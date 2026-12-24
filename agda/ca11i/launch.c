/* Step CA11I: a small launcher, so that the peak resident memory that Linux reports for a program is the program's own.

       launch <fork|spawn> <seconds, 0 for no limit> <report> <ballast MiB> <keep|free> <program> [argument...]

   Linux keeps `ru_maxrss` through exec: what was resident in the image that called exec is counted with the program. After
   `fork` that is the child's copy of the launcher, and after `posix_spawn`, which shares the launcher's memory until exec,
   it is the launcher's own peak so far. So the figure is max(launcher's part, program's peak). The report says what the
   launcher's peak was: a `maxrss_kib` above `launcher_peak_kib` is the program's, and any other is only an upper bound.

   The ballast is anonymous memory that the launcher touches before it starts the program, and gives back if told `free`.
   It is there to show the effect; a measurement uses `fork 0 <report> 0 free`.

   Input and output are the caller's. The report is written once the program has ended, whatever way it ended:

       outcome=exit|signal|timeout|nostart   code=<exit code, signal or errno>
       launcher_peak_kib=  maxrss_kib=  user_us=  system_us=  elapsed_ns=

   `maxrss_kib` is that of the one largest process among the program and the descendants that it waited for, not a sum. */
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <spawn.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

extern char **environ;

static volatile sig_atomic_t timed_out = 0;
static volatile pid_t child = 0;

static void die(const char *what) {
    fprintf(stderr, "launch: %s: %s\n", what, strerror(errno));
    exit(2);
}

static void on_alarm(int signal_number) {
    (void)signal_number;
    timed_out = 1;
    kill(-child, SIGKILL);              /* the program's process group, so what it started goes too */
}

/* The peak of this very image. getrusage would give the caller's peak as well, by the effect described above. */
static long own_peak_kib(void) {
    FILE *status = fopen("/proc/self/status", "r");
    char line[256];
    long kib = -1;
    if (!status) die("/proc/self/status");
    while (fgets(line, sizeof line, status))
        if (sscanf(line, "VmHWM: %ld kB", &kib) == 1) break;
    fclose(status);
    if (kib < 0) { errno = ENODATA; die("VmHWM"); }
    return kib;
}

static long number(const char *text, long most) {
    char *end;
    errno = 0;
    long value = strtol(text, &end, 10);
    if (errno || end == text || *end || value < 0 || value > most) { errno = EINVAL; die(text); }
    return value;
}

/* 0, or the errno of a program that couldn't be started. */
static int start_by_fork(char **command) {
    int told[2], failed = 0;
    if (pipe2(told, O_CLOEXEC)) die("pipe2");
    pid_t pid = fork();
    if (pid < 0) die("fork");
    if (pid == 0) {
        setpgid(0, 0);
        execvp(command[0], command);
        failed = errno;
        if (write(told[1], &failed, sizeof failed) < 0) _exit(126);
        _exit(127);
    }
    setpgid(pid, pid);                  /* on both sides, so that it holds from here on; fails harmlessly after the exec */
    child = pid;
    close(told[1]);
    ssize_t got;
    do got = read(told[0], &failed, sizeof failed); while (got < 0 && errno == EINTR);
    close(told[0]);
    return got == (ssize_t)sizeof failed ? failed : 0;
}

static int start_by_spawn(char **command) {
    posix_spawnattr_t attributes;
    pid_t pid = 0;
    if (posix_spawnattr_init(&attributes) || posix_spawnattr_setflags(&attributes, POSIX_SPAWN_SETPGROUP)
        || posix_spawnattr_setpgroup(&attributes, 0)) die("posix_spawnattr");
    int failed = posix_spawnp(&pid, command[0], NULL, &attributes, command, environ);
    posix_spawnattr_destroy(&attributes);
    child = pid;
    return failed;
}

int main(int argc, char **argv) {
    if (argc < 7 || (strcmp(argv[1], "fork") && strcmp(argv[1], "spawn")) || (strcmp(argv[5], "keep") && strcmp(argv[5], "free"))) {
        fputs("launch <fork|spawn> <seconds> <report> <ballast MiB> <keep|free> <program> [argument...]\n", stderr);
        return 2;
    }
    long seconds = number(argv[2], 1000000);
    size_t ballast = (size_t)number(argv[4], 1 << 20) << 20;
    FILE *report = fopen(argv[3], "we");         /* closed on exec */
    if (!report) die(argv[3]);
    if (ballast) {
        char *memory = mmap(NULL, ballast, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        if (memory == MAP_FAILED) die("mmap");
        for (size_t i = 0; i < ballast; i += 4096) ((volatile char *)memory)[i] = 1;
        if (!strcmp(argv[5], "free") && munmap(memory, ballast)) die("munmap");
    }
    struct sigaction action = { .sa_handler = on_alarm };
    if (sigaction(SIGALRM, &action, NULL)) die("sigaction");

    struct timespec began, ended;
    clock_gettime(CLOCK_MONOTONIC, &began);
    int failed = strcmp(argv[1], "fork") ? start_by_spawn(argv + 6) : start_by_fork(argv + 6);
    if (!failed && seconds) alarm((unsigned)seconds);

    int status = 0;
    struct rusage usage = { 0 };
    if (child) {
        siginfo_t info;                          /* first only look, so that the alarm can't meet a pid that is free again */
        while (waitid(P_PID, (id_t)child, &info, WEXITED | WNOWAIT)) if (errno != EINTR) die("waitid");
        clock_gettime(CLOCK_MONOTONIC, &ended);
        alarm(0);
        if (wait4(child, &status, 0, &usage) != child) die("wait4");
    } else ended = began;

    const char *outcome = failed ? "nostart" : timed_out ? "timeout" : WIFSIGNALED(status) ? "signal" : "exit";
    int code = failed ? failed : WIFSIGNALED(status) ? WTERMSIG(status) : WEXITSTATUS(status);
    long long elapsed = (ended.tv_sec - began.tv_sec) * 1000000000LL + (ended.tv_nsec - began.tv_nsec);
    fprintf(report, "outcome=%s\ncode=%d\nlauncher_peak_kib=%ld\nmaxrss_kib=%ld\nuser_us=%lld\nsystem_us=%lld\nelapsed_ns=%lld\n",
            outcome, code, own_peak_kib(), usage.ru_maxrss, usage.ru_utime.tv_sec * 1000000LL + usage.ru_utime.tv_usec,
            usage.ru_stime.tv_sec * 1000000LL + usage.ru_stime.tv_usec, elapsed);
    if (fclose(report)) die("report");
    return 0;                                    /* the launcher did its work; how the program ended is in the report */
}
