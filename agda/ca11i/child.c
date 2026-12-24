/* Step CA11I: the smallest program to measure, which knows its own peak.

       child <MiB> <exit code, or 'killed', or 'waits'>

   It touches that much memory, prints the peak resident memory of its own image in KiB (VmHWM, which starts afresh at
   exec, unlike ru_maxrss), and ends in the way it is told. */
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    size_t bytes = (size_t)atol(argv[1]) << 20;
    char *memory = bytes ? malloc(bytes) : NULL;
    if (bytes && !memory) return 2;
    for (size_t i = 0; i < bytes; i += 4096) ((volatile char *)memory)[i] = 1;
    FILE *status = fopen("/proc/self/status", "r");
    char line[256];
    if (!status) return 2;
    while (fgets(line, sizeof line, status))
        if (!strncmp(line, "VmHWM:", 6)) printf("%ld\n", atol(line + 6));
    fflush(stdout);
    if (!strcmp(argv[2], "killed")) raise(SIGKILL);
    if (!strcmp(argv[2], "waits")) for (;;) pause();
    return atoi(argv[2]);
}
