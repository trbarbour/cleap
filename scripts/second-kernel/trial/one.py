"""TRIAL, never to land. one.py LIMIT_S MODULE NAME: what each kernel says of the closure of one constant, and at what cost."""
import os, subprocess, sys, time
lim, m, n = int(sys.argv[1]), sys.argv[2], sys.argv[3]
b = subprocess.run(["lean", "--print-prefix"], check=True, capture_output=True, text=True).stdout.strip() + "/bin/"
f = f"{os.environ['RUNNER_TEMP']}/{os.getpid()}.ndjson"
with open(f, "wb") as o:
    r = subprocess.run([b + "leanexport", m, "--", n], stdout=o, stderr=subprocess.PIPE)
if r.returncode:
    print("ROW", m, n, "EXPORT", r.stderr.decode()[:200].replace("\n", " "), flush=True); sys.exit()
row = [m, n, str(os.path.getsize(f) >> 10)]
for what, cmd in (("con-ron", [b + "con-ron", "--verified", "--jobs=1", f]), ("lean", [b + "leanchecker", "--from-export", f])):
    t = time.time(); log = f + ".log"
    with open(log, "wb") as o:
        p = subprocess.Popen(cmd, stdout=o, stderr=subprocess.STDOUT)
        peak, code = 0, None
        while True:
            pid, st, ru = os.wait4(p.pid, os.WNOHANG)
            if pid: code, peak = os.waitstatus_to_exitcode(st), ru.ru_maxrss >> 10; break
            if time.time() - t > lim: p.kill(); os.wait4(p.pid, 0); code = "LIMIT"; break
            time.sleep(.05)
    last = (open(log, errors="replace").read().strip().splitlines() or [""])[-1][:150]
    row += [what, str(code), f"{time.time()-t:.1f}s", f"{peak}MB"] + ([last] if code else [])
print("ROW", " | ".join(row), flush=True); os.remove(f)
