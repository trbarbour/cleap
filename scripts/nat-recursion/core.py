"""Compiles core's own sources again, in dependency order, over the compiled files of a toolchain.

    core.py TOOLCHAIN STATE LIMIT PACKAGE ...

A file is compiled when it, or something it imports, isn't in STATE yet. STATE lists what is done, so the program can
be stopped and started again. LIMIT is in seconds; with 0 it only says whether all is done. The exit code is 0 if all
is, 1 if a file failed, and 3 if the time ran out first. The compiled files are replaced, never written through, since a
toolchain made with hard links shares them.
"""
import sys, re, subprocess, time, os, concurrent.futures as cf
from pathlib import Path

tc, state, limit, pkgs = Path(sys.argv[1]).resolve(), Path(sys.argv[2]), float(sys.argv[3]), sys.argv[4:]
src, lib = tc / "src/lean", tc / "lib/lean"
tmp = Path(str(state.resolve()) + ".tmp"); tmp.mkdir(parents=True, exist_ok=True)
IMPORT = re.compile(r"^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)\s*$")

def header(text: str) -> tuple[list[str], bool]:
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    out, prelude = [], False
    for line in text.splitlines():
        line = line.split("--")[0].strip()
        if not line or line == "module": continue
        if line == "prelude": prelude = True; continue
        m = IMPORT.match(line)
        if not m: break
        out.append(m.group(1))
    return out, prelude

files = {}
for p in pkgs:
    for f in [src / f"{p}.lean", *sorted((src / p).rglob("*.lean"))]:
        files[".".join(f.relative_to(src).with_suffix("").parts)] = f
deps = {}
for m, f in files.items():
    imports, prelude = header(f.read_text(encoding="utf-8"))
    deps[m] = [d for d in imports + ([] if prelude else ["Init"]) if d in files]
done = set(state.read_text().split()) if state.exists() else set()
start = time.time()

def build(m: str) -> tuple[str, int, str, float]:
    t = time.time(); o = tmp / m
    r = subprocess.run([tc / "bin/lean", "-j1", "-o", f"{o}.olean", "-i", f"{o}.ilean", files[m].relative_to(src)],
                       cwd=src, capture_output=True, text=True)
    if r.returncode == 0:
        target = lib.joinpath(*m.split("."))
        for g in tmp.glob(m + ".*"):
            ext = g.name[len(m):]
            if ext.split(".")[1] in ("olean", "ilean", "ir"): os.replace(g, str(target) + ext)
    return m, r.returncode, r.stdout + r.stderr, time.time() - t

failed: dict[str, str] = {}
users: dict[str, list[str]] = {}
left = {m: {d for d in ds if d not in done} for m, ds in deps.items() if m not in done}
for m, ds in left.items():
    for d in ds: users.setdefault(d, []).append(m)
ready = sorted(m for m, ds in left.items() if not ds)
with cf.ThreadPoolExecutor(4) as pool, open(state, "a") as log:
    running = set()
    while ready or running:
        while ready and len(running) < 8 and time.time() - start < limit:
            running.add(pool.submit(build, ready.pop(0)))
        if not running: break
        fin, running = cf.wait(running, return_when=cf.FIRST_COMPLETED)
        for f in fin:
            m, code, out, dt = f.result()
            if code: failed[m] = out; print(f"FAILED {m}\n{out[:1500]}", flush=True); continue
            done.add(m); log.write(m + "\n"); log.flush()
            for u in users.get(m, []):
                left[u].discard(m)
                if not left[u]: ready.append(u)
print(f"{len(done)} of {len(files)} done, {len(failed)} failed, {time.time() - start:.0f} s")
if failed: sys.exit(1)
if len(done & files.keys()) != len(files): sys.exit(3)
