"""Single-process crashes at write boundaries in a fresh private directory."""
import os
import tempfile
from pathlib import Path

FIRST = b"0,1 | 20 cut\n"
NEXT = b"2,0 | 40 exhausted\n"
TAIL = NEXT[:8]
EXIT = 73


def run(root, stop):
    """Complete records in these fixtures are known valid. Stage with a fresh name."""
    path = root / "screen"
    raw = path.read_bytes()
    keep = raw[:raw.rfind(b"\n") + 1]
    yield "read"
    with tempfile.NamedTemporaryFile(dir=root, delete=False, buffering=0) as temp:
        yield "create"
        for c in keep:
            if temp.write(bytes([c])) != 1:
                raise IOError("short stage write")
            yield "write"
        os.fsync(temp.fileno())
        yield "flush"
    yield "close"
    os.replace(temp.name, path)
    yield "replace"
    directory = os.open(root, os.O_RDONLY | os.O_DIRECTORY)
    try:
        os.fsync(directory)
        yield "directory"
    finally:
        os.close(directory)
    if stop:
        return
    with path.open("ab", buffering=0) as out:
        yield "reopen"
        for c in NEXT:
            if out.write(bytes([c])) != 1:
                raise IOError("short append")
            yield "append"
        os.fsync(out.fileno())
        yield "append-flush"
    yield "append-close"


def crash(root, index, recovery_only):
    pid = os.fork()
    if pid == 0:
        try:
            for i, _ in enumerate(run(root, recovery_only)):
                if i == index:
                    os._exit(EXIT)
        finally:
            os._exit(1)
    _, status = os.waitpid(pid, 0)
    assert os.waitstatus_to_exitcode(status) == EXIT
    return (root / 'screen').read_bytes()


def exercise(root):
    path = root / 'screen'
    path.write_bytes(FIRST + TAIL)
    operations = list(run(root, False))
    assert path.read_bytes() == FIRST + NEXT
    pairs = 0
    for i, op in enumerate(operations):
        path.write_bytes(FIRST + TAIL)
        seen = crash(root, i, False)
        before = i < operations.index("replace")
        n = operations[:i+1].count("append")
        assert seen == FIRST + (TAIL if before else NEXT[:n]), (i, op, seen)
        kept = FIRST + NEXT if n == len(NEXT) else FIRST
        retry = list(run(root, True))
        assert path.read_bytes() == kept
        for j, second in enumerate(retry):
            path.write_bytes(seen)
            again = crash(root, j, True)
            expected = seen if j < retry.index("replace") else kept
            assert again == expected, (i, j, second, again)
            # The owner supplies a new record only if its previous one was incomplete.
            list(run(root, kept == FIRST + NEXT))
            assert path.read_bytes() == FIRST + NEXT
            pairs += 1
    print(len(operations), "first stops,", pairs, "second stops, exact final file")
    path.write_bytes(b"0,1 ")
    with path.open("ab") as f:
        f.write(FIRST)
    assert path.read_bytes() == b"0,1 0,1 | 20 cut\n"
    print("unsafe append reproduced the glued line")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        exercise(Path(folder))
