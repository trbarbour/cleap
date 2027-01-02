"""Exercise both compiled readers against the landed independent account."""
import importlib.util
from pathlib import Path
import subprocess
import sys

sys.dont_write_bytecode = True
spec = importlib.util.spec_from_file_location('ca38n_run', Path(__file__).resolve().parents[1]/'ca38n/run.py')
assert spec and spec.loader
r = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = r
spec.loader.exec_module(r)


class Check:
    def __init__(self, path):
        self.path = path

    def ask(self, requests, counts=None):
        lines = []
        for s in requests:
            lines.append(s)
            if s.startswith('fH '):
                lines.append('nH '+s[3:])
        result = subprocess.run([self.path], input='\n'.join(lines)+'\n', capture_output=True,
                                text=True, check=True, timeout=180)
        replies = result.stdout.splitlines()
        assert len(replies) == len(lines)
        out = []
        answers = iter(replies)
        for s in requests:
            got = next(answers)
            if s.startswith('fH '):
                assert got == next(answers), s
            out.append(got)
        return out


def tiny():
    plan = r.tree(1,2)
    req = r.requested(9,(),plan)
    a = r.spot_of(r.rows(req,tuple(r.names_of(plan)))[0].text)
    return r.Load('one short place',r.caller_of(req),r.text(r.shared(req,[a])))


def faults(program):
    x = tiny()
    req = x.caller.request
    a, = r.read(x.text).spots
    for name, refs in [('duplicate',(0,1)), ('duplicate and late bad reference',(0,1,2))]:
        t = r.text(r.a_shared(r.VERSION, req, (a,a), refs))
        for lead in ('','0'):
            s = lead+t
            expected = r.strictly(x.caller,s,1)
            assert list(program.ask([f'fH 1. {r.asking(req)} {s}'])) == [expected]
            print(name, 'bad header' if lead else 'normal header', expected, sep=' | ')
    assert list(program.ask(['fH '+s for s in ('',' ','  ','   ','1. 2. x','0 0 0','0 0 0 ')])) == ['not a request']*7


if __name__ == '__main__':
    program = Check(Path(sys.argv[1]).resolve())
    faults(program)
    print(*r.compared(program), sep='\n')
