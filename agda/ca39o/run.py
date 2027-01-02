"""Check LF framing independently, including empty frames and every byte split."""
import itertools
import subprocess
import sys

EXACT = b'e 9 9 9 9 0 1 36 2 1 1 0'
LONG = b'e 9 9 9 9 0 1 9 2 1 1 2 0 1000 0'
GOOD = (b'g 24 2',EXACT,b'9 0 1+0')


def model(line,l,d):
    if len(line)>l:
        return b'too long'
    ns = line.split(b' ')[1:]
    if any(not x.isdigit() for x in ns):
        return b'malformed'
    if any(len(x.lstrip(b'0'))>d for x in ns):
        return b'too many digits'
    return b'fine'


def cases():
    for k in range(6):
        for word in itertools.product(b' 09x',repeat=k):
            line = b'e'+bytes(word)
            for l in (k,k+1):
                for d in (0,1,2):
                    yield f'v {l} {d}'.encode(),line,model(line,l,d)
    for c in range(256):
        if c!=10:
            line = b'e '+bytes([c])
            yield b'v 3 1',line,model(line,3,1)
    for n in range(10000):
        for zeros in (0,5):
            w = str(n).encode()
            yield b'p 20 4',b'p '+b'0'*zeros+w,w+b' '+w
    for bad in [(b'g 99 3',LONG,b'too many digits'),
                (b'g 4 1',b'e 1x0',b'too long'),
                (b'g 5 1',b'e 10x',b'malformed'),
                (b'g 20 1',b'e 00\r',b'malformed'),
                (b'g 1000000 0',EXACT,b'no limits'),
                (b'v 0 1000000',b'',b'no limits'),
                (b'g '+b'0'*18+b' 0',b'',b'no limits'),
                (b'n',EXACT,b'no limits'),
                (b'',b'',b'no limits')]:
        yield bad
        yield GOOD
    yield b'g 99 4',LONG,b'9 0 1+0'
    yield b'v 999999 999999',EXACT,b'fine'
    for k in [4095,4096,4097,65536]:
        yield b'v 999999 1', b'e '+b'0'*k+b'9', b'fine'
        yield b'g 99 9',b'e x'+b'0'*k,b'too long'
        yield GOOD


def run():
    rows = list(cases())
    data = b''.join(a+b'\n'+b+b'\n' for a,b,_ in rows)
    for arg in ('byte','seven','default'):
        p = subprocess.run([sys.argv[1],arg], input=data,capture_output=True,check=True,timeout=120)
        for row,got in zip(rows,p.stdout.splitlines(),strict=True):
            assert got==row[2],(arg,row,got)
        print(arg,len(rows),'pairs',len(data),'bytes')
    for tail in [b'',b'v',b'v 10 1\n',b'v 10 1\ne 1']:
        p = subprocess.run([sys.argv[1]],input=tail,capture_output=True,check=True,timeout=10)
        assert p.stdout==(b'incomplete frame\n' if tail else b'')
    print('four EOF cases')


if __name__=='__main__':
    run()
