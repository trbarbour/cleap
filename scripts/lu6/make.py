import re,sys,subprocess
from itertools import batched
from pathlib import Path
R=Path('/home/user/cleap/scripts'); O=Path('/tmp/all/files'); O.mkdir(exist_ok=True)
for d in ('m143','m145'): pass
import importlib.util
def load(n,p):
    s=importlib.util.spec_from_file_location(n,p); m=importlib.util.module_from_spec(s); sys.modules[n]=m; s.loader.exec_module(m); return m
sys.path[:0]=[str(R/'lu3')]
m143=load('m143',R/'m143/measure.py'); lu4=load('lu4',R/'lu4/measure.py'); q=load('queries',R/'m135b/queries.py')
qs=lambda s:'"'+s.replace('\\','\\\\').replace('"','\\"')+'"'
turn=0
def both(g,k,t,w=''):
    global turn; turn+=1
    return f'{w}both_time {qs(g+"|"+k)} {turn} {t}\n'
rs=m143.everything()
for k in range(4):
    p=rs[k::4]
    (O/f'sums{k}.lean').write_text('import Both\n'+''.join(f'import {m}\n' for m in sorted({r.module for r in p}))+''.join(r.at_place([both(r.group,r.key,r.term)]) for r in p))
for f in (lu4.weeks,lu4.places,lu4.hard):
    for i,t in enumerate(f()):
        seen=set(); L=[]
        for x in t.replace('import Clock','import Both').split('\n'):
            m=re.fullmatch(r'(open .* in )?lu4_time "([^|]*)\|(show|find)\|(.*?)" #logic_neg_(?:show|find) (.*)',x)
            if m is None: L.append(x)
            elif m[3]=='find' and (m[2],m[4]) not in seen:
                seen.add((m[2],m[4])); L.append(both(m[2],m[4].replace('\\"','"').replace('\\\\','\\'),m[5],m[1] or ''))
        (O/f'{f.__name__}{i}.lean').write_text('\n'.join(L))
subprocess.run(['python3','-B',str(R/'m135/asked.py'),'/tmp/all/s','1351','24'],check=True)
HEAD='import Both\nimport Cleap.Bridge.AddRefRec\nopen Cleap.Std (N)\nopen Cleap.Bridge Cleap.Bridge.NegTable\nset_option maxRecDepth 100000\n'
for i,some in enumerate(batched(q.chosen(Path('/tmp/all/s')),13)):
    T=HEAD
    for text in some:
        name,n,guards=text.split('\t'); s='q_'+''.join(c if c.isalnum() else '_' for c in name)
        free='; '.join(f'let x{j} : N := free' for j in range(int(n)))
        body=' &> '.join([*map(q.guard,guards.split(';')),'x0'])
        T+=f'@[logic] def {s} : N :=\n  {free}\n  {body}\n#logic_graph {s}\n#logic_neg_table {s} rules [{q.TABLE}]\n'+both('sample',name,f'({s}.replyAny (Request.any {s}.input) (⟨0, Cleap.Bridge.defaultSchedule, 2⟩ : RunReport {s}.ctx {s}.L))')
    (O/f'sample{i}.lean').write_text(T)
