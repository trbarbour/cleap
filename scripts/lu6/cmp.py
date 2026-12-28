import json,glob,collections,re
B={}
for f in glob.glob('/tmp/all/out/*.log'):
    for l in open(f):
        if l.startswith('BOTH\t'):
            r=json.loads(l[5:]); B.setdefault(r['key'],{})[r['side']]=r
def cls(r):
    if len(r['said'])!=1: return ('?',len(r['said']))
    m=r['said'][0]; t=m['text']
    if m['error']:
        return ('both' if 'undecided: the query' in t else 'limit' if re.search('heartbeats|recursion depth',t) else 'error',)
    way='direct'
    if t.startswith('asked the query'): way='table'; t=t.split(':\n',1)[1]
    v='yes' if t.startswith('has a result') else 'no' if re.match('no result|this value is excluded|excluded|certified',t) else 'open:'+t[:14]
    return (way,v)
C=collections.Counter(); bad=[]
for k,s in B.items():
    if len(s)<2: continue
    o,n=cls(s['old']),cls(s['new']); g=k.split('|')[0]
    same=[m['text'] for m in s['old']['said']]==[m['text'] for m in s['new']['said']]
    C[g,o,n,same]+=1
    vo,vn=o[-1],n[-1]
    if vo in('yes','no') and vn!=vo: bad.append((k,o,n))
for x,c in sorted(C.items(),key=str): print(c,*x)
print(len(B),'requests; lost or changed answers:',bad)
sl=sorted(((s['new']['beats']-s['old']['beats'],s['new']['us']/1e3-s['old']['us']/1e3,k,cls(s['old']),cls(s['new'])) for k,s in B.items() if len(s)==2),reverse=True)
for x in sl[:6]: print('beats+',x)
for x in sorted(sl,key=lambda x:-x[1])[:8]: print('ms+',x)
print('ms total',sum(s['old']['us'] for s in B.values() if len(s)==2)/1e6,sum(s['new']['us'] for s in B.values() if len(s)==2)/1e6)
