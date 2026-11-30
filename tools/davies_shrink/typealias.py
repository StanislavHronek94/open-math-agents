import re,sys,os,pickle
sys.path.insert(0,os.path.dirname(__file__))
from minify import PAIRS
HERE=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
inp,out,names=sys.argv[1],sys.argv[2],sys.argv[3].split(',')
D=pickle.load(open(os.path.join(HERE,'dset.pkl'),'rb'))
consts=set(l.strip() for l in open(os.path.join(HERE,'consts.txt'),encoding='utf-8'))
s=open(inp,encoding='utf-8').read()
alltok=set(re.findall(r"[\w'!?₀-₉]+",s))
lines=s.split('\n')
skip=re.compile(r'\s*(open|namespace|end|import|set_option)\b')
def gen():
    for o in list(range(0x3b1,0x3ca))+list(range(0x391,0x3aa))+list(range(0x3ca,0x3fc)):
        import unicodedata
        if o in (0x3bb,0x3a0,0x3a3) or not chr(o).isalpha() or unicodedata.category(chr(o))=='Cn': continue
        yield chr(o)
    a='abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ'
    for x in a:
        for y in a+'0123456789_':
            for z in a+'0123456789_': yield x+y+z
g=gen(); mp={}
for t in names:
    pat=re.compile(r"(?<![\w.'@])"+re.escape(t)+r"(?![\w'!?.])")
    prev=set();nxt=set()
    for l in lines:
        if skip.match(l) or 'OMA.solution' in l: continue
        for m in pat.finditer(l):
            if m.start()>0: prev.add(l[m.start()-1])
            if m.end()<len(l): nxt.add(l[m.end()])
    while True:
        c=next(g)
        if c in D or c in alltok or c in consts: continue
        if all(p+c[0] not in PAIRS for p in prev) and all(c[-1]+q not in PAIRS for q in nxt): break
    mp[t]=(c,pat)
res=[]
for l in lines:
    if skip.match(l) or 'OMA.solution' in l: res.append(l); continue
    for t,(c,pat) in mp.items(): l=pat.sub(c,l)
    res.append(l)
i=0
while i<len(res) and not res[i].startswith('noncomputable section'): i+=1
i+=1
res[i:i]=['abbrev %s:=@%s'%(c,t) for t,(c,_) in mp.items()]
o='\n'.join(res); open(out,'w',encoding='utf-8').write(o); print(len(o.encode()))
