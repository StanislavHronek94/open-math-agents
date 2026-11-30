import gzip,json,re,os,sys
d=json.load(gzip.open('data/extra3.json.gz','rt'))
have=set(f[3:-5] for f in os.listdir('statements') if f.startswith('mo-'))
taken=set(json.load(open(sys.argv[1])))
seen=set(int(x) for x in open(sys.argv[2]).read().split())
BAD={'ag.algebraic-geometry','set-theory','lo.logic','ct.category-theory','at.algebraic-topology','modular-forms','elliptic-curves','automorphic-forms','iwasawa-theory','galois-representations','abelian-varieties','dg.differential-geometry','ap.analysis-of-pdes','mp.mathematical-physics','reference-request','soft-question','oa.operator-algebras','qa.quantum-algebra','motives','arithmetic-geometry','homological-algebra','rt.representation-theory','big-list','teaching','career','ho.history-overview','algorithms','computational-complexity','na.numerical-analysis','st.statistics','sg.symplectic-geometry','kt.k-theory-and-homology','mathematical-finance','quantum-mechanics','physics'}
KW=re.compile(r'(is it true|prove that|conjecture|is this true|true that|always|must|does it follow|holds? for all|holds? for every|is it possible|show that)',re.I)
OE=re.compile(r'(^(what|how many|which|characteri|find |references?|how |why )|reference|literature|asymptotic|estimate|bound on|bounds on|closed form|closed-form|algorithm|name)',re.I)
out=[]
for r in d['rows']:
    i,t,f,tags,sc,v,a,dt,au,b=r
    if str(i) in have or i in taken or i in seen: continue
    if len(b)>=1199: continue
    if OE.search(t.strip()): continue
    if not KW.search(b): continue
    if set(tags)&BAD: continue
    out.append((sc,i,t,tags))
out.sort(reverse=True)
print(len(out))
for o in out[:int(sys.argv[3])]: print(o[0],o[1],o[2][:100],','.join(o[3][:3]))
