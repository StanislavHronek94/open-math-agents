import gzip,json,re,os,sys
d=json.load(gzip.open('data/extra3.json.gz','rt'))
have=set(f[3:-5] for f in os.listdir('statements') if f.startswith('mo-'))
taken=set(json.load(open(sys.argv[1]))) if len(sys.argv)>1 and os.path.exists(sys.argv[1]) else set()
EL={'inequalities','elementary-number-theory','polynomials','linear-algebra','matrices','real-analysis','sequences-and-series','prime-numbers','integer-sequences','divisors-multiples','matrix-theory','convexity','binomial-coefficients','combinatorial-identities','finite-groups','permutations','recurrences','trigonometry','euclidean-geometry','partitions','continued-fractions','diophantine-equations','determinants','eigenvalues','positive-matrices','calculus','integration','graph-theory','co.combinatorics','nt.number-theory','ca.classical-analysis-and-odes','gr.group-theory','fa.functional-analysis','cv.complex-variables','gn.general-topology','pr.probability','additive-combinatorics','finite-fields','arithmetic-progression','real-polynomials','power-series','special-functions','analytic-number-theory'}
BAD={'ag.algebraic-geometry','set-theory','lo.logic','ct.category-theory','at.algebraic-topology','modular-forms','elliptic-curves','automorphic-forms','iwasawa-theory','galois-representations','abelian-varieties','dg.differential-geometry','ap.analysis-of-pdes','mp.mathematical-physics','reference-request','soft-question','oa.operator-algebras','qa.quantum-algebra','motives','sobolev-spaces','stochastic-processes','computational-complexity','algorithms','big-list','arithmetic-geometry','homological-algebra','rt.representation-theory'}
KW=re.compile(r'(is it true|prove that|show that|conjecture|is there|does there exist|do there exist|is this true|true that|can one prove|always|must|for all|for every|does it follow|is it possible)',re.I)
OE=re.compile(r'(^(what|how many|which|characteri|find |references?|how |why )|reference|literature|known\?|asymptotic|estimate|bound on|bounds on)',re.I)
out=[]
for r in d['rows']:
    i,t,f,tags,sc,v,a,dt,au,b=r
    if str(i) in have or i in taken: continue
    if len(b)>=1199: continue
    if OE.search(t.strip()): continue
    if not KW.search(b+' '+t): continue
    if not (set(tags)&EL) or (set(tags)&BAD): continue
    out.append((sc,i,t,tags))
out.sort(reverse=True)
print(len(out))
for o in out[:int(sys.argv[2]) if len(sys.argv)>2 else 300]: print(o[0],o[1],o[2][:100],','.join(o[3][:3]))
