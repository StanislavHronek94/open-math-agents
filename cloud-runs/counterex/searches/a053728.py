# Exact target OMA.S_oeis_a053728.main: for every prime p>7 there is n>=1 with aliquotSum n = p.
# Witness search: n = q*r with q<r distinct primes has aliquotSum = 1+q+r, so it suffices that p-1 = q+r, q<r primes.
# Also n = q^2 gives 1+q. Search p up to N; report any p with no such witness (would then need full search, n <= (p-1)^2).
import sys
N=int(sys.argv[1]); M=N+2
s=bytearray([1])*(M+1); s[0]=s[1]=0
for i in range(2,int(M**.5)+1):
    if s[i]: s[i*i::i]=bytearray(len(s[i*i::i]))
P=[i for i in range(M+1) if s[i]]
bad=[]
for p in P:
    if p<=7: continue
    m=p-1; ok=s[p-1] # q^2 case: aliquotSum(q^2)=1+q
    if not ok:
        for q in P:
            if 2*q>=m: break
            if s[m-q]: ok=True; break
    if not ok: bad.append(p)
print("checked primes 7<p<=%d: %d without a q*r or q^2 witness: %s"%(N,len(bad),bad[:20]))
