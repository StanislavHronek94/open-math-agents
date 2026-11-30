import pickle, time
from sympy import QQ
from sympy.polys.matrices import DomainMatrix
M10,M8,M12,cols,rhs=pickle.load(open('sys.pkl','rb'))
idx={m:i for i,m in enumerate(M12)}
nr=len(M12); nc=len(cols)
for s in (1,-1):
    t0=time.time()
    A=[[QQ(0)]*(nc+1) for _ in range(nr)]
    for j,col in enumerate(cols):
        for i,v in col.items(): A[i][j]=QQ(int(v))
    for m,cf in rhs[s]:
        A[idx[m]][nc]=QQ(cf.p,cf.q) if hasattr(cf,'p') else QQ(int(cf))
    dm=DomainMatrix(A,(nr,nc+1),QQ).to_sparse()
    R,piv=dm.rref()
    ok = nc not in piv
    print("sign",s,"rank",len(piv),"consistent",ok,time.time()-t0)
    if ok:
        Rd=R.to_dense().rep.to_ddm() if hasattr(R.to_dense().rep,'to_ddm') else R.to_dense().rep
        sol=[QQ(0)]*nc
        for r,pc in enumerate(piv):
            sol[pc]=Rd[r][nc]
        pickle.dump((s,[(x.numerator,x.denominator) for x in sol]),open('sol.pkl','wb'))
        nz=sum(1 for x in sol if x!=0); print("nonzeros",nz, "max den",max(x.denominator for x in sol))
