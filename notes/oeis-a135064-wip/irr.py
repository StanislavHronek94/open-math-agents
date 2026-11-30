def fibs(N):
    f=[0,1]
    for i in range(N): f.append(f[-1]+f[-2])
    return f
f=fibs(400)
def good(p,n):
    n%=p
    for x in range(p):
        if (x**5-10*n*x*x-24*n)%p==0: return False
    for u in range(p):
        for v in range(p):
            c=-10*n+2*u*v-u**3
            b=u*u-v
            if (b*v+c*u)%p==0 and (c*v+24*n)%p==0: return False
    return True
bad=[]
for j in range(72):
    n=f[2*j]+f[2*j+2]
    g=[p for p in (17,19,23) if good(p,n)]
    if not g: bad.append(j)
print("bad",bad, f[144]%7429, f[143]%7429)
for ps in [(3,5,7,11,13,17,19,23,29,31)]:
    pass
J={17:[],19:[],23:[]}
for j in range(72):
    n=f[2*j]+f[2*j+2]
    for p in (17,19,23):
        if good(p,n):
            J[p].append(j); break
import json; json.dump(J,open('J.json','w')); print(J)
