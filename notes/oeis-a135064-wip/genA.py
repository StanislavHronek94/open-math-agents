import pickle
M10,M8,M12,cols,rhs=pickle.load(open('sys.pkl','rb'))
s,sol=pickle.load(open('sol.pkl','rb'))
V="abcd"
def mono(m):
    parts=[]
    for v,e in zip(V,m):
        if e==1: parts.append(v)
        elif e>1: parts.append(f"{v}^{e}")
    return "*".join(parts) if parts else "1"
def poly(ms,cs):
    out=[]
    for m,(p,q) in zip(ms,cs):
        if p==0: continue
        assert q==1
        t=mono(m)
        out.append(("+" if p>0 else "-")+" "+(f"{abs(p)}*{t}" if abs(p)!=1 or t=="1" else t))
    # wrap lines
    lines=[]; cur="     "
    for t in out:
        if len(cur)+len(t)>95: lines.append(cur); cur="     "
        cur+=" "+t
    lines.append(cur)
    return "\n".join(lines).replace("      +","      ",1) if out[0].startswith("+") else "\n".join(lines)
A2=poly(M10,sol[:len(M10)]); A4=poly(M8,sol[len(M10):])
E2="a*b+a*c+a*d+a*e+b*c+b*d+b*e+c*d+c*e+d*e"
E3="a*b*c+a*b*d+a*b*e+a*c*d+a*c*e+a*d*e+b*c*d+b*c*e+b*d*e+c*d*e"
E4="a*b*c*d+a*b*c*e+a*b*d*e+a*c*d*e+b*c*d*e"
E5="a*b*c*d*e"
TH="a*b+b*c+c*d+d*e+e*a"
DL="(a-b)*(a-c)*(a-d)*(a-e)*(b-c)*(b-d)*(b-e)*(c-d)*(c-e)*(d-e)"
lean=f'''import Mathlib

namespace OMA.A135064

/-- The pentagonal resolvent identity for a quintic with e1 = e2 = e4 = 0. -/
theorem pent_id {{R : Type*}} [CommRing R] (a b c d e : R) (h1 : a + b + c + d + e = 0)
    (h2 : {E2} = 0)
    (h4 : {E4} = 0) :
    ({TH}) ^ 6 - 25 * ({E3}) * ({E5}) * ({TH}) ^ 2
      - ({DL}) * ({TH})
      - ({E3}) ^ 4 = 0 := by
  obtain rfl : e = -(a + b + c + d) := by linear_combination h1
  linear_combination
    ({A2}) * h2 +
    ({A4}) * h4

end OMA.A135064
'''
open('/opt/lean/fc/W/P1.lean','w').write(lean)
print(len(lean))
