from sympy import symbols, Poly, expand, Rational
x,u,e,t,d=symbols('x u e t d')
Hu=25*u**4+(1000*x**4-1620*x**2)*u**3+(10000*x**8-48600*x**6+37350*x**4-810)*u**2+(-324000*x**10+747000*x**8-364500*x**6-16200*x**4+26244*x**2)*u+2624400*x**12-3645000*x**10+1265625*x**8+262440*x**6-182250*x**4+6561
U3=((45*x+3)**2+246+e)/Rational(125)
P=Poly(expand(125**4*Hu.subs(u,U3).subs(x,64+t)),t,e)
terms=[]
for (i,j),c in P.terms():
    assert c>0 and c==int(c)
    m="*".join(([f"t^{i}"] if i>1 else (["t"] if i==1 else []))+([f"e^{j}"] if j>1 else (["e"] if j==1 else [])))
    terms.append(f"{int(c)}*{m}" if m else f"{int(c)}")
body=" +\n      ".join(terms)
Hd=str(expand(Hu.subs(u,d**2))).replace("**","^")
lean=f'''import Mathlib

namespace OMA.A135064

theorem region3 (x d : ℤ) (hx : 64 ≤ x) (hd : (45 * x + 3) ^ 2 + 246 ≤ 125 * d ^ 2) :
    0 < {Hd} := by
  obtain ⟨t, rfl⟩ : ∃ t : ℤ, x = 64 + t := ⟨x - 64, by ring⟩
  have ht : 0 ≤ t := by linarith
  obtain ⟨e, he⟩ : ∃ e : ℤ, 125 * d ^ 2 = (45 * (64 + t) + 3) ^ 2 + 246 + e := ⟨_, by ring⟩
  have he0 : 0 ≤ e := by linarith
  have key : 125 ^ 4 * ({Hd.replace("x","(64 + t)")}) =
      {body} := by
    have hd2 : d ^ 2 = ((45 * (64 + t) + 3) ^ 2 + 246 + e) / 125 := by
      rw [← he]; simp
    sorry
  sorry

end OMA.A135064
'''
open('/opt/lean/fc/W/Q1.lean','w').write(lean); print(len(lean), len(terms))
