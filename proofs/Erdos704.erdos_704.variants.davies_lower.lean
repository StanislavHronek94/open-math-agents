import FormalConjectures.ErdosProblems.«704»
import Mathlib
noncomputable section
section
namespace OMA.av
open Filter Finset Real Complex
open scoped BigOperators
def H1:Prop:=
 ∀ c∈Set.Ioo (0:ℝ) 2,∀ᶠ d:ℕ in atTop,
  let Ω:ℝ->ℝ:=fun t=>
   (∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*t *u)*(1-u^2)^(((d:ℝ)-3)/2))/
   (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))
  ∃ (P:Polynomial ℝ) (B:ℝ),
   P.eval 0=1∧0<B∧c^d≤1+1/B∧
   ∀ s:ℝ,0≤ s->-B≤P.eval (s^2)*Ω (s/(2*Real.pi))
def H2:Prop:=
 ∀ (d:ℕ),5≤d→
  let Ω:ℝ->ℝ:=fun t=>
   (∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*t *u)*(1-u^2)^(((d:ℝ)-3)/2))/
   (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))
  ∀ (P:Polynomial ℝ) (B:ℝ),
   P.eval 0=1->0<B->(∀ s:ℝ,0≤ s->-B≤P.eval (s^2)*Ω (s/(2*Real.pi)))→
   ∀ ε:ℝ,0<ε→
    ∃ (m:ℕ) (ℓ:ℕ) (U:Fin ℓ->Finset (Fin d->ℤ))
     (Z:Fin ℓ->(Fin d->ℤ)->(Fin d->ℤ)->ℝ) (o6 a:ℝ),
     0< m∧o6<B/(1+B)+ε∧
     (∀ q (S:Finset (Fin d->ℤ)),S⊆U q->0≤∑ u∈S,∑ v∈S,Z q u v)∧
     1≤o6+a-∑ q:Fin ℓ,∑ u∈U q,∑ v∈U q,Z q u v∧
     ∀ τ:ℝ,0≤τ→
      0≤o6-∑ q:Fin ℓ,∑ u∈U q,Z q u u+a*Ω ((m:ℝ)*τ)-
       ∑ q:Fin ℓ,∑ u∈U q,∑ v∈(U q).erase u,
        Z q u v*Ω (Real.sqrt (∑ i:Fin d,((v i-u i:ℤ):ℝ)^2)*τ)
def H3:Prop:=
 ∀ (d:ℕ),5≤d→
  let Ω:ℝ->ℝ:=fun t=>
   (∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*t *u)*(1-u^2)^(((d:ℝ)-3)/2))/
   (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))
  ∀ (W:Finset (Fin d->ℤ)) (og:ℝ) (cw:(Fin d->ℤ)->ℝ),
   (∀ w∈W,w≠0)→
   (∀ τ:ℝ,0≤τ→
    0≤og+∑ w∈W,cw w*Ω (Real.sqrt (∑ i:Fin d,((w i:ℤ):ℝ)^2)*τ))→
   ∀ ε:ℝ,0<ε→
    ∃ (L:ℕ) (ι:ℕ) (Γ:Fin ι->Matrix (Fin d) (Fin d) ℤ) (neg:Fin ι->Fin ι),
     0<L∧0<ι∧Function.Involutive neg∧
     (∀ t,Γ (neg t)=-(Γ t))∧
     (∀ t (w:Fin d->ℤ),
      ∑ i:Fin d,(((Γ t).mulVec w i:ℤ):ℝ)^2=
       (L:ℝ)^2*∑ i:Fin d,((w i:ℤ):ℝ)^2)∧
     ∀ θ:Fin d->ℝ,
      0<og+ε+(1/(ι:ℝ))*
       ∑ t:Fin ι,∑ w∈W,
        cw w*Real.cos (2*Real.pi*∑ i:Fin d,(((Γ t).mulVec w i:ℤ):ℝ)*θ i)
lemma ln {M:ℕ} [NeZero M] (a b c:ZMod M):
  Complex.exp (2*Real.pi*Complex.I*(((a+b).val:ℝ)*(c.val:ℝ)/(M:ℝ)))=
  Complex.exp (2*Real.pi*Complex.I*((a.val:ℝ)*(c.val:ℝ)/(M:ℝ)))*
  Complex.exp (2*Real.pi*Complex.I*((b.val:ℝ)*(c.val:ℝ)/(M:ℝ))):=by
 have D3:(M:ℂ)≠0:=Nat.cast_ne_zero.mpr (NeZero.ne M)
 have hval:(a+b).val=(a.val+b.val) % M:=ZMod.val_add a b
 set q:ℕ:=(a.val+b.val)/M
 have hdiv:a.val+b.val=(a+b).val+M*q:=by
  rw [hval,Nat.mod_add_div]
 let n:ℤ:=-((q*c.val:ℕ):ℤ)
 have hn:(n:ℂ)=-((q:ℂ)*(c.val:ℂ)):=by dsimp [n];push_cast;ring
 have Ma:((a.val:ℂ)+(b.val:ℂ))=((a+b).val:ℂ)+(M:ℂ)*(q:ℂ):=by
  exact_mod_cast hdiv
 have t3:
   (((a+b).val:ℂ)*(c.val:ℂ)/(M:ℂ))=
   ((a.val:ℂ)*(c.val:ℂ)/(M:ℂ)+(b.val:ℂ)*(c.val:ℂ)/(M:ℂ))+(n:ℂ):=by
  rw [hn]
  field_simp [D3]
  linear_combination-(c.val:ℂ)*Ma
 rw [← Complex.exp_add]
 have cY:
   2*(Real.pi:ℂ)*Complex.I*(((a+b).val:ℝ)*(c.val:ℝ)/(M:ℝ))=
   (2*(Real.pi:ℂ)*Complex.I*((a.val:ℝ)*(c.val:ℝ)/(M:ℝ))+
    2*(Real.pi:ℂ)*Complex.I*((b.val:ℝ)*(c.val:ℝ)/(M:ℝ)))+
   (n:ℂ)*(2*(Real.pi:ℂ)*Complex.I):=by
  push_cast
  rw [t3]
  ring
 rw [cY,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
lemma ie {M:ℕ} [NeZero M] (z:ℤ) (c:ZMod M):
  Complex.exp (2*Real.pi*Complex.I*((((z:ZMod M).val:ℝ)*(c.val:ℝ))/(M:ℝ)))=
  Complex.exp (2*Real.pi*Complex.I*((z:ℝ)*((c.val:ℝ)/(M:ℝ)))):=by
 have D3:(M:ℂ)≠0:=Nat.cast_ne_zero.mpr (NeZero.ne M)
 have z4:(((z:ZMod M).val:ℤ):ZMod M)=(z:ZMod M):=by simp
 have dT:(M:ℤ)∣((z:ZMod M).val:ℤ)-z:=
  (ZMod.intCast_eq_intCast_iff_dvd_sub z ((z:ZMod M).val:ℤ) M).mp z4.symm
 obtain ⟨q,hq⟩:=dT
 let n:ℤ:=q*(c.val:ℤ)
 have hn:(n:ℂ)=(q:ℂ)*(c.val:ℂ):=by dsimp [n];push_cast;ring
 have RX:(((z:ZMod M).val:ℂ)-(z:ℂ))=(M:ℂ)*(q:ℂ):=by
  exact_mod_cast hq
 have t3:
   (((z:ZMod M).val:ℂ)*(c.val:ℂ)/(M:ℂ))=
   (z:ℂ)*((c.val:ℂ)/(M:ℂ))+(n:ℂ):=by
  rw [hn]
  field_simp [D3]
  linear_combination (c.val:ℂ)*RX
 have cY:
   2*(Real.pi:ℂ)*Complex.I*((((z:ZMod M).val:ℝ)*(c.val:ℝ))/(M:ℝ))=
   2*(Real.pi:ℂ)*Complex.I*((z:ℝ)*((c.val:ℝ)/(M:ℝ)))+
   (n:ℂ)*(2*(Real.pi:ℂ)*Complex.I):=by
  push_cast
  rw [t3]
  ring
 rw [cY,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
lemma zn {M:ℕ} [NeZero M] (x:ZMod M):
  (∑ w:ZMod M,Complex.exp (2*Real.pi*Complex.I*((x.val:ℝ)*(w.val:ℝ)/(M:ℝ))))=
   if x=0 then (M:ℂ) else 0:=by
 have zW:0<M:=NeZero.pos M
 have hM:(M:ℝ)≠0:=Nat.cast_ne_zero.mpr (NeZero.ne M)
 have D3:(M:ℂ)≠0:=Nat.cast_ne_zero.mpr (NeZero.ne M)
 by_cases hx:x=0
 ·subst hx
  simp [ZMod.card]
 ·simp only [hx,↓reduceIte]
  have Mb:0<x.val:=Nat.pos_of_ne_zero (fun h=>hx ((ZMod.val_eq_zero x).mp h));have Pl:x.val<M:=ZMod.val_lt x;set ζ:ℂ:=Complex.exp (2*Real.pi*Complex.I*((x.val:ℝ)/(M:ℝ)));have hsum:
    (∑ w:ZMod M,Complex.exp (2*Real.pi*Complex.I*((x.val:ℝ)*(w.val:ℝ)/(M:ℝ))))=
    ∑ k∈Finset.range M,ζ^k:=by
   have heq:∀ w:ZMod M,
     Complex.exp (2*Real.pi*Complex.I*((x.val:ℝ)*(w.val:ℝ)/(M:ℝ)))=
     ζ^w.val:=by
    intro w
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
   simp_rw [heq]
   refine Finset.sum_bij (fun w _=>w.val) (fun w _=>Finset.mem_range.mpr (ZMod.val_lt w))
    (fun a _ b _ h=>ZMod.val_injective M h) ?_ (fun _ _=>rfl)
   intro k hk
   refine ⟨(k:ZMod M),Finset.mem_univ _,ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩
  rw [hsum];have Mc:ζ≠1:=by
   intro h1;rw [Complex.exp_eq_one_iff] at h1;obtain ⟨m,hm⟩:=h1;have D4:2*Real.pi*((x.val:ℝ)/(M:ℝ))=(m:ℝ)*(2*Real.pi):=by
    have:=congrArg Complex.im hm;simpa [Complex.mul_im,Complex.mul_re] using this
   have hdiv:(x.val:ℝ)/(M:ℝ)=(m:ℝ):=by
    have uC:2*Real.pi≠0:=by positivity
    exact mul_left_cancel₀ uC (by linarith)
   have hmul:(x.val:ℝ)=(m:ℝ)*(M:ℝ):=(div_eq_iff hM).mp hdiv;have Md:(x.val:ℤ)=m*(M:ℤ):=by exact_mod_cast hmul
   have:(0:ℤ)< m*(M:ℤ)∧m*(M:ℤ)<(M:ℤ):=by
    rw [← Md];exact ⟨by exact_mod_cast Mb,by exact_mod_cast Pl⟩
   have gx:1≤ m:=by nlinarith
   have:(M:ℤ)≤ m*(M:ℤ):=by nlinarith
   omega
  rw [geom_sum_eq Mc];have Qb:ζ^M=1:=by
   dsimp only [ζ];rw [← Complex.exp_nat_mul];have:(M:ℂ)*(2*Real.pi*Complex.I*((x.val:ℝ)/(M:ℝ)))=
     ((x.val:ℤ):ℂ)*(2*Real.pi*Complex.I):=by
    push_cast;field_simp [D3]
   rw [this,Complex.exp_int_mul_two_pi_mul_I]
  rw [Qb,sub_self,zero_div]
lemma tj {d M:ℕ} [NeZero M] (x:Fin d->ZMod M):
  (∑ w:Fin d->ZMod M,
   Complex.exp (2*Real.pi*Complex.I*
    ∑ i:Fin d,((x i).val:ℝ)*((w i).val:ℝ)/(M:ℝ)))=
   if x=0 then ((M:ℂ)^d) else 0:=by
 set g:Fin d->ZMod M->ℂ:=fun i a=>
  Complex.exp (2*Real.pi*Complex.I*(((x i).val:ℝ)*(a.val:ℝ)/(M:ℝ)))
 have oG:∀ w:Fin d->ZMod M,
   Complex.exp (2*Real.pi*Complex.I*
    ∑ i:Fin d,((x i).val:ℝ)*((w i).val:ℝ)/(M:ℝ))=
   ∏ i:Fin d,g i (w i):=by
  intro w
  dsimp only [g]
  simp only [Complex.ofReal_sum]
  rw [Finset.mul_sum,Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _=> ?_
  congr 1;push_cast;ring
 simp_rw [oG]
 rw [← Fintype.prod_sum g]
 have mw:∀ i:Fin d,(∑ a:ZMod M,g i a)=if x i=0 then (M:ℂ) else 0:=fun i=>
  zn (x i)
 simp_rw [mw]
 by_cases hx:x=0
 ·subst hx
  simp
 ·simp only [hx,↓reduceIte]
  have h7:∃ i:Fin d,x i≠0:=by
   by_contra Cv;push Not at Cv;exact hx (funext Cv)
  obtain ⟨i₀,ig⟩:=h7;exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [ig])
lemma z5 {d M:ℕ} [NeZero M] (w x y:Fin d->ZMod M):
  Complex.exp (2*Real.pi*Complex.I*
   ∑ i:Fin d,(((y-x) i).val:ℝ)*((w i).val:ℝ)/(M:ℝ))=
  Complex.exp (2*Real.pi*Complex.I*
   ∑ i:Fin d,((y i).val:ℝ)*((w i).val:ℝ)/(M:ℝ))*
  starRingEnd ℂ (Complex.exp (2*Real.pi*Complex.I*
   ∑ i:Fin d,((x i).val:ℝ)*((w i).val:ℝ)/(M:ℝ))):=by
 have Na:
   starRingEnd ℂ (Complex.exp (2*Real.pi*Complex.I*
    ∑ i:Fin d,((x i).val:ℝ)*((w i).val:ℝ)/(M:ℝ)))=
   Complex.exp (-(2*Real.pi*Complex.I*
    ∑ i:Fin d,((x i).val:ℝ)*((w i).val:ℝ)/(M:ℝ))):=by
  rw [← Complex.exp_conj]
  congr 1
  simp [map_mul,map_ofNat,Complex.conj_ofReal,Complex.conj_I]
 rw [Na,<-Complex.exp_add]
 have tk:∀ i:Fin d,
   Complex.exp (2*Real.pi*Complex.I*(((y i-x i).val:ℝ)*((w i).val:ℝ)/(M:ℝ)))*
   Complex.exp (2*Real.pi*Complex.I*(((x i).val:ℝ)*((w i).val:ℝ)/(M:ℝ)))=
   Complex.exp (2*Real.pi*Complex.I*(((y i).val:ℝ)*((w i).val:ℝ)/(M:ℝ))):=by
  intro i
  rw [← ln,sub_add_cancel]
 have oG:
   Complex.exp (2*Real.pi*Complex.I*
    ∑ i:Fin d,(((y-x) i).val:ℝ)*((w i).val:ℝ)/(M:ℝ))*
   Complex.exp (2*Real.pi*Complex.I*
    ∑ i:Fin d,((x i).val:ℝ)*((w i).val:ℝ)/(M:ℝ))=
   Complex.exp (2*Real.pi*Complex.I*
    ∑ i:Fin d,((y i).val:ℝ)*((w i).val:ℝ)/(M:ℝ)):=by
  push_cast
  simp_rw [Finset.mul_sum,Complex.exp_sum,<-Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _=>tk i
 have h7:Complex.exp (2*Real.pi*Complex.I*
   ∑ i:Fin d,((x i).val:ℝ)*((w i).val:ℝ)/(M:ℝ))≠0:=Complex.exp_ne_zero _
 apply mul_right_cancel₀ h7
 rw [oG,<-Complex.exp_add]
 congr 1
 ring
lemma x0 {d M:ℕ} [NeZero M] (A:Finset (Fin d->ZMod M)) (v:Fin d->ZMod M):
  (((∑ x∈A,∑ y∈A,if y-x=v then (1:ℝ) else 0:ℝ):ℝ):ℂ)=
  (1/((M:ℂ)^d))*
   ∑ w:Fin d->ZMod M,
    (Complex.normSq (∑ x∈A,Complex.exp (2*Real.pi*Complex.I*
     ∑ i:Fin d,((x i).val:ℝ)*((w i).val:ℝ)/(M:ℝ))):ℂ)*
    starRingEnd ℂ (Complex.exp (2*Real.pi*Complex.I*
     ∑ i:Fin d,((v i).val:ℝ)*((w i).val:ℝ)/(M:ℝ))):=by
 have RY:((M:ℂ)^d)≠0:=pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne M))
 set χ:(Fin d->ZMod M)->(Fin d->ZMod M)->ℂ:=fun w x=>
  Complex.exp (2*Real.pi*Complex.I*
   ∑ i:Fin d,((x i).val:ℝ)*((w i).val:ℝ)/(M:ℝ))
 have D5:∀ w x y,χ w (y-x)=χ w y *starRingEnd ℂ (χ w x):=fun w x y=>
  z5 w x y
 have Qc:∀ x y:Fin d->ZMod M,
   ((if y-x=v then (1:ℝ) else 0:ℝ):ℂ)=
   (1/((M:ℂ)^d))*∑ w:Fin d->ZMod M,χ w y *starRingEnd ℂ (χ w x)*starRingEnd ℂ (χ w v):=by
  intro x y
  have h1:∑ w:Fin d->ZMod M,χ w y *starRingEnd ℂ (χ w x)*starRingEnd ℂ (χ w v)=
    ∑ w:Fin d->ZMod M,χ w (y-x-v):=by
   refine Finset.sum_congr rfl fun w _=> ?_
   rw [D5 w v (y-x),D5 w x y]
  rw [h1,tj]
  by_cases h:y-x=v
  ·have h0:y-x-v=0:=sub_eq_zero.mpr h
   simp [h,RY]
  ·have h0:y-x-v≠0:=sub_ne_zero.mpr h
   simp [h,h0]
 conv_lhs=>simp only [Complex.ofReal_sum]
 simp_rw [Qc,<-Finset.mul_sum]
 congr 1
 trans ∑ x∈A,∑ w:Fin d->ZMod M,
   ∑ y∈A,χ w y *starRingEnd ℂ (χ w x)*starRingEnd ℂ (χ w v)
 ·refine Finset.sum_congr rfl fun x _=>Finset.sum_comm
 rw [Finset.sum_comm]
 refine Finset.sum_congr rfl fun w _=> ?_
 have bB:((Complex.normSq (∑ x∈A,χ w x):ℝ):ℂ)=
   (∑ y∈A,χ w y)*(∑ x∈A,starRingEnd ℂ (χ w x)):=by
  rw [← map_sum]
  exact (Complex.mul_conj (∑ x∈A,χ w x)).symm
 change ∑ x∈A,∑ y∈A,χ w y *starRingEnd ℂ (χ w x)*starRingEnd ℂ (χ w v)=
   ((Complex.normSq (∑ x∈A,χ w x):ℝ):ℂ)*starRingEnd ℂ (χ w v)
 rw [bB]
 have FI:∀ (a b:(Fin d->ZMod M)->ℂ) (c:ℂ),
   (∑ x∈A,∑ y∈A,a y *b x*c)=((∑ y∈A,a y)*(∑ x∈A,b x))*c:=by
  intro a b c
  rw [Finset.sum_mul,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _=> ?_
  rw [Finset.mul_sum,Finset.sum_mul]
 exact FI (fun y=>χ w y) (fun x=>starRingEnd ℂ (χ w x)) (starRingEnd ℂ (χ w v))
lemma tn {ι d M:ℕ} [NeZero M]
  (Γ:Fin ι->Matrix (Fin d) (Fin d) ℤ) (neg:Fin ι->Fin ι)
  (oz:Function.Involutive neg) (z6:∀ t,Γ (neg t)=-(Γ t))
  (u:Fin d->ℤ) (w:Fin d->ZMod M):
  (∑ t:Fin ι,starRingEnd ℂ (Complex.exp (2*Real.pi*Complex.I*
   ∑ i:Fin d,((((Γ t).mulVec u i:ZMod M).val:ℝ)*((w i).val:ℝ))/(M:ℝ))))=
  ((∑ t:Fin ι,Real.cos (2*Real.pi*
   ∑ i:Fin d,(((Γ t).mulVec u i:ℤ):ℝ)*(((w i).val:ℝ)/(M:ℝ)))):ℂ):=by
 have mx:∀ t:Fin ι,
   starRingEnd ℂ (Complex.exp (2*Real.pi*Complex.I*
    ∑ i:Fin d,((((Γ t).mulVec u i:ZMod M).val:ℝ)*((w i).val:ℝ))/(M:ℝ)))=
   Complex.exp (-(2*Real.pi*Complex.I*
    ∑ i:Fin d,(((Γ t).mulVec u i:ℤ):ℝ)*(((w i).val:ℝ)/(M:ℝ)))):=by
  intro t
  have h1:
    Complex.exp (2*Real.pi*Complex.I*
     ∑ i:Fin d,((((Γ t).mulVec u i:ZMod M).val:ℝ)*((w i).val:ℝ))/(M:ℝ))=
    Complex.exp (2*Real.pi*Complex.I*
     ∑ i:Fin d,(((Γ t).mulVec u i:ℤ):ℝ)*(((w i).val:ℝ)/(M:ℝ))):=by
   simp only [Complex.ofReal_sum]
   rw [Finset.mul_sum,Finset.mul_sum,Complex.exp_sum,Complex.exp_sum]
   refine Finset.prod_congr rfl fun i _=> ?_
   have hi:=ie ((Γ t).mulVec u i) (w i)
   push_cast at hi ⊢
   exact hi
  rw [h1,<-Complex.exp_conj]
  congr 1
  simp [map_mul,map_ofNat,Complex.conj_ofReal,Complex.conj_I]
 simp_rw [mx]
 set f:Fin ι->ℝ:=fun t=>
  2*Real.pi*∑ i:Fin d,(((Γ t).mulVec u i:ℤ):ℝ)*(((w i).val:ℝ)/(M:ℝ))
 have Nb:∀ t,f (neg t)=-(f t):=by
  intro t;dsimp only [f];rw [z6 t];simp only [Matrix.neg_mulVec,Pi.neg_apply,Int.cast_neg,neg_mul,Finset.sum_neg_distrib,mul_neg]
 have h2:
   (2:ℂ)*∑ t:Fin ι,Complex.exp (-(f t:ℂ)*Complex.I)=
   (2:ℂ)*∑ t:Fin ι,(Real.cos (f t):ℂ):=by
  have Vn:∑ t:Fin ι,Complex.exp (-(f t:ℂ)*Complex.I)=
    ∑ t:Fin ι,Complex.exp (-(f (neg t):ℂ)*Complex.I):=
   (Equiv.sum_comp (Function.Involutive.toPerm neg oz) _).symm
  calc
   (2:ℂ)*∑ t:Fin ι,Complex.exp (-(f t:ℂ)*Complex.I)
     =(∑ t:Fin ι,Complex.exp (-(f t:ℂ)*Complex.I))+
      (∑ t:Fin ι,Complex.exp (-(f (neg t):ℂ)*Complex.I)):=by
       rw [two_mul];congr 1
   _=∑ t:Fin ι,(Complex.exp (-(f t:ℂ)*Complex.I)+
      Complex.exp ((f t:ℂ)*Complex.I)):=by
       rw [← Finset.sum_add_distrib];refine Finset.sum_congr rfl fun t _=> ?_
       rw [Nb t];push_cast;simp
   _=∑ t:Fin ι,(2:ℂ)*(Real.cos (f t):ℂ):=by
       refine Finset.sum_congr rfl fun t _=> ?_
       rw [Complex.exp_mul_I,Complex.exp_mul_I];simp only [Complex.cos_neg,Complex.sin_neg,<-Complex.ofReal_cos];ring
   _=(2:ℂ)*∑ t:Fin ι,(Real.cos (f t):ℂ):=by rw [Finset.mul_sum]
 have heq:(∑ t:Fin ι,Complex.exp (-(2*(Real.pi:ℂ)*Complex.I*
   ∑ i:Fin d,(((Γ t).mulVec u i:ℤ):ℝ)*(((w i).val:ℝ)/(M:ℝ)))))=
   ∑ t:Fin ι,Complex.exp (-(f t:ℂ)*Complex.I):=by
  refine Finset.sum_congr rfl fun t _=> ?_
  dsimp only [f];congr 1;push_cast;ring
 rw [heq]
 have wz:=mul_left_cancel₀ (by norm_num:(2:ℂ)≠0) h2
 simpa [f] using wz
lemma mz {d M:ℕ} [NeZero M] (A:Finset (Fin d->ZMod M))
  (U:Finset (Fin d->ℤ)) (Z:(Fin d->ℤ)->(Fin d->ℤ)->ℝ)
  (hZ:∀ S⊆U,0≤∑ u∈S,∑ v∈S,Z u v)
  (T:Matrix (Fin d) (Fin d) ℤ):
  0≤∑ u∈U,∑ v∈U,Z u v*
   ∑ x∈A,∑ y∈A,
    if y-x=(fun i=>(T.mulVec (v-u) i:ZMod M)) then (1:ℝ) else 0:=by
 classical
 set emb:(Fin d->ℤ)->(Fin d->ZMod M):=fun u i=>(T.mulVec u i:ZMod M)
 have FJ:∀ u v,(fun i=>(T.mulVec (v-u) i:ZMod M))=emb v-emb u:=by
  intro u v;ext i;simp [emb,Matrix.mulVec_sub]
 have FK:∀ u v,
   (∑ x∈A,∑ y∈A,if y-x=emb v-emb u then (1:ℝ) else 0)=
   ∑ s:Fin d->ZMod M,
    if s+emb u∈A∧s+emb v∈A then (1:ℝ) else 0:=by
  intro u v
  have h1:∀ x∈A,
    (∑ y∈A,if y-x=emb v-emb u then (1:ℝ) else 0)=
    if x-emb u+emb v∈A then (1:ℝ) else 0:=by
   intro x _
   have heq:∀ y:Fin d->ZMod M,(y-x=emb v-emb u)↔y=x-emb u+emb v:=by
    intro y;constructor<;>intro h
    ·calc y=(y-x)+x:=by abel
      _=(emb v-emb u)+x:=by rw [h]
      _=x-emb u+emb v:=by abel
    ·rw [h];abel
   simp_rw [heq]
   simp [Finset.sum_ite_eq']
  rw [Finset.sum_congr rfl h1]
  have h2:(∑ x∈A,if x-emb u+emb v∈A then (1:ℝ) else 0)=
    ∑ x:Fin d->ZMod M,if x∈A∧x-emb u+emb v∈A then (1:ℝ) else 0:=by
   rw [show A=Finset.univ.filter (fun x=>x∈A) by ext x;simp,Finset.sum_filter]
   refine Finset.sum_congr rfl fun x _=>by split_ifs<;>simp_all
  rw [h2]
  refine Fintype.sum_equiv (Equiv.subRight (emb u)) _ _ fun x=> ?_
  simp [Equiv.subRight_apply,sub_add_cancel]
 simp_rw [FJ,FK,Finset.mul_sum]
 have Nc:
   (∑ u∈U,∑ v∈U,∑ s:Fin d->ZMod M,
    Z u v*(if s+emb u∈A∧s+emb v∈A then (1:ℝ) else 0))=
   ∑ s:Fin d->ZMod M,∑ u∈U,∑ v∈U,
    Z u v*(if s+emb u∈A∧s+emb v∈A then (1:ℝ) else 0):=by
  calc
   (∑ u∈U,∑ v∈U,∑ s:Fin d->ZMod M,
     Z u v*(if s+emb u∈A∧s+emb v∈A then (1:ℝ) else 0))
     =∑ u∈U,∑ s:Fin d->ZMod M,∑ v∈U,
       Z u v*(if s+emb u∈A∧s+emb v∈A then (1:ℝ) else 0):=
      Finset.sum_congr rfl fun _ _=>Finset.sum_comm
   _=∑ s:Fin d->ZMod M,∑ u∈U,∑ v∈U,
      Z u v*(if s+emb u∈A∧s+emb v∈A then (1:ℝ) else 0):=Finset.sum_comm
 rw [Nc]
 apply Finset.sum_nonneg
 intro s _
 let S:Finset (Fin d->ℤ):=U.filter (fun u=>s+emb u∈A)
 have hS:S⊆U:=Finset.filter_subset _ _
 have RZ:
   (∑ u∈U,∑ v∈U,Z u v*(if s+emb u∈A∧s+emb v∈A then (1:ℝ) else 0))=
   ∑ u∈S,∑ v∈S,Z u v:=by
  simp only [S,Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _=> ?_
  by_cases hu:s+emb u∈A
  ·simp only [hu,true_and,↓reduceIte]
   refine Finset.sum_congr rfl fun v _=>by split_ifs<;>ring
  ·simp only [hu,false_and,↓reduceIte,mul_zero,Finset.sum_const_zero]
 rw [RZ]
 exact hZ S hS
lemma main:H1->H2->H3->type_of% @Erdos704.erdos_704.variants.davies_lower:=by
 classical
 intro h1 h2 h3 c hc;filter_upwards [h1 c hc,eventually_ge_atTop 5] with d Me t4
 intro k Pm;obtain ⟨col⟩:=Pm;have Hr:0<k:=by
  by_contra WM;have Pn:k=0:=by omega
  subst Pn;exact Fin.elim0 (col 0)
 have JK:(0:ℝ)<k:=by exact_mod_cast Hr
 obtain ⟨P,B,R0,Cw,WN,Ib⟩:=Me;have Ow:0<1+B:=by linarith
 suffices hinv:(k:ℝ)⁻¹≤B/(1+B) by
  have hle:(1+B)/B≤(k:ℝ):=by
   rw [div_le_iff₀ Cw];have hmul:=mul_le_mul_of_nonneg_left hinv (mul_pos JK Ow).le;field_simp [JK.ne',Ow.ne'] at hmul;linarith
  have Vd:1+1/B=(1+B)/B:=by field_simp [Cw.ne'];ring
  linarith
 apply le_of_forall_pos_le_add;intro δ kQ;set ε:ℝ:=δ/2 with R1
 have hε:0<ε:=by positivity
 obtain ⟨m,ℓ,U,Z,o6,a,Mf,RM,Pp,bB,z7⟩:=
  h2 d t4 P B R0 Cw Ib ε hε
 have Hs:0<d:=by omega
 let w₀ :Fin d->ℤ:=fun i=>if i.val=0 then (m:ℤ) else 0
 have h9:w₀ ≠0:=by
  intro h0;have:=congrFun h0 ⟨0,Hs⟩;simp only [w₀,Pi.zero_apply,↓reduceIte] at this;exact (Nat.cast_ne_zero.mpr Mf.ne') this
 have t5:Real.sqrt (∑ i:Fin d,((w₀ i:ℤ):ℝ)^2)=(m:ℝ):=by
  have nZ:∑ i:Fin d,((w₀ i:ℤ):ℝ)^2=(m:ℝ)^2:=by
   rw [Finset.sum_eq_single ⟨0,Hs⟩]
   ·simp [w₀]
   ·intro i _ hi
    have Mg:i.val≠0:=fun h=>hi (Fin.ext h)
    simp [w₀,Mg]
   ·intro h;exact absurd (Finset.mem_univ _) h
  rw [nZ,Real.sqrt_sq (Nat.cast_nonneg m)]
 let W:Finset (Fin d->ℤ):=
  insert w₀ ((Finset.univ:Finset (Fin ℓ)).biUnion fun q=>
   (U q).biUnion fun u=>((U q).erase u).image fun v=>v-u)
 have Pq:∀ w∈W,w≠0:=by
  intro w hw;rcases Finset.mem_insert.mp hw with rfl | B4
  ·exact h9
  ·obtain ⟨q,_,h1⟩:=Finset.mem_biUnion.mp B4
   obtain ⟨u,_,h2⟩:=Finset.mem_biUnion.mp h1;obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp h2;exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hv)
 let og:ℝ:= o6-∑ q:Fin ℓ,∑ u∈U q,Z q u u;let cw:(Fin d->ℤ)->ℝ:=fun w=>
  (if w=w₀ then a else 0)-
   ∑ q:Fin ℓ,∑ u∈U q,∑ v∈(U q).erase u,if v-u=w then Z q u v else 0
 have x3:∀ f:(Fin d->ℤ)->ℝ,
   (∑ w∈W,cw w*f w)=
   a*f w₀ -∑ q:Fin ℓ,∑ u∈U q,∑ v∈(U q).erase u,Z q u v*f (v-u):=by
  intro f
  have eE:
    (∑ w∈W,cw w*f w)=
    (∑ w∈W,(if w=w₀ then a else 0)*f w)-
    ∑ w∈W,(∑ q:Fin ℓ,∑ u∈U q,∑ v∈(U q).erase u,
      if v-u=w then Z q u v else 0)*f w:=by
   rw [← Finset.sum_sub_distrib]
   exact Finset.sum_congr rfl fun w _=>sub_mul _ _ _
  rw [eE]
  have hA:(∑ w∈W,(if w=w₀ then a else 0)*f w)=a*f w₀ :=by
   rw [Finset.sum_eq_single w₀]
   ·simp
   ·intro w _ hw;simp [hw]
   ·intro h;exact absurd (Finset.mem_insert_self _ _) h
  have hB:
    (∑ w∈W,(∑ q:Fin ℓ,∑ u∈U q,∑ v∈(U q).erase u,
      if v-u=w then Z q u v else 0)*f w)=
    ∑ q:Fin ℓ,∑ u∈U q,∑ v∈(U q).erase u,Z q u v*f (v-u):=by
   simp_rw [Finset.sum_mul]
   rw [Finset.sum_comm]
   refine Finset.sum_congr rfl fun q _=> ?_
   rw [Finset.sum_comm]
   refine Finset.sum_congr rfl fun u hu=> ?_
   rw [Finset.sum_comm]
   refine Finset.sum_congr rfl fun v hv=> ?_
   have k5:v-u∈W:=
    Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨q,Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨u,hu,Finset.mem_image.mpr ⟨v,hv,rfl⟩⟩⟩)
   rw [Finset.sum_eq_single (v-u)]
   ·simp
   ·intro w _ hw;simp [hw.symm]
   ·intro h;exact absurd k5 h
  rw [hA,hB]
 have Mh:∀ τ:ℝ,0≤τ→
   0≤og+∑ w∈W,cw w*
    ((∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*
        (Real.sqrt (∑ i:Fin d,((w i:ℤ):ℝ)^2)*τ)*u)*
        (1-u^2)^(((d:ℝ)-3)/2))/
      (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))):=by
  intro τ p8
  rw [x3,t5]
  have h:=z7 τ p8
  dsimp only [og] at h ⊢
  simp only [Pi.sub_apply]
  linarith
 obtain ⟨L,ι,Γ,neg,Mi,JL,FL,z6,JM,z8⟩:=
  h3 d t4 W og cw Pq Mh ε hε
 have JN:(0:ℝ)<ι:=by exact_mod_cast JL
 have Qd:(0:ℝ)<(m:ℝ)*(L:ℝ):=by positivity
 let E:(Fin d->ℤ)->EuclideanSpace ℝ (Fin d):=
  fun x=>WithLp.toLp 2 fun i=>((x i:ℤ):ℝ)/((m:ℝ)*(L:ℝ))
 have JO:∀ (x:Fin d->ℤ) (t:Fin ι),
   (Erdos704.unitDistanceGraph d).Adj (E x) (E (x+(Γ t).mulVec w₀)):=by
  intro x t
  change dist (E x) (E (x+(Γ t).mulVec w₀))=1
  rw [EuclideanSpace.dist_eq]
  have eE:∑ i:Fin d,dist ((E x) i) ((E (x+(Γ t).mulVec w₀)) i)^2=1:=by
   have oi:∀ i:Fin d,
      dist ((E x) i) ((E (x+(Γ t).mulVec w₀)) i)^2=
      (((Γ t).mulVec w₀ i:ℤ):ℝ)^2/((m:ℝ)*(L:ℝ))^2:=by
    intro i
    rw [Real.dist_eq]
    change |((x i:ℤ):ℝ)/((m:ℝ)*(L:ℝ))-
      (((x i+(Γ t).mulVec w₀ i:ℤ):ℝ))/((m:ℝ)*(L:ℝ))| ^2=_
    rw [sq_abs]
    push_cast
    ring
   simp_rw [oi,<-Finset.sum_div,JM t w₀];have Ic:∑ i:Fin d,((w₀ i:ℤ):ℝ)^2=(m:ℝ)^2:=by
    rw [← Real.sq_sqrt (Finset.sum_nonneg fun i _=>sq_nonneg _),t5]
   rw [Ic];field_simp [Qd.ne']
  rw [eE,Real.sqrt_one]
 let ρ:ℕ:=(∑ t:Fin ι,∑ i:Fin d,((Γ t).mulVec w₀ i).natAbs)+1;have JQ:∀ (t:Fin ι) (i:Fin d),((Γ t).mulVec w₀ i).natAbs<ρ:=by
  intro t i;have h1:((Γ t).mulVec w₀ i).natAbs≤∑ j:Fin d,((Γ t).mulVec w₀ j).natAbs:=
   Finset.single_le_sum (f:=fun j=>((Γ t).mulVec w₀ j).natAbs) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
  have h2:(∑ j:Fin d,((Γ t).mulVec w₀ j).natAbs)≤
    ∑ s:Fin ι,∑ j:Fin d,((Γ s).mulVec w₀ j).natAbs:=
   Finset.single_le_sum (f:=fun s=>∑ j:Fin d,((Γ s).mulVec w₀ j).natAbs) (fun _ _=>Nat.zero_le _) (Finset.mem_univ t)
  omega
 have Pr:∀ N:ℕ,
   (((2*N+1:ℕ):ℝ)/((2*N+1+2*ρ:ℕ):ℝ))^d*(k:ℝ)⁻¹≤o6+ε:=by
  intro N
  set M:ℕ:=2*N+1+2*ρ with Ve
  have zW:0<M:=by omega
  have:NeZero M:=⟨zW.ne'⟩
  let QN:Finset (Fin d->ℤ):=Fintype.piFinset fun _:Fin d=>Finset.Icc (-(N:ℤ)) (N:ℤ)
  have FM:QN.card=(2*N+1)^d:=by
   simp only [QN,Fintype.card_piFinset,Int.card_Icc];have hlen:((N:ℤ)+1+(N:ℤ)).toNat=2*N+1:=by omega
   simp [hlen]
  have Ps:∃ iC:Fin k,(2*N+1)^d≤k*(QN.filter fun x=>col (E x)=iC).card:=by
   have hsum:∑ iC:Fin k,(QN.filter fun x=>col (E x)=iC).card=QN.card:=by
    rw [← Finset.card_biUnion]
    · congr 1;ext x;simp
    · intro a _ b _ hab
      exact Finset.disjoint_filter.mpr fun x _ ha hb=>hab (ha.symm.trans hb)
   have Ie:(Finset.univ:Finset (Fin k)).Nonempty:=⟨⟨0,Hr⟩,Finset.mem_univ _⟩;obtain ⟨iC,_,zX⟩:=Finset.exists_max_image (Finset.univ:Finset (Fin k))
    (fun iC=>(QN.filter fun x=>col (E x)=iC).card) Ie
   refine ⟨iC, ?_⟩
   calc
       (2*N+1)^d=QN.card:=FM.symm
    _=∑ c₁ :Fin k,(QN.filter fun x=>col (E x)=c₁).card:=hsum.symm
    _≤∑ _:Fin k,(QN.filter fun x=>col (E x)=iC).card:=
         Finset.sum_le_sum fun c₁ _=>zX c₁ (Finset.mem_univ c₁)
    _=k*(QN.filter fun x=>col (E x)=iC).card:=by simp
  obtain ⟨iC,zX⟩:=Ps
  set AN:Finset (Fin d->ℤ):=QN.filter fun x=>col (E x)=iC
  let FN:(Fin d->ℤ)->(Fin d->ZMod M):=fun x i=>(x i:ZMod M)
  have FO:Set.InjOn FN (AN:Set (Fin d->ℤ)):=by
   intro x hx y hy uE;have JT:x∈QN:=(Finset.mem_filter.mp hx).1;have JU:y∈QN:=(Finset.mem_filter.mp hy).1;ext i;have R2:=Finset.mem_Icc.mp (Fintype.mem_piFinset.mp JT i);have R3:=Finset.mem_Icc.mp (Fintype.mem_piFinset.mp JU i);have z4:=congrFun uE i;have dT:(M:ℤ)∣y i-x i:=
    (ZMod.intCast_eq_intCast_iff_dvd_sub (x i) (y i) M).mp z4
   obtain ⟨q,hq⟩:=dT;have bw: |y i-x i| <(M:ℤ):=by
    rw [abs_lt];constructor<;>omega
   have t6:q=0:=by
    by_contra Cx;have Ht:1≤ |q| :=Int.one_le_abs Cx
    have h1:(M:ℤ)≤ |y i-x i| :=by
      rw [hq,abs_mul,abs_of_pos (by exact_mod_cast zW:(0:ℤ)<M)];nlinarith
    omega
   rw [t6,mul_zero] at hq;omega
  set kW:Finset (Fin d->ZMod M):=AN.image FN
  have t7:kW.card=AN.card:=Finset.card_image_of_injOn FO
  have D6:0<kW.card:=by
   rw [t7];by_contra h0;have Hu:AN.card=0:=by omega
   rw [Hu,mul_zero] at zX;have:0<(2*N+1)^d:=by positivity
   omega
  have JV:∀ x∈kW,∀ y∈kW,∀ t:Fin ι,
    y-x≠(fun i=>((Γ t).mulVec w₀ i:ZMod M)):=by
   intro x hx y hy t heq
   obtain ⟨x₀,Hv,rfl⟩:=Finset.mem_image.mp hx
   obtain ⟨x5,Hw,rfl⟩:=Finset.mem_image.mp hy
   have JT:=(Finset.mem_filter.mp Hv).1
   have JU:=(Finset.mem_filter.mp Hw).1
   have R4:=(Finset.mem_filter.mp Hv).2
   have R5:=(Finset.mem_filter.mp Hw).2
   have Pt:x5=x₀ +(Γ t).mulVec w₀ :=by
    ext i;have R2:=Finset.mem_Icc.mp (Fintype.mem_piFinset.mp JT i);have R3:=Finset.mem_Icc.mp (Fintype.mem_piFinset.mp JU i);have R6: |((Γ t).mulVec w₀ i)| <(ρ:ℤ):=by
      rw [← Int.natCast_natAbs];exact_mod_cast JQ t i
    have z4:((x5 i-x₀ i:ℤ):ZMod M)=(((Γ t).mulVec w₀ i:ℤ):ZMod M):=by
      have:=congrFun heq i;simpa [FN] using this
    have dT:(M:ℤ)∣((Γ t).mulVec w₀ i)-(x5 i-x₀ i):=
      (ZMod.intCast_eq_intCast_iff_dvd_sub (x5 i-x₀ i) ((Γ t).mulVec w₀ i) M).mp z4
    obtain ⟨q,hq⟩:=dT;have bw: |((Γ t).mulVec w₀ i)-(x5 i-x₀ i)| <(M:ℤ):=by
      rw [abs_lt] at R6 ⊢;constructor<;>omega
    have t6:q=0:=by
      by_contra Cx;have Ht:1≤ |q| :=Int.one_le_abs Cx
      have h1:(M:ℤ)≤ |((Γ t).mulVec w₀ i)-(x5 i-x₀ i)| :=by
        rw [hq,abs_mul,abs_of_pos (by exact_mod_cast zW:(0:ℤ)<M)];nlinarith
      omega
    rw [t6,mul_zero] at hq;simp only [Pi.add_apply];omega
   have JW:=JO x₀ t
   rw [← Pt] at JW
   exact col.valid JW (R4.trans R5.symm)
  let ku:(Fin d->ZMod M)->ℝ:=fun v=>
   ∑ x∈kW,∑ y∈kW,if y-x=v then (1:ℝ) else 0
  let Q:ℝ:=
   (o6+ε)*(kW.card:ℝ)+
   (1/(ι:ℝ))*(a*∑ t:Fin ι,ku (fun i=>((Γ t).mulVec w₀ i:ZMod M)))-
   (1/(ι:ℝ))*∑ t:Fin ι,∑ q:Fin ℓ,∑ u∈U q,∑ v∈U q,
    Z q u v*ku (fun i=>((Γ t).mulVec (v-u) i:ZMod M))
  have FQ:Q≤(o6+ε)*(kW.card:ℝ):=by
   have Nd:∑ t:Fin ι,ku (fun i=>((Γ t).mulVec w₀ i:ZMod M))=0:=by
    apply Finset.sum_eq_zero;intro t _;dsimp only [ku];apply Finset.sum_eq_zero;intro x hx;apply Finset.sum_eq_zero;intro y hy;rw [if_neg (JV x hx y hy t)]
   have Pu:0≤∑ t:Fin ι,∑ q:Fin ℓ,∑ u∈U q,∑ v∈U q,
      Z q u v*ku (fun i=>((Γ t).mulVec (v-u) i:ZMod M)):=
    Finset.sum_nonneg fun t _=>Finset.sum_nonneg fun q _=>
      mz kW (U q) (Z q) (Pp q) (Γ t)
   have R7:0≤(1/(ι:ℝ))*∑ t:Fin ι,∑ q:Fin ℓ,∑ u∈U q,∑ v∈U q,
      Z q u v*ku (fun i=>((Γ t).mulVec (v-u) i:ZMod M)):=
    mul_nonneg (by positivity) Pu
   dsimp only [Q];rw [Nd,mul_zero,mul_zero,add_zero];linarith
  have FR:(kW.card:ℝ)^2/((M:ℝ)^d)≤Q:=by
   have Mj:ku 0=(kW.card:ℝ):=by
    dsimp only [ku];have:∀ x∈kW,(∑ y∈kW,if y-x=0 then (1:ℝ) else 0)=1:=by
      intro x hx;have heq:∀ y:Fin d->ZMod M,(y-x=0)↔y=x:=fun y=>sub_eq_zero
      simp_rw [heq];rw [Finset.sum_ite_eq' kW x,if_pos hx]
    rw [Finset.sum_congr rfl this];simp
   have JX:Q=
      (og+ε)*ku 0+
      (1/(ι:ℝ))*∑ t:Fin ι,∑ w∈W,
        cw w*ku (fun i=>((Γ t).mulVec w i:ZMod M)):=by
    have iD:∀ t:Fin ι,
        (∑ q:Fin ℓ,∑ u∈U q,∑ v∈U q,
         Z q u v*ku (fun i=>((Γ t).mulVec (v-u) i:ZMod M)))=
        (∑ q:Fin ℓ,∑ u∈U q,Z q u u)*ku 0+
        ∑ q:Fin ℓ,∑ u∈U q,∑ v∈(U q).erase u,
         Z q u v*ku (fun i=>((Γ t).mulVec (v-u) i:ZMod M)):=by
      intro t
      rw [Finset.sum_mul,<-Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _=> ?_
      rw [Finset.sum_mul,<-Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u hu=> ?_
      rw [← Finset.add_sum_erase _ _ hu]
      have Nf:(fun i:Fin d=>((Γ t).mulVec (u-u) i:ZMod M))=0:=by
        ext i;simp [Matrix.mulVec_zero]
      rw [Nf]
    have Mk:∀ t:Fin ι,
        (∑ w∈W,cw w*ku (fun i=>((Γ t).mulVec w i:ZMod M)))=
        a*ku (fun i=>((Γ t).mulVec w₀ i:ZMod M))-
        ∑ q:Fin ℓ,∑ u∈U q,∑ v∈(U q).erase u,
         Z q u v*ku (fun i=>((Γ t).mulVec (v-u) i:ZMod M)):=fun t=>
      x3 (fun w=>ku (fun i=>((Γ t).mulVec w i:ZMod M)))
    dsimp only [Q,og]
    simp_rw [iD,Mk]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      <-Finset.mul_sum,Mj]
    field_simp [JN.ne']
    ring
   set qC:(Fin d->ZMod M)->ℝ:=fun w=>
    Complex.normSq (∑ x∈kW,Complex.exp (2*Real.pi*Complex.I*
      ∑ i:Fin d,((x i).val:ℝ)*((w i).val:ℝ)/(M:ℝ)))
   set il:(Fin d->ZMod M)->ℝ:=fun w=>
    og+ε+(1/(ι:ℝ))*∑ t:Fin ι,∑ u∈W,
      cw u*Real.cos (2*Real.pi*
        ∑ i:Fin d,(((Γ t).mulVec u i:ℤ):ℝ)*(((w i).val:ℝ)/(M:ℝ)))
   have Cy:Q=(1/((M:ℝ)^d))*∑ w:Fin d->ZMod M,qC w*il w:=by
    apply Complex.ofReal_injective;rw [JX];push_cast;have JY:∀ v:Fin d->ZMod M,((ku v:ℝ):ℂ)=
        (1/((M:ℂ)^d))*∑ w:Fin d->ZMod M,(qC w:ℂ)*
         starRingEnd ℂ (Complex.exp (2*Real.pi*Complex.I*
          ∑ i:Fin d,((v i).val:ℝ)*((w i).val:ℝ)/(M:ℝ))):=fun v=>
      x0 kW v
    rw [JY 0];have Cz:∀ w:Fin d->ZMod M,
        starRingEnd ℂ (Complex.exp (2*Real.pi*Complex.I*
         ∑ i:Fin d,(((0:Fin d->ZMod M) i).val:ℝ)*((w i).val:ℝ)/(M:ℝ)))=1:=by
      intro w;simp
    simp_rw [Cz,mul_one];have JZ:
        (∑ t:Fin ι,∑ u∈W,
         (cw u:ℂ)*(ku (fun i=>((Γ t).mulVec u i:ZMod M)):ℂ))=
        (1/((M:ℂ)^d))*∑ w:Fin d->ZMod M,(qC w:ℂ)*
         (∑ t:Fin ι,∑ u∈W,(cw u:ℂ)*
          (Real.cos (2*Real.pi*
           ∑ i:Fin d,(((Γ t).mulVec u i:ℤ):ℝ)*(((w i).val:ℝ)/(M:ℝ))):ℂ)):=by
      have z9:
         (∑ t:Fin ι,∑ u∈W,
          (cw u:ℂ)*(ku (fun i=>((Γ t).mulVec u i:ZMod M)):ℂ))=
         ∑ u∈W,(cw u:ℂ)*
          ∑ t:Fin ι,(ku (fun i=>((Γ t).mulVec u i:ZMod M)):ℂ):=by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _=>(Finset.mul_sum _ _ _).symm
      rw [z9]
      have J0:∀ u∈W,
         (∑ t:Fin ι,(ku (fun i=>((Γ t).mulVec u i:ZMod M)):ℂ))=
         (1/((M:ℂ)^d))*∑ w:Fin d->ZMod M,(qC w:ℂ)*
          ((∑ t:Fin ι,Real.cos (2*Real.pi*
           ∑ i:Fin d,(((Γ t).mulVec u i:ℤ):ℝ)*(((w i).val:ℝ)/(M:ℝ)))):ℂ):=by
        intro u _
        simp_rw [JY,<-Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _=> ?_
        rw [← Finset.mul_sum,tn Γ neg FL z6 u w]
      have Ig:
         (∑ u∈W,(cw u:ℂ)*∑ t:Fin ι,(ku (fun i=>((Γ t).mulVec u i:ZMod M)):ℂ))=
         ∑ u∈W,(cw u:ℂ)*((1/((M:ℂ)^d))*∑ w:Fin d->ZMod M,(qC w:ℂ)*
          ((∑ t:Fin ι,Real.cos (2*Real.pi*
           ∑ i:Fin d,(((Γ t).mulVec u i:ℤ):ℝ)*(((w i).val:ℝ)/(M:ℝ)))):ℂ)):=
        Finset.sum_congr rfl fun u hu=>by rw [J0 u hu]
      rw [Ig]
      simp_rw [mul_left_comm (cw _:ℂ) (1/((M:ℂ)^d)),<-Finset.mul_sum]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _=> ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _=>Finset.sum_congr rfl fun u _=>by ring
    rw [JZ];simp_rw [il];push_cast;rw [← mul_assoc,mul_comm ((og:ℂ)+ε) (1/((M:ℂ)^d)),mul_assoc,
      <-mul_assoc (1/(ι:ℂ)),mul_comm (1/(ι:ℂ)) (1/((M:ℂ)^d)),
      mul_assoc (1/((M:ℂ)^d)),<-mul_add,Finset.mul_sum,Finset.mul_sum,
      <-Finset.sum_add_distrib]
    congr 1;refine Finset.sum_congr rfl fun w _=>by ring
   rw [Cy];have Aa:∀ w:Fin d->ZMod M,0≤qC w*il w:=by
    intro w;apply mul_nonneg (Complex.normSq_nonneg _);exact (z8 (fun i=>((w i).val:ℝ)/(M:ℝ))).le
   have Ih:qC 0*il 0≤∑ w:Fin d->ZMod M,qC w*il w:=
    Finset.single_le_sum (fun w _=>Aa w) (Finset.mem_univ 0)
   have Ng:qC 0=(kW.card:ℝ)^2:=by
    dsimp only [qC];simp [sq]
   have R8:1≤ il 0:=by
    dsimp only [il];have Nh:∀ (t:Fin ι) (u:Fin d->ℤ),
        Real.cos (2*Real.pi*∑ i:Fin d,(((Γ t).mulVec u i:ℤ):ℝ)*
         ((((0:Fin d->ZMod M) i).val:ℝ)/(M:ℝ)))=1:=by
      intro t u;simp
    simp_rw [Nh,mul_one];have Ni:(∑ u∈W,cw u)=
        a-∑ q:Fin ℓ,∑ u∈U q,∑ v∈(U q).erase u,Z q u v:=by
      simpa only [mul_one] using x3 (fun _=>(1:ℝ))
    simp_rw [Ni];rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];have L6:
        (∑ q:Fin ℓ,∑ u∈U q,Z q u u)+
        (∑ q:Fin ℓ,∑ u∈U q,∑ v∈(U q).erase u,Z q u v)=
        ∑ q:Fin ℓ,∑ u∈U q,∑ v∈U q,Z q u v:=by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _=> ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u hu=>Finset.add_sum_erase _ _ hu
    have Ii:(1/(ι:ℝ))*((ι:ℝ)*(a-∑ q:Fin ℓ,∑ u∈U q,∑ v∈(U q).erase u,Z q u v))=
        a-∑ q:Fin ℓ,∑ u∈U q,∑ v∈(U q).erase u,Z q u v:=by
      field_simp [JN.ne']
    rw [Ii];dsimp only [og];linarith
   calc
       (kW.card:ℝ)^2/((M:ℝ)^d)
      =(1/((M:ℝ)^d))*((kW.card:ℝ)^2*1):=by ring
    _≤(1/((M:ℝ)^d))*(qC 0*il 0):=by
         rw [Ng];exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left R8 (sq_nonneg _)) (by positivity)
    _≤(1/((M:ℝ)^d))*∑ w:Fin d->ZMod M,qC w*il w:=
         mul_le_mul_of_nonneg_left Ih (by positivity)
  have Bv:(kW.card:ℝ)/((M:ℝ)^d)≤o6+ε:=by
   have J1:(0:ℝ)<kW.card:=by exact_mod_cast D6
   have R9:(kW.card:ℝ)^2/((M:ℝ)^d)≤(o6+ε)*(kW.card:ℝ):=
    FR.trans FQ
   have hmul:(kW.card:ℝ)*((kW.card:ℝ)/((M:ℝ)^d))≤
      (kW.card:ℝ)*(o6+ε):=by
    have nZ:(kW.card:ℝ)*((kW.card:ℝ)/((M:ℝ)^d))=
        (kW.card:ℝ)^2/((M:ℝ)^d):=by ring
    linarith
   exact le_of_mul_le_mul_left hmul J1
  have J2:((2*N+1:ℕ):ℝ)^d/(k:ℝ)≤(kW.card:ℝ):=by
   rw [div_le_iff₀ JK,t7];have:((2*N+1:ℕ):ℝ)^d≤(k:ℝ)*(AN.card:ℝ):=by exact_mod_cast zX
   linarith
  calc
     (((2*N+1:ℕ):ℝ)/((M:ℕ):ℝ))^d*(k:ℝ)⁻¹
    =(((2*N+1:ℕ):ℝ)^d/(k:ℝ))/((M:ℝ)^d):=by
        rw [div_pow];ring
   _≤(kW.card:ℝ)/((M:ℝ)^d):=
        div_le_div_of_nonneg_right J2 (by positivity)
   _≤o6+ε:=Bv
 have qW:Tendsto
   (fun N:ℕ=>(((2*N+1:ℕ):ℝ)/((2*N+1+2*ρ:ℕ):ℝ))^d*(k:ℝ)⁻¹)
   atTop (nhds (1^d*(k:ℝ)⁻¹)):=by
  have Ac:Tendsto
    (fun N:ℕ=>(((2*N+1:ℕ):ℝ)/((2*N+1+2*ρ:ℕ):ℝ)))
    atTop (nhds 1):=by
   have h1:Tendsto (fun N:ℕ=>(2*(ρ:ℝ))/(2*(N:ℝ)+1)) atTop (nhds 0):=by
    have Ad:Tendsto (fun N:ℕ=>2*(N:ℝ)+1) atTop atTop:=
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num:(0:ℝ)<2)).atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop Ad
   have h2:Tendsto (fun N:ℕ=>(1+(2*(ρ:ℝ))/(2*(N:ℝ)+1))⁻¹) atTop (nhds (1+0)⁻¹):=
    (tendsto_const_nhds.add h1).inv₀ (by norm_num)
   rw [add_zero,inv_one] at h2
   refine h2.congr fun N=> ?_
   have kg:(2*(N:ℝ)+1)≠0:=by positivity
   have Ml:(2*(N:ℝ)+1+2*(ρ:ℝ))≠0:=by positivity
   push_cast
   field_simp [kg,Ml]
  exact (Ac.pow d).mul_const _
 have Vf:(k:ℝ)⁻¹≤o6+ε:=by
  have:=le_of_tendsto qW (Eventually.of_forall Pr);simpa using this
 linarith
end OMA.av
end
section
open Filter Finset MeasureTheory Polynomial
open scoped Topology Classical BigOperators
namespace OMA.eM
lemma ff (m:ℕ) (hm:1≤ m):
  (m.factorial:ℝ)≤Real.exp 1*(m:ℝ)*((m:ℝ)/Real.exp 1)^m:=by
 induction m,hm using Nat.le_induction with
 | base=>
  simp only [Nat.factorial_one,Nat.cast_one,pow_one,mul_one]
  have he:Real.exp 1≠0:=(Real.exp_pos 1).ne'
  have:Real.exp 1*(1/Real.exp 1)=1:=by field_simp [he]
  linarith
 | succ k hk ih=>
  have t8:(0:ℝ)<(k:ℝ):=by exact_mod_cast hk
  have dk:(0:ℝ)<((k+1:ℕ):ℝ):=by positivity
  have iE:(0:ℝ)<Real.exp 1:=Real.exp_pos 1
  have iF:(1:ℝ)≤((k+1:ℕ):ℝ)*Real.log (((k+1:ℕ):ℝ)/(k:ℝ)):=by
   have h1:=Real.one_sub_inv_le_log_of_pos (div_pos dk t8);have hinv:1-(((k+1:ℕ):ℝ)/(k:ℝ))⁻¹=1/((k+1:ℕ):ℝ):=by
    push_cast;field_simp [t8.ne',(by positivity:(k:ℝ)+1≠0)];ring
   rw [hinv] at h1;have hmul:=mul_le_mul_of_nonneg_left h1 dk.le;rwa [mul_one_div_cancel dk.ne'] at hmul
  have sx:Real.exp 1≤(((k+1:ℕ):ℝ)/(k:ℝ))^(k+1):=by
   calc
       Real.exp 1≤Real.exp (((k+1:ℕ):ℝ)*Real.log (((k+1:ℕ):ℝ)/(k:ℝ))):=
        Real.exp_le_exp.mpr iF
    _=((((k+1:ℕ):ℝ)/(k:ℝ))^((k+1:ℕ):ℝ)):=by
        rw [Real.rpow_def_of_pos (div_pos dk t8),mul_comm]
    _=(((k+1:ℕ):ℝ)/(k:ℝ))^(k+1):=Real.rpow_natCast _ _
  have nS:(k:ℝ)*((k:ℝ)/Real.exp 1)^k≤
    (((k+1:ℕ):ℝ)/Real.exp 1)^(k+1):=by
   have h1:Real.exp 1*(k:ℝ)^(k+1)≤((k+1:ℕ):ℝ)^(k+1):=by
    rw [div_pow,le_div_iff₀ (pow_pos t8 _)] at sx;exact sx
   rw [div_pow,div_pow,le_div_iff₀ (pow_pos iE _)]
   have h2:(k:ℝ)*((k:ℝ)^k/Real.exp 1^k)*Real.exp 1^(k+1)=
      Real.exp 1*(k:ℝ)^(k+1):=by
    rw [pow_succ (Real.exp 1),pow_succ (k:ℝ)]
    field_simp [(pow_pos iE k).ne']
   linarith
  calc
     ((k+1).factorial:ℝ)
    =((k+1:ℕ):ℝ)*(k.factorial:ℝ):=by
        rw [Nat.factorial_succ,Nat.cast_mul]
   _≤((k+1:ℕ):ℝ)*(Real.exp 1*(k:ℝ)*((k:ℝ)/Real.exp 1)^k):=
        mul_le_mul_of_nonneg_left ih dk.le
   _=Real.exp 1*((k+1:ℕ):ℝ)*((k:ℝ)*((k:ℝ)/Real.exp 1)^k):=by ring
   _≤Real.exp 1*((k+1:ℕ):ℝ)*(((k+1:ℕ):ℝ)/Real.exp 1)^(k+1):=
        mul_le_mul_of_nonneg_left nS (by positivity)
lemma lq (m:ℕ):
  Real.Gamma ((m:ℝ)+1/2)≤2*(m.factorial:ℝ):=by
 induction m with
 | zero=>
  simp only [Nat.cast_zero,zero_add,Nat.factorial_zero,Nat.cast_one,mul_one,
   Real.Gamma_one_half_eq]
  have uC:Real.pi≤4:=Real.pi_lt_four.le
  calc Real.sqrt Real.pi≤Real.sqrt 4:=Real.sqrt_le_sqrt uC
   _=2:=by norm_num
 | succ k ih=>
  have kg:(0:ℝ)<(k:ℝ)+1/2:=by positivity
  have hrec:Real.Gamma (((k+1:ℕ):ℝ)+1/2)=
    ((k:ℝ)+1/2)*Real.Gamma ((k:ℝ)+1/2):=by
   have:((k+1:ℕ):ℝ)+1/2=((k:ℝ)+1/2)+1:=by push_cast;ring
   rw [this,Real.Gamma_add_one kg.ne']
  rw [hrec,Nat.factorial_succ,Nat.cast_mul]
  have hle:(k:ℝ)+1/2≤((k+1:ℕ):ℝ):=by push_cast;linarith
  have Pv:0≤Real.Gamma ((k:ℝ)+1/2):=Real.Gamma_nonneg_of_nonneg kg.le
  calc ((k:ℝ)+1/2)*Real.Gamma ((k:ℝ)+1/2)
    ≤((k+1:ℕ):ℝ)*Real.Gamma ((k:ℝ)+1/2):=mul_le_mul_of_nonneg_right hle Pv
   _≤((k+1:ℕ):ℝ)*(2*(k.factorial:ℝ)):=mul_le_mul_of_nonneg_left ih (by positivity)
   _=2*(((k+1:ℕ):ℝ)*(k.factorial:ℝ)):=by ring
lemma p9 (d:ℕ) (hd:6≤d):
  let ν:ℝ:=(d:ℝ)/2-1
  Real.Gamma (ν+1)*(2/ν)^ν≤
   2*Real.exp 2*(ν+1)^2*Real.exp ((Real.log 2-1)*ν):=by
 intro ν
 have B5:(2:ℝ)≤ν:=by
  have:(6:ℝ)≤(d:ℝ):=by exact_mod_cast hd
  dsimp [ν];linarith
 have aJ:0<ν:=by linarith
 have iE:0<Real.exp 1:=Real.exp_pos 1
 have Ae:(ν/Real.exp 1)^ν*(2/ν)^ν=Real.exp ((Real.log 2-1)*ν):=by
  rw [← Real.mul_rpow (by positivity) (by positivity)];have hmul:ν/Real.exp 1*(2/ν)=2/Real.exp 1:=by field_simp [aJ.ne',iE.ne']
  rw [hmul,Real.rpow_def_of_pos (by positivity),Real.log_div (by norm_num) iE.ne',
   Real.log_exp]
 rcases Nat.even_or_odd d with ⟨m,rfl⟩ | ⟨m,rfl⟩
 ·have t9:3≤ m:=by omega
  have x6:ν=((m-1:ℕ):ℝ):=by
   dsimp [ν];have:(m:ℝ)-1=((m-1:ℕ):ℝ):=by rw [Nat.cast_sub (by omega)];simp
   push_cast;linarith
  have Mm:Real.Gamma (ν+1)=((m-1).factorial:ℝ):=by
   rw [x6,Real.Gamma_nat_eq_factorial]
  have tq:=ff (m-1) (by omega);rw [← x6,<-Mm] at tq;have Ij:(ν/Real.exp 1)^(m-1)=(ν/Real.exp 1)^ν:=by
   rw [x6,Real.rpow_natCast]
  rw [Ij] at tq;have z9:Real.Gamma (ν+1)*(2/ν)^ν≤
    Real.exp 1*ν*Real.exp ((Real.log 2-1)*ν):=by
   calc
       Real.Gamma (ν+1)*(2/ν)^ν
      ≤(Real.exp 1*ν*(ν/Real.exp 1)^ν)*(2/ν)^ν:=
        mul_le_mul_of_nonneg_right tq (by positivity)
    _=Real.exp 1*ν*((ν/Real.exp 1)^ν*(2/ν)^ν):=by ring
    _=Real.exp 1*ν*Real.exp ((Real.log 2-1)*ν):=by rw [Ae]
  have J3:Real.exp 1*ν≤2*Real.exp 2*(ν+1)^2:=by
   have Vo:Real.exp 1≤Real.exp 2:=Real.exp_le_exp.mpr (by norm_num);have h1:ν≤(ν+1)^2:=by nlinarith
   nlinarith [Real.exp_pos 1,Real.exp_pos 2]
  exact z9.trans (mul_le_mul_of_nonneg_right J3 (Real.exp_pos _).le)
 ·have t9:3≤ m:=by omega
  have Af:ν+1=(m:ℝ)+1/2:=by dsimp [ν];push_cast;ring
  have uS:(m:ℝ)=ν+1/2:=by linarith
  have Mn:Real.Gamma (ν+1)≤2*(m.factorial:ℝ):=by
   rw [Af];exact lq m
  have tq:=ff m (by omega);have Sb:((m:ℝ)/Real.exp 1)^m≤
    Real.exp 1*(ν+1)*(ν/Real.exp 1)^ν:=by
   have h1:((m:ℝ)/Real.exp 1)^m=((m:ℝ)/Real.exp 1)^(m:ℝ):=
    (Real.rpow_natCast _ _).symm
   rw [h1,uS,Real.rpow_add (by positivity),
    show (ν+1/2)/Real.exp 1=(ν/Real.exp 1)*(1+1/(2*ν)) by
      field_simp [aJ.ne',iE.ne'],
    Real.mul_rpow (by positivity) (by positivity)]
   have D7:(1+1/(2*ν))^ν≤Real.exp 1:=by
    have hle:=Real.add_one_le_exp (1/(2*ν));have xq:1+1/(2*ν)≤Real.exp (1/(2*ν)):=by linarith
    calc (1+1/(2*ν))^ν
        ≤(Real.exp (1/(2*ν)))^ν:=Real.rpow_le_rpow (by positivity) xq aJ.le
      _=Real.exp (1/(2*ν)*ν):=(Real.exp_mul _ _).symm
      _=Real.exp (1/2):=by congr 1;field_simp [aJ.ne']
      _≤Real.exp 1:=Real.exp_le_exp.mpr (by norm_num)
   have D8:((ν/Real.exp 1)*(1+1/(2*ν)))^((1:ℝ)/2)≤ν+1:=by
    have tu:(ν/Real.exp 1)*(1+1/(2*ν))=(ν+1/2)/Real.exp 1:=by
      field_simp [aJ.ne',iE.ne']
    rw [tu];have ra:(ν+1/2)/Real.exp 1≤ν+1:=by
      have Hx:(1:ℝ)≤Real.exp 1:=Real.one_le_exp (by norm_num)
      calc
          (ν+1/2)/Real.exp 1≤(ν+1/2)/1:=
           div_le_div_of_nonneg_left (by positivity) zero_lt_one Hx
        _≤ν+1:=by linarith
    have Pw:(ν+1)^((1:ℝ)/2)≤ν+1:=by
      calc
          (ν+1)^((1:ℝ)/2)≤(ν+1)^(1:ℝ):=
           Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _=ν+1:=Real.rpow_one _
    exact (Real.rpow_le_rpow (by positivity) ra (by norm_num)).trans Pw
   calc
       (ν/Real.exp 1)^ν*(1+1/(2*ν))^ν*
         ((ν/Real.exp 1)*(1+1/(2*ν)))^((1:ℝ)/2)
      ≤(ν/Real.exp 1)^ν*Real.exp 1*(ν+1):=by gcongr
    _=Real.exp 1*(ν+1)*(ν/Real.exp 1)^ν:=by ring
  have Ta:Real.exp 1*Real.exp 1=Real.exp 2:=by
   rw [← Real.exp_add];norm_num
  have FT:Real.Gamma (ν+1)≤2*Real.exp 2*(ν+1)^2*(ν/Real.exp 1)^ν:=by
   have WO:(m:ℝ)≤ν+1:=by linarith
   calc Real.Gamma (ν+1)
      ≤2*(m.factorial:ℝ):=Mn
    _≤2*(Real.exp 1*(m:ℝ)*((m:ℝ)/Real.exp 1)^m):=by gcongr
    _≤2*(Real.exp 1*(ν+1)*(Real.exp 1*(ν+1)*(ν/Real.exp 1)^ν)):=by gcongr
    _=2*(Real.exp 1*Real.exp 1)*(ν+1)^2*(ν/Real.exp 1)^ν:=by ring
    _=2*Real.exp 2*(ν+1)^2*(ν/Real.exp 1)^ν:=by rw [Ta]
  calc
     Real.Gamma (ν+1)*(2/ν)^ν
    ≤(2*Real.exp 2*(ν+1)^2*(ν/Real.exp 1)^ν)*(2/ν)^ν:=
      mul_le_mul_of_nonneg_right FT (by positivity)
   _=2*Real.exp 2*(ν+1)^2*((ν/Real.exp 1)^ν*(2/ν)^ν):=by ring
   _=2*Real.exp 2*(ν+1)^2*Real.exp ((Real.log 2-1)*ν):=by rw [Ae]
lemma jg (μ:Measure ℝ) [IsFiniteMeasure μ]
  (wL:ContinuousOn (fun t:ℝ=>(μ (Set.Icc 0 t)).toReal) (Set.Icc 0 (1/4)))
  (qU:(μ (Set.Icc 0 0)).toReal=0)
  (wA:0<(μ (Set.Icc 0 (1/4))).toReal)
  (uT:∀ a b:ℝ,0≤a->a≤b->b≤1/4→
   (b-a)/(2*Real.pi)≤(μ (Set.Icc 0 b)).toReal-(μ (Set.Icc 0 a)).toReal)
  (k:ℕ):
  ∃ t:Fin k->ℝ,
   (∀ i:Fin k,0<t i∧t i<1/4)∧
   ∀ (g:ℝ->ℝ) (nJ nV:ℝ),ContinuousOn g (Set.Icc 0 (1/4))->0≤nJ->0≤nV→
    (∀ x∈Set.Icc (0:ℝ) (1/4), |g x| ≤nJ)→
    (∀ x y:ℝ,x∈Set.Icc (0:ℝ) (1/4)->y∈Set.Icc (0:ℝ) (1/4)→
      |x-y| ≤2*Real.pi*(μ (Set.Icc 0 (1/4))).toReal/((k+1:ℕ):ℝ)→
      |g x-g y| ≤nV)→
    |(μ (Set.Icc 0 (1/4))).toReal/((k+1:ℕ):ℝ)*(∑ i:Fin k,g (t i))-
      ∫ x in Set.Icc (0:ℝ) (1/4),g x ∂μ| ≤
      nV*(μ (Set.Icc 0 (1/4))).toReal+
      nJ*((μ (Set.Icc 0 (1/4))).toReal/((k+1:ℕ):ℝ)):=by
 let F:ℝ->ℝ:=fun x=>(μ (Set.Icc 0 x)).toReal
 let M₀ :ℝ:=F (1/4)
 have jx:0<M₀ :=wA
 have Ik:MonotoneOn F (Set.Icc 0 (1/4)):=by
  intro a ha b hb hab;have:=uT a b ha.1 hab hb.2;have qX:0≤(b-a)/(2*Real.pi):=div_nonneg (by linarith) (by positivity);linarith
 have Il:∀ r:ℕ,r≤k+1→
   ∃ x∈Set.Icc (0:ℝ) (1/4),F x=(r:ℝ)/((k+1:ℕ):ℝ)*M₀ :=by
  intro r hr
  by_cases D9:r=0
  ·subst D9;exact ⟨0,⟨le_rfl,by norm_num⟩,by simp [F,qU]⟩
  by_cases Sc:r=k+1
  ·subst Sc
   refine ⟨1/4,⟨by norm_num,le_rfl⟩, ?_⟩;have h7:((k+1:ℕ):ℝ)≠0:=by positivity
   field_simp [h7];rfl
  have k5:(r:ℝ)/((k+1:ℕ):ℝ)*M₀ ∈Set.Icc (F 0) (F (1/4)):=by
   have Tb:F 0=0:=qU;rw [Tb];refine ⟨by positivity, ?_⟩;have ra:(r:ℝ)/((k+1:ℕ):ℝ)≤1:=by
    rw [div_le_one (by positivity)];exact_mod_cast hr
   calc (r:ℝ)/((k+1:ℕ):ℝ)*M₀ ≤1*M₀ :=mul_le_mul_of_nonneg_right ra jx.le
    _=F (1/4):= one_mul _
  exact intermediate_value_Icc (by norm_num:(0:ℝ)≤1/4) wL k5
 choose J4 Im Io using Il
 let τ:Fin (k+2)->ℝ:=fun r=>
  if r.1=0 then 0 else if r.1=k+1 then 1/4 else J4 r.1 (by omega)
 have nB:∀ r:Fin (k+2),τ r∈Set.Icc (0:ℝ) (1/4):=by
  intro r;dsimp [τ];split_ifs
  ·exact ⟨le_rfl,by norm_num⟩
  ·exact ⟨by norm_num,le_rfl⟩
  ·exact Im r.1 (by omega)
 have sy:∀ r:Fin (k+2),F (τ r)=(r.1:ℝ)/((k+1:ℕ):ℝ)*M₀ :=by
  intro r;dsimp [τ];split_ifs with h0 Tc
  ·rw [h0];simp [F,qU]
  ·rw [Tc];have h7:((k+1:ℕ):ℝ)≠0:=by positivity
   field_simp [h7];rfl
  ·exact Io r.1 (by omega)
 have oQ:∀ w7 w8:Fin (k+2),w7<w8->τ w7<τ w8:=by
  intro w7 w8 bw;by_contra Ag;push Not at Ag;have Mp:=Ik (nB w8) (nB w7) Ag;rw [sy w7,sy w8] at Mp;have FU:(w7.1:ℝ)<(w8.1:ℝ):=by exact_mod_cast bw
  have hdiv:(w7.1:ℝ)/((k+1:ℕ):ℝ)<(w8.1:ℝ)/((k+1:ℕ):ℝ):=
   div_lt_div_of_pos_right FU (by positivity)
  nlinarith
 have FV:∀ j:Fin (k+1),
   τ j.succ-τ j.castSucc≤2*Real.pi*M₀ /((k+1:ℕ):ℝ):=by
  intro j
  have bw:τ j.castSucc<τ j.succ:= oQ _ _ Fin.castSucc_lt_succ
  have h1:=uT (τ j.castSucc) (τ j.succ) (nB _).1 bw.le (nB _).2
  change (τ j.succ-τ j.castSucc)/(2*Real.pi)≤F (τ j.succ)-F (τ j.castSucc) at h1
  rw [sy j.succ,sy j.castSucc] at h1
  have cY:((j.succ.1:ℝ)/((k+1:ℕ):ℝ)*M₀)-
    ((j.castSucc.1:ℝ)/((k+1:ℕ):ℝ)*M₀)=M₀ /((k+1:ℕ):ℝ):=by
   simp only [Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one]
   have h7:((k+1:ℕ):ℝ)≠0:=by positivity
   field_simp [h7];ring
  rw [cY,div_le_iff₀ (by positivity)] at h1
  linarith [show M₀ /((k+1:ℕ):ℝ)*(2*Real.pi)=2*Real.pi*M₀ /((k+1:ℕ):ℝ) by ring]
 have rb:∀ j:Fin (k+1),
   (μ (Set.Ioc (τ j.castSucc) (τ j.succ))).toReal=M₀ /((k+1:ℕ):ℝ):=by
  intro j
  have bw:τ j.castSucc<τ j.succ:= oQ _ _ Fin.castSucc_lt_succ
  have fh:Disjoint (Set.Icc (0:ℝ) (τ j.castSucc)) (Set.Ioc (τ j.castSucc) (τ j.succ)):=
   Set.disjoint_left.mpr fun x h1 h2=>not_lt_of_ge h1.2 h2.1
  have bO:Set.Icc (0:ℝ) (τ j.castSucc)∪Set.Ioc (τ j.castSucc) (τ j.succ)=
    Set.Icc (0:ℝ) (τ j.succ):=
   Set.Icc_union_Ioc_eq_Icc (nB _).1 bw.le
  have tk:μ (Set.Icc (0:ℝ) (τ j.succ))=
    μ (Set.Icc (0:ℝ) (τ j.castSucc))+μ (Set.Ioc (τ j.castSucc) (τ j.succ)):=by
   rw [← bO,measure_union fh measurableSet_Ioc]
  have x7:=congrArg ENNReal.toReal tk
  rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at x7
  have Td:(μ (Set.Icc (0:ℝ) (τ j.castSucc))).toReal=F (τ j.castSucc):=rfl
  have Sd:(μ (Set.Icc (0:ℝ) (τ j.succ))).toReal=F (τ j.succ):=rfl
  rw [Td,Sd,sy j.castSucc,sy j.succ] at x7
  simp only [Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one] at x7
  have h7:((k:ℝ)+1)≠0:=by positivity
  have cY:((j.1:ℝ)+1)/((k:ℝ)+1)*M₀ -(j.1:ℝ)/((k:ℝ)+1)*M₀ =
    M₀ /((k:ℝ)+1):=by field_simp [h7];ring
  push_cast
  linarith
 let t:Fin k->ℝ:=fun i=>τ ⟨i.1+1,by omega⟩
 refine ⟨t,fun i=> ?_, ?_⟩
 ·have h0:τ ⟨0,by omega⟩=0:=by simp [τ]
  have h1:τ ⟨k+1,by omega⟩=1/4:=by simp [τ]
  refine ⟨?_, ?_⟩
  ·rw [← h0];exact oQ ⟨0,by omega⟩ ⟨i.1+1,by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
  ·rw [← h1];exact oQ ⟨i.1+1,by omega⟩ ⟨k+1,by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
 ·intro g nJ nV Ip WQ Vp Mq J5
  have Px:μ ({(0:ℝ)})=0:=by
   have:Set.Icc (0:ℝ) 0={0}:=Set.Icc_self 0;rw [← this];exact (ENNReal.toReal_eq_zero_iff _).mp qU |>.resolve_right (measure_ne_top μ _)
  have Bw:∫ x in Set.Icc (0:ℝ) (1/4),g x ∂μ=
    ∫ x in Set.Ioc (0:ℝ) (1/4),g x ∂μ:=by
   have cZ:(Set.Icc (0:ℝ) (1/4):Set ℝ)=ᵐ[μ] Set.Ioc (0:ℝ) (1/4):=by
    rw [ae_eq_set];refine ⟨measure_mono_null (fun x hx=> ?_) Px,measure_mono_null (fun x hx=> ?_) measure_empty⟩
    · simp only [Set.mem_sdiff,Set.mem_Icc,Set.mem_Ioc,Set.mem_singleton_iff] at hx ⊢
      by_contra h7;exact hx.2 ⟨lt_of_le_of_ne hx.1.1 (Ne.symm h7),hx.1.2⟩
    · simp only [Set.mem_sdiff,Set.mem_Icc,Set.mem_Ioc,Set.mem_empty_iff_false] at hx ⊢
      exact hx.2 ⟨hx.1.1.le,hx.1.2⟩
   exact setIntegral_congr_set cZ
  have Bx:(⋃ j∈(Finset.univ:Finset (Fin (k+1))),
    Set.Ioc (τ j.castSucc) (τ j.succ))=Set.Ioc (0:ℝ) (1/4):=by
   have h0:τ ⟨0,by omega⟩=0:=by simp [τ]
   have h1:τ ⟨k+1,by omega⟩=1/4:=by simp [τ]
   ext x;simp only [Set.mem_iUnion,Finset.mem_univ,exists_true_left,Set.mem_Ioc]
   constructor
   ·rintro ⟨j,Ox,Se⟩
    exact ⟨lt_of_le_of_lt (nB _).1 Ox,Se.trans (nB _).2⟩
   ·rintro ⟨J6,Hy⟩
    let S:Finset (Fin (k+1)):=Finset.univ.filter fun j=>x≤τ j.succ
    have Hz:S.Nonempty:=⟨⟨k,by omega⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      change x≤τ ⟨k+1,by omega⟩;rw [h1];exact Hy⟩⟩
    let o7:=S.min' Hz;have Ec:=Finset.mem_filter.mp (Finset.min'_mem S Hz);refine ⟨o7, ?_,Ec.2⟩;by_cases Sf:o7.1=0
    · have:o7.castSucc=⟨0,by omega⟩:=Fin.ext Sf
      rw [this,h0];exact J6
    · let mA:Fin (k+1):=⟨o7.1-1,by omega⟩
      have bw:mA<o7:=Fin.lt_def.mpr (by dsimp [mA];omega);have hnot:mA∉S:=fun hm=>not_le_of_gt bw (Finset.min'_le S mA hm)
      have pB:τ mA.succ<x:=by
        by_contra hle;push Not at hle;exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hle⟩)
      have heq:mA.succ= o7.castSucc:=Fin.ext (by simp [mA];omega);rwa [heq] at pB
  have Ed:((Finset.univ:Finset (Fin (k+1))):Set (Fin (k+1))).PairwiseDisjoint
    (fun j:Fin (k+1)=>Set.Ioc (τ j.castSucc) (τ j.succ)):=by
   intro gP _ gQ _ h7
   wlog bw:gP<gQ generalizing gP gQ
   ·exact (this (Finset.mem_coe.mpr (Finset.mem_univ _)) (Finset.mem_coe.mpr (Finset.mem_univ _)) h7.symm
      (lt_of_le_of_ne (not_lt.mp bw) h7.symm)).symm
   refine Set.disjoint_left.mpr fun x h1 h2=> ?_
   have hle:τ gP.succ≤τ gQ.castSucc:=by
    rcases eq_or_lt_of_le (show gP.succ≤gQ.castSucc by simp [Fin.le_def];omega) with heq | Py
    · rw [heq]
    · exact (oQ _ _ Py).le
   linarith [h1.2,h2.1]
  have CA:IntegrableOn g (Set.Icc (0:ℝ) (1/4)) μ:=
   Ip.integrableOn_compact isCompact_Icc
  have hg_int:∀ j∈(Finset.univ:Finset (Fin (k+1))),
    IntegrableOn g (Set.Ioc (τ j.castSucc) (τ j.succ)) μ:=fun j _=>
   CA.mono_set fun x hx=>⟨(nB _).1.trans hx.1.le,hx.2.trans (nB _).2⟩
  have FW:∫ x in Set.Icc (0:ℝ) (1/4),g x ∂μ=
    ∑ j:Fin (k+1),∫ x in Set.Ioc (τ j.castSucc) (τ j.succ),g x ∂μ:=by
   rw [Bw,<-Bx]
   exact integral_biUnion_finset Finset.univ (fun _ _=>measurableSet_Ioc) Ed hg_int
  rw [FW,Fin.sum_univ_castSucc,Finset.mul_sum];have iG:(∑ i:Fin k,M₀ /((k+1:ℕ):ℝ)*g (t i))-
    ((∑ i:Fin k,∫ x in Set.Ioc (τ i.castSucc.castSucc) (τ i.castSucc.succ),g x ∂μ)+
      ∫ x in Set.Ioc (τ (Fin.last k).castSucc) (τ (Fin.last k).succ),g x ∂μ)=
    (∑ i:Fin k,(M₀ /((k+1:ℕ):ℝ)*g (t i)-
      ∫ x in Set.Ioc (τ i.castSucc.castSucc) (τ i.castSucc.succ),g x ∂μ))-
    ∫ x in Set.Ioc (τ (Fin.last k).castSucc) (τ (Fin.last k).succ),g x ∂μ:=by
   rw [Finset.sum_sub_distrib];ring
  rw [iG];have FX:∀ i:Fin k,
    |M₀ /((k+1:ℕ):ℝ)*g (t i)-
      ∫ x in Set.Ioc (τ i.castSucc.castSucc) (τ i.castSucc.succ),g x ∂μ| ≤
    nV*(M₀ /((k+1:ℕ):ℝ)):=by
   intro i
   let s:=Set.Ioc (τ i.castSucc.castSucc) (τ i.castSucc.succ)
   have Sg:τ i.castSucc.succ=t i:=rfl
   have hconst:M₀ /((k+1:ℕ):ℝ)*g (t i)=∫ _x in s,g (t i) ∂μ:=by
    rw [setIntegral_const,smul_eq_mul,Measure.real_def,rb i.castSucc]
   have xt:IntegrableOn (fun _x:ℝ=>g (t i)) s μ:=integrableOn_const (measure_ne_top μ s)
   rw [hconst,<-integral_sub xt (hg_int i.castSucc (Finset.mem_univ _))]
   calc
       |∫ x in s,(g (t i)-g x) ∂μ|
      ≤∫ x in s, |g (t i)-g x| ∂μ:=abs_integral_le_integral_abs
    _≤∫ _x in s,nV ∂μ:=by
        refine setIntegral_mono_on (xt.sub
          (hg_int i.castSucc (Finset.mem_univ _))).abs
         (integrableOn_const (measure_ne_top μ s)) measurableSet_Ioc fun x hx=> ?_
        have J7:x∈Set.Icc (0:ℝ) (1/4):=
         ⟨(nB _).1.trans hx.1.le,hx.2.trans (nB _).2⟩
        have J8:t i∈Set.Icc (0:ℝ) (1/4):=nB _;have mB: |t i-x| ≤2*Real.pi*M₀ /((k+1:ℕ):ℝ):=by
         rw [← Sg,abs_of_nonneg (by linarith [hx.2])];linarith [hx.1,FV i.castSucc]
        exact J5 (t i) x J8 J7 mB
    _=nV*(M₀ /((k+1:ℕ):ℝ)):=by
        rw [setIntegral_const,smul_eq_mul,Measure.real_def,rb i.castSucc,mul_comm]
  have FY: |∫ x in Set.Ioc (τ (Fin.last k).castSucc) (τ (Fin.last k).succ),g x ∂μ| ≤
    nJ*(M₀ /((k+1:ℕ):ℝ)):=by
   let s:=Set.Ioc (τ (Fin.last k).castSucc) (τ (Fin.last k).succ)
   calc
       |∫ x in s,g x ∂μ|
      ≤∫ x in s, |g x| ∂μ:=abs_integral_le_integral_abs
    _≤∫ _x in s,nJ ∂μ:=by
        refine setIntegral_mono_on (hg_int (Fin.last k) (Finset.mem_univ _)).abs
         (integrableOn_const (measure_ne_top μ s)) measurableSet_Ioc fun x hx=>
         Mq x ⟨(nB _).1.trans hx.1.le,hx.2.trans (nB _).2⟩
    _=nJ*(M₀ /((k+1:ℕ):ℝ)):=by
        rw [setIntegral_const,smul_eq_mul,Measure.real_def,rb (Fin.last k),mul_comm]
  have Iq: |∑ i:Fin k,(M₀ /((k+1:ℕ):ℝ)*g (t i)-
      ∫ x in Set.Ioc (τ i.castSucc.castSucc) (τ i.castSucc.succ),g x ∂μ)| ≤
    nV*M₀ :=by
   calc
       |∑ i:Fin k,_|
      ≤∑ i:Fin k, |M₀ /((k+1:ℕ):ℝ)*g (t i)-
         ∫ x in Set.Ioc (τ i.castSucc.castSucc) (τ i.castSucc.succ),g x ∂μ| :=
        Finset.abs_sum_le_sum_abs _ _
    _≤∑ _i:Fin k,(nV*(M₀ /((k+1:ℕ):ℝ))):=Finset.sum_le_sum fun i _=>FX i
    _=(k:ℝ)/((k+1:ℕ):ℝ)*(nV*M₀):=by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];ring
    _≤1*(nV*M₀):=by
        gcongr;rw [div_le_one (by positivity)];exact_mod_cast Nat.le_succ k
    _=nV*M₀ := one_mul _
  calc
     |(∑ i:Fin k,_)-∫ x in Set.Ioc (τ (Fin.last k).castSucc) (τ (Fin.last k).succ),g x ∂μ|
    ≤ |∑ i:Fin k,_| + |∫ x in Set.Ioc (τ (Fin.last k).castSucc) (τ (Fin.last k).succ),g x ∂μ| :=
      abs_sub _ _
   _≤nV*M₀ +nJ*(M₀ /((k+1:ℕ):ℝ)):=add_le_add Iq FY
lemma iq {c ε:ℝ} (qu:0<c)
  (Ah:0<Real.log 2-Real.log c-2*ε):
  ∀ᶠ d:ℕ in atTop,
   let ν:ℝ:=(d:ℝ)/2-1
   2*Real.exp 2*(ν+1)^2*Real.exp ((-2*Real.log 2+4*ε)*ν)≤(c^d)⁻¹:=by
 let a:ℝ:=Real.log 2-Real.log c-2*ε
 have aw:0<a:=Ah
 have CB:Tendsto (fun d:ℕ=>
   2*Real.exp 2*((d:ℝ)/2)^2*Real.exp (2*Real.log 2-4*ε)*
    Real.exp (-(a*(d:ℝ)))) atTop (𝓝 0):=by
  have fj:Tendsto (fun x:ℝ=>x^2*Real.exp (-(a*x))) atTop (𝓝 0):=by
   have FZ:Tendsto (fun x:ℝ=>(27/a^3)/x) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop tendsto_id
   refine squeeze_zero' (eventually_atTop.mpr ⟨1,fun x _=>by positivity⟩) ?_ FZ;filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
   have gA:0<x:=by linarith
   have Ir:(a*x/3)^3≤Real.exp (a*x):=by
    have h1:a*x/3≤Real.exp (a*x/3):=by linarith [Real.add_one_le_exp (a*x/3)]
    calc
        (a*x/3)^3≤(Real.exp (a*x/3))^3:=
         pow_le_pow_left₀ (by positivity) h1 3
      _=Real.exp ((3:ℕ)*(a*x/3)):=(Real.exp_nat_mul _ 3).symm
      _=Real.exp (a*x):=by congr 1;push_cast;ring
   rw [Real.exp_neg,<-div_eq_mul_inv];rw [div_le_div_iff₀ (Real.exp_pos _) gA];have hmul:(27/a^3)*(a*x/3)^3=x^3:=by field_simp [aw.ne'];ring
   have hle:x^3≤(27/a^3)*Real.exp (a*x):=by
    rw [← hmul];exact mul_le_mul_of_nonneg_left Ir (by positivity)
   nlinarith
  have hcomp:=fj.comp tendsto_natCast_atTop_atTop
  have hmul:=hcomp.const_mul (2*Real.exp 2*(1/4)*Real.exp (2*Real.log 2-4*ε))
  rw [mul_zero] at hmul
  refine hmul.congr fun d=> ?_
  simp only [Function.comp_apply]
  ring_nf
 filter_upwards [CB.eventually (Iio_mem_nhds zero_lt_one)] with d hd
 have J9:(c^d)⁻¹=Real.exp (-(Real.log c*(d:ℝ))):=by
  rw [Real.exp_neg,Real.exp_mul,Real.exp_log qu,Real.rpow_natCast]
 rw [J9]
 have F0:2*Real.exp 2*((d:ℝ)/2-1+1)^2*
   Real.exp ((-2*Real.log 2+4*ε)*((d:ℝ)/2-1))*Real.exp (Real.log c*(d:ℝ))=
   2*Real.exp 2*((d:ℝ)/2)^2*Real.exp (2*Real.log 2-4*ε)*
    Real.exp (-(a*(d:ℝ))):=by
  have h1:(d:ℝ)/2-1+1=(d:ℝ)/2:=by ring
  rw [h1]
  have h2:Real.exp ((-2*Real.log 2+4*ε)*((d:ℝ)/2-1))*Real.exp (Real.log c*(d:ℝ))=
    Real.exp (2*Real.log 2-4*ε)*Real.exp (-(a*(d:ℝ))):=by
   rw [← Real.exp_add,<-Real.exp_add];congr 1;dsimp [a];ring
  calc
     2*Real.exp 2*((d:ℝ)/2)^2*
       Real.exp ((-2*Real.log 2+4*ε)*((d:ℝ)/2-1))*Real.exp (Real.log c*(d:ℝ))
    =2*Real.exp 2*((d:ℝ)/2)^2*
       (Real.exp ((-2*Real.log 2+4*ε)*((d:ℝ)/2-1))*Real.exp (Real.log c*(d:ℝ))):=by ring
   _=_:=by rw [h2];ring
 rw [Real.exp_neg,<-one_div,le_div_iff₀ (Real.exp_pos _)]
 linarith [F0,hd]
lemma gB {d Ld kd:ℕ} {c ε:ℝ}
  (uG:6≤d) (qu:0<c)
  (uS:Ld+kd=Nat.floor (((d:ℝ)/2-1)/2))
  (qY:2*Real.exp 2*(((d:ℝ)/2-1)+1)^2*
   Real.exp ((-2*Real.log 2+4*ε)*((d:ℝ)/2-1))≤(c^d)⁻¹)
  (jd:Fin Ld->ℝ) (td:Fin kd->ℝ)
  (uU:∀ ℓ:Fin Ld,(d:ℝ)/2-1<jd ℓ∧jd ℓ≤2*((d:ℝ)/2-1))
  (oC:∀ i:Fin kd,0<td i∧td i<1/4)
  (x8:∀ s∈Set.Icc (0:ℝ) (2*((d:ℝ)/2-1)),
   0≤(∏ ℓ:Fin Ld,(1-s^2/(jd ℓ)^2))*
    ((∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*(s/(2*Real.pi))*u)*
      (1-u^2)^(((d:ℝ)-3)/2))/
     (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))))
  (Ai:∀ s:ℝ,0<s→
   |(∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*(s/(2*Real.pi))*u)*
     (1-u^2)^(((d:ℝ)-3)/2))/
    (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))| ≤
    Real.Gamma (((d:ℝ)/2-1)+1)*(2/s)^((d:ℝ)/2-1))
  (CD:∀ y∈Set.Icc (0:ℝ) (1/4),
   |(∏ ℓ:Fin Ld,(y-((d:ℝ)/2-1)^2/(jd ℓ)^2))*(∏ i:Fin kd,(y-td i))| ≤
   Real.exp ((1-3*Real.log 2+4*ε)*((d:ℝ)/2-1))):
  ∃ (P:Polynomial ℝ) (B:ℝ),
   P.eval 0=1∧0<B∧c^d≤1+1/B∧
   ∀ s:ℝ,0≤ s→
    -B≤P.eval (s^2)*
     ((∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*(s/(2*Real.pi))*u)*
        (1-u^2)^(((d:ℝ)-3)/2))/
      (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))):=by
 let ν:ℝ:=(d:ℝ)/2-1
 have B5:(2:ℝ)≤ν:=by
  have h6:(6:ℝ)≤(d:ℝ):=by exact_mod_cast uG
  dsimp [ν];linarith
 have aJ:0<ν:=by linarith
 let m:ℕ:=Nat.floor (ν/2)
 have zY:(m:ℝ)≤ν/2:=Nat.floor_le (by linarith)
 let P:Polynomial ℝ:=
  (∏ ℓ:Fin Ld,(1-Polynomial.C (((jd ℓ)^2)⁻¹)*Polynomial.X))*
  (∏ i:Fin kd,(1-Polynomial.C (td i/ν^2)*Polynomial.X))
 let B:ℝ:=2*Real.exp 2*(ν+1)^2*Real.exp ((-2*Real.log 2+4*ε)*ν)
 have Ee:0<B:=by dsimp [B];positivity
 refine ⟨P,B, ?_,Ee, ?_, ?_⟩
 ·simp [P,Polynomial.eval_prod]
 ·have Vg:B*c^d≤1:=by
   have h1:B≤1/c^d:=by simpa [one_div,B,ν] using qY
   exact (le_div_iff₀ (pow_pos qu d)).mp h1
  have hinv:c^d≤1/B:=(le_div_iff₀ Ee).mpr (by linarith);linarith
 ·intro s hs
  have Ka:P.eval (s^2)=
    (∏ ℓ:Fin Ld,(1-s^2/(jd ℓ)^2))*
    (∏ i:Fin kd,(1-td i*s^2/ν^2)):=by
   simp only [P,Polynomial.eval_mul,Polynomial.eval_prod,Polynomial.eval_sub,
    Polynomial.eval_one,Polynomial.eval_C,Polynomial.eval_X]
   congr 1
   ·refine Finset.prod_congr rfl fun ℓ _=>by ring
   ·refine Finset.prod_congr rfl fun i _=>by ring
  rw [Ka];by_cases lu:s≤2*ν
  ·have F1:0≤∏ i:Fin kd,(1-td i*s^2/ν^2):=by
    refine Finset.prod_nonneg fun i _=> ?_
    have Sh:td i≤1/4:=(oC i).2.le;have Vh:s^2≤4*ν^2:=by nlinarith
    have hmul:td i*s^2≤ν^2:=by nlinarith [(oC i).1]
    have hdiv:td i*s^2/ν^2≤1:=(div_le_one (by positivity)).mpr hmul;linarith
   have mC:=x8 s ⟨hs,lu⟩;have Pz:0≤(∏ ℓ:Fin Ld,(1-s^2/(jd ℓ)^2))*
     (∏ i:Fin kd,(1-td i*s^2/ν^2))*
     ((∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*(s/(2*Real.pi))*u)*
        (1-u^2)^(((d:ℝ)-3)/2))/
      (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))):=by
    have tu:(∏ ℓ:Fin Ld,(1-s^2/(jd ℓ)^2))*
      (∏ i:Fin kd,(1-td i*s^2/ν^2))*
      ((∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*(s/(2*Real.pi))*u)*
          (1-u^2)^(((d:ℝ)-3)/2))/
        (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2)))=
      (∏ i:Fin kd,(1-td i*s^2/ν^2))*
      ((∏ ℓ:Fin Ld,(1-s^2/(jd ℓ)^2))*
        ((∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*(s/(2*Real.pi))*u)*
           (1-u^2)^(((d:ℝ)-3)/2))/
          (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2)))):=by ring
    rw [tu]
    exact mul_nonneg F1 mC
   linarith
  ·push Not at lu
   have ve:0<s:=by linarith
   let y:ℝ:=ν^2/s^2;have ly:0<y:=by dsimp [y];positivity
   have Mr:y≤1/4:=by
    dsimp [y];rw [div_le_div_iff₀ (by positivity) (by norm_num)];nlinarith
   have PA:(∏ ℓ:Fin Ld,(1-s^2/(jd ℓ)^2))*
     (∏ i:Fin kd,(1-td i*s^2/ν^2))=
     y⁻¹^m*((∏ ℓ:Fin Ld,(y-ν^2/(jd ℓ)^2))*
      (∏ i:Fin kd,(y-td i))):=by
    have h1:∏ ℓ:Fin Ld,(1-s^2/(jd ℓ)^2)=
      y⁻¹^Ld*∏ ℓ:Fin Ld,(y-ν^2/(jd ℓ)^2):=by
     calc
         ∏ ℓ:Fin Ld,(1-s^2/(jd ℓ)^2)
        =∏ ℓ:Fin Ld,(y⁻¹*(y-ν^2/(jd ℓ)^2)):=by
          refine Finset.prod_congr rfl fun ℓ _=> ?_
          dsimp [y];have PC:jd ℓ≠0:=by dsimp [ν] at aJ;linarith [(uU ℓ).1]
          field_simp [aJ.ne',ve.ne',PC]
      _=(∏ Vq:Fin Ld,y⁻¹)*∏ ℓ:Fin Ld,(y-ν^2/(jd ℓ)^2):=Finset.prod_mul_distrib
      _=y⁻¹^Ld*∏ ℓ:Fin Ld,(y-ν^2/(jd ℓ)^2):=by simp
    have h2:∏ i:Fin kd,(1-td i*s^2/ν^2)=
      y⁻¹^kd*∏ i:Fin kd,(y-td i):=by
     calc
         ∏ i:Fin kd,(1-td i*s^2/ν^2)
        =∏ i:Fin kd,(y⁻¹*(y-td i)):=by
          refine Finset.prod_congr rfl fun i _=> ?_
          dsimp [y];field_simp [aJ.ne',ve.ne']
      _=(∏ _i:Fin kd,y⁻¹)*∏ i:Fin kd,(y-td i):=Finset.prod_mul_distrib
      _=y⁻¹^kd*∏ i:Fin kd,(y-td i):=by simp
    change Ld+kd=m at uS
    rw [h1,h2,<-uS,pow_add];ring
   have Kc:(2/s)^ν=(2/ν)^ν*y^(ν/2):=by
    have Iu:y^(ν/2)=(ν/s)^ν:=by
     dsimp [y];rw [← div_pow,<-Real.rpow_natCast (ν/s) 2,<-Real.rpow_mul (by positivity)];congr 1;push_cast;ring
    rw [Iu,<-Real.mul_rpow (by positivity) (by positivity)];congr 1;field_simp [aJ.ne',ve.ne']
   have Oy:y⁻¹^m*y^(ν/2)≤1:=by
    rw [← Real.rpow_natCast y⁻¹ m,Real.inv_rpow ly.le,<-Real.rpow_neg ly.le,
     <-Real.rpow_add ly]
    have Iv:0≤-(m:ℝ)+ν/2:=by linarith
    exact Real.rpow_le_one ly.le (by linarith) Iv
   have Vr:=p9 d uG;have hR:=CD y ⟨ly.le,Mr⟩;have RN: |(∏ ℓ:Fin Ld,(1-s^2/(jd ℓ)^2))*
     (∏ i:Fin kd,(1-td i*s^2/ν^2))*
     ((∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*(s/(2*Real.pi))*u)*
        (1-u^2)^(((d:ℝ)-3)/2))/
      (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2)))| ≤B:=by
    rw [abs_mul,PA,abs_mul,abs_of_pos (pow_pos (inv_pos.mpr ly) m)]
    calc
       y⁻¹^m* |(∏ ℓ:Fin Ld,(y-ν^2/(jd ℓ)^2))*(∏ i:Fin kd,(y-td i))| *
        |(∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*(s/(2*Real.pi))*u)*
           (1-u^2)^(((d:ℝ)-3)/2))/
          (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))|
      ≤y⁻¹^m* |(∏ ℓ:Fin Ld,(y-ν^2/(jd ℓ)^2))*(∏ i:Fin kd,(y-td i))| *
          (Real.Gamma (ν+1)*(2/s)^ν):=
        mul_le_mul_of_nonneg_left (Ai s ve) (by positivity)
     _=(Real.Gamma (ν+1)*(2/ν)^ν)*(y⁻¹^m*y^(ν/2))*
          |(∏ ℓ:Fin Ld,(y-ν^2/(jd ℓ)^2))*(∏ i:Fin kd,(y-td i))| :=by
        rw [Kc];ring
     _≤(2*Real.exp 2*(ν+1)^2*Real.exp ((Real.log 2-1)*ν))*1*
          Real.exp ((1-3*Real.log 2+4*ε)*ν):=by
        gcongr
     _=B:=by
        dsimp [B];rw [mul_one,mul_assoc,<-Real.exp_add];congr 2;ring
   linarith [neg_abs_le ((∏ ℓ:Fin Ld,(1-s^2/(jd ℓ)^2))*
    (∏ i:Fin kd,(1-td i*s^2/ν^2))*
    ((∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*(s/(2*Real.pi))*u)*
      (1-u^2)^(((d:ℝ)-3)/2))/
     (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))))]
def H1:Prop:=
 ∃ (d₀ :ℕ) (L:ℕ->ℕ) (j:∀ d:ℕ,Fin (L d)->ℝ),
  (∀ d:ℕ,d₀ ≤d→
   let ν:ℝ:=(d:ℝ)/2-1
   let Ω:ℝ->ℝ:=fun t=>
    (∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*t *u)*(1-u^2)^(((d:ℝ)-3)/2))/
    (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))
   (∀ ℓ:Fin (L d),ν<j d ℓ∧j d ℓ≤2*ν)∧
   (∀ s∈Set.Icc (0:ℝ) (2*ν),
    0≤(∏ ℓ:Fin (L d),(1-s^2/(j d ℓ)^2))*Ω (s/(2*Real.pi)))∧
   (∀ s:ℝ,0<s-> |Ω (s/(2*Real.pi))| ≤Real.Gamma (ν+1)*(2/s)^ν))∧
  ∀ f:ℝ->ℝ,Continuous f→
   Tendsto (fun d:ℕ=>(((d:ℝ)/2-1)⁻¹)*∑ ℓ:Fin (L d),
     f (((d:ℝ)/2-1)^2/(j d ℓ)^2))
    atTop (𝓝 (∫ t in (1/4:ℝ)..1,f t *(Real.sqrt (1-t)/(2*Real.pi*t^((3:ℝ)/2)))))
def H2:Prop:=
 ∃ (μ:Measure ℝ),IsFiniteMeasure μ∧
  μ (Set.Icc (0:ℝ) 1)=ENNReal.ofReal (1/2)∧
  μ (Set.Icc (0:ℝ) 1)ᶜ =0∧
  (∀ f:ℝ->ℝ,Continuous f→
   ∫ t in Set.Icc (1/4:ℝ) 1,f t ∂μ=
    ∫ t in (1/4:ℝ)..1,f t *(Real.sqrt (1-t)/(2*Real.pi*t^((3:ℝ)/2))))∧
  ContinuousOn (fun t:ℝ=>(μ (Set.Icc 0 t)).toReal) (Set.Icc 0 (1/4))∧
  (μ (Set.Icc (0:ℝ) 0)).toReal=0∧
  0<(μ (Set.Icc (0:ℝ) (1/4))).toReal∧
  (∀ a b:ℝ,0≤a->a≤b->b≤1/4→
   (b-a)/(2*Real.pi)≤(μ (Set.Icc 0 b)).toReal-(μ (Set.Icc 0 a)).toReal)∧
  (∀ y∈Set.Icc (0:ℝ) (1/4),∀ ε:ℝ,0<ε→
   ∃ M:ℝ,0<M∧
    ∫ t in Set.Icc (0:ℝ) 1,Real.log (max |y-t| (Real.exp (-M))) ∂μ≤1-3*Real.log 2+ε)
lemma main:H1->H2->OMA.av.H1:=by
 intro Iw F2;dsimp only [OMA.av.H1];intro c hc;obtain ⟨d₀,L,j,Kd,Aj⟩:=Iw;obtain ⟨μ,Ix,F3,_,y8,wL,qU,wA,uT,Iy⟩:=
  F2
 have:IsFiniteMeasure μ:=Ix;have qu:0<c:=hc.1;have Ke:c<2:=hc.2;have PE:Real.log c<Real.log 2:=Real.log_lt_log qu Ke;set ε:ℝ:=(Real.log 2-Real.log c)/12;have B6:0<ε:=by dsimp [ε];linarith
 have Bz:μ ({(1/4:ℝ)})=0:=by
  by_contra h7;have kg:0<(μ ({(1/4:ℝ)})).toReal:=
   ENNReal.toReal_pos h7 (measure_ne_top μ _)
  have vf:=wL (1/4) ⟨by norm_num,le_rfl⟩;rw [Metric.continuousWithinAt_iff] at vf;obtain ⟨δ,sA,kQ⟩:=vf (μ ({(1/4:ℝ)})).toReal kg;let a:ℝ:=max 0 (1/4-δ/2);have CF:a<1/4:=max_lt (by norm_num) (by linarith);have Kf:a∈Set.Icc (0:ℝ) (1/4):=⟨le_max_left _ _,CF.le⟩;have mB:dist a (1/4)<δ:=by
   rw [Real.dist_eq,abs_of_neg (by linarith)];have:1/4-δ/2≤a:=le_max_right _ _;linarith
  have iH:=kQ Kf mB;rw [Real.dist_eq] at iH;have fh:Disjoint (Set.Icc (0:ℝ) a) {(1/4:ℝ)}:=
   Set.disjoint_singleton_right.mpr fun h=>not_lt_of_ge h.2 CF
  have eE:Set.Icc (0:ℝ) a∪{(1/4:ℝ)}⊆Set.Icc (0:ℝ) (1/4):=
   Set.union_subset (Set.Icc_subset_Icc_right CF.le) (Set.singleton_subset_iff.mpr ⟨by norm_num,le_rfl⟩)
  have hle:μ (Set.Icc (0:ℝ) a)+μ {(1/4:ℝ)}≤μ (Set.Icc (0:ℝ) (1/4)):=by
   rw [← measure_union fh (measurableSet_singleton _)];exact measure_mono eE
  have PF:=ENNReal.toReal_mono (measure_ne_top μ _) hle;rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at PF;rw [abs_of_nonpos (by linarith)] at iH;linarith
 have vg:∀ g:ℝ->ℝ,Continuous g→
   ∫ t in Set.Icc (0:ℝ) 1,g t ∂μ=
    (∫ t in Set.Icc (0:ℝ) (1/4),g t ∂μ)+(∫ t in Set.Icc (1/4:ℝ) 1,g t ∂μ):=by
  intro g hg
  have bO:Set.Icc (0:ℝ) 1=Set.Icc (0:ℝ) (1/4)∪Set.Ioc (1/4:ℝ) 1:=
   (Set.Icc_union_Ioc_eq_Icc (by norm_num) (by norm_num)).symm
  have fh:Disjoint (Set.Icc (0:ℝ) (1/4)) (Set.Ioc (1/4:ℝ) 1):=
   Set.disjoint_left.mpr fun x h1 h2=>not_lt_of_ge h1.2 h2.1
  have Ak:(Set.Ioc (1/4:ℝ) 1:Set ℝ)=ᵐ[μ] Set.Icc (1/4:ℝ) 1:=by
   rw [ae_eq_set];refine ⟨measure_mono_null (fun x hx=> ?_) measure_empty,measure_mono_null (fun x hx=> ?_) Bz⟩
   ·simp only [Set.mem_sdiff,Set.mem_Ioc,Set.mem_Icc,Set.mem_empty_iff_false] at hx ⊢
    exact hx.2 ⟨hx.1.1.le,hx.1.2⟩
   ·simp only [Set.mem_sdiff,Set.mem_Icc,Set.mem_Ioc,Set.mem_singleton_iff] at hx ⊢
    by_contra h7;exact hx.2 ⟨lt_of_le_of_ne hx.1.1 (Ne.symm h7),hx.1.2⟩
  rw [bO,setIntegral_union fh measurableSet_Ioc
   (hg.continuousOn.integrableOn_compact isCompact_Icc)
   ((hg.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self),
   setIntegral_congr_set Ak]
 let M₀ :ℝ:=(μ (Set.Icc (0:ℝ) (1/4))).toReal;let zZ:ℝ:=∫ t in (1/4:ℝ)..1,(1:ℝ)*(Real.sqrt (1-t)/(2*Real.pi*t^((3:ℝ)/2)));have y9:M₀ +zZ=1/2:=by
  have h1:=vg (fun _=>(1:ℝ)) continuous_const;rw [setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one,
   Measure.real_def,Measure.real_def,F3,ENNReal.toReal_ofReal (by norm_num),
   y8 (fun _=>(1:ℝ)) continuous_const] at h1
  linarith
 have Ef:∀ y∈Set.Icc (0:ℝ) (1/4),
   ∃ (M δ:ℝ),0<M∧0<δ∧
    (∫ t in Set.Icc (0:ℝ) 1,Real.log (max |y-t| (Real.exp (-M))) ∂μ≤1-3*Real.log 2+ε)∧
    ∀ y' ∈Set.Icc (0:ℝ) (1/4), |y' -y| <δ->∀ t∈Set.Icc (0:ℝ) 1,
     Real.log (max |y' -t| (Real.exp (-M)))≤Real.log (max |y-t| (Real.exp (-M)))+ε:=by
  intro y hy
  obtain ⟨M,Kg,Kh⟩:=Iy y hy ε B6
  let Φ:ℝ×ℝ->ℝ:=fun p=>Real.log (max |p.1-p.2| (Real.exp (-M)))
  have F4:Continuous Φ:=
   Continuous.log (((continuous_fst.sub continuous_snd).abs).max continuous_const) fun p=>
    ne_of_gt (lt_of_lt_of_le (Real.exp_pos (-M)) (le_max_right _ _))
  have za:=((isCompact_Icc (a:=(0:ℝ)) (b:=1/4)).prod
   (isCompact_Icc (a:=(0:ℝ)) (b:=1))).uniformContinuousOn_of_continuous F4.continuousOn
  rw [Metric.uniformContinuousOn_iff] at za
  obtain ⟨δ,sA,kQ⟩:=za ε B6
  refine ⟨M,δ,Kg,sA,Kh,fun y' Eg mB t ht=> ?_⟩
  have CJ:dist (y',t) (y,t)<δ:=by
   rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg,Real.dist_eq];exact mB
  have iH:=kQ (y',t) ⟨Eg,ht⟩ (y,t) ⟨hy,ht⟩ CJ
  rw [Real.dist_eq] at iH
  dsimp [Φ] at iH
  linarith [le_abs_self (Real.log (max |y' -t| (Real.exp (-M)))-Real.log (max |y-t| (Real.exp (-M))))]
 choose PG CK Oz CL Eh xo using Ef;have Ei:Set.Icc (0:ℝ) (1/4)⊆
   ⋃ (y:Set.Icc (0:ℝ) (1/4)),Metric.ball y.1 (CK y.1 y.2):=by
  intro y hy
  exact Set.mem_iUnion.mpr ⟨⟨y,hy⟩,Metric.mem_ball_self (CL y hy)⟩
 obtain ⟨CM,Ki⟩:=isCompact_Icc.elim_finite_subcover
  (fun y:Set.Icc (0:ℝ) (1/4)=>Metric.ball y.1 (CK y.1 y.2))
  (fun _=>Metric.isOpen_ball) Ei
 let e9:Set.Icc (0:ℝ) (1/4)->ℝ->ℝ:=fun p t=>
  Real.log (max |p.1-t| (Real.exp (-(PG p.1 p.2))))
 have ob:∀ p:Set.Icc (0:ℝ) (1/4),Continuous (e9 p):=fun p=>
  Continuous.log (((continuous_const.sub continuous_id).abs).max continuous_const) fun t=>
   ne_of_gt (lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _))
 have ya:Tendsto (fun d:ℕ=>(d:ℝ)/2-1) atTop atTop:=by
  have h1:Tendsto (fun d:ℕ=>(d:ℝ)/2) atTop atTop:=
   Tendsto.atTop_div_const (by norm_num:(0:ℝ)<2) tendsto_natCast_atTop_atTop
  exact h1.atTop_add tendsto_const_nhds
 have Ej:Tendsto (fun d:ℕ=>(L d:ℝ)/((d:ℝ)/2-1)) atTop (𝓝 zZ):=by
  have h1:=Aj (fun _=>(1:ℝ)) continuous_const;refine h1.congr fun d=> ?_
  simp [div_eq_inv_mul]
 have vh:Tendsto (fun d:ℕ=>((Nat.floor (((d:ℝ)/2-1)/2):ℕ):ℝ)/((d:ℝ)/2-1))
   atTop (𝓝 (1/2:ℝ)):=by
  have Ms:Tendsto (fun d:ℕ=>((d:ℝ)/2-1)⁻¹) atTop (𝓝 0):=
   tendsto_inv_atTop_zero.comp ya
  have HB:Tendsto (fun d:ℕ=>(1/2:ℝ)-((d:ℝ)/2-1)⁻¹) atTop (𝓝 (1/2:ℝ)):=by
   simpa using tendsto_const_nhds.sub Ms
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' HB tendsto_const_nhds ?_ ?_
  ·filter_upwards [eventually_ge_atTop 6] with d hd
   have aJ:(0:ℝ)<(d:ℝ)/2-1:=by
    have h6:(6:ℝ)≤(d:ℝ):=by exact_mod_cast hd
    linarith
   have bw:=Nat.lt_floor_add_one (((d:ℝ)/2-1)/2);rw [le_div_iff₀ aJ];have tu:(1/2-((d:ℝ)/2-1)⁻¹)*((d:ℝ)/2-1)=((d:ℝ)/2-1)/2-1:=by
    rw [sub_mul,inv_mul_cancel₀ aJ.ne'];ring
   linarith
  ·filter_upwards [eventually_ge_atTop 6] with d hd
   have aJ:(0:ℝ)<(d:ℝ)/2-1:=by
    have h6:(6:ℝ)≤(d:ℝ):=by exact_mod_cast hd
    linarith
   have hle:=Nat.floor_le (by linarith:(0:ℝ)≤((d:ℝ)/2-1)/2);rw [div_le_iff₀ aJ];linarith
 let eN:ℕ->ℕ:=fun d=>Nat.floor (((d:ℝ)/2-1)/2)-L d
 have zb:∀ᶠ d:ℕ in atTop,L d<Nat.floor (((d:ℝ)/2-1)/2):=by
  have cY:Tendsto (fun d:ℕ=>((Nat.floor (((d:ℝ)/2-1)/2):ℕ):ℝ)/((d:ℝ)/2-1)-
    (L d:ℝ)/((d:ℝ)/2-1)) atTop (𝓝 M₀):=by
   have:(1/2:ℝ)-zZ=M₀ :=by linarith [y9]
   rw [← this];exact vh.sub Ej
  filter_upwards [cY.eventually (Ioi_mem_nhds wA),eventually_ge_atTop 6] with d fk uG
  have aJ:(0:ℝ)<(d:ℝ)/2-1:=by
   have h6:(6:ℝ)≤(d:ℝ):=by exact_mod_cast uG
   linarith
  have FU:(L d:ℝ)<((Nat.floor (((d:ℝ)/2-1)/2):ℕ):ℝ):=by
   rw [← sub_pos] at fk ⊢;have:=mul_pos fk aJ;have tu:(((Nat.floor (((d:ℝ)/2-1)/2):ℕ):ℝ)/((d:ℝ)/2-1)-
     (L d:ℝ)/((d:ℝ)/2-1))*((d:ℝ)/2-1)=
     ((Nat.floor (((d:ℝ)/2-1)/2):ℕ):ℝ)-(L d:ℝ):=by
    rw [sub_mul,div_mul_cancel₀ _ aJ.ne',div_mul_cancel₀ _ aJ.ne']
   linarith
  exact_mod_cast FU
 have Al:Tendsto (fun d:ℕ=>((eN d+1:ℕ):ℝ)/((d:ℝ)/2-1)) atTop (𝓝 M₀):=by
  have h1:Tendsto (fun d:ℕ=>((Nat.floor (((d:ℝ)/2-1)/2):ℕ):ℝ)/((d:ℝ)/2-1)-
    (L d:ℝ)/((d:ℝ)/2-1)+((d:ℝ)/2-1)⁻¹) atTop (𝓝 (M₀ +0)):=by
   have eE:(1/2:ℝ)-zZ=M₀ :=by linarith [y9]
   exact (eE▸vh.sub Ej).add (tendsto_inv_atTop_zero.comp ya)
  rw [add_zero] at h1;refine h1.congr' ?_;filter_upwards [zb,eventually_ge_atTop 6] with d bw uG
  have aJ:(0:ℝ)<(d:ℝ)/2-1:=by
   have h6:(6:ℝ)≤(d:ℝ):=by exact_mod_cast uG
   linarith
  dsimp [eN];rw [Nat.cast_add,Nat.cast_one,Nat.cast_sub bw.le];field_simp [aJ.ne']
 have Iz:∀ p∈CM,∀ᶠ d:ℕ in atTop,
   let ν:ℝ:=(d:ℝ)/2-1
   (ν⁻¹*∑ ℓ:Fin (L d),e9 p (ν^2/(j d ℓ)^2)≤
    (∫ t in Set.Icc (1/4:ℝ) 1,e9 p t ∂μ)+ε)∧
   ∀ (t:Fin (eN d)->ℝ),
    (∀ i:Fin (eN d),0<t i∧t i<1/4)→
    (∀ (g:ℝ->ℝ) (nJ nV:ℝ),ContinuousOn g (Set.Icc 0 (1/4))->0≤nJ->0≤nV→
     (∀ x∈Set.Icc (0:ℝ) (1/4), |g x| ≤nJ)→
     (∀ x y:ℝ,x∈Set.Icc (0:ℝ) (1/4)->y∈Set.Icc (0:ℝ) (1/4)→
       |x-y| ≤2*Real.pi*M₀ /((eN d+1:ℕ):ℝ)-> |g x-g y| ≤nV)→
     |M₀ /((eN d+1:ℕ):ℝ)*(∑ i:Fin (eN d),g (t i))-
       ∫ x in Set.Icc (0:ℝ) (1/4),g x ∂μ| ≤
       nV*M₀ +nJ*(M₀ /((eN d+1:ℕ):ℝ)))→
    ν⁻¹*∑ i:Fin (eN d),e9 p (t i)≤
     (∫ x in Set.Icc (0:ℝ) (1/4),e9 p x ∂μ)+ε:=by
  intro p _
  have Ek:=Aj (e9 p) (ob p)
  rw [← y8 (e9 p) (ob p)] at Ek
  have h1:=Ek.eventually (Iio_mem_nhds (by linarith:∫ t in Set.Icc (1/4:ℝ) 1,e9 p t ∂μ<
   (∫ t in Set.Icc (1/4:ℝ) 1,e9 p t ∂μ)+ε))
  obtain ⟨Si,Sj⟩:=isCompact_Icc.exists_bound_of_continuousOn (ob p).continuousOn
  let nJ:ℝ:=max Si 1
  have IA:0<nJ:=lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have El:∀ x∈Set.Icc (0:ℝ) (1/4), |e9 p x| ≤nJ:=fun x hx=>
   (Sj x hx).trans (le_max_left _ _)
  have za:=(isCompact_Icc (a:=(0:ℝ)) (b:=1/4)).uniformContinuousOn_of_continuous
   (ob p).continuousOn
  rw [Metric.uniformContinuousOn_iff] at za
  have jx:0<M₀ :=wA
  have Am:0<ε/(4*M₀):=by positivity
  obtain ⟨Kj,F6,F7⟩:=za (ε/(4*M₀)) Am
  have Em:Tendsto (fun d:ℕ=>((eN d+1:ℕ):ℝ)) atTop atTop:=by
   have hmul:Tendsto (fun d:ℕ=>(((eN d+1:ℕ):ℝ)/((d:ℝ)/2-1))*((d:ℝ)/2-1))
     atTop atTop:=Tendsto.pos_mul_atTop jx Al ya
   refine hmul.congr' ?_;filter_upwards [eventually_ge_atTop 6] with d uG
   have aJ:(0:ℝ)<(d:ℝ)/2-1:=by
    have h6:(6:ℝ)≤(d:ℝ):=by exact_mod_cast uG
    linarith
   exact div_mul_cancel₀ _ aJ.ne'
  have F8:∀ᶠ d:ℕ in atTop,
    2*Real.pi*M₀ /((eN d+1:ℕ):ℝ)<Kj∧
    nJ*(M₀ /((eN d+1:ℕ):ℝ))≤ε/4:=by
   have xq:Tendsto (fun d:ℕ=>2*Real.pi*M₀ /((eN d+1:ℕ):ℝ)) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop Em
   have wz:Tendsto (fun d:ℕ=>nJ*(M₀ /((eN d+1:ℕ):ℝ))) atTop (𝓝 0):=by
    simpa using (tendsto_const_nhds.div_atTop Em).const_mul nJ
   exact (xq.eventually (Iio_mem_nhds F6)).and
    (wz.eventually (Iio_mem_nhds (by positivity:(0:ℝ)<ε/4))) |>.mono fun d hd=>
     ⟨hd.1,hd.2.le⟩
  have En:∀ᶠ d:ℕ in atTop,
    |((eN d+1:ℕ):ℝ)/((d:ℝ)/2-1)-M₀| *nJ≤ε/4:=by
   have eE:Tendsto (fun d:ℕ=> |((eN d+1:ℕ):ℝ)/((d:ℝ)/2-1)-M₀| *nJ)
     atTop (𝓝 0):=by
    have:Tendsto (fun d:ℕ=> |((eN d+1:ℕ):ℝ)/((d:ℝ)/2-1)-M₀|) atTop (𝓝 0):=by
     simpa [sub_self] using (Al.sub (tendsto_const_nhds (x:=M₀))).abs
    simpa using this.mul_const nJ
   exact (eE.eventually (Iio_mem_nhds (by positivity:(0:ℝ)<ε/4))).mono fun _ h=>h.le
  filter_upwards [h1,F8,En,eventually_ge_atTop 6] with d Sk ⟨Mt,Vi⟩ rg uG
  refine ⟨Sk.le,fun t oC CN=> ?_⟩
  have aJ:(0:ℝ)<(d:ℝ)/2-1:=by
   have h6:(6:ℝ)≤(d:ℝ):=by exact_mod_cast uG
   linarith
  have WR:=CN (e9 p) nJ (ε/(4*M₀)) (ob p).continuousOn IA.le Am.le
   El fun x y hx hy uE=>by
    have bw:dist x y<Kj:=by rw [Real.dist_eq];exact lt_of_le_of_lt uE Mt
    have OA:=F7 x hx y hy bw;rw [Real.dist_eq] at OA;exact OA.le
  have PH:ε/(4*M₀)*M₀ =ε/4:=by field_simp [jx.ne']
  have Vs:M₀ /((eN d+1:ℕ):ℝ)*(∑ i:Fin (eN d),e9 p (t i))≤
    (∫ x in Set.Icc (0:ℝ) (1/4),e9 p x ∂μ)+ε/2:=by
   have:=le_abs_self (M₀ /((eN d+1:ℕ):ℝ)*(∑ i:Fin (eN d),e9 p (t i))-
    ∫ x in Set.Icc (0:ℝ) (1/4),e9 p x ∂μ)
   linarith
  have PI: |∑ i:Fin (eN d),e9 p (t i)| ≤((eN d+1:ℕ):ℝ)*nJ:=by
   calc
      |∑ i:Fin (eN d),e9 p (t i)|
     ≤∑ i:Fin (eN d), |e9 p (t i)| :=Finset.abs_sum_le_sum_abs _ _
    _≤∑ _i:Fin (eN d),nJ:=Finset.sum_le_sum fun i _=>
       El (t i) ⟨(oC i).1.le,(oC i).2.le⟩
    _=(eN d:ℝ)*nJ:=by simp
    _≤((eN d+1:ℕ):ℝ)*nJ:=by gcongr;exact_mod_cast Nat.le_succ _
  have L7:
    ((d:ℝ)/2-1)⁻¹*(∑ i:Fin (eN d),e9 p (t i))-
     M₀ /((eN d+1:ℕ):ℝ)*(∑ i:Fin (eN d),e9 p (t i))≤ε/4:=by
   have dk:(0:ℝ)<((eN d+1:ℕ):ℝ):=by positivity
   have yb:((d:ℝ)/2-1)⁻¹*(∑ i:Fin (eN d),e9 p (t i))-
     M₀ /((eN d+1:ℕ):ℝ)*(∑ i:Fin (eN d),e9 p (t i))=
     (((eN d+1:ℕ):ℝ)/((d:ℝ)/2-1)-M₀)*
       ((∑ i:Fin (eN d),e9 p (t i))/((eN d+1:ℕ):ℝ)):=by
    field_simp [aJ.ne',dk.ne']
   rw [yb]
   calc
      (((eN d+1:ℕ):ℝ)/((d:ℝ)/2-1)-M₀)*
        ((∑ i:Fin (eN d),e9 p (t i))/((eN d+1:ℕ):ℝ))
     ≤ |(((eN d+1:ℕ):ℝ)/((d:ℝ)/2-1)-M₀)*
        ((∑ i:Fin (eN d),e9 p (t i))/((eN d+1:ℕ):ℝ))| :=le_abs_self _
    _= |((eN d+1:ℕ):ℝ)/((d:ℝ)/2-1)-M₀| *
        (|∑ i:Fin (eN d),e9 p (t i)| /((eN d+1:ℕ):ℝ)):=by
       rw [abs_mul,abs_div,abs_of_pos dk]
    _≤ |((eN d+1:ℕ):ℝ)/((d:ℝ)/2-1)-M₀| *nJ:=by
       gcongr;rw [div_le_iff₀ dk];linarith
    _≤ε/4:=rg
  linarith
 have BA:∀ᶠ d:ℕ in atTop,∀ p∈CM,
   let ν:ℝ:=(d:ℝ)/2-1
   (ν⁻¹*∑ ℓ:Fin (L d),e9 p (ν^2/(j d ℓ)^2)≤
    (∫ t in Set.Icc (1/4:ℝ) 1,e9 p t ∂μ)+ε)∧
   ∀ (t:Fin (eN d)->ℝ),
    (∀ i:Fin (eN d),0<t i∧t i<1/4)→
    (∀ (g:ℝ->ℝ) (nJ nV:ℝ),ContinuousOn g (Set.Icc 0 (1/4))->0≤nJ->0≤nV→
     (∀ x∈Set.Icc (0:ℝ) (1/4), |g x| ≤nJ)→
     (∀ x y:ℝ,x∈Set.Icc (0:ℝ) (1/4)->y∈Set.Icc (0:ℝ) (1/4)→
       |x-y| ≤2*Real.pi*M₀ /((eN d+1:ℕ):ℝ)-> |g x-g y| ≤nV)→
     |M₀ /((eN d+1:ℕ):ℝ)*(∑ i:Fin (eN d),g (t i))-
       ∫ x in Set.Icc (0:ℝ) (1/4),g x ∂μ| ≤
       nV*M₀ +nJ*(M₀ /((eN d+1:ℕ):ℝ)))→
    ν⁻¹*∑ i:Fin (eN d),e9 p (t i)≤
     (∫ x in Set.Icc (0:ℝ) (1/4),e9 p x ∂μ)+ε:=
  Filter.eventually_all_finset CM |>.mpr Iz
 have IB:=iq (c:=c) (ε:=ε) qu (by dsimp [ε];linarith);filter_upwards [eventually_ge_atTop (max d₀ 6),zb,BA,IB] with
  d hd Sl PJ qY
 have Mu:d₀ ≤d:=le_trans (le_max_left _ _) hd;have uG:6≤d:=le_trans (le_max_right _ _) hd;let ν:ℝ:=(d:ℝ)/2-1;have B5:(2:ℝ)≤ν:=by
  have h6:(6:ℝ)≤(d:ℝ):=by exact_mod_cast uG
  dsimp [ν];linarith
 have aJ:0<ν:=by linarith
 obtain ⟨uU,x8,Ai⟩:=Kd d Mu;obtain ⟨t,oC,CN⟩:=jg μ wL qU wA uT (eN d);let m:ℕ:=Nat.floor (ν/2);have uS:L d+eN d=m:=Nat.add_sub_of_le Sl.le;have zY:(m:ℝ)≤ν/2:=Nat.floor_le (by linarith);have CD:∀ y∈Set.Icc (0:ℝ) (1/4),
   |(∏ ℓ:Fin (L d),(y-ν^2/(j d ℓ)^2))*(∏ i:Fin (eN d),(y-t i))| ≤
   Real.exp ((1-3*Real.log 2+4*ε)*ν):=by
  intro y hy
  by_cases h0:(∏ ℓ:Fin (L d),(y-ν^2/(j d ℓ)^2))*(∏ i:Fin (eN d),(y-t i))=0
  ·rw [h0,abs_zero];exact (Real.exp_pos _).le
  have HC:∏ ℓ:Fin (L d),(y-ν^2/(j d ℓ)^2)≠0:=(mul_ne_zero_iff.mp h0).1
  have HG:∏ i:Fin (eN d),(y-t i)≠0:=(mul_ne_zero_iff.mp h0).2
  have B7:∀ ℓ:Fin (L d), |y-ν^2/(j d ℓ)^2| ≠0:=fun ℓ h=>
   HC (Finset.prod_eq_zero (Finset.mem_univ ℓ) (abs_eq_zero.mp h))
  have HI:∀ i:Fin (eN d), |y-t i| ≠0:=fun i h=>
   HG (Finset.prod_eq_zero (Finset.mem_univ i) (abs_eq_zero.mp h))
  have Eo:=Ki hy
  simp only [Set.mem_iUnion,exists_prop] at Eo
  obtain ⟨p,Kk,IE⟩:=Eo
  have B8: |y-p.1| <CK p.1 p.2:=by simpa [Metric.mem_ball,Real.dist_eq] using IE
  obtain ⟨Vt,PK⟩:=PJ p Kk
  have Vu:=PK t oC CN
  have IG:Real.log |(∏ ℓ:Fin (L d),(y-ν^2/(j d ℓ)^2))*(∏ i:Fin (eN d),(y-t i))| =
    (∑ ℓ:Fin (L d),Real.log |y-ν^2/(j d ℓ)^2|)+
    (∑ i:Fin (eN d),Real.log |y-t i|):=by
   rw [abs_mul,Real.log_mul (abs_ne_zero.mpr HC) (abs_ne_zero.mpr HG),
    Finset.abs_prod,Finset.abs_prod,
    Real.log_prod (fun ℓ _=>B7 ℓ),Real.log_prod (fun i _=>HI i)]
  have IJ:ν⁻¹*Real.log |(∏ ℓ:Fin (L d),(y-ν^2/(j d ℓ)^2))*
    (∏ i:Fin (eN d),(y-t i))| ≤1-3*Real.log 2+4*ε:=by
   rw [IG,mul_add]
   have D7:∀ ℓ:Fin (L d),Real.log |y-ν^2/(j d ℓ)^2| ≤
     e9 p (ν^2/(j d ℓ)^2)+ε:=by
    intro ℓ
    have Ox:=(uU ℓ).1
    have Sm:0<j d ℓ:=by dsimp [ν] at aJ;linarith
    have F9:ν^2/(j d ℓ)^2∈Set.Icc (0:ℝ) 1:=by
     refine ⟨by positivity, ?_⟩;rw [div_le_one (by positivity)];exact pow_le_pow_left₀ aJ.le (by dsimp [ν];linarith) 2
    have tv:0< |y-ν^2/(j d ℓ)^2| :=
     lt_of_le_of_ne (abs_nonneg _) (Ne.symm (B7 ℓ))
    exact (Real.log_le_log tv (le_max_left _ _)).trans
     (xo p.1 p.2 y hy B8 _ F9)
   have D8:∀ i:Fin (eN d),Real.log |y-t i| ≤e9 p (t i)+ε:=by
    intro i;have F9:t i∈Set.Icc (0:ℝ) 1:=⟨(oC i).1.le,by linarith [(oC i).2]⟩;have tv:0< |y-t i| :=lt_of_le_of_ne (abs_nonneg _) (Ne.symm (HI i))
    exact (Real.log_le_log tv (le_max_left _ _)).trans
     (xo p.1 p.2 y hy B8 _ F9)
   have IL:(∑ ℓ:Fin (L d),Real.log |y-ν^2/(j d ℓ)^2|)+
       (∑ i:Fin (eN d),Real.log |y-t i|)≤
     (∑ ℓ:Fin (L d),e9 p (ν^2/(j d ℓ)^2))+
     (∑ i:Fin (eN d),e9 p (t i))+(m:ℝ)*ε:=by
    have pC:=Finset.sum_le_sum (s:=Finset.univ) fun ℓ _=>D7 ℓ
    have lu:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>D8 i
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
     nsmul_eq_mul] at pC lu
    have hcast:(L d:ℝ)+(eN d:ℝ)=(m:ℝ):=by exact_mod_cast uS
    linarith [show (L d:ℝ)*ε+(eN d:ℝ)*ε=(m:ℝ)*ε by rw [← add_mul,hcast]]
   have Sn:ν⁻¹*((m:ℝ)*ε)≤ε:=by
    have h1:ν⁻¹*(m:ℝ)≤1/2:=by
     rw [inv_mul_le_iff₀ aJ];linarith
    nlinarith
   have OB:(∫ t in Set.Icc (1/4:ℝ) 1,e9 p t ∂μ)+
     (∫ t in Set.Icc (0:ℝ) (1/4),e9 p t ∂μ)≤1-3*Real.log 2+ε:=by
    linarith [vg (e9 p) (ob p),Eh p.1 p.2]
   calc
      ν⁻¹*(∑ ℓ:Fin (L d),Real.log |y-ν^2/(j d ℓ)^2|)+
        ν⁻¹*(∑ i:Fin (eN d),Real.log |y-t i|)
     =ν⁻¹*((∑ ℓ:Fin (L d),Real.log |y-ν^2/(j d ℓ)^2|)+
        (∑ i:Fin (eN d),Real.log |y-t i|)):=(mul_add _ _ _).symm
    _≤ν⁻¹*((∑ ℓ:Fin (L d),e9 p (ν^2/(j d ℓ)^2))+
        (∑ i:Fin (eN d),e9 p (t i))+(m:ℝ)*ε):=
       mul_le_mul_of_nonneg_left IL (inv_nonneg.mpr aJ.le)
    _=(ν⁻¹*∑ ℓ:Fin (L d),e9 p (ν^2/(j d ℓ)^2))+
       (ν⁻¹*∑ i:Fin (eN d),e9 p (t i))+ν⁻¹*((m:ℝ)*ε):=by ring
    _≤((∫ t in Set.Icc (1/4:ℝ) 1,e9 p t ∂μ)+ε)+
       ((∫ t in Set.Icc (0:ℝ) (1/4),e9 p t ∂μ)+ε)+ε:=by linarith
    _≤1-3*Real.log 2+4*ε:=by linarith
  have Ga:Real.log |(∏ ℓ:Fin (L d),(y-ν^2/(j d ℓ)^2))*
    (∏ i:Fin (eN d),(y-t i))| ≤(1-3*Real.log 2+4*ε)*ν:=by
   have:=mul_le_mul_of_nonneg_right IJ aJ.le
   rwa [inv_mul_eq_div,div_mul_cancel₀ _ aJ.ne'] at this
  rw [← Real.exp_log (abs_pos.mpr h0)]
  exact Real.exp_le_exp.mpr Ga
 exact gB uG qu uS qY (j d) t uU oC x8 Ai CD
end OMA.eM
end
section
namespace OMA.ek
open Finset Matrix MvPolynomial MeasureTheory Filter Set
open scoped Topology FourierTransform Real
lemma position {n:ℕ} (W:Finset (Fin (n+1)->ℤ)) (h:∀ w∈W,w≠0):
  ∃ (L:ℤ) (A:Matrix (Fin (n+1)) (Fin (n+1)) ℤ),0<L∧
   (∀ w,(A*ᵥ w) ⬝ᵥ (A*ᵥ w)=L^2*(w ⬝ᵥ w))∧
   ∀ w∈W,(A*ᵥ w) 0≠0:=by
 let form (w:Fin (n+1)->ℤ):MvPolynomial (Fin n) ℤ:=
  ((∑ i:Fin n,X i^2)-1)*C (w 0)-
   2*∑ i:Fin n,X i*C (w i.succ)
 have tw (w:Fin (n+1)->ℤ) (u:Fin n->ℤ):
   eval u (form w)=((∑ i,u i^2)-1)*w 0-2*∑ i,u i*w i.succ:=by
  simp [form]
 have IP (w:Fin (n+1)->ℤ) (hn:w≠0):form w≠0:=by
  intro h;have z (u:Fin n->ℤ):=congrArg (eval u) h;apply hn;funext j;refine Fin.cases ?_ (fun i=> ?_) j
  ·have hz:=z 0
   rw [tw] at hz;simpa using hz
  ·have hz:=z (fun j=>if j=i then 1 else 0)
   simp [tw,ite_pow,zero_pow,ite_mul] at hz;simpa using hz
 have Ao (W:Finset (Fin (n+1)->ℤ)) (h:∀ w∈W,w≠0):
   ∃ u:Fin n->ℤ,∀ w∈W,eval u (form w)≠0:=by
  classical
  by_contra! fail
  have vanish:(∏ w∈W,form w)=0:=by
   apply MvPolynomial.funext;intro u;obtain ⟨w,hw,he⟩:=fail u;simpa using Finset.prod_eq_zero hw he
  exact (Finset.prod_ne_zero_iff.mpr (fun w hw=>IP w (h w hw))) vanish
 let reflection (v:Fin (n+1)->ℤ):Matrix (Fin (n+1)) (Fin (n+1)) ℤ:=
  (v ⬝ᵥ v)•1-(2:ℤ)•vecMulVec v v
 have action (v w:Fin (n+1)->ℤ):
   reflection v*ᵥ w=(v ⬝ᵥ v)•w-(2*(v ⬝ᵥ w))•v:=by
  dsimp only [reflection]
  rw [sub_mulVec,smul_mulVec,smul_mulVec,one_mulVec,vecMulVec_mulVec]
  ext i
  simp [mul_assoc]
 have Ep (v w:Fin (n+1)->ℤ):
   (reflection v*ᵥ w) ⬝ᵥ (reflection v*ᵥ w)=(v ⬝ᵥ v)^2*(w ⬝ᵥ w):=by
  simp only [action,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
   smul_eq_mul]
  rw [dotProduct_comm w v]
  ring
 obtain ⟨u,hu⟩:=Ao W h
 let v:Fin (n+1)->ℤ:=Fin.cons 1 u
 have dot (w):v ⬝ᵥ w=w 0+∑ i,u i*w i.succ:=by
  simp [dotProduct,Fin.sum_univ_succ,v]
 have self:v ⬝ᵥ v=1+∑ i,u i^2:=by simp [dot,v,pow_two]
 refine ⟨_,reflection v, ?_,Ep v, ?_⟩
 ·rw [self]
  positivity
 ·intro w hw
  have he:=hu w hw;rw [tw] at he;rw [action];simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,self,dot];have hv:v 0=1:=rfl;rw [hv];intro eq;apply he;linarith
lemma decay (g:ℝ->ℝ) (hg:Continuous g):
  Tendsto (fun t:ℝ=>∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*t*u)*g u) atTop (𝓝 0):=by
 classical
 let S:=Ioc (-1:ℝ) 1
 let f:ℝ->ℂ:=S.indicator fun u=>(g u:ℂ)
 have hm:MeasurableSet S:=measurableSet_Ioc
 have h:=(Real.tendsto_integral_exp_smul_cocompact f).mono_left atTop_le_cocompact
 have hr:=(Complex.continuous_re.tendsto 0).comp h
 change Tendsto _ atTop (𝓝 (0:ℝ)) at hr
 convert hr using 1
 funext t
 change _=(∫ u:ℝ,Real.fourierChar (-(u*t))•f u).re
 have eq:(fun u:ℝ=>Real.fourierChar (-(u*t))•f u)=
   S.indicator (fun u=>(Complex.exp ((2*Real.pi*(-(u*t)):ℝ)*Complex.I))*(g u:ℂ)):=by
  funext u
  by_cases hu:u∈S<;>simp [f,hu,Circle.smul_def,Real.fourierChar_apply]
 rw [eq,integral_indicator hm,intervalIntegral.integral_of_le (by norm_num)]
 let b (u:ℝ):=Complex.exp ((2*Real.pi*(-(u*t)):ℝ)*Complex.I)*(g u:ℂ)
 have hb:Continuous b:=by dsimp [b];fun_prop
 have hi:IntegrableOn b S:=hb.integrableOn_Icc.mono_set Ioc_subset_Icc_self
 change _=(∫ u in S,b u).re
 change _=RCLike.re (∫ u in S,b u)
 rw [← integral_re hi]
 apply setIntegral_congr_fun hm
 intro u _
 change _=(Complex.exp (↑(2*Real.pi*(-(u*t)))*Complex.I)*(g u:ℂ)).re
 rw [Complex.mul_re,Complex.exp_re]
 simp [mul_left_comm,mul_comm,mul_assoc]
lemma Ap {I:Type*} [Fintype I] [Nonempty I] (bad:Finset I)
  (g:I->ℝ) (D M ε:ℝ) (hD:0≤D) (hM:0≤M)
  (small:2*D*M<ε) (km:(bad.card:ℝ)≤D*Fintype.card I)
  (good:∀ i∉bad,-(D*M)≤g i) (rough:∀ i∈bad,-M≤g i):
  0<ε+(1/(Fintype.card I:ℝ))*∑ i,g i:=by
 classical
 let N:ℝ:=Fintype.card I
 have hn:0<N:=by dsimp [N];exact_mod_cast (Fintype.card_pos (α:=I))
 have lo (i:I):-(D*M)-(if i∈bad then M else 0)≤g i:=by
  by_cases hi:i∈bad
  ·simp only [hi,if_true];linarith [rough i hi,mul_nonneg hD hM]
  ·simpa [hi] using good i hi
 have hsum:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>lo i)
 simp [sum_sub_distrib] at hsum
 have jL:=mul_le_mul_of_nonneg_right km hM
 change 0<ε+(1/N)*_
 rw [one_div,<-div_eq_inv_mul]
 suffices H:-ε<(∑ i,g i)/N by linarith
 apply (lt_div_iff₀ hn).mpr
 dsimp [N] at *
 nlinarith [mul_lt_mul_of_pos_right small hn]
def H1:Prop:=∀ d:ℕ,5≤d→
 let sq (w:(Fin d->ℤ)):ℝ:=∑ i,(w i:ℝ)^2
 let zd (L:ℕ) (A:(Matrix (Fin d) (Fin d) ℤ)):=∀ w:(Fin d->ℤ),sq (A*ᵥ w)=(L:ℝ)^2*sq w
 let pull (A:(Matrix (Fin d) (Fin d) ℤ)) (θ:Fin d->ℝ) (j:Fin d):=∑ i,(A i j:ℝ)*θ i
 let Good (q:ℕ) (γ:ℝ) (θ:Fin d->ℝ):=
  ∀ v:(Fin d->ℤ),(∃ i,¬ (q:ℤ)∣v i)->γ^2≤∑ i,(θ i-(v i:ℝ)/q)^2
 ∀ q:ℕ,0<q->∀ δ:ℝ,0<δ→
  ∃ (L m:ℕ) (B:Fin m->(Matrix (Fin d) (Fin d) ℤ)) (γ:ℝ),0<L∧0< m∧0<γ∧
  (∀ i,zd L (B i))∧∀ θ,∃ bad:Finset (Fin m),
   (bad.card:ℝ)≤δ*m∧∀ i∉bad,Good q γ (pull (B i) θ)
def H2:Prop:=∀ d:ℕ,5≤d→
 let sq (w:(Fin d->ℤ)):ℝ:=∑ i,(w i:ℝ)^2
 let zd (L:ℕ) (A:(Matrix (Fin d) (Fin d) ℤ)):=∀ w:(Fin d->ℤ),sq (A*ᵥ w)=(L:ℝ)^2*sq w
 let phase (w:(Fin d->ℤ)) (θ:Fin d->ℝ):=
  Real.cos (2*Real.pi*∑ i,(w i:ℝ)*θ i)
 let Good (q:ℕ) (γ:ℝ) (θ:Fin d->ℝ):=
  ∀ v:(Fin d->ℤ),(∃ i,¬ (q:ℤ)∣v i)->γ^2≤∑ i,(θ i-(v i:ℝ)/q)^2
 let eo (d:ℕ) (t:ℝ):ℝ:=
  (∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*t*u)*(1-u^2)^(((d:ℝ)-3)/2))/
  (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))
 ∀ (W:Finset ((Fin d->ℤ))) (δ:ℝ),0<δ→
  (∀ w∈W,∃ i:Fin d,i.val<4∧w i≠0)→
  ∃ q:ℕ,0<q∧∀ γ:ℝ,0<γ→
   ∃ (L j:ℕ) (G:Fin j->(Matrix (Fin d) (Fin d) ℤ)) (neg:Fin j->Fin j),
    0<L∧0<j∧Function.Involutive neg∧(∀ i,G (neg i)=-(G i))∧
    (∀ i,zd L (G i))∧∀ θ,Good q γ θ→
    ∃ τ:ℝ,0≤τ∧∀ w∈W,
     |(1/(j:ℝ))*(∑ i,phase (G i*ᵥ w) θ)-eo d (Real.sqrt (sq w)*τ)| ≤δ
lemma yd {j:ℕ} (hj:0<j) (f:Fin j->ℝ) (h:∀ i, |f i| ≤1):
  |(1/(j:ℝ))*∑ i,f i| ≤1:=by
 have OC:0<(j:ℝ):=by exact_mod_cast hj
 rw [abs_mul,abs_of_pos (by positivity),one_div,<-div_eq_inv_mul]
 apply (div_le_iff₀ OC).mpr
 calc
  |∑ i,f i| ≤∑ i, |f i| :=Finset.abs_sum_le_sum_abs _ _
  _≤∑ _i:Fin j,(1:ℝ):=Finset.sum_le_sum (fun i _=>h i)
  _=_:=by simp
lemma pD {α:Type*} (W:Finset α) (c k r:α->ℝ) (δ z:ℝ)
  (close:∀ i∈W, |k i-r i| ≤δ) (pos:0≤z+∑ i∈W,c i*r i):
  -(δ*∑ i∈W, |c i|)≤z+∑ i∈W,c i*k i:=by
 have h (i) (hi:i∈W):-(δ*|c i|)≤c i*k i-c i*r i:=by
  have h1:=mul_le_mul_of_nonneg_left (close i hi) (abs_nonneg (c i));rw [← abs_mul] at h1;have h2:=(abs_le.mp h1).1;linarith only [h2,mul_sub (c i) (k i) (r i),mul_comm δ |c i|]
 have hh:=Finset.sum_le_sum h
 rw [Finset.sum_neg_distrib,<-Finset.mul_sum,Finset.sum_sub_distrib] at hh
 linarith
lemma main:H1->H2->OMA.av.H3:=by
 classical
 let sq {d:ℕ} (w:(Fin d->ℤ)):ℝ:=∑ i,(w i:ℝ)^2;let zd {d:ℕ} (L:ℕ) (A:(Matrix (Fin d) (Fin d) ℤ)):=∀ w:(Fin d->ℤ),sq (A*ᵥ w)=(L:ℝ)^2*sq w;let pull {d:ℕ} (A:(Matrix (Fin d) (Fin d) ℤ)) (θ:Fin d->ℝ) (j:Fin d):=∑ i,(A i j:ℝ)*θ i;let phase {d:ℕ} (w:(Fin d->ℤ)) (θ:Fin d->ℝ):=
  Real.cos (2*Real.pi*∑ i,(w i:ℝ)*θ i)
 let Good {d:ℕ} (q:ℕ) (γ:ℝ) (θ:Fin d->ℝ):=
  ∀ v:(Fin d->ℤ),(∃ i,¬ (q:ℤ)∣v i)->γ^2≤∑ i,(θ i-(v i:ℝ)/q)^2
 let eo (d:ℕ) (t:ℝ):ℝ:=
  (∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*t*u)*(1-u^2)^(((d:ℝ)-3)/2))/
  (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))
 have limit (d:ℕ) (hd:5≤d):Tendsto (eo d) atTop (𝓝 0):=by
  have vj:5≤(d:ℝ):=by exact_mod_cast hd
  have hc:=(Real.continuous_rpow_const (by linarith:0≤((d:ℝ)-3)/2)).comp
   (show Continuous (fun u:ℝ=>1-u^2) by fun_prop)
  unfold eo;simpa [eo] using (decay _ hc).div_const (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))
 have nonneg {ι:Type} (d:ℕ) (hd:5≤d) (W:Finset ι) (r c:ι->ℝ)
   (hr:∀ i∈W,0<r i) (og:ℝ)
   (hf:∀ t:ℝ,0≤t->0≤og+∑ i∈W,c i*eo d (r i*t)):0≤og:=by
  have hi (i) (h:i∈W):Tendsto (fun t:ℝ=>c i*eo d (r i*t)) atTop (𝓝 (0:ℝ)):=by
   simpa using ((limit d hd).comp (tendsto_id.const_mul_atTop (hr i h))).const_mul (c i)
  have hs:=tendsto_finsetSum W hi
  have hh:Tendsto (fun t:ℝ=>og+∑ i∈W,c i*eo d (r i*t)) atTop (𝓝 og):=by
   simpa using hs.const_add og
  apply ge_of_tendsto hh
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht using hf t ht
 have fl {d:ℕ} (A:(Matrix (Fin d) (Fin d) ℤ)) (w:(Fin d->ℤ)) (θ):phase (A*ᵥ w) θ=phase w (pull A θ):=by
  unfold phase pull;congr 2;simp only [mulVec,dotProduct,Int.cast_sum,Int.cast_mul,Finset.sum_mul,Finset.mul_sum];rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;ring
 have B9 {d L K:ℕ} {A B:(Matrix (Fin d) (Fin d) ℤ)} (a:zd L A) (b:zd K B):zd (L*K) (A*B):=by
  intro w;rw [← mulVec_mulVec,a,b];push_cast;ring
 have sq_pos {d:ℕ} {w:(Fin d->ℤ)} (h:w≠0):0<sq w:=by
  obtain ⟨i,hi⟩:∃ i,w i≠0:=by simpa [funext_iff] using h
  apply Finset.sum_pos' (fun j _=>sq_nonneg _) ⟨i,mem_univ _, ?_⟩;exact sq_pos_of_ne_zero (by exact_mod_cast hi)
 have rh {n:ℕ} (W:Finset ((Fin (n+1)->ℤ))) (h:∀ w∈W,w≠0):
   ∃ (l:ℕ) (A:(Matrix (Fin (n+1)) (Fin (n+1)) ℤ)),0<l∧zd l A∧∀ w∈W,(A*ᵥ w) 0≠0:=by
  obtain ⟨L,A,hL,hs,hp⟩:=position W h
  refine ⟨L.toNat,A,by omega, ?_,hp⟩
  intro w
  have eq:=hs w
  simp only [dotProduct,<-pow_two] at eq
  have lift:(L.toNat:ℝ)=(L:ℝ):=by exact_mod_cast Int.toNat_of_nonneg hL.le
  rw [lift]
  unfold sq
  exact_mod_cast eq
 intro IQ PL d hd;cases d with
 | zero=>omega
 | succ n=>
  let d:=n+1
  dsimp only
  intro W z c hn hf ε he
  obtain ⟨l,A,hl,hA,Mv⟩:=rh W hn
  let M:=∑ w∈W, |c w|
  have hM:0≤M:=Finset.sum_nonneg fun _ _=>abs_nonneg _
  let δ:=ε/(4*(M+1))
  have kQ:0<δ:=by dsimp [δ];positivity
  have Kl:2*δ*M<ε:=by
   have hr:δ*(4*(M+1))=ε:=div_mul_cancel₀ _ (by positivity);nlinarith [mul_nonneg kQ.le hM]
  let AW:=W.image (A*ᵥ ·)
  obtain ⟨q,hq,iI⟩:=PL d hd AW δ kQ (by
   intro v hv;obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hv;exact ⟨0,by simp [d],Mv w hw⟩)
  obtain ⟨b,m,B,γ,hb,hm,sX,hB,IT⟩:=IQ d hd q hq δ kQ
  obtain ⟨k,j,G,neg,hk,hj,oz,mC,hG,uV⟩:=iI γ sX
  have hz:0≤z:=nonneg d hd W (fun w=>Real.sqrt (sq w)) c
   (fun w hw=>Real.sqrt_pos.2 (sq_pos (hn w hw))) z hf
  let e:=Fintype.equivFin (Fin m×Fin j)
  let family (p:Fin m×Fin j):=B p.1*(G p.2*A)
  let flip (p:Fin m×Fin j):=(p.1,neg p.2)
  refine ⟨b*(k*l),_,fun t=>family (e.symm t),fun t=>e (flip (e.symm t)),
   by positivity,by simpa using Nat.mul_pos hm hj, ?_, ?_, ?_, ?_⟩
  ·intro t
   simp [flip,oz (e.symm t).2]
  ·intro t
   simp [family,flip,mC]
  ·intro t
   exact B9 (hB _) (B9 (hG _) hA)
  ·intro θ
   let K (i:Fin m) (w:(Fin d->ℤ)):=
    (1/(j:ℝ))*∑ a,phase (G a*ᵥ (A*ᵥ w)) (pull (B i) θ)
   let F (i:Fin m):=z+∑ w∈W,c w*K i w;obtain ⟨bad,t3,z0⟩:=IT θ;have rough (i:Fin m):-M≤F i:=by
    have hh:=pD W c (K i) (fun _=>0) 1 z (fun w _=>by
     simp only [sub_zero];exact yd hj _ (fun a=>abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)) (by simpa using hz)
    simpa [M,F] using hh
   have good (i) (hi:i∉bad):-(δ*M)≤F i:=by
    obtain ⟨τ,p8,ye⟩:=uV _ (z0 i hi);apply pD W c (K i) (fun w=>eo d (Real.sqrt (sq w)*((l:ℝ)*τ))) δ z
    ·intro w hw
     have H:=ye (A*ᵥ w) (Finset.mem_image_of_mem _ hw);change |K i w-eo d (Real.sqrt (sq (A*ᵥ w))*τ)| ≤δ at H
     rw [hA w,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)] at H;simpa [K,mul_assoc,mul_left_comm,mul_comm] using H
    ·exact hf _ (by positivity)
   let _:Nonempty (Fin m):=⟨⟨0,hm⟩⟩;have total:=Ap bad F δ M ε kQ.le hM Kl
    (by simpa using t3) good (fun i _=>rough i)
   change 0<z+ε+(1/_)*∑ t,∑ w∈W,c w*phase (family (e.symm t)*ᵥ w) θ;rw [show (∑ t,∑ w∈W,c w*phase (family (e.symm t)*ᵥ w) θ)=
    ∑ p:Fin m×Fin j,∑ w∈W,c w*phase (family p*ᵥ w) θ from e.symm.sum_comp (fun p=>∑ w∈W,c w*phase (family p*ᵥ w) θ)]
   simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Fintype.sum_prod_type] at *;simp only [F,K,Finset.sum_add_distrib,Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at total;have hsum (i:Fin m):
     (∑ w∈W,c w*((1/(j:ℝ))*∑ a,phase (G a*ᵥ (A*ᵥ w)) (pull (B i) θ)))=
     (1/(j:ℝ))*∑ a,∑ w∈W,c w*phase (family (i,a)*ᵥ w) θ:=by
    rw [Finset.sum_comm (s:=Finset.univ) (t:=W),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    simp only [family,<-mulVec_mulVec,fl (B i),Finset.mul_sum]
    ring
   simp_rw [hsum] at total;rw [← Finset.mul_sum] at total;have Ca:(m:ℝ)≠0:=by positivity
   have OC:(j:ℝ)≠0:=by positivity
   convert total using 1;field_simp;ring
end OMA.ek
end
section
namespace bS
open MeasureTheory Set Filter Finset
namespace aj
set_option maxHeartbeats 1500000 in
lemma dD:
  let B:=fun (ν x:ℝ)=>∑' n:ℕ,(-(x^2)/4)^n/((n.factorial:ℝ)*(ascPochhammer ℝ n).eval (ν+1))
  (∀ a x:ℝ,0≤a→
   (∫ u in (-1:ℝ)..1,Real.cos (x*u)*(1-u^2)^a)/(∫ u in (-1:ℝ)..1,(1-u^2)^a)=B (a+1/2) x)∧
  (∀ a x:ℝ,0≤a->x^2<2*(2*a+3)->0<B (a+1/2) x)∧
  (∀ a x:ℝ,0≤a->x^2<2*a+3->1/2<B (a+1/2) x∧B (a+1/2) x≤1):=by
 let moment (a:ℝ) (n:ℕ):ℝ:=
  ∫ u in (-1:ℝ)..1,u^(2*n)*(1-u^2)^a
 have bI (a:ℝ) (ha:0≤a) (n:ℕ):
   (2*n+2*a+3)*moment a (n+1)=(2*n+1)*moment a n:=by
  let w (u:ℝ):=(1-u^2)^a
  have wc:Continuous w:=
   (Real.continuous_rpow_const ha).comp (by fun_prop:Continuous (fun u:ℝ=>1-u^2))
  let f (u:ℝ):=u^(2*n+1)*(1-u^2)^(a+1)
  let df (u:ℝ):=(2*(n:ℝ)+1)*(u^(2*n)*w u)-
   (2*(n:ℝ)+2*a+3)*(u^(2*(n+1))*w u)
  have fc:Continuous f:=by
   exact (continuous_id.pow _).mul ((Real.continuous_rpow_const (by linarith:0≤a+1)).comp
    (by fun_prop:Continuous (fun u:ℝ=>1-u^2)))
  have deriv (u:ℝ) (hu:u∈Ioo (-1:ℝ) 1):HasDerivAt f (df u) u:=by
   have lz:0<1-u^2:=by nlinarith [hu.1,hu.2,mul_pos (sub_pos.mpr hu.2) (show 0<u+1 by linarith [hu.1])]
   have fj:=(hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_pow 2 u);have hpow:=(Real.hasDerivAt_rpow_const (Or.inl lz.ne') (p:=a+1)).comp u fj;convert (hasDerivAt_pow (2*n+1) u).mul hpow using 1;all_goals try rfl
   simp only [df,w,Function.comp_apply,Pi.sub_apply];rw [show a+1-1=a by ring,Real.rpow_add_one lz.ne'];simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,
    pow_add,pow_one,Nat.reduceSub,zero_sub,Nat.mul_add,Nat.mul_one]
   ring
  have dc:Continuous df:=by dsimp [df];fun_prop
  have h:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num:(-1:ℝ)≤1)
   fc.continuousOn deriv (dc.intervalIntegrable _ _)
  have zero:f 1-f (-1)=0:=by
   have hp:a+1≠0:=by linarith
   simp [f,Real.zero_rpow hp]
  rw [zero] at h
  dsimp only [df] at h
  rw [intervalIntegral.integral_sub,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  ·exact (sub_eq_zero.mp h).symm
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
 have zq (a:ℝ) (ha:0≤a) (n:ℕ):
   ((4:ℝ)^n*n.factorial*(ascPochhammer ℝ n).eval (a+3/2))*moment a n=
    ((2*n).factorial:ℝ)*moment a 0:=by
  induction n with
  | zero=>simp
  | succ n ih=>
   have PN:2*(n+1)=(2*n+1)+1:=by omega
   rw [pow_succ,Nat.factorial_succ,ascPochhammer_succ_eval,PN,Nat.factorial_succ (2*n+1),
    Nat.factorial_succ (2*n)]
   push_cast
   calc
    _=(2*(n:ℝ)+2)*(4^n*(n.factorial:ℝ)*(ascPochhammer ℝ n).eval (a+3/2))*
     ((2*n+2*a+3)*moment a (n+1)):=by ring
    _=(2*(n:ℝ)+2)*(2*n+1)*((4^n*(n.factorial:ℝ)*(ascPochhammer ℝ n).eval (a+3/2))*moment a n):=by
     rw [bI a ha];ring
    _=_:=by rw [ih];ring
 have oa (a:ℝ) (ha:0≤a):0< moment a 0:=by
  simp only [moment,mul_zero,pow_zero,one_mul];apply intervalIntegral.intervalIntegral_pos_of_pos_on
  ·exact ((Real.continuous_rpow_const ha).comp
    (by fun_prop:Continuous (fun u:ℝ=>1-u^2))).intervalIntegrable _ _
  ·intro u hu
   apply Real.rpow_pos_of_pos;nlinarith [mul_pos (sub_pos.mpr hu.2) (show 0<u+1 by linarith [hu.1])]
  ·norm_num
 have o8 (a x:ℝ) (ha:0≤a):
   HasSum (fun n:ℕ=>((-1:ℝ)^n*x^(2*n)/(2*n).factorial)*moment a n)
    (∫ u in (-1:ℝ)..1,Real.cos (x*u)*(1-u^2)^a):=by
  let w (u:ℝ):=(1-u^2)^a
  have wc:Continuous w:=(Real.continuous_rpow_const ha).comp
   (by fun_prop:Continuous (fun u:ℝ=>1-u^2))
  let F (n:ℕ) (u:ℝ):=((-1:ℝ)^n*(x*u)^(2*n)/(2*n).factorial)*w u
  let b (n:ℕ) (u:ℝ):=(|x|^(2*n)/(2*n).factorial)*w u
  have hb (u:ℝ):HasSum (fun n=>b n u) (Real.cosh |x| *w u):=
   (Real.hasSum_cosh |x|).mul_right _
  have hsum:HasSum (fun n=>∫ u in (-1:ℝ)..1,F n u)
    (∫ u in (-1:ℝ)..1,Real.cos (x*u)*w u):=by
   apply intervalIntegral.hasSum_integral_of_dominated_convergence b
   ·intro n
    exact (by dsimp [F];fun_prop:Continuous (F n)).aestronglyMeasurable
   ·intro n
    filter_upwards [] with u hu
    rw [Set.uIoc_of_le (by norm_num:(-1:ℝ)≤1)] at hu;have lz: |u| ≤1:=abs_le.mpr ⟨hu.1.le,hu.2⟩
    have fj:0≤1-u^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (show 0≤u+1 by linarith [hu.1])]
    have hw:0≤w u:=Real.rpow_nonneg fj _;simp only [F,b,Real.norm_eq_abs,abs_mul,abs_div,abs_pow,abs_neg,abs_one,one_pow,one_mul,
     abs_of_nonneg hw,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (2*n).factorial)]
    gcongr;exact mul_le_of_le_one_right (abs_nonneg _) lz
   ·exact Filter.Eventually.of_forall (fun u _=>(hb u).summable)
   ·convert (wc.intervalIntegrable (μ:=volume) (-1:ℝ) 1).const_mul (Real.cosh |x|) using 1
    exact funext (fun u=>(hb u).tsum_eq)
   ·exact Filter.Eventually.of_forall (fun u _=>(Real.hasSum_cos (x*u)).mul_right (w u))
  convert hsum using 1
  funext n
  dsimp only [F,moment]
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext u
  dsimp [w]
  rw [mul_pow]
  ring
 have sF (a x:ℝ) (ha:0≤a):
   (∫ u in (-1:ℝ)..1,Real.cos (x*u)*(1-u^2)^a)/(∫ u in (-1:ℝ)..1,(1-u^2)^a)=
    ∑' n:ℕ,(-(x^2)/4)^n/((n.factorial:ℝ)*(ascPochhammer ℝ n).eval (a+3/2)):=by
  have hu:=(o8 a x ha).div_const (moment a 0)
  have cG:=(oa a ha).ne'
  have denom:(∫ u in (-1:ℝ)..1,(1-u^2)^a)=moment a 0:=by simp [moment]
  rw [denom,<-hu.tsum_eq]
  apply tsum_congr
  intro n
  have hp:=(ascPochhammer_pos n (a+3/2) (by linarith:0<a+3/2)).ne'
  have hf:(n.factorial:ℝ)≠0:=by positivity
  have So:((2*n).factorial:ℝ)≠0:=by positivity
  have hc:=zq a ha n
  let p:=(ascPochhammer ℝ n).eval (a+3/2)
  change 4^n*(n.factorial:ℝ)*p*moment a n=_ at hc
  change p≠0 at hp
  have Km:(-(x^2)/4)^n=((-1:ℝ)^n*x^(2*n))/4^n:=by
   rw [div_pow,show-(x^2)=(-1:ℝ)*x^2 by ring,mul_pow,pow_mul]
  rw [Km]
  change ((-1:ℝ)^n*x^(2*n)/(2*n).factorial*moment a n)/moment a 0=
   ((-1:ℝ)^n*x^(2*n)/4^n)/((n.factorial:ℝ)*p)
  generalize ((-1:ℝ)^n*x^(2*n))=y
  field_simp [cG,hp,hf,So]
  linear_combination y *hc
 have oH (a x:ℝ) (ha:0≤a) (hx:x^2<2*(2*a+3)):
   0<∫ u in (-1:ℝ)..1,Real.cos (x*u)*(1-u^2)^a:=by
  let w (u:ℝ):=(1-u^2)^a
  have wc:Continuous w:=(Real.continuous_rpow_const ha).comp
   (by fun_prop:Continuous (fun u:ℝ=>1-u^2))
  have r:=bI a ha 0
  norm_num at r
  have cG:= oa a ha
  have Sp:0< moment a 1:=by
   by_contra! h;nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith:0≤2*a+3) h]
  have hi:0< moment a 0-x^2/2*moment a 1:=by nlinarith [mul_pos (sub_pos.mpr hx) Sp]
  apply hi.trans_le
  change (∫ u in (-1:ℝ)..1,u^(2*0)*w u)-
    x^2/2*(∫ u in (-1:ℝ)..1,u^(2*1)*w u)≤_
  rw [← intervalIntegral.integral_const_mul,<-intervalIntegral.integral_sub]
  ·apply intervalIntegral.integral_mono_on (by norm_num)
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by change Continuous (fun u=>Real.cos (x*u)*w u);fun_prop) _ _)
   intro u hu;have fj:0≤1-u^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (show 0≤u+1 by linarith [hu.1])]
   have hw:0≤w u:=Real.rpow_nonneg fj _;have bound:=mul_le_mul_of_nonneg_right (Real.one_sub_sq_div_two_le_cos (x:=x*u)) hw;change _≤Real.cos (x*u)*w u;nlinarith only [bound]
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
 have mD (a x:ℝ) (ha:0≤a) (hx:x^2<2*a+3):
   let F:=(∫ u in (-1:ℝ)..1,Real.cos (x*u)*(1-u^2)^a)/(∫ u in (-1:ℝ)..1,(1-u^2)^a)
   1/2<F∧F≤1:=by
  let w (u:ℝ):=(1-u^2)^a
  have wc:Continuous w:=(Real.continuous_rpow_const ha).comp
   (by fun_prop:Continuous (fun u:ℝ=>1-u^2))
  have cc:Continuous (fun u:ℝ=>Real.cos (x*u)*w u):=by fun_prop
  have Kn (u:ℝ) (hu:u∈Icc (-1:ℝ) 1):0≤w u:=by
   apply Real.rpow_nonneg;nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (show 0≤u+1 by linarith [hu.1])]
  let m:=∫ u in (-1:ℝ)..1,w u
  have cG:0< m:=by
   apply intervalIntegral.intervalIntegral_pos_of_pos_on (wc.intervalIntegrable _ _)
   ·intro u hu
    apply Real.rpow_pos_of_pos;nlinarith [mul_pos (sub_pos.mpr hu.2) (show 0<u+1 by linarith [hu.1])]
   ·norm_num
  let m2:=∫ u in (-1:ℝ)..1,u^2*w u
  have hm:(2*a+3)*m2=m:=by
   simpa only [moment,w,Nat.cast_zero,zero_add,mul_zero,pow_zero,one_mul,Nat.reduceAdd,
    Nat.mul_one] using bI a ha 0
  have Mx:0< m2:=by
   by_contra! h;linarith [mul_nonpos_of_nonneg_of_nonpos (by linarith:0≤2*a+3) h]
  change 1/2<(∫ u in (-1:ℝ)..1,Real.cos (x*u)*w u)/m∧_≤1
  constructor
  ·apply (lt_div_iff₀ cG).mpr
   calc
    (1/2:ℝ)*m< m-x^2/2*m2:=by nlinarith [mul_pos (sub_pos.mpr hx) Mx]
    _≤_:=by
     dsimp only [m,m2];rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub]
     ·apply intervalIntegral.integral_mono_on (by norm_num) (Continuous.intervalIntegrable (by fun_prop) _ _) (cc.intervalIntegrable _ _)
      intro u hu;nlinarith only [mul_le_mul_of_nonneg_right (Real.one_sub_sq_div_two_le_cos (x:=x*u)) (Kn u hu)]
     all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  ·change (∫ u in (-1:ℝ)..1,Real.cos (x*u)*w u)/m≤1
   apply (div_le_one cG).mpr;apply intervalIntegral.integral_mono_on (by norm_num) (cc.intervalIntegrable _ _) (wc.intervalIntegrable _ _);intro u hu;exact mul_le_of_le_one_left (Kn u hu) (Real.cos_le_one _)
 let B:=fun (ν x:ℝ)=>∑' n:ℕ,(-(x^2)/4)^n/((n.factorial:ℝ)*(ascPochhammer ℝ n).eval (ν+1))
 have eq (a x:ℝ) (ha:0≤a):
   (∫ u in (-1:ℝ)..1,Real.cos (x*u)*(1-u^2)^a)/(∫ u in (-1:ℝ)..1,(1-u^2)^a)=B (a+1/2) x:=by
  simpa only [B,show a+1/2+1=a+3/2 by ring] using sF a x ha
 refine ⟨eq,?_,?_⟩
 rotate_left
 ·intro a x ha hx
  change 1/2<B (a+1/2) x∧B (a+1/2) x≤1;rw [← eq a x ha];exact mD a x ha hx
 intro a x ha hx
 change 0<B (a+1/2) x
 rw [← eq a x ha]
 apply div_pos (oH a x ha hx)
 simpa only [moment,mul_zero,pow_zero,one_mul] using oa a ha
end aj
open MeasureTheory Set Filter Finset
open scoped Topology BigOperators
namespace aj
set_option maxHeartbeats 2800000 in
lemma cM:
  let B:=fun (ν x:ℝ)=>∑' n:ℕ,(-(x^2)/4)^n/((n.factorial:ℝ)*(ascPochhammer ℝ n).eval (ν+1))
  (∀ ν,B ν 0=1)∧
  (∀ ν,-1<ν->∀ x,HasDerivAt (B ν) (-x/(2*(ν+1))*B (ν+1) x) x)∧
  (∀ ν,-1<ν->∀ x,B ν x=B (ν+1) x-x^2/(4*(ν+1)*(ν+2))*B (ν+2) x):=by
 let oL:=fun (ν x:ℝ)=>∑' n:ℕ,(-(x^2)/4)^n/((n.factorial:ℝ)*(ascPochhammer ℝ n).eval (ν+1))
 have tx (c:ℝ) (n:ℕ):
   c*(ascPochhammer ℝ n).eval (c+1)=
    (c+n)*(ascPochhammer ℝ n).eval c:=by
  calc
   _=(ascPochhammer ℝ (n+1)).eval c:=by
    simp [ascPochhammer_succ_left,Polynomial.eval_comp]
   _=_:=by rw [ascPochhammer_succ_eval];ring
 let coeff (b:ℝ) (n:ℕ):ℝ:=
  1/((n.factorial:ℝ)*(ascPochhammer ℝ n).eval b)
 have zr (b:ℝ):coeff b 0=1:=by simp [coeff]
 have CP {b:ℝ} (hb:0<b) (n:ℕ):
   coeff b (n+1)=(1/(b+n)/(n+1))*coeff b n:=by
  have hp:=(ascPochhammer_pos n b hb).ne'
  have Sq:b+(n:ℝ)≠0:=by positivity
  have hn:(n:ℝ)+1≠0:=by positivity
  have hf:(n.factorial:ℝ)≠0:=by positivity
  simp only [coeff,ascPochhammer_succ_eval,Nat.factorial_succ,Nat.cast_mul,
   Nat.cast_add,Nat.cast_one]
  field_simp
 have nE {b:ℝ} (hb:0<b) (t:ℝ):
   Summable (fun n=>‖coeff b n*t^n‖):=by
  have hi:Tendsto (fun n:ℕ=>1/(b+(n:ℝ))) atTop (𝓝 0):=by
   simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_left atTop b tendsto_natCast_atTop_atTop)
  have hq:Tendsto (fun n:ℕ=>(1/(b+n)/(n+1))*t) atTop (𝓝 0):=by
   simpa only [div_eq_mul_inv,one_div,one_mul,zero_mul] using
    (hi.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))).mul_const t
  apply summable_of_ratio_norm_eventually_le (r:=1/2) (by norm_num)
  have ze:Tendsto (fun n:ℕ=>‖(1/(b+n)/(n+1))*t‖) atTop (𝓝 0):=by
   simpa using hq.norm
  filter_upwards [ze.eventually_lt_const (by norm_num:(0:ℝ)<1/2)] with n hn
  simp only [norm_norm]
  rw [CP hb,pow_succ]
  have he:((1/(b+(n:ℝ))/(n+1))*coeff b n)*(t^n*t)=
    ((1/(b+n)/(n+1))*t)*(coeff b n*t^n):=by ring
  rw [he,norm_mul]
  exact mul_le_mul_of_nonneg_right hn.le (norm_nonneg _)
 have Aq (ν:ℝ):oL ν 0=1:=by
  dsimp only [oL];rw [tsum_eq_single 0]
  ·simp
  ·intro n hn
   simp [zero_pow hn]
 let entire (b t:ℝ):ℝ:=∑' n:ℕ,coeff b n*t^n
 have yg {b:ℝ} (hb:0<b) (n:ℕ):
   ((n:ℝ)+1)*coeff b (n+1)=1/b*coeff (b+1) n:=by
  have hp:=(ascPochhammer_pos n (b+1) (by linarith)).ne'
  have hn:(n:ℝ)+1≠0:=by positivity
  have hf:(n.factorial:ℝ)≠0:=by positivity
  have Ar:=hb.ne'
  simp only [coeff,ascPochhammer_succ_left,Polynomial.eval_mul,
   Polynomial.eval_comp,Polynomial.eval_X,Polynomial.eval_add,Polynomial.eval_one,
   Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp
 have ux {b:ℝ} (hb:0<b) (t:ℝ):
   entire b t=1+∑' n:ℕ,coeff b (n+1)*t^(n+1):=by
  simpa [entire,zr] using (nE hb t).of_norm.tsum_eq_zero_add
 have wS {b:ℝ} (hb:0<b) (t:ℝ):
   HasDerivAt (entire b) (1/b*entire (b+1) t) t:=by
  let R:ℝ:= |t| +1
  have hR:0<R:=by dsimp [R];positivity
  let g:ℕ->ℝ->ℝ:=fun n y=>coeff b (n+1)*y^(n+1)
  let g' :ℕ->ℝ->ℝ:=fun n y=>1/b*coeff (b+1) n*y^n
  let u:ℕ->ℝ:=fun n=>‖1/b‖*‖coeff (b+1) n*R^n‖
  have hu:Summable u:=(nE (by linarith:0<b+1) R).mul_left _
  have hd:∀ n y,y∈Set.Ioo (-R) R->HasDerivAt (g n) (g' n y) y:=by
   intro n y hy;have ht:HasDerivAt (fun z:ℝ=>coeff b (n+1)*z^(n+1))
     (coeff b (n+1)*(((n+1:ℕ):ℝ)*y^n)) y:=by
    simpa only [Pi.pow_apply,id_eq,Nat.add_sub_cancel,mul_one] using
     ((hasDerivAt_id y).pow (n+1)).const_mul (coeff b (n+1))
   convert ht using 1;dsimp [g'];simp only [Nat.cast_add,Nat.cast_one];rw [← mul_assoc,mul_comm (coeff b (n+1)),yg hb]
  have PO:∀ n y,y∈Set.Ioo (-R) R->‖g' n y‖≤u n:=by
   intro n y hy;have Sr:‖y‖≤R:=by
    rw [Real.norm_eq_abs];exact abs_le.mpr ⟨by linarith [hy.1],hy.2.le⟩
   dsimp [g',u];simp only [abs_mul,abs_pow,abs_of_pos hR];rw [← mul_assoc];apply mul_le_mul_of_nonneg_left _ (mul_nonneg (abs_nonneg _) (abs_nonneg _));exact pow_le_pow_left₀ (abs_nonneg _) Sr n
  have h0:(0:ℝ)∈Set.Ioo (-R) R:=⟨by linarith,hR⟩
  have ht:t∈Set.Ioo (-R) R:=by
   dsimp [R];constructor<;>linarith [le_abs_self t,neg_abs_le t]
  have Ko:Summable (fun n=>g n 0):=by simp [g]
  have hd:=hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo (convex_Ioo (-R) R).isPreconnected
   hd PO h0 Ko ht
  have he:(fun y=>1+∑' n,g n y)=entire b:=by
   ext y;exact (ux hb y).symm
  have h:=hd.const_add 1
  rw [he] at h
  convert h using 1<;>(try rfl)
  dsimp [g',entire]
  simp_rw [mul_assoc]
  rw [tsum_mul_left]
 have dF (ν x:ℝ):
   oL ν x=entire (ν+1) (-(x^2)/4):=by
  apply tsum_congr
  intro n
  simp only [coeff,div_eq_mul_inv,mul_comm,one_mul]
 have rj {ν:ℝ} (qK:-1<ν) (x:ℝ):
   HasDerivAt (oL ν) (-x/(2*(ν+1))* oL (ν+1) x) x:=by
  have hg:HasDerivAt (fun y:ℝ=>-(y^2)/4) (-x/2) x:=by
   convert (((hasDerivAt_id x).pow 2).neg.div_const 4) using 1<;>first | rfl | (simp;ring)
  have hh:=(wS (by linarith:0<ν+1) (-(x^2)/4)).comp x hg
  simp only [Function.comp_def] at hh
  simp_rw [← dF] at hh
  convert hh using 1<;>(try rfl)
  rw [dF (ν+1)]
  have Vw:ν+1≠0:=by linarith
  field_simp
 have mE {b:ℝ} (hb:0<b) (n:ℕ):
   coeff b (n+1)=coeff (b+1) (n+1)+
    1/(b*(b+1))*coeff (b+2) n:=by
  have Ar:=hb.ne'
  have HJ:b+1≠0:=by positivity
  have hp:=(ascPochhammer_pos n b hb).ne'
  have sY:=(ascPochhammer_pos n (b+1) (by linarith)).ne'
  have q0:=(ascPochhammer_pos n (b+2) (by linarith)).ne'
  have hf:(n.factorial:ℝ)≠0:=by positivity
  have hn:(n:ℝ)+1≠0:=by positivity
  have Sq:b+(n:ℝ)≠0:=by positivity
  have Vx:b+1+(n:ℝ)≠0:=by positivity
  have hrel:=tx (b+1) n
  have Mz:(ascPochhammer ℝ n).eval (b+2)=
    ((b+1+n)*(ascPochhammer ℝ n).eval (b+1))/(b+1):=by
   apply (eq_div_iff HJ).mpr
   simpa only [show b+1+1=b+2 by ring,mul_comm] using hrel
  simp only [coeff,ascPochhammer_succ_left,Polynomial.eval_mul,
   Polynomial.eval_comp,Polynomial.eval_X,Polynomial.eval_add,Polynomial.eval_one,
   Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  rw [show b+1+1=b+2 by ring,Mz]
  field_simp
  ring
 have sG {b:ℝ} (hb:0<b) (t:ℝ):
   entire b t=entire (b+1) t+t/(b*(b+1))*entire (b+2) t:=by
  rw [ux hb,ux (by linarith:0<b+1)]
  have he:(fun n:ℕ=>coeff b (n+1)*t^(n+1))=
    (fun n=>coeff (b+1) (n+1)*t^(n+1)+
     t/(b*(b+1))*(coeff (b+2) n*t^n)):=by
   ext n
   rw [mE hb,pow_succ]
   ring
  have pC:=(summable_nat_add_iff 1).mpr (nE (by linarith:0<b+1) t).of_norm
  have lu:=(nE (by linarith:0<b+2) t).of_norm.mul_left
   (t/(b*(b+1)))
  rw [he,pC.tsum_add lu,tsum_mul_left]
  dsimp only [entire]
  ring
 have rm {ν:ℝ} (qK:-1<ν) (x:ℝ):
   oL ν x= oL (ν+1) x-
    x^2/(4*(ν+1)*(ν+2))* oL (ν+2) x:=by
  simp_rw [dF]
  have he:=sG (by linarith:0<ν+1) (-(x^2)/4)
  rw [show ν+1+1=ν+2 by ring,show ν+1+2=ν+2+1 by ring] at he
  convert he using 1
  field_simp
  ring
 exact ⟨Aq,fun _ h=>rj h,fun _ h=>rm h⟩
end aj
namespace aj
lemma bF (B:ℝ->ℝ->ℝ)
  (hd:∀ ν,-1<ν->∀ x,HasDerivAt (B ν) (-x/(2*(ν+1))*B (ν+1) x) x)
  (hr:∀ ν,-1<ν->∀ x,B ν x=B (ν+1) x-x^2/(4*(ν+1)*(ν+2))*B (ν+2) x)
  (kg:∀ a x:ℝ,0≤a->x^2<2*(2*a+3)->0<B (a+1/2) x)
  (ν x:ℝ) (qK:1/2≤ν) (hx:0<x) (CQ:B ν x=0):
  ∃ v≠0,HasDerivAt (B ν) v x:=by
 refine ⟨_,?_,hd ν (by linarith) x⟩
 intro hz
 have h1:B (ν+1) x=0:=(mul_eq_zero.mp hz).resolve_left
  (div_ne_zero (neg_ne_zero.mpr hx.ne') (by nlinarith))
 have Gc (n:ℕ):B (ν+n) x=0∧B (ν+n+1) x=0:=by
  induction n with
  | zero=>simpa using And.intro CQ h1
  | succ n ih=>
   have h:=hr (ν+n) (by linarith [Nat.cast_nonneg (α:=ℝ) n]) x
   rw [ih.1,ih.2,zero_sub,zero_eq_neg] at h
   have hn:0<ν+(n:ℝ):=by linarith [Nat.cast_nonneg (α:=ℝ) n]
   have h2:=(mul_eq_zero.mp h).resolve_left
    (div_ne_zero (pow_ne_zero 2 hx.ne') (by positivity))
   push_cast
   constructor
   ·simpa only [add_assoc] using ih.2
   ·convert h2 using 2
    ring
 obtain ⟨n,hn⟩:=exists_nat_gt (x^2)
 have hp:=kg (ν+n-1/2) x (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  (by nlinarith [Nat.cast_nonneg (α:=ℝ) n])
 rw [sub_add_cancel] at hp
 exact hp.ne' (Gc n).1
end aj
namespace aj
lemma d0 (B:ℝ->ℝ->ℝ)
  (hr:∀ ν,-1<ν->∀ x,B ν x=B (ν+1) x-x^2/(4*(ν+1)*(ν+2))*B (ν+2) x)
  (uH:∀ a x:ℝ,0≤a->x^2<2*a+3->1/2<B (a+1/2) x∧B (a+1/2) x≤1)
  (ν x:ℝ) (qK:1/2≤ν) (hbound:x^2≤(ν+1)*(ν+2)):
  0<B ν x:=by
 let good (n:ℕ):=0<B (ν+n) x∧B (ν+n+1) x≤2*B (ν+n) x
 have down (n:ℕ) (hg:good (n+1)):good n:=by
  let t:=ν+n;have hn:0≤(n:ℝ):=Nat.cast_nonneg _;have ht:0<t:=by dsimp [t];linarith
  have yb:(ν+1)*(ν+2)≤(t+1)*(t+2):=
   mul_le_mul (by dsimp [t];linarith) (by dsimp [t];linarith)
    (by linarith) (by linarith)
  have hq:0≤x^2/(4*(t+1)*(t+2)):=by positivity
  have iI:x^2/(4*(t+1)*(t+2))≤1/4:=by
   apply (div_le_iff₀ (by positivity)).mpr;linarith only [hbound.trans yb,show 1/4*(4*(t+1)*(t+2))=(t+1)*(t+2) by ring]
  have hg' :0<B (t+1) x∧B (t+2) x≤2*B (t+1) x:=by
   dsimp [good] at hg;have Er:ν+((n+1:ℕ):ℝ)=t+1:=by dsimp [t];push_cast;ring
   rw [Er,show t+1+1=t+2 by ring] at hg;exact hg
  have lo:=mul_le_mul_of_nonneg_left hg'.2 hq;have hi:=mul_le_mul_of_nonneg_right iI (mul_nonneg (by norm_num:(0:ℝ)≤2) hg'.1.le);change 0<B t x∧B (t+1) x≤2*B t x;rw [hr t (by linarith) x];constructor<;>linarith only [hg'.1,lo,hi]
 obtain ⟨N,hN⟩:=exists_nat_gt (x^2)
 have hn:0≤(N:ℝ):=Nat.cast_nonneg _
 have h0:=uH (ν+N-1/2) x (by linarith) (by linarith)
 have h1:=uH (ν+N+1-1/2) x (by linarith) (by linarith)
 rw [sub_add_cancel] at h0 h1
 have Ss:good N:=⟨by linarith [h0.1],by linarith [h0.1,h1.2]⟩
 have propagate (k:ℕ):good k->good 0:=by
  induction k with
  | zero=>exact id
  | succ k ih=>exact fun h=>ih (down k h)
 simpa only [Nat.cast_zero,add_zero] using (propagate N Ss).1
end aj
open Set Filter Finset
open scoped Topology
namespace aj
lemma jy {f:ℝ->ℝ} {ν:ℝ} (qK:0≤ν)
  (hc:Continuous f) (kg:∀ x∈Icc 0 ν,0<f x)
  (wM:∀ x∈Ioc ν (2*ν),f x=0->∃ v≠0,HasDerivAt f v x):
  ∃ (n:ℕ) (j:Fin n->ℝ),Function.Injective j∧
   (∀ i,j i∈Ioc ν (2*ν))∧
   (∀ x∈Icc 0 (2*ν),f x=0↔∃ i,j i=x)∧
   ∀ g:ℝ->ℝ,(∑ i,g (j i))=∑ᶠ z:{x:ℝ//x∈Ioc ν (2*ν)∧f x=0},g z:=by
 classical
 let Z:={x:ℝ | x∈Ioc ν (2*ν)∧f x=0}
 have eq:Z=Icc 0 (2*ν)∩f ⁻¹' {0}:=by
  ext x;change (_∧f x=0)↔_∧f x=0;constructor
  ·rintro ⟨⟨hx,hu⟩,hz⟩
   exact ⟨⟨qK.trans hx.le,hu⟩,hz⟩
  ·rintro ⟨⟨hx,hu⟩,hz⟩
   refine ⟨⟨?_,hu⟩,hz⟩;by_contra! h;exact (kg x ⟨hx,h⟩).ne' hz
 have compact:IsCompact Z:=eq▸isCompact_Icc.inter_right (isClosed_singleton.preimage hc)
 have discrete:IsDiscrete Z:=by
  rw [isDiscrete_iff_nhdsNE];intro x hx;obtain ⟨v,hv,hd⟩:=wM x hx.1 hx.2;rw [← disjoint_iff];apply Filter.disjoint_principal_right.mpr;filter_upwards [hd.eventually_ne (c:=0) hv] with y hy
  exact fun hh=>hy hh.2
 let _:Fintype Z:=(compact.finite discrete).fintype
 let e:=(Fintype.equivFin Z).symm
 let j (i:Fin (Fintype.card Z)):ℝ:=(e i).val
 refine ⟨_,j,Subtype.val_injective.comp e.injective,fun i=>(e i).property.1,?_,?_⟩
 ·intro x hx
  constructor
  ·intro h
   have hZ:x∈Z:=eq▸⟨hx,h⟩;exact ⟨e.symm ⟨x,hZ⟩,congrArg Subtype.val (e.apply_symm_apply ⟨x,hZ⟩)⟩
  ·rintro ⟨i,rfl⟩
   exact (e i).property.2
 ·intro g
  change (∑ i,(fun z:Z=>g z) (e i))=∑ᶠ z:Z,g z;rw [finsum_eq_sum_of_fintype];exact e.sum_comp (fun z:Z=>g z)
end aj
open Set Filter Finset
namespace aj
lemma vb (U:ℝ) (S:Finset ℝ) (f:ℝ->ℝ)
  (hf:ContinuousOn f (Icc 0 U)) (h0:0<f 0)
  (hS:∀ r∈S,r∈Ioc 0 U)
  (hZ:∀ x∈Icc 0 U,f x=0↔x∈S)
  (wM:∀ r∈S,∃ c≠0,HasDerivAt f c r):
  ∀ x∈Icc 0 U,0≤(∏ r∈S,(r-x))*f x:=by
 classical
 induction S using Finset.induction_on generalizing f with
 | empty=>
  intro x hx
  suffices hh:0≤f x by simpa using hh
  by_contra! hn
  obtain ⟨y,hy,he⟩:=intermediate_value_Icc' hx.1
   (hf.mono (Icc_subset_Icc_right hx.2)) (show 0∈Icc (f x) (f 0) from ⟨hn.le,h0.le⟩)
  exact Finset.notMem_empty y ((hZ y ⟨hy.1,hy.2.trans hx.2⟩).mp he)
 | @insert r S hr ih=>
  have Kq:=hS r (mem_insert_self _ _)
  have Kr:=(hZ r ⟨Kq.1.le,Kq.2⟩).mpr (mem_insert_self _ _)
  obtain ⟨cr,Sv,OD⟩:=wM r (mem_insert_self _ _)
  let g (x:ℝ):ℝ:=-(dslope f r x)
  have decomp (x:ℝ):f x=(r-x)*g x:=by
   have e:=sub_smul_dslope f r x;simp only [smul_eq_mul,Kr,sub_zero] at e;dsimp only [g];linarith only [e,show (r-x)*-(dslope f r x)=(x-r)*dslope f r x by ring]
  have Ko:0<g 0:=by
   rw [decomp 0,sub_zero] at h0;exact pos_of_mul_pos_right h0 Kq.1.le
  have Sw:ContinuousOn g (Icc 0 U):=by
   intro y hy;apply ContinuousWithinAt.neg;by_cases h:y=r
   ·subst y
    exact (continuousAt_dslope_same.mpr OD.differentiableAt).continuousWithinAt
   ·exact (continuousWithinAt_dslope_of_ne h).mpr (hf y hy)
  have OE (y:ℝ) (hy:y∈Icc 0 U):g y=0↔y∈S:=by
   by_cases h:y=r
   ·subst y
    simp only [g,dslope_same,OD.deriv,neg_eq_zero,Sv,hr]
   ·have OG:f y=0↔y∈S:=by simpa [h] using hZ y hy
    rw [decomp y,mul_eq_zero] at OG;simpa [sub_ne_zero.mpr (Ne.symm h)] using OG
  have MA (y:ℝ) (hy:y∈S):∃ c≠0,HasDerivAt g c y:=by
   have PQ:y≠r:=by rintro rfl;exact hr hy
   have OH:=hS y (mem_insert_of_mem hy);have gy:=(OE y ⟨OH.1.le,OH.2⟩).mpr hy;obtain ⟨c,hc,dy⟩:=wM y (mem_insert_of_mem hy);have dg:DifferentiableAt ℝ g y:=
    ((differentiableAt_dslope_of_ne PQ).mpr dy.differentiableAt).neg
   refine ⟨_,?_,dg.hasDerivAt⟩;intro h;have eq:=((hasDerivAt_const y r).sub (hasDerivAt_id y)).mul dg.hasDerivAt;have df:=eq.congr_of_eventuallyEq (Eventually.of_forall decomp);exact hc (by simpa [gy,h] using dy.unique df)
  have inner:=ih g Sw Ko (fun y hy=>hS y (mem_insert_of_mem hy)) OE MA
  intro x hx
  rw [prod_insert hr,decomp x]
  have hh:=mul_nonneg (sq_nonneg (r-x)) (inner x hx)
  nlinarith only [hh]
end aj
open Set Filter Finset
open scoped Topology
def H1:Prop:=
 let B:=fun (ν x:ℝ)=>∑' n:ℕ,(-(x^2)/4)^n/((n.factorial:ℝ)*(ascPochhammer ℝ n).eval (ν+1))
 ∃ d₁ :ℕ,∀ d:ℕ,d₁ ≤d->∀ x:ℝ,0<x→
  let ν:=(d:ℝ)/2-1
  |B ν x| ≤Real.Gamma (ν+1)*(2/x)^ν
def H2:Prop:=
 let B:=fun (ν x:ℝ)=>∑' n:ℕ,(-(x^2)/4)^n/((n.factorial:ℝ)*(ascPochhammer ℝ n).eval (ν+1))
 ∀ f:ℝ->ℝ,Continuous f→
  Tendsto (fun d:ℕ=>
   let ν:=(d:ℝ)/2-1
   ν⁻¹*∑ᶠ z:{x:ℝ//x∈Ioc ν (2*ν)∧B ν x=0},f (ν^2/(z:ℝ)^2))
   atTop (𝓝 (∫ t in (1/4:ℝ)..1,f t*(Real.sqrt (1-t)/(2*Real.pi*t^((3:ℝ)/2)))))
lemma main:H1->H2->OMA.eM.H1:=by
 classical
 intro Sz count;let B:=fun (ν x:ℝ)=>∑' n:ℕ,(-(x^2)/4)^n/((n.factorial:ℝ)*(ascPochhammer ℝ n).eval (ν+1))
 obtain ⟨d₁,PS⟩:=Sz;obtain ⟨hB,kg,uH⟩:=aj.dD;obtain ⟨hzero,w9,hrec⟩:=aj.cM;have Ks (d:ℕ):∃ (l:ℕ) (j:Fin l->ℝ),5≤d→
   let ν:=(d:ℝ)/2-1
   Function.Injective j∧(∀ i,j i∈Ioc ν (2*ν))∧
   (∀ x∈Icc 0 (2*ν),B ν x=0↔∃ i,j i=x)∧
   ∀ g:ℝ->ℝ,(∑ i,g (j i))=∑ᶠ z:{x:ℝ//x∈Ioc ν (2*ν)∧B ν x=0},g z:=by
  by_cases hd:5≤d
  ·let ν:ℝ:=(d:ℝ)/2-1
   have dR:5≤(d:ℝ):=by exact_mod_cast hd
   have hv:1/2≤ν:=by dsimp [ν];linarith
   have hc:Continuous (B ν):=continuous_iff_continuousAt.mpr
    (fun x=>(w9 ν (by linarith) x).continuousAt)
   have positive (x:ℝ) (hx:x∈Icc 0 ν):0<B ν x:=by
    apply aj.d0 B hrec uH ν x hv;nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (add_nonneg hx.1 (by linarith:0≤ν))]
   have simple (x:ℝ) (hx:x∈Ioc ν (2*ν)) (hz:B ν x=0):
     ∃ v≠0,HasDerivAt (B ν) v x:=
    aj.bF B w9 hrec kg ν x hv (by linarith [hx.1]) hz
   obtain ⟨l,j,h⟩:=aj.jy (by linarith:0≤ν) hc positive simple;exact ⟨l,j,fun _=>h⟩
  ·exact ⟨0,Fin.elim0,fun h=>(hd h).elim⟩
 choose L j hj using Ks;refine ⟨max 5 d₁,L,j,?_,?_⟩;swap
 ·intro f hf
  apply (count f hf).congr';filter_upwards [eventually_ge_atTop 5] with d hd
  let ν:ℝ:=(d:ℝ)/2-1;exact congrArg (fun y:ℝ=>ν⁻¹*y)
   (((hj d hd).2.2.2 (fun x:ℝ=>f (ν^2/x^2))).symm)
 intro d hd;have t4:5≤d:=by omega
 have uI:d₁ ≤d:=by omega
 let ν:ℝ:=(d:ℝ)/2-1;let a:ℝ:=((d:ℝ)-3)/2;have dR:5≤(d:ℝ):=by exact_mod_cast t4
 have qK:1/2≤ν:=by dsimp [ν];linarith
 have ha:0≤a:=by dsimp [a];linarith
 have Kt:a+1/2=ν:=by dsimp [a,ν];ring
 have vk (x:ℝ):
   (∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*(x/(2*Real.pi))*u)*(1-u^2)^a)/
   (∫ u in (-1:ℝ)..1,(1-u^2)^a)=B ν x:=by
  rw [show 2*Real.pi*(x/(2*Real.pi))=x by field_simp]
  simpa only [Kt] using hB a x ha
 obtain ⟨hinj,wC,Ku,_⟩:=hj d t4;change (∀ i,ν<j d i∧j d i≤2*ν)∧_∧_;refine ⟨wC,?_,?_⟩
 ·intro x hx
  change 0≤(∏ i:Fin (L d),(1-x^2/(j d i)^2))*
   ((∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*(x/(2*Real.pi))*u)*(1-u^2)^a)/
   (∫ u in (-1:ℝ)..1,(1-u^2)^a))
  rw [vk];let S:=Finset.univ.image (j d);have k5 (r:ℝ):r∈S↔∃ i,j d i=r:=by simp [S]
  have OI (r:ℝ) (hr:r∈S):r∈Ioc 0 (2*ν):=by
   obtain ⟨i,rfl⟩:=(k5 r).mp hr;exact ⟨lt_trans (by linarith:0<ν) (wC i).1,(wC i).2⟩
  have hz (r:ℝ) (hr:r∈Icc 0 (2*ν)):B ν r=0↔r∈S:=
   (Ku r hr).trans (k5 r).symm
  have CS (r:ℝ) (hr:r∈S):∃ c≠0,HasDerivAt (B ν) c r:=by
   have hy:= OI r hr;exact aj.bF B w9 hrec kg ν r qK hy.1
    ((hz r ⟨hy.1.le,hy.2⟩).mpr hr)
  have hc:Continuous (B ν):=continuous_iff_continuousAt.mpr
   (fun r=>(w9 ν (by linarith) r).continuousAt)
  have MB:0<B ν 0:=by rw [show B ν 0=1 from hzero ν];norm_num
  have nonneg:=aj.vb (2*ν) S (B ν) hc.continuousOn MB OI hz CS x hx;dsimp only [S] at nonneg;rw [Finset.prod_image hinj.injOn] at nonneg;have fact (i:Fin (L d)):1-x^2/(j d i)^2=(j d i-x)*((j d i+x)/(j d i)^2):=by
   have hp:0<j d i:=lt_trans (by linarith:0<ν) (wC i).1;field_simp;ring
  have hp:0≤∏ i:Fin (L d),(j d i+x)/(j d i)^2:=by
   apply Finset.prod_nonneg;intro i _;exact div_nonneg (add_nonneg (le_trans (by linarith:0≤ν) (wC i).1.le) hx.1) (sq_nonneg _)
  simp_rw [fact];rw [Finset.prod_mul_distrib];linarith only [mul_nonneg nonneg hp,show (∏ i:Fin (L d),(j d i-x))*(∏ i:Fin (L d),(j d i+x)/(j d i)^2)*B ν x=
   ((∏ i:Fin (L d),(j d i-x))*B ν x)*(∏ i:Fin (L d),(j d i+x)/(j d i)^2) by ring]
 ·intro x hx
  change |(∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*(x/(2*Real.pi))*u)*(1-u^2)^a)/
   (∫ u in (-1:ℝ)..1,(1-u^2)^a)| ≤_
  rw [vk];exact PS d uI x hx
open Set Finset
namespace aF
lemma CT (S:Finset ℝ) (a b h:ℝ) (hh:0<h)
  (hS:∀ x∈S,x∈Ioc a b) (Ah:∀ x∈S,∀ y∈S,x<y->h≤y-x):
  S.card≤⌊(b-a)/h⌋₊+1:=by
 classical
 let idx (x:ℝ):=⌊(x-a)/h⌋₊
 have k5 (x:ℝ) (hx:x∈S):idx x∈range (⌊(b-a)/h⌋₊+1):=by
  apply Finset.mem_range.mpr;exact Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right
   (sub_le_sub_right (hS x hx).2 _) hh.le))
 have inc (x y:ℝ) (hx:x∈S) (hy:y∈S) (hl:x<y):idx x< idx y:=by
  have J6:0≤(x-a)/h:=div_nonneg (sub_nonneg.mpr (hS x hx).1.le) hh.le;have Hy:=Nat.floor_le J6;have hg:=Ah x hx y hy hl;have oM:(x-a)/h+1≤(y-a)/h:=by
   apply (le_div_iff₀ hh).mpr;rw [add_mul,div_mul_cancel₀ _ hh.ne',one_mul];linarith
  apply Nat.succ_le_iff.mp;apply (Nat.le_floor_iff (div_nonneg (sub_nonneg.mpr (hS y hy).1.le) hh.le)).mpr;push_cast;dsimp [idx];linarith only [Hy,oM]
 have inj:(S:Set ℝ).InjOn idx:=by
  intro x hx y hy he;rcases lt_trichotomy x y with h|h|h
  ·exact ((inc x y hx hy h).ne he).elim
  ·exact h
  ·exact ((inc y x hy hx h).ne he.symm).elim
 simpa only [card_range] using card_le_card_of_injOn idx k5 inj
lemma CV (S:Finset ℝ) (a b h:ℝ) (hab:a≤b) (hh:0<h)
  (hit:∀ t:ℝ,a≤t->t+h≤b->∃ z∈S,z∈Ioc t (t+h)):
  ⌊(b-a)/h⌋₊ ≤S.card:=by
 classical
 let m:=⌊(b-a)/h⌋₊
 have ml:(m:ℝ)*h≤b-a:=
  (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hab) hh.le))
 have point (i:Fin m):∃ z∈S,z∈Ioc (a+i.val*h) (a+i.val*h+h):=by
  apply hit
  ·nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i.val) hh.le]
  ·have hn:(i.val:ℝ)+1≤(m:ℝ):=by exact_mod_cast i.isLt
   nlinarith [mul_le_mul_of_nonneg_right hn hh.le]
 choose z hS hz using point
 have strict (i j:Fin m) (hij:i<j):z i<z j:=by
  have hn:(i.val:ℝ)+1≤(j.val:ℝ):=by exact_mod_cast hij
  nlinarith [(hz i).2,(hz j).1,mul_le_mul_of_nonneg_right hn hh.le]
 have inj:Function.Injective z:=StrictMono.injective (fun i j hij=>strict i j hij)
 let f (i:Fin m):S:=⟨z i,hS i⟩
 have hinj:Function.Injective f:=fun i j he=>inj (congrArg Subtype.val he)
 simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective f hinj
end aF
open Set Filter Real
namespace aF
lemma g5 (y z q:ℝ->ℝ) (a b k:ℝ) (hk:0<k) (hab:a<b)
  (xv:k*(b-a)=Real.pi) (hy:∀ t∈Icc a b,HasDerivAt y (z t) t)
  (hz:∀ t∈Icc a b,HasDerivAt z (-q t*y t) t) (hq:∀ t∈Ioo a b,k^2≤q t)
  (CW:0<y b):∃ t∈Ioc a b,y t=0:=by
 by_contra hn
 have yc:ContinuousOn y (Icc a b):=fun t ht=>(hy t ht).continuousAt.continuousWithinAt
 have zc:ContinuousOn z (Icc a b):=fun t ht=>(hz t ht).continuousAt.continuousWithinAt
 have Kw (x:ℝ) (hx:x∈Icc a b):0≤y x:=by
  by_contra! oz;obtain ⟨t,ht,he⟩:=intermediate_value_Icc hx.2
   (yc.mono (Icc_subset_Icc_left hx.1)) (show 0∈Icc (y x) (y b) from ⟨oz.le,CW.le⟩)
  have SB:x<t:=lt_of_le_of_ne ht.1 (fun h=>oz.ne (h▸he));exact hn ⟨t,⟨lt_of_le_of_lt hx.1 SB,ht.2⟩,he⟩
 let s (t:ℝ):=Real.sin (k*(t-a))
 let c (t:ℝ):=Real.cos (k*(t-a))
 let W (t:ℝ):=z t*s t-y t*(k*c t)
 have Wc:ContinuousOn W (Icc a b):=by dsimp [W,s,c];fun_prop
 have dW (t:ℝ) (ht:t∈Icc a b):
   HasDerivAt W ((k^2-q t)*y t*s t) t:=by
  have dt:HasDerivAt (fun u:ℝ=>k*(u-a)) k t:=by
   simpa using ((hasDerivAt_id t).sub_const a).const_mul k
  convert ((hz t ht).mul dt.sin).sub ((hy t ht).mul (dt.cos.const_mul k)) using 1
  all_goals first | rfl | (dsimp [s];ring)
 have mon:AntitoneOn W (Icc a b):=by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) Wc
   (fun t ht=>(dW t (interior_subset ht)).hasDerivWithinAt)
  intro t ht;rw [interior_Icc] at ht;have MC:0≤k*(t-a):=mul_nonneg hk.le (sub_nonneg.mpr ht.1.le);have Kx:k*(t-a)≤Real.pi:=xv▸mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2.le _) hk.le;exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
   (sub_nonpos.mpr (hq t ht)) (Kw t ⟨ht.1.le,ht.2.le⟩)) (Real.sin_nonneg_of_nonneg_of_le_pi MC Kx)
 have hh:=mon (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.le
 dsimp [W,s,c] at hh
 rw [sub_self,mul_zero,Real.sin_zero,Real.cos_zero,xv,Real.sin_pi,Real.cos_pi] at hh
 nlinarith [mul_pos CW hk,mul_nonneg (Kw a ⟨le_rfl,hab.le⟩) hk.le]
lemma yh (y z q:ℝ->ℝ) (a b k:ℝ) (hk:0<k) (hab:a<b)
  (xv:k*(b-a)=Real.pi) (hy:∀ t∈Icc a b,HasDerivAt y (z t) t)
  (hz:∀ t∈Icc a b,HasDerivAt z (-q t*y t) t) (hq:∀ t∈Ioo a b,k^2≤q t):
  ∃ t∈Ioc a b,y t=0:=by
 rcases lt_trichotomy 0 (y b) with hp|he|hn
 ·exact g5 y z q a b k hk hab xv hy hz hq hp
 ·exact ⟨b,⟨hab,le_rfl⟩,he.symm⟩
 ·obtain ⟨t,ht,he⟩:=g5 (fun t=>-y t) (fun t=>-z t) q a b k hk hab xv
   (fun t ht=>(hy t ht).neg)
   (fun t ht=>by convert (hz t ht).neg using 1<;>first | rfl | ring)
   hq (neg_pos.mpr hn)
  exact ⟨t,ht,neg_eq_zero.mp he⟩
end aF
open Set Filter Real
namespace aF
lemma sH (y z q:ℝ->ℝ) (a b k:ℝ) (hk:0<k) (hab:a<b)
  (hy:∀ t∈Icc a b,HasDerivAt y (z t) t)
  (hz:∀ t∈Icc a b,HasDerivAt z (-q t*y t) t)
  (hq:∀ t∈Ioo a b,q t≤k^2) (ha:y a=0) (hb:y b=0) (hn:z a≠0):
  Real.pi≤k*(b-a):=by
 by_contra! small
 let θ (t:ℝ):=k*(t-(a+b)/2)
 let h (t:ℝ):=k*Real.tan (θ t)
 let E (t:ℝ):=y t*z t+h t*(y t)^2
 let D (t:ℝ):=(z t+h t*y t)^2+(k^2-q t)*(y t)^2
 have dE (t:ℝ) (ht:t∈Icc a b):HasDerivAt E (D t) t:=by
  have mid:θ t∈Ioo (-(Real.pi/2)) (Real.pi/2):=by
   dsimp [θ];constructor<;>nlinarith [mul_nonneg hk.le (sub_nonneg.mpr ht.1),mul_nonneg hk.le (sub_nonneg.mpr ht.2)]
  have hc:=(Real.cos_pos_of_mem_Ioo mid).ne';have SD:HasDerivAt θ k t:=by simpa [θ] using ((hasDerivAt_id t).sub_const ((a+b)/2)).const_mul k
  have dh:HasDerivAt h (k^2+(h t)^2) t:=by
   convert (((Real.hasDerivAt_tan hc).comp t SD).const_mul k) using 1;all_goals first | rfl | skip
   have hh:1/(Real.cos (θ t))^2=1+(Real.tan (θ t))^2:=
    (div_eq_iff (pow_ne_zero 2 hc)).mpr (Real.one_add_tan_sq_mul_cos_sq_eq_one hc).symm
   rw [hh];dsimp [h];ring
  convert ((hy t ht).mul (hz t ht)).add (dh.mul ((hy t ht).pow 2)) using 1;all_goals first | rfl | (dsimp [D];norm_num;ring)
 have mon:MonotoneOn E (Icc a b):=by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
   (fun t ht=>(dE t ht).continuousAt.continuousWithinAt)
   (fun t ht=>(dE t (interior_subset ht)).hasDerivWithinAt)
  intro t ht;rw [interior_Icc] at ht;exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr (hq t ht)) (sq_nonneg _))
 have al:a∈Icc a b:=left_mem_Icc.mpr hab.le
 have bl:b∈Icc a b:=right_mem_Icc.mpr hab.le
 have Ea:E a=0:=by simp [E,ha]
 have Eb:E b=0:=by simp [E,hb]
 have constant (t:ℝ) (ht:t∈Icc a b):E t=0:=by
  have lo:=mon al ht ht.1;have hi:=mon ht bl ht.2;rw [Ea] at lo;rw [Eb] at hi;exact le_antisymm hi lo
 have dz:HasDerivWithinAt E 0 (Icc a b) a:=
  (hasDerivWithinAt_const a (Icc a b) (0:ℝ)).congr_of_mem constant al
 have uq:=uniqueDiffOn_Icc hab _ al
 have zero:=((dE a al).hasDerivWithinAt.derivWithin uq).symm.trans (dz.derivWithin uq)
 simp [D,ha,hn] at zero
end aF
open Set Finset
namespace aF
lemma tA (S:Finset ℝ) (y z q:ℝ->ℝ) (a b k K:ℝ)
  (hk:0<k) (hK:0<K) (hab:a≤b)
  (hy:∀ t∈Icc a b,HasDerivAt y (z t) t)
  (hz:∀ t∈Icc a b,HasDerivAt z (-q t*y t) t)
  (hq:∀ t∈Ioo a b,k^2≤q t∧q t≤K^2)
  (hS:∀ t,t∈S↔t∈Ioc a b∧y t=0)
  (hs:∀ t∈S,z t≠0):
  ⌊(b-a)/(Real.pi/k)⌋₊ ≤S.card∧S.card≤⌊(b-a)/(Real.pi/K)⌋₊+1:=by
 have hl:0<Real.pi/k:=div_pos Real.pi_pos hk
 have hU:0<Real.pi/K:=div_pos Real.pi_pos hK
 constructor
 ·apply CV S a b (Real.pi/k) hab hl
  intro t ht hb;let c:=t+Real.pi/k;have SF:t<c:=by dsimp [c];linarith
  have OJ:c≤b:=hb;have sub:Icc t c⊆Icc a b:=Icc_subset_Icc ht hb;have PW (u:ℝ) (hu:u∈Ioo t c):k^2≤q u:=
   (hq u ⟨lt_of_le_of_lt ht hu.1,lt_of_lt_of_le hu.2 OJ⟩).1
  obtain ⟨x,hx,he⟩:=yh y z q t c k hk SF
   (by dsimp [c];field_simp;ring) (fun u hu=>hy u (sub hu)) (fun u hu=>hz u (sub hu)) PW
  exact ⟨x,(hS x).mpr ⟨⟨lt_of_le_of_lt ht hx.1,hx.2.trans OJ⟩,he⟩,hx⟩
 ·apply CT S a b (Real.pi/K) hU (fun x hx=>((hS x).mp hx).1)
  intro x hx v hv OL;obtain ⟨w2,SG⟩:=(hS x).mp hx;obtain ⟨HK,SH⟩:=(hS v).mp hv;have sub:Icc x v⊆Icc a b:=Icc_subset_Icc w2.1.le HK.2;apply (div_le_iff₀ hK).mpr;rw [mul_comm];exact sH y z q x v K hK OL (fun u hu=>hy u (sub hu)) (fun u hu=>hz u (sub hu))
   (fun u hu=>(hq u ⟨w2.1.trans hu.1,lt_of_lt_of_le hu.2 HK.2⟩).2) SG SH (hs x hx)
end aF
open Set Finset Real
namespace aF
lemma zt (ν a b:ℝ) (qK:1≤ν) (ha:1≤a) (hab:a≤b) (hb:b≤2)
  (S:Finset ℝ) (y z:ℝ->ℝ)
  (hy:∀ t∈Icc (ν*a) (ν*b),HasDerivAt y (z t) t)
  (hz:∀ t∈Icc (ν*a) (ν*b),HasDerivAt z (-(1-(ν^2-1/4)/t^2)*y t) t)
  (hS:∀ t,t∈S↔t∈Ioc (ν*a) (ν*b)∧y t=0)
  (hs:∀ t∈S,z t≠0):
  (b-a)*(Real.sqrt (1-1/a^2)/Real.pi)-1/ν≤(S.card:ℝ)/ν∧
  (S.card:ℝ)/ν≤(b-a)*(Real.sqrt (1-1/b^2)/Real.pi)+2/ν:=by
 let c:=ν^2-1/4
 let q (t:ℝ):=1-c/t^2
 have uy:0<ν:=by linarith
 have CX:0<a:=by linarith
 have yj:0<b:=CX.trans_le hab
 have cp:0≤c:=by dsimp [c];nlinarith [mul_nonneg (by linarith:0≤ν-1) (by linarith:0≤ν+1)]
 have uW (t:ℝ) (ht:ν≤t):0<q t:=by
  have MD:=uy.trans_le ht;have nZ:ν^2≤t^2:=by gcongr
  dsimp [q];apply sub_pos.mpr;apply (div_lt_one (sq_pos_of_pos MD)).mpr;dsimp [c];linarith
 have qm {s t:ℝ} (hs:0<s) (WS:s≤t):q s≤q t:=by
  apply sub_le_sub_left;exact div_le_div_of_nonneg_left cp (sq_pos_of_pos hs) (by gcongr)
 have va:ν≤ν*a:=by nlinarith [mul_nonneg uy.le (by linarith:0≤a-1)]
 have ab:ν*a≤ν*b:=mul_le_mul_of_nonneg_left hab uy.le
 let k:=Real.sqrt (q (ν*a))
 let K:=Real.sqrt (q (ν*b))
 have kp:0<k:=Real.sqrt_pos.mpr (uW _ va)
 have Kp:0<K:=Real.sqrt_pos.mpr (uW _ (va.trans ab))
 have kk:k^2=q (ν*a):=Real.sq_sqrt (uW _ va).le
 have KK:K^2=q (ν*b):=Real.sq_sqrt (uW _ (va.trans ab)).le
 have bounds:=tA S y z q (ν*a) (ν*b) k K kp Kp ab hy hz
  (fun t ht=>⟨kk▸qm (uy.trans_le va) ht.1.le,KK▸qm (lt_trans (uy.trans_le va) ht.1) ht.2.le⟩) hS hs
 have OM (r:ℝ) (hr:0<r):q (ν*r)=1-1/r^2+1/(4*ν^2*r^2):=by
  dsimp [q,c];field_simp;ring
 have nonneg (r:ℝ) (hr:1≤r):0≤1-1/r^2:=by
  apply sub_nonneg.mpr;apply (div_le_one (sq_pos_of_pos (by linarith:0<r))).mpr;nlinarith [mul_nonneg (by linarith:0≤r-1) (by linarith:0≤r+1)]
 have HJ:1≤b:=ha.trans hab
 have L:Real.sqrt (1-1/a^2)≤k:=by
  apply Real.sqrt_le_sqrt;rw [OM a CX];exact le_add_of_nonneg_right (by positivity)
 have R:K≤Real.sqrt (1-1/b^2)+1/(2*ν):=by
  have e:=Real.sq_sqrt (nonneg b HJ);have hh:1/(4*ν^2*b^2)≤1/(4*ν^2):=by
   apply one_div_le_one_div_of_le (by positivity);nlinarith [mul_nonneg (by positivity:0≤4*ν^2) (show 0≤b^2-1 by nlinarith [mul_self_le_mul_self (by norm_num:(0:ℝ)≤1) HJ])]
  rw [OM b yj] at KK;have t:(1/(2*ν))^2=1/(4*ν^2):=by ring
  apply (sq_le_sq₀ Kp.le (by positivity)).mp;rw [add_sq,KK,e,t];linarith only [hh,mul_nonneg (Real.sqrt_nonneg (1-1/b^2)) (by positivity:0≤1/(2*ν)),
   show 2*Real.sqrt (1-1/b^2)*(1/(2*ν))=2*(Real.sqrt (1-1/b^2)*(1/(2*ν))) by ring]
 have fL:=Nat.lt_floor_add_one ((ν*b-ν*a)/(Real.pi/k))
 have fU:=Nat.floor_le (div_nonneg (sub_nonneg.mpr ab) (div_pos Real.pi_pos Kp).le)
 have bL:((⌊(ν*b-ν*a)/(Real.pi/k)⌋₊:ℕ):ℝ)≤S.card:=by exact_mod_cast bounds.1
 have bU:(S.card:ℝ)≤(⌊(ν*b-ν*a)/(Real.pi/K)⌋₊:ℕ)+1:=by exact_mod_cast bounds.2
 have Tf (t:ℝ):(ν*b-ν*a)/(Real.pi/t)=ν*(b-a)*t/Real.pi:=by rw [div_div_eq_mul_div];ring
 rw [Tf] at fL fU bL bU
 constructor
 ·apply (le_div_iff₀ uy).mpr
  have comp:=div_le_div_of_nonneg_right
   (mul_le_mul_of_nonneg_left L (mul_nonneg uy.le (sub_nonneg.mpr hab))) Real.pi_pos.le
  calc
   _=ν*(b-a)*Real.sqrt (1-1/a^2)/Real.pi-1:=by field_simp
   _≤_:=by linarith
 ·apply (div_le_iff₀ uy).mpr
  have comp:=div_le_div_of_nonneg_right
   (mul_le_mul_of_nonneg_left R (mul_nonneg uy.le (sub_nonneg.mpr hab))) Real.pi_pos.le
  have Qe:(b-a)/(2*Real.pi)≤1:=(div_le_one (by positivity)).mpr (by linarith [Real.pi_gt_three])
  calc
   _≤ν*(b-a)*(Real.sqrt (1-1/b^2)+1/(2*ν))/Real.pi+1:=by linarith
   _=ν*(b-a)*Real.sqrt (1-1/b^2)/Real.pi+(b-a)/(2*Real.pi)+1:=by field_simp
   _≤((b-a)*(Real.sqrt (1-1/b^2)/Real.pi)+2/ν)*ν:=by
    rw [add_mul,div_mul_cancel₀ _ uy.ne'];linarith only [Qe,show (b-a)*(Real.sqrt (1-1/b^2)/Real.pi)*ν=ν*(b-a)*Real.sqrt (1-1/b^2)/Real.pi by ring]
end aF
namespace aF
lemma BD (B:ℝ->ℝ->ℝ)
  (hd:∀ ν,-1<ν->∀ x,HasDerivAt (B ν) (-x/(2*(ν+1))*B (ν+1) x) x)
  (hr:∀ ν,-1<ν->∀ x,B ν x=B (ν+1) x-x^2/(4*(ν+1)*(ν+2))*B (ν+2) x)
  (ν:ℝ) (qK:1/2≤ν):
  let y (x:ℝ):=x^(ν+1/2)*B ν x
  ∃ z:ℝ->ℝ,(∀ x:ℝ,0<x->HasDerivAt y (z x) x)∧
   (∀ x:ℝ,0<x->HasDerivAt z (-(1-(ν^2-1/4)/x^2)*y x) x):=by
 let m:=ν+1/2
 let u:=B ν
 let v (x:ℝ):=-x/(2*(ν+1))*B (ν+1) x
 have hu (x:ℝ):HasDerivAt u (v x) x:=hd ν (by linarith) x
 have hv (x:ℝ) (hx:0<x):HasDerivAt v (-(2*ν+1)/x*v x-u x) x:=by
  have ht:=(((hasDerivAt_id x).neg.div_const (2*(ν+1))).mul (hd (ν+1) (by linarith) x));have PZ:ν+1≠0:=by linarith
  have P1:ν+2≠0:=by linarith
  convert ht using 1;all_goals first | rfl | skip
  dsimp only [v,u,Pi.neg_apply,id_eq];rw [hr ν (by linarith) x,show ν+1+1=ν+2 by ring];field_simp [hx.ne',PZ,P1];ring
 let w (x:ℝ):=x^m
 have hw (x:ℝ) (hx:0<x):HasDerivAt w (w x*(m/x)) x:=by
  convert Real.hasDerivAt_rpow_const (p:=m) (Or.inl hx.ne') using 1;dsimp [w];rw [Real.rpow_sub hx,Real.rpow_one];ring
 let z (x:ℝ):=w x*(m/x*u x+v x)
 refine ⟨z,?_,?_⟩
 ·intro x hx
  convert (hw x hx).mul (hu x) using 1;all_goals first | rfl | (dsimp only [z];ring)
 ·intro x hx
  have dm:HasDerivAt (fun t:ℝ=>m/t) (-m/x^2) x:=by
   convert (hasDerivAt_const x m).div (hasDerivAt_id x) hx.ne' using 1;all_goals first | rfl | simp
  convert (hw x hx).mul (((dm.mul (hu x)).add (hv x hx))) using 1;all_goals first | rfl | skip
  change-(1-(ν^2-1/4)/x^2)*(w x*u x)=
   w x*(m/x)*(m/x*u x+v x)+w x*((-m/x^2*u x+m/x*v x)+(-(2*ν+1)/x*v x-u x))
  dsimp only [m];field_simp [hx.ne'];ring
end aF
open Set Finset Real
namespace aF
lemma mF (B:ℝ->ℝ->ℝ)
  (hd:∀ ν,-1<ν->∀ x,HasDerivAt (B ν) (-x/(2*(ν+1))*B (ν+1) x) x)
  (hr:∀ ν,-1<ν->∀ x,B ν x=B (ν+1) x-x^2/(4*(ν+1)*(ν+2))*B (ν+2) x)
  (ν a b:ℝ) (qK:1≤ν) (ha:1≤a) (hab:a≤b) (hb:b≤2)
  (S:Finset ℝ) (hS:∀ t,t∈S↔t∈Ioc (ν*a) (ν*b)∧B ν t=0)
  (hs:∀ t∈S,∃ c≠0,HasDerivAt (B ν) c t):
  (b-a)*(Real.sqrt (1-1/a^2)/Real.pi)-1/ν≤(S.card:ℝ)/ν∧
  (S.card:ℝ)/ν≤(b-a)*(Real.sqrt (1-1/b^2)/Real.pi)+2/ν:=by
 let m:=ν+1/2
 let y (x:ℝ):=x^m*B ν x
 obtain ⟨z,hy,hz⟩:=BD B hd hr ν (by linarith)
 have hA:0<ν*a:=mul_pos (by linarith) (by linarith)
 have vanish (t:ℝ) (ht:0<t):y t=0↔B ν t=0:=by
  simp [y,(Real.rpow_pos_of_pos ht m).ne']
 apply zt ν a b qK ha hab hb S y z (fun t ht=>hy t (hA.trans_le ht.1))
  (fun t ht=>hz t (hA.trans_le ht.1))
 ·intro t
  rw [hS];exact and_congr_right (fun h=>(vanish t (hA.trans h.1)).symm)
 ·intro t k5
  obtain ⟨c,hn,hc⟩:=hs t k5;obtain ⟨ht,he⟩:=(hS t).mp k5;have hp:=hA.trans ht.1;have d:=(Real.hasDerivAt_rpow_const (p:=m) (Or.inl hp.ne')).mul hc;have eq:=(hy t hp).unique d;rw [eq];simpa [he] using mul_ne_zero (Real.rpow_pos_of_pos hp m).ne' hn
end aF
open Set Finset MeasureTheory
namespace aF
lemma CY (W:Finset ℝ) (a b v M e:ℝ) (g r:ℝ->ℝ)
  (hab:a≤b) (hv:0<v) (hM:1≤M) (he:0≤e) (Hx:e≤1)
  (hg:ContinuousOn g (Icc a b)) (hr:ContinuousOn r (Icc a b))
  (Cc: |g a| ≤M) (Cd:∀ x∈Icc a b, |r x| ≤M)
  (HL:∀ x∈Icc a b, |g x-g a| ≤e)
  (HM:∀ x∈Icc a b, |r x-r a| ≤e)
  (hW:∀ x∈W,x∈Icc a b)
  (low:(b-a)*r a-1/v≤W.card/v)
  (up:(W.card:ℝ)/v≤(b-a)*r b+2/v):
  |(∑ x∈W,g x)/v-∫ x in a..b,g x*r x| ≤4*M*e*(b-a)+4*M/v:=by
 let l:=b-a
 let mass:ℝ:=W.card/v
 have hl:0≤l:=sub_nonneg.mpr hab
 have OO:0≤M:=by linarith
 have hb:=Set.right_mem_Icc.mpr hab
 have upper:mass≤l*M+2/v:=up.trans (by
  gcongr;exact (le_abs_self _).trans (Cd b hb))
 have md: |mass-l*r a| ≤l*e+2/v:=by
  apply abs_le.mpr;have P2:=mul_nonneg hl he;have SJ:=(abs_le.mp (HM b hb)).2;have hm:=mul_le_mul_of_nonneg_left SJ hl;change l*r a-1/v≤ mass at low;change mass≤l*r b+2/v at up;have hd:1/v≤2/v:=div_le_div_of_nonneg_right (by norm_num) hv.le;constructor<;>nlinarith only [low,up,hm,P2,hd]
 have sample: |(∑ x∈W,g x)/v-g a*mass| ≤e*mass:=by
  have hi:=(Finset.abs_sum_le_sum_abs (s:=W) (f:=fun x=>g x-g a)).trans
   (Finset.sum_le_sum (s:=W) (fun x hx=>HL x (hW x hx)))
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul] at hi;dsimp [mass];rw [show (∑ x∈W,g x)/v-g a*(W.card/v)=((∑ x∈W,g x)-W.card*g a)/v by ring,
   abs_div,abs_of_pos hv]
  exact (div_le_div_of_nonneg_right hi hv.le).trans_eq (by ring)
 have middle:=(abs_mul (g a) (mass-l*r a)).le.trans (mul_le_mul Cc md (abs_nonneg _) OO)
 have Es (x:ℝ) (hx:x∈Icc a b): |g x*r x-g a*r a| ≤2*M*e:=by
  have a1:=mul_le_mul (HL x hx) (Cd x hx) (abs_nonneg _) he;have a2:=mul_le_mul Cc (HM x hx) (abs_nonneg _) OO
  calc
   _= |(g x-g a)*r x+g a*(r x-r a)| :=by congr 1;ring
   _≤_:=abs_add_le _ _
   _≤_:=by rw [abs_mul,abs_mul];linarith
 have vl: |(∫ x in a..b,g x*r x)-l*(g a*r a)| ≤l*(2*M*e):=by
  have hi:IntervalIntegrable (fun x=>g x*r x) volume a b:=(hg.mul hr).intervalIntegrable_of_Icc hab;rw [show l*(g a*r a)=∫ _x in a..b,g a*r a by simp [l];ring,← intervalIntegral.integral_sub hi intervalIntegrable_const];have oz:∀ x∈Icc a b,-(2*M*e)≤g x*r x-g a*r a:=fun x hx=>(abs_le.mp (Es x hx)).1
  have kg:∀ x∈Icc a b,g x*r x-g a*r a≤2*M*e:=fun x hx=>(abs_le.mp (Es x hx)).2
  have hj:=hi.sub (intervalIntegrable_const (c:=g a*r a));have h1:=intervalIntegral.integral_mono_on hab intervalIntegrable_const hj oz;have h2:=intervalIntegral.integral_mono_on hab hj intervalIntegrable_const kg;simp only [intervalIntegral.integral_const,smul_eq_mul,mul_neg] at h1 h2;exact abs_le.mpr ⟨h1,h2⟩
 have hE:=mul_le_mul_of_nonneg_left upper he
 have Tg:2*e/v≤2*M/v:=by gcongr;linarith
 have As: |(∑ x∈W,g x)/v-∫ x in a..b,g x*r x| ≤
   |(∑ x∈W,g x)/v-g a*mass| + |g a*(mass-l*r a)| + |(∫ x in a..b,g x*r x)-l*(g a*r a)| :=by
  have h:=abs_sub_le ((∑ x∈W,g x)/v) (g a*mass) (∫ x in a..b,g x*r x)
  have h' :=abs_sub_le (g a*mass) (l*(g a*r a)) (∫ x in a..b,g x*r x)
  rw [abs_sub_comm (l*(g a*r a))] at h'
  rw [show g a*mass-l*(g a*r a)=g a*(mass-l*r a) by ring] at h'
  linarith only [h,h']
 change _≤4*M*e*l+4*M/v
 calc
  _≤_:=As
  _≤e*mass+M*(l*e+2/v)+l*(2*M*e):=by linarith only [sample,middle,vl]
  _≤e*(l*M+2/v)+M*(l*e+2/v)+l*(2*M*e):=by linarith only [hE]
  _=4*M*e*l+2*e/v+2*M/v:=by ring
  _≤_:=by linarith only [Tg,show 4*M/v=2*M/v+2*M/v by ring]
end aF
open Set Finset MeasureTheory
namespace aF
lemma CZ (S:Finset ℝ) (v M e:ℝ) (g r:ℝ->ℝ)
  (hv:0<v) (hM:1≤M) (he:0≤e) (Hx:e≤1)
  (hg:ContinuousOn g (Set.Icc 1 2)) (hr:ContinuousOn r (Set.Icc 1 2))
  (Cc:∀ x∈Set.Icc 1 2, |g x| ≤M) (Cd:∀ x∈Set.Icc 1 2, |r x| ≤M)
  (N:ℕ) (hN:0<N)
  (P3:∀ x∈Set.Icc 1 2,∀ y∈Set.Icc 1 2, |x-y| ≤1/(N:ℝ)→
   |g x-g y| ≤e∧ |r x-r y| ≤e)
  (hS:∀ x∈S,x∈Set.Ioc 1 2)
  (Ky:∀ a b:ℝ,1≤a->a≤b->b≤2→
   let W:=S.filter (fun x=>a<x∧x≤b)
   (b-a)*r a-1/v≤(W.card:ℝ)/v∧(W.card:ℝ)/v≤(b-a)*r b+2/v):
  |(∑ x∈S,g x)/v-∫ x in (1:ℝ)..2,g x*r x| ≤4*M*e+4*M*N/v:=by
 classical
 let u (i:ℕ):ℝ:=1+i/(N:ℝ)
 let P (i:ℕ):=S.filter (fun x=>x≤u i)
 have SN:(0:ℝ)<N:=by exact_mod_cast hN
 have u0:u 0=1:=by simp [u]
 have uN:u N=2:=by simp [u,SN.ne'];norm_num
 have um (i j:ℕ) (hij:i≤j):u i≤u j:=by
  dsimp [u];gcongr
 have ud (i:ℕ):u (i+1)-u i=1/(N:ℝ):=by simp [u];ring
 have u1 (i:ℕ):1≤u i:=u0▸um 0 i (Nat.zero_le _)
 have u2 (i:ℕ) (hi:i≤N):u i≤2:=uN▸um i N hi
 have ME (i:ℕ) (hi:i≤N):
   |(∑ x∈P i,g x)/v-∫ x in (1:ℝ)..u i,g x*r x| ≤
    4*M*e*(u i-1)+4*M*i/v:=by
  induction i with
  | zero=>
   have emp:P 0=∅:=by
    apply Finset.eq_empty_iff_forall_notMem.mpr;intro x hx;obtain ⟨h,hh⟩:=Finset.mem_filter.mp hx;exact (hS x h).1.not_ge (u0▸hh)
   simp [emp,u0]
  | succ i ih=>
   have ai:=u1 i
   have ab:=um i (i+1) (by omega)
   have bt:=u2 (i+1) hi
   have Kz:u i∈Set.Icc (1:ℝ) 2:=⟨ai,ab.trans bt⟩
   have sub:Set.Icc (u i) (u (i+1))⊆Set.Icc (1:ℝ) 2:=
    fun _ hx=>⟨ai.trans hx.1,hx.2.trans bt⟩
   let W:=S.filter (fun x=>u i<x∧x≤u (i+1))
   have prop (x:ℝ) (hx:x∈Set.Icc (u i) (u (i+1))):
     |g x-g (u i)| ≤e∧ |r x-r (u i)| ≤e:=by
    apply P3 x (sub hx) (u i) Kz
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1),<-ud i]
    linarith [hx.2]
   have c:=Ky (u i) (u (i+1)) ai ab bt
   have Nj:=CY W (u i) (u (i+1)) v M e g r ab hv hM he Hx
    (hg.mono sub) (hr.mono sub) (Cc _ Kz) (fun x hx=>Cd x (sub hx))
    (fun x hx=>(prop x hx).1) (fun x hx=>(prop x hx).2)
    (fun x hx=>⟨(Finset.mem_filter.mp hx).2.1.le,(Finset.mem_filter.mp hx).2.2⟩)
    c.1 c.2
   have split:P (i+1)=P i∪W:=by
    ext x;simp only [P,W,Finset.mem_filter,Finset.mem_union];constructor
    ·rintro ⟨hs,hx⟩
     rcases le_or_gt x (u i) with h|h
     ·exact Or.inl ⟨hs,h⟩
     ·exact Or.inr ⟨hs,h,hx⟩
    ·rintro (⟨hs,h⟩|⟨hs,_,h⟩)
     exact ⟨hs,h.trans ab⟩;exact ⟨hs,h⟩
   have KA:Disjoint (P i) W:=Finset.disjoint_left.mpr (fun _ h₁ h₂ =>
    (Finset.mem_filter.mp h₂).2.1.not_ge (Finset.mem_filter.mp h₁).2)
   have i₁ :=(hg.mul hr).mono (Set.Icc_subset_Icc (le_refl _) Kz.2)
   have j:=intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (i₁.intervalIntegrable_of_Icc ai) (((hg.mul hr).mono sub).intervalIntegrable_of_Icc ab)
   simp only [Pi.mul_apply] at j
   have SO:=ih (by omega)
   rw [split,Finset.sum_union KA,← j,add_div,add_sub_add_comm]
   refine (abs_add_le _ _).trans ?_
   push_cast
   nlinarith only [Nj,SO,show 4*M*((i:ℝ)+1)/v=4*M*i/v+4*M/v by ring]
 have KB:P N=S:=by
  ext x;simp only [P,Finset.mem_filter,uN,and_iff_left_iff_imp];exact fun h=>(hS x h).2
 have h:=ME N (le_refl _)
 rw [KB,uN] at h
 norm_num at h
 exact h
end aF
open Filter Set Finset MeasureTheory
open scoped Topology
namespace aF
lemma yk (g r:ℝ->ℝ)
  (hg:ContinuousOn g (Set.Icc 1 2)) (hr:ContinuousOn r (Set.Icc 1 2))
  (F:ℕ->ℝ)
  (data:∀ d:ℕ,5≤d→
   let v:=(d:ℝ)/2-1
   ∃ S:Finset ℝ,F d=(∑ x∈S,g x)/v∧
    (∀ x∈S,x∈Set.Ioc 1 2)∧
    ∀ a b:ℝ,1≤a->a≤b->b≤2→
     let W:=S.filter (fun x=>a<x∧x≤b)
     (b-a)*r a-1/v≤(W.card:ℝ)/v∧(W.card:ℝ)/v≤(b-a)*r b+2/v):
  Tendsto F atTop (𝓝 (∫ x in (1:ℝ)..2,g x*r x)):=by
 obtain ⟨G,hG⟩:=isCompact_Icc.exists_bound_of_continuousOn hg
 obtain ⟨R,hR⟩:=isCompact_Icc.exists_bound_of_continuousOn hr
 let M:=max 1 (max G R)
 have hM:1≤M:=le_max_left _ _
 have WT:0<M:=by linarith
 have Cc (x:ℝ) (hx:x∈Set.Icc (1:ℝ) 2): |g x| ≤M:=
  (hG x hx).trans ((le_max_left G R).trans (le_max_right _ _))
 have Cd (x:ℝ) (hx:x∈Set.Icc (1:ℝ) 2): |r x| ≤M:=
  (hR x hx).trans ((le_max_right G R).trans (le_max_right _ _))
 apply Metric.tendsto_atTop.mpr
 intro ε hε
 let e:=min 1 (ε/(16*M))
 have he:0<e:=lt_min (by norm_num) (by positivity)
 have e1:e≤1:=min_le_left _ _
 have KC:=(le_div_iff₀ (show 0<16*M by positivity)).mp (min_le_right 1 (ε/(16*M)))
 obtain ⟨SP,F7,ug⟩:=Metric.uniformContinuousOn_iff.mp
  (isCompact_Icc.uniformContinuousOn_of_continuous hg) e he
 obtain ⟨SQ,P8,ur⟩:=Metric.uniformContinuousOn_iff.mp
  (isCompact_Icc.uniformContinuousOn_of_continuous hr) e he
 let δ:=min SP SQ
 have kQ:0<δ:=lt_min F7 P8
 obtain ⟨N,hN⟩:=exists_nat_gt (1/δ)
 have OP:(0:ℝ)<N:=(one_div_pos.mpr kQ).trans hN
 have step:1/(N:ℝ)<δ:=(div_lt_iff₀ OP).mpr (by
  rw [mul_comm];exact (div_lt_iff₀ kQ).mp hN)
 have P9 (x:ℝ) (hx:x∈Set.Icc 1 2) (y:ℝ) (hy:y∈Set.Icc 1 2)
   (hd: |x-y| ≤1/(N:ℝ)): |g x-g y| ≤e∧ |r x-r y| ≤e:=by
  have OQ:dist x y<δ:=(show dist x y≤1/(N:ℝ) from hd).trans_lt step
  exact ⟨(ug x hx y hy (OQ.trans_le (min_le_left _ _))).le,
   (ur x hx y hy (OQ.trans_le (min_le_right _ _))).le⟩
 obtain ⟨D,hD⟩:=exists_nat_gt (2*(8*M*N/ε+1))
 refine ⟨max D 5,?_⟩
 intro d hd
 have t4:5≤d:=by omega
 have SR:(D:ℝ)≤d:=by exact_mod_cast (show D≤d by omega)
 let v:=(d:ℝ)/2-1
 have hv:8*M*N/ε<v:=by dsimp [v];linarith only [hD,SR]
 have OR:0<v:=lt_of_le_of_lt (by positivity) hv
 have small:4*M*N/v<ε/2:=(div_lt_iff₀ OR).mpr (by
  have h:=(div_lt_iff₀ hε).mp hv;linarith only [h,show v*ε=2*(ε/2*v) by ring])
 obtain ⟨S,eq,hS,count⟩:=data d t4
 rw [Real.dist_eq,eq]
 have bound:=CZ S v M e g r OR hM he.le e1 hg hr Cc Cd N
  (by exact_mod_cast OP) P9 hS count
 have c:e*(16*M)≤ε:=KC
 nlinarith only [bound,c,small,hε]
end aF
open Set Filter Finset MeasureTheory
open scoped Topology
namespace aF
lemma sI (B:ℝ->ℝ->ℝ)
  (hd:∀ ν,-1<ν->∀ x,HasDerivAt (B ν) (-x/(2*(ν+1))*B (ν+1) x) x)
  (hr:∀ ν,-1<ν->∀ x,B ν x=B (ν+1) x-x^2/(4*(ν+1)*(ν+2))*B (ν+2) x)
  (positive:∀ ν:ℝ,1≤ν->∀ x∈Set.Icc 0 ν,0<B ν x)
  (simple:∀ ν:ℝ,1≤ν->∀ x∈Set.Ioc ν (2*ν),B ν x=0→
   ∃ c≠0,HasDerivAt (B ν) c x)
  (f:ℝ->ℝ) (hf:Continuous f):
  Tendsto (fun d:ℕ=>
   let ν:=(d:ℝ)/2-1
   ν⁻¹*∑ᶠ z:{x:ℝ//x∈Set.Ioc ν (2*ν)∧B ν x=0},f (ν^2/(z:ℝ)^2))
   atTop (𝓝 (∫ x in (1:ℝ)..2,f (1/x^2)*(Real.sqrt (1-1/x^2)/Real.pi))):=by
 classical
 let g (x:ℝ):=f (1/x^2)
 let r (x:ℝ):=Real.sqrt (1-1/x^2)/Real.pi
 have cn:ContinuousOn (fun x:ℝ=>1/x^2) (Set.Icc (1:ℝ) 2):=
  continuousOn_const.div (continuousOn_id.pow _) (fun x hx=>pow_ne_zero _ (by linarith [hx.1]))
 have cg:ContinuousOn g (Set.Icc (1:ℝ) 2):=hf.comp_continuousOn cn
 have cr:ContinuousOn r (Set.Icc (1:ℝ) 2):=
  (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub cn)).div_const _
 apply yk g r cg cr
 intro d t4
 let ν:ℝ:=(d:ℝ)/2-1
 have dR:5≤(d:ℝ):=by exact_mod_cast t4
 have qK:1≤ν:=by dsimp [ν];linarith
 have vp:0<ν:=by linarith
 have hc:Continuous (B ν):=continuous_iff_continuousAt.mpr
  (fun x=>(hd ν (by linarith) x).continuousAt)
 obtain ⟨n,j,hinj,hj,zeros,Qf⟩:=
  aj.jy vp.le hc (positive ν qK) (simple ν qK)
 let k (i:Fin n):=j i/ν
 have Qg:Function.Injective k:=fun i l he=>hinj ((div_left_inj' vp.ne').mp he)
 let S:=Finset.univ.image k
 have Gd (x:ℝ):x∈S↔∃ i,k i=x:=by simp [S]
 have Et (i:Fin n):k i∈Set.Ioc (1:ℝ) 2:=by
  obtain ⟨lo,up⟩:=hj i;exact ⟨(lt_div_iff₀ vp).mpr (by simpa using lo),(div_le_iff₀ vp).mpr up⟩
 refine ⟨S,?_,?_,?_⟩
 ·change ν⁻¹*(∑ᶠ z:{x:ℝ//x∈Set.Ioc ν (2*ν)∧B ν x=0},f (ν^2/(z:ℝ)^2))=
   (∑ x∈S,g x)/ν
  rw [← Qf (fun x:ℝ=>f (ν^2/x^2))];dsimp only [S];rw [Finset.sum_image Qg.injOn];have term (i:Fin n):f (ν^2/(j i)^2)=g (k i):=by
   dsimp [g,k];congr 1;rw [div_pow,one_div_div]
  simp_rw [term];ring
 ·intro x hx
  obtain ⟨i,rfl⟩:=(Gd x).mp hx;exact Et i
 ·intro a b ha hab hb
  let W:=S.filter (fun x=>a<x∧x≤b);let T:=W.image (fun x=>ν*x);have ti:Function.Injective (fun x:ℝ=>ν*x):=mul_right_injective₀ vp.ne';have KD:T.card=W.card:=Finset.card_image_of_injective _ ti;have KE (t:ℝ):t∈T↔t∈Set.Ioc (ν*a) (ν*b)∧B ν t=0:=by
   constructor
   ·intro h
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp h;obtain ⟨hs,lo,up⟩:=Finset.mem_filter.mp hx;obtain ⟨i,rfl⟩:=(Gd x).mp hs;have eq:ν*k i=j i:=by dsimp [k];field_simp
    have xi:=hj i;have zz:=(zeros (j i) ⟨vp.le.trans xi.1.le,xi.2⟩).mpr ⟨i,rfl⟩;exact ⟨⟨mul_lt_mul_of_pos_left lo vp,mul_le_mul_of_nonneg_left up vp.le⟩,eq.symm▸zz⟩
   ·rintro ⟨h,hz⟩
    have ax:=mul_le_mul_of_nonneg_left ha vp.le;have bx:=mul_le_mul_of_nonneg_left hb vp.le;have hI:t∈Set.Icc 0 (2*ν):=⟨by linarith [h.1],by linarith [h.2]⟩;obtain ⟨i,hi⟩:=(zeros t hI).mp hz;have eq:ν*k i=t:=by dsimp [k];rw [hi];field_simp
    refine Finset.mem_image.mpr ⟨k i,Finset.mem_filter.mpr ⟨(Gd _).mpr ⟨i,rfl⟩,?_,?_⟩,eq⟩
    ·exact (mul_lt_mul_iff_right₀ vp).mp (eq.symm▸h.1)
    ·exact (mul_le_mul_iff_right₀ vp).mp (eq.symm▸h.2)
  have CS (x:ℝ) (hx:x∈T):∃ c≠0,HasDerivAt (B ν) c x:=by
   obtain ⟨⟨lo,up⟩,hz⟩:=(KE x).mp hx;apply simple ν qK x _ hz;have aa:=mul_le_mul_of_nonneg_left ha vp.le;have bb:=mul_le_mul_of_nonneg_left hb vp.le;exact ⟨by linarith,by linarith⟩
  have hh:=mF B hd hr ν a b qK ha hab hb T KE CS;rw [KD] at hh;exact hh
end aF
open MeasureTheory Set
namespace aj
lemma iJ (f:ℝ->ℝ) (SW:Continuous f):
  (∫ t in (1:ℝ)..2,f (1/t^2)*(Real.sqrt (1-1/t^2)/Real.pi))=
   ∫ u in (1/4:ℝ)..1,
    f u*(Real.sqrt (1-u)/(2*Real.pi*u^(3/2:ℝ))):=by
 let φ:ℝ->ℝ:=fun t=>1/t^2
 let HN:ℝ->ℝ:=fun t=>-(2/t^3)
 let g:ℝ->ℝ:=fun u=>f u*(Real.sqrt (1-u)/(2*Real.pi*u^(3/2:ℝ)))
 have oM:(1:ℝ)≤2:=by norm_num
 have xw {t:ℝ} (ht:t∈uIcc (1:ℝ) 2):0<t:=by
  rw [uIcc_of_le oM] at ht;exact lt_of_lt_of_le zero_lt_one ht.1
 have Au {t:ℝ} (ht:t∈Ioo (min (1:ℝ) 2) (max 1 2)):0<t:=by
  rw [min_eq_left oM,max_eq_right oM] at ht;exact lt_trans zero_lt_one ht.1
 have hc:ContinuousOn φ (uIcc (1:ℝ) 2):=
  continuousOn_const.div (continuousOn_id.pow 2) (fun t ht=>pow_ne_zero _ (xw ht).ne')
 have hd:∀ t∈Ioo (min (1:ℝ) 2) (max 1 2),HasDerivAt φ (HN t) t:=by
  intro t ht;have q2:=(Au ht).ne';have hh:=(hasDerivAt_const t (1:ℝ)).div (hasDerivAt_pow 2 t) (pow_ne_zero _ q2);apply hh.congr_deriv;change (0*t^2-1*((2:ℝ)*t^(2-1)))/(t^2)^2=-(2/t^3);norm_num;field_simp [q2]
 have hn:∀ t∈Ioo (min (1:ℝ) 2) (max 1 2),HN t≤0:=by
  intro t ht;have h:=Au ht;exact neg_nonpos.mpr (div_nonneg (by norm_num) (pow_nonneg h.le _))
 have sub:=intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos (g:=g) hc hd hn
 have h1:φ 1=1:=by norm_num [φ]
 have h2:φ 2=1/4:=by norm_num [φ]
 calc
  _=-(∫ t in (1:ℝ)..2,(g∘φ) t *HN t):=by
   rw [← intervalIntegral.integral_neg];apply intervalIntegral.integral_congr;intro t ht;have q2:=xw ht;have hs:Real.sqrt (1/t^2)=1/t:=by
    rw [Real.sqrt_div (by norm_num),Real.sqrt_one,Real.sqrt_sq q2.le]
   have hr:(1/t^2)^(3/2:ℝ)=1/t^3:=by
    rw [Real.rpow_div_two_eq_sqrt 3 (by positivity),hs];norm_num [one_div,inv_pow]
   dsimp [g,φ,HN,Function.comp_def];rw [hr];field_simp [q2.ne',Real.pi_ne_zero]
  _=_:=by
   rw [sub,h1,h2,<-intervalIntegral.integral_symm]
end aj
lemma iK:H2:=by
 let B:=fun (ν x:ℝ)=>∑' n:ℕ,(-(x^2)/4)^n/
  ((n.factorial:ℝ)*(ascPochhammer ℝ n).eval (ν+1))
 obtain ⟨_,kg,uH⟩:=aj.dD;obtain ⟨_,w9,hrec⟩:=aj.cM;intro f hf;rw [← aj.iJ f hf];apply aF.sI B w9 hrec _ _ f hf
 ·intro ν hv x hx
  apply aj.d0 B hrec uH ν x (by linarith);nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (add_nonneg hx.1 (by linarith:0≤ν))]
 ·intro ν hv x hx hz
  exact aj.bF B w9 hrec kg ν x
   (by linarith) (by linarith [hx.1]) hz
end bS
open Finset Polynomial
namespace OMA.bX
def coef (a:ℝ) (k:ℕ):ℝ:=1/((k.factorial:ℝ)*Real.Gamma (a+k+1))
lemma sZ (t:ℝ) (ht:0<t) (k:ℕ):
  (ascPochhammer ℝ k).eval t *Real.Gamma t=Real.Gamma (t+k):=by
 induction k with
 | zero=>simp
 | succ k h=>
  rw [ascPochhammer_succ_right]
  simp only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_natCast,
   Nat.cast_succ]
  rw [← add_assoc t,Real.Gamma_add_one (by positivity:t+(k:ℝ)≠0),← h]
  ring
lemma ro (t:ℝ) (ht:0≤t) (k:ℕ):
  Ring.choose (t+k) k*((k.factorial:ℝ)*Real.Gamma (t+1))=Real.Gamma (t+k+1):=by
 have h:=Ring.factorial_nsmul_multichoose_eq_ascPochhammer (t+1) k
 rw [Polynomial.ascPochhammer_smeval_eq_eval,nsmul_eq_mul,Ring.multichoose_eq,
  show t+1+k-1=t+k by ring] at h
 rw [← mul_assoc,mul_comm (Ring.choose _ _) _,h,sZ _ (by linarith)]
 congr 1
 ring
lemma convolution (m k:ℕ):
  (∑ p∈antidiagonal k,coef ((m:ℝ)/2) p.1*coef ((m:ℝ)/2) p.2)=
  ((m+2*k).factorial:ℝ)/
   ((k.factorial:ℝ)*(m+k).factorial*(Real.Gamma ((m:ℝ)/2+k+1))^2):=by
 let a:=(m:ℝ)/2
 have ha:0≤a:=by positivity
 have gp (i:ℕ):0<Real.Gamma (a+i+1):=Real.Gamma_pos_of_pos (by positivity)
 let G:=Real.Gamma (a+k+1)
 have hG:G≠0:=(gp k).ne'
 have vm (p:ℕ×ℕ) (hp:p∈antidiagonal k):
   coef a p.1*coef a p.2=
    Ring.choose (a+k) p.1*Ring.choose (a+k) p.2/G^2:=by
  obtain ⟨i,j⟩:=p
  have ij:i+j=k:=by simpa using hp
  have Er:a+j+i=a+k:=by rw [← ij];push_cast;ring
  have KF:a+i+j=a+k:=by rw [← ij];push_cast;ring
  have h1:=ro (a+j) (by positivity) i
  have h2:=ro (a+i) (by positivity) j
  rw [Er] at h1
  rw [KF] at h2
  change _=G at h1 h2
  dsimp only [coef,Prod.fst,Prod.snd]
  have F (n:ℕ):(n.factorial:ℝ)≠0:=by positivity
  field_simp [hG,(gp i).ne',(gp j).ne',F]
  have both:=congrArg₂ (fun x y:ℝ=>x*y) h1 h2
  nlinarith only [both]
 change (∑ p∈antidiagonal k,coef a p.1*coef a p.2)=_/(_*G^2)
 rw [sum_congr rfl vm,← sum_div,← Ring.add_choose_eq k (Commute.all _ _)]
 have eq:a+k+(a+k)=((m+2*k:ℕ):ℝ):=by dsimp [a];push_cast;ring
 rw [eq,Ring.choose_natCast]
 have tq:=Nat.add_choose_mul_factorial_mul_factorial (m+k) k
 rw [show m+k+k=m+2*k by omega] at tq
 have fact:((m+2*k).choose k:ℝ)*((m+k).factorial:ℝ)*(k.factorial:ℝ)=
   ((m+2*k).factorial:ℝ):=by exact_mod_cast tq
 field_simp [hG]
 nlinarith only [fact]
end OMA.bX
open Finset Polynomial
namespace OMA.bX
lemma wa (a z:ℝ) (ha:0≤a):
  Summable (fun k:ℕ=>‖coef a k*z^k‖):=by
 have gl:0<Real.Gamma (a+1):=Real.Gamma_pos_of_pos (by positivity)
 have gp (n:ℕ):0<Real.Gamma (a+n+1):=Real.Gamma_pos_of_pos (by positivity)
 have ge (n:ℕ):Real.Gamma (a+1)≤Real.Gamma (a+n+1):=by
  induction n with
  | zero=>simp
  | succ n h=>
   push_cast
   rw [show a+((n:ℝ)+1)+1=(a+n+1)+1 by ring,
    Real.Gamma_add_one (by positivity:a+(n:ℝ)+1≠0)]
   exact h.trans (le_mul_of_one_le_left (gp n).le (by linarith [Nat.cast_nonneg (α:=ℝ) n]))
 refine Summable.of_nonneg_of_le (fun _=>norm_nonneg _) ?_
  ((Real.summable_pow_div_factorial |z|).div_const (Real.Gamma (a+1)))
 intro n
 simp only [Real.norm_eq_abs,abs_mul,coef,abs_div,abs_one,abs_pow,
  abs_of_pos (show 0<(n.factorial:ℝ)*Real.Gamma (a+n+1) by positivity)]
 rw [show 1/((n.factorial:ℝ)*Real.Gamma (a+n+1))*|z|^n=
  (|z|^n/n.factorial)/Real.Gamma (a+n+1) by ring]
 exact div_le_div_of_nonneg_left (by positivity) gl (ge n)
def qw (a c:ℝ):ℝ:=c^a*∑' k:ℕ,coef a k*(-(c^2))^k
lemma zu (a x:ℝ) (ha:0≤a):
  qw a (x/2)=(x/2)^a/Real.Gamma (a+1)*
   ∑' k:ℕ,(-(x^2)/4)^k/((k.factorial:ℝ)*(ascPochhammer ℝ k).eval (a+1)):=by
 unfold qw
 rw [div_mul_eq_mul_div,mul_div_assoc,<-tsum_div_const]
 congr 1
 apply tsum_congr
 intro k
 have h:=sZ (a+1) (by positivity) k
 rw [show a+1+k=a+k+1 by ring] at h
 simp only [coef,← h]
 rw [show-(x^2)/4=-((x/2)^2) by ring]
 ring
lemma zv (m:ℕ) (c:ℝ) (hc:0≤c):
  (qw ((m:ℝ)/2) c)^2=∑' k:ℕ,
   ((-1:ℝ)^k*c^(m+2*k))*((m+2*k).factorial:ℝ)/
    ((k.factorial:ℝ)*(m+k).factorial*(Real.Gamma ((m:ℝ)/2+k+1))^2):=by
 let a:=(m:ℝ)/2
 have ha:0≤a:=by positivity
 have pw:(c^a)^2=c^m:=by
  rw [← Real.rpow_natCast (c^a) 2,← Real.rpow_mul hc,show a*(2:ℕ)=(m:ℝ) by dsimp [a];ring,
   Real.rpow_natCast]
 unfold qw
 change (c^a*∑' k:ℕ,coef a k*(-(c^2))^k)^2=_
 rw [mul_pow,pw,pow_two,tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
  (wa a _ ha) (wa a _ ha),← tsum_mul_left]
 apply tsum_congr
 intro k
 have fact (p:ℕ×ℕ) (hp:p∈antidiagonal k):
   coef a p.1*(-(c^2))^p.1*(coef a p.2*(-(c^2))^p.2)=
   (coef a p.1*coef a p.2)*(-(c^2))^k:=by
  have h:p.1+p.2=k:=by simpa using hp
  rw [← h,pow_add]
  ring
 rw [sum_congr rfl fact,← Finset.sum_mul,convolution,
  show-(c^2)=(-1)*c^2 by ring,mul_pow,← pow_mul,pow_add]
 ring
end OMA.bX
namespace OMA.bf
open Complex MeasureTheory
open scoped Real
def phase (k:ℤ) (t:ℝ):ℂ:=
 exp (I*k*t)
def expCoeff (z:ℝ) (n:ℕ):ℂ:=
 (z:ℂ)^n/(n.factorial:ℂ)
lemma zf (k l:ℤ) (t:ℝ):
  phase k t *phase l t=phase (k+l) t:=by
 simp only [phase,<-exp_add,Int.cast_add]
 congr 1
 ring
lemma Ev (k:ℤ) (t:ℝ) (j:ℕ):
  phase k t^j=phase (j*k) t:=by
 simp only [phase,<-exp_nat_mul,Int.cast_mul,Int.cast_natCast]
 congr 1
 ring
lemma vn (k:ℤ) (t:ℝ):‖phase k t‖=1:=by
 rw [phase,show I*k*t=(((k:ℝ)*t:ℝ):ℂ)*I by push_cast;ring];exact norm_exp_ofReal_mul_I _
lemma rr (c:ℝ) (k:ℤ) (t:ℝ):
  HasSum (fun j:ℕ=>expCoeff c j*phase (j*k) t) (exp ((c:ℂ)*phase k t)):=by
 rw [Complex.exp_eq_exp_ℂ]
 apply (NormedSpace.expSeries_div_hasSum_exp ((c:ℂ)*phase k t)).congr_fun
 intro j
 rw [← Ev,mul_pow]
 simp [expCoeff,div_eq_mul_inv]
 ring
lemma ym (k:ℤ):
  ∫ t in (0:ℝ)..2*Real.pi,phase k t=if k=0 then (2*Real.pi:ℂ) else 0:=by
 unfold phase
 split_ifs with hk
 ·simp [hk]
 ·have hc:I*(k:ℂ)≠0:=mul_ne_zero I_ne_zero (Int.cast_ne_zero.mpr hk)
  rw [integral_exp_mul_complex hc];have h1:exp (I*k*(2*Real.pi))=1:=by
   rw [← exp_int_mul_two_pi_mul_I k];ring_nf
  simp [h1]
set_option maxHeartbeats 900000 in
lemma zw (c:ℝ) (n:ℕ) (t:ℝ):
  HasSum (fun ik:ℕ×ℕ=>(expCoeff c ik.1*expCoeff (-c) ik.2)*
   phase ((ik.1:ℤ)-ik.2-n) t)
   ((exp ((c:ℂ)*phase 1 t)*exp ((-c:ℝ)*phase (-1) t))*phase (-(n:ℤ)) t):=by
 let a:ℕ->ℂ:=fun j=>expCoeff c j*phase ((j:ℤ)*1) t
 let b:ℕ->ℂ:=fun k=>expCoeff (-c) k*phase ((k:ℤ)*(-1)) t
 have ha:HasSum a (exp ((c:ℂ)*phase 1 t)):=rr c 1 t
 have hb:HasSum b (exp ((-c:ℝ)*phase (-1) t)):=rr (-c) (-1) t
 have hab:Summable (fun ik:ℕ×ℕ=>a ik.1*b ik.2):=
  summable_mul_of_summable_norm (f:=a) (g:=b) (summable_norm_iff.mpr ha.summable)
   (summable_norm_iff.mpr hb.summable)
 have h:=(ha.mul hb hab).mul_right (phase (-(n:ℤ)) t)
 apply h.congr_fun
 rintro ⟨j,k⟩
 simp only [a,b,Int.mul_neg_one,mul_one]
 symm
 calc
  _=(expCoeff c j*expCoeff (-c) k)*
    ((phase j t*phase (-(k:ℤ)) t)*phase (-(n:ℤ)) t):=by ring
  _=_:=by rw [zf,zf];simp only [sub_eq_add_neg]
lemma C2 (c:ℝ) (n:ℕ) (t:ℝ):
  ‖(exp ((c:ℂ)*phase 1 t)*exp ((-c:ℝ)*phase (-1) t))*phase (-(n:ℤ)) t‖=1:=by
 rw [norm_mul,vn,mul_one,<-exp_add,norm_exp]
 suffices h:(((c:ℂ)*phase 1 t)+(-c:ℝ)*phase (-1) t).re=0 by rw [h,Real.exp_zero]
 simp [phase,add_re,mul_re,exp_re]
lemma wq (c:ℝ) (n:ℕ):
  HasSum (fun k:ℕ=>(expCoeff c (k+n)*expCoeff (-c) k)*(2*Real.pi:ℂ))
   (∫ t in (0:ℝ)..2*Real.pi,
    (exp ((c:ℂ)*phase 1 t)*exp ((-c:ℝ)*phase (-1) t))*phase (-(n:ℤ)) t):=by
 let W:ℕ×ℕ->ℂ:=fun ik=>expCoeff c ik.1*expCoeff (-c) ik.2
 let T:ℕ×ℕ->ℝ->ℂ:=fun ik t=>W ik*phase ((ik.1:ℤ)-ik.2-n) t
 let f:ℝ->ℂ:=fun t=>
  (exp ((c:ℂ)*phase 1 t)*exp ((-c:ℝ)*phase (-1) t))*phase (-(n:ℤ)) t
 have hc (x:ℝ):Summable (fun k=>‖expCoeff x k‖):=
  summable_norm_iff.mpr (NormedSpace.expSeries_div_summable (x:ℂ))
 have hw:Summable (fun ik=>‖W ik‖):=(hc c).mul_norm (hc (-c))
 have hI:HasSum (fun ik=>∫ t in (0:ℝ)..2*Real.pi,T ik t)
   (∫ t in (0:ℝ)..2*Real.pi,f t):=by
  apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun ik _=>‖W ik‖)
  ·intro ik
   exact (show Continuous (T ik) by dsimp [T,phase];fun_prop).aestronglyMeasurable
  ·intro ik
   filter_upwards with t ht
   simp [T,vn]
  ·exact Filter.Eventually.of_forall fun _ _=>hw
  ·exact intervalIntegrable_const
  ·exact Filter.Eventually.of_forall fun t _=>zw c n t
 have term (ik:ℕ×ℕ):
   (∫ t in (0:ℝ)..2*Real.pi,T ik t)=if ik.1=ik.2+n then W ik*(2*Real.pi:ℂ) else 0:=by
  dsimp only [T]
  rw [intervalIntegral.integral_const_mul,ym]
  have hz:(ik.1:ℤ)-ik.2-n=0↔ik.1=ik.2+n:=by omega
  by_cases mask:ik.1=ik.2+n<;>simp [hz,mask]
 let e:ℕ->ℕ×ℕ:=fun k=>(k+n,k)
 have inj:Function.Injective e:=fun _ _ h=>congrArg Prod.snd h
 have ho (ik:ℕ×ℕ) (he:ik∉Set.range e):(∫ t in (0:ℝ)..2*Real.pi,T ik t)=0:=by
  rw [term,if_neg];intro hh;exact he ⟨ik.2,Prod.ext hh.symm rfl⟩
 have he:=(inj.hasSum_iff ho).mpr hI
 apply he.congr_fun
 intro k
 simp only [Function.comp_apply,term,e,if_true,W]
lemma jh (c:ℝ) (n:ℕ):
  |∑' k:ℕ,(-1:ℝ)^k*c^(n+2*k)/
   ((k.factorial:ℝ)*(k+n).factorial)| ≤1:=by
 let s:ℝ:=∑' k:ℕ,(-1:ℝ)^k*c^(n+2*k)/((k.factorial:ℝ)*(k+n).factorial)
 let f:ℝ->ℂ:=fun t=>
  (exp ((c:ℂ)*phase 1 t)*exp ((-c:ℝ)*phase (-1) t))*phase (-(n:ℤ)) t
 have hs:(s:ℂ)*(2*Real.pi)=∫ t in (0:ℝ)..2*Real.pi,f t:=by
  rw [← (wq c n).tsum_eq,tsum_mul_right];congr 1;dsimp [s];rw [Complex.ofReal_tsum];apply tsum_congr;intro k;push_cast;simp only [expCoeff,ofReal_neg];rw [show (-(c:ℂ))=(-1)*c by ring,mul_pow,pow_add,pow_add,
   show 2*k=k+k by omega,pow_add]
  ring
 have bound:=intervalIntegral.norm_integral_le_of_norm_le_const
  (a:=0) (b:=2*Real.pi) (C:=1) (f:=f) (fun t _=>le_of_eq (C2 c n t))
 rw [← hs,norm_mul,<-Complex.ofReal_ofNat (n:=2),<-Complex.ofReal_mul,
  Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs,sub_zero,
  abs_of_pos Real.two_pi_pos,one_mul] at bound
 change |s| ≤1
 exact (mul_le_mul_iff_left₀ Real.two_pi_pos).mp (by simpa [mul_comm] using bound)
end OMA.bf
open MeasureTheory
open scoped Real
namespace OMA.bf
lemma C4 (s:ℕ):
  (2/Real.pi)*(∫ t in (0:ℝ)..Real.pi/2,Real.cos t^s)=
   (s.factorial:ℝ)/(2^s*(Real.Gamma ((s:ℝ)/2+1))^2):=by
 induction s using Nat.twoStepInduction with
 | zero=>
  simp [Real.pi_ne_zero]
 | one=>
  have hg:=Real.Gamma_add_one (by norm_num:(1/2:ℝ)≠0)
  rw [Real.Gamma_one_half_eq] at hg
  simp only [pow_one,integral_cos,Real.sin_pi_div_two,Real.sin_zero,sub_zero,
   mul_one,Nat.factorial_one,Nat.cast_one,hg,mul_pow,Real.sq_sqrt Real.pi_pos.le]
  field_simp
 | more n ih _=>
  have nS:
    (∫ t in (0:ℝ)..Real.pi/2,Real.cos t^(n+2))=
     ((n:ℝ)+1)/((n:ℝ)+2)*∫ t in (0:ℝ)..Real.pi/2,Real.cos t^n:=by
   rw [integral_cos_pow n]
   simp
  have hg:Real.Gamma (((n+2:ℕ):ℝ)/2+1)=
    ((n:ℝ)/2+1)*Real.Gamma ((n:ℝ)/2+1):=by
   rw [show ((n+2:ℕ):ℝ)/2=(n:ℝ)/2+1 by push_cast;ring,
    Real.Gamma_add_one (by positivity)]
  rw [nS,mul_left_comm,ih,hg,Nat.factorial_succ (n+1),Nat.factorial_succ n,pow_add]
  push_cast
  have hn:(n:ℝ)+2≠0:=by positivity
  have Av:(n:ℝ)/2+1≠0:=by positivity
  have SX:=(Real.Gamma_pos_of_pos (by positivity:0<(n:ℝ)/2+1)).ne'
  field_simp [hn,Av,SX]
  ring
end OMA.bf
open MeasureTheory
namespace OMA.bf
lemma pL (m:ℕ) (x:ℝ):
  (∑' k:ℕ,((-1:ℝ)^k*x^(m+2*k)/((k.factorial:ℝ)*(m+k).factorial))*
   ((2/Real.pi)*∫ t in (0:ℝ)..Real.pi/2,Real.cos t^(m+2*k)))=
  (2/Real.pi)*∫ t in (0:ℝ)..Real.pi/2,
   ∑' k:ℕ,(-1:ℝ)^k*(x*Real.cos t)^(m+2*k)/
    ((k.factorial:ℝ)*(m+k).factorial):=by
 let a:ℕ->ℝ:=fun k=>(-1:ℝ)^k*x^(m+2*k)/
  ((k.factorial:ℝ)*(m+k).factorial)
 let b:ℕ->ℝ:=fun k=> |x|^m*((|x|^2)^k/(k.factorial:ℝ))
 let F:ℕ->ℝ->ℝ:=fun k t=>a k*Real.cos t^(m+2*k)
 have sb:Summable b:=(Real.summable_pow_div_factorial (|x|^2)).mul_left (|x|^m)
 have dom (k:ℕ) (t:ℝ):‖F k t‖≤b k:=by
  have KG: |Real.cos t| ^(m+2*k)≤1:=pow_le_one₀ (abs_nonneg _) (abs_le.mpr
   ⟨Real.neg_one_le_cos t,Real.cos_le_one t⟩)
  have fac:(1:ℝ)≤(m+k).factorial:=by exact_mod_cast Nat.factorial_pos (m+k)
  calc
   ‖F k t‖= |a k| * |Real.cos t|^(m+2*k):=by simp [F,Real.norm_eq_abs]
   _≤ |a k| *1:=mul_le_mul_of_nonneg_left KG (abs_nonneg _)
   _=(|x|^(m+2*k)/k.factorial)/(m+k).factorial:=by
    simp [a,abs_div,abs_mul,abs_pow,div_div]
   _≤ |x|^(m+2*k)/k.factorial:=div_le_self (by positivity) fac
   _=b k:=by rw [pow_add,pow_mul];dsimp [b];ring
 have hi:HasSum (fun k:ℕ=>∫ t in (0:ℝ)..Real.pi/2,F k t)
   (∫ t in (0:ℝ)..Real.pi/2,∑' k:ℕ,F k t):=by
  apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun k _=>b k)
  ·intro k
   exact (show Continuous (F k) by dsimp [F];fun_prop).aestronglyMeasurable
  ·exact fun k=>Filter.Eventually.of_forall fun t _=>dom k t
  ·exact Filter.Eventually.of_forall fun _ _=>sb
  ·exact intervalIntegrable_const
  ·exact Filter.Eventually.of_forall fun t _=>(sb.of_norm_bounded fun k=>dom k t).hasSum
 calc
  _=(2/Real.pi)*∑' k:ℕ,∫ t in (0:ℝ)..Real.pi/2,F k t:=by
   rw [← tsum_mul_left];apply tsum_congr;intro k;dsimp only [F];rw [intervalIntegral.integral_const_mul];dsimp only [a];ring
  _=_:=by
   rw [hi.tsum_eq];congr 1;apply intervalIntegral.integral_congr;intro t _;apply tsum_congr;intro k;dsimp only [F,a];rw [mul_pow];ring
end OMA.bf
open Finset Polynomial MeasureTheory
namespace OMA.bX
lemma jM (m:ℕ) (x:ℝ) (hx:0<x):
  (qw ((m:ℝ)/2) (x/2))^2=
   (2/Real.pi)*∫ t in (0:ℝ)..Real.pi/2,
    ∑' k:ℕ,(-1:ℝ)^k*(x*Real.cos t)^(m+2*k)/
     ((k.factorial:ℝ)*(m+k).factorial):=by
 rw [zv m _ (by positivity),← OMA.bf.pL]
 apply tsum_congr
 intro k
 rw [OMA.bf.C4]
 have h:((m+2*k:ℕ):ℝ)/2+1=(m:ℝ)/2+k+1:=by push_cast;ring
 rw [h,div_pow]
 ring
lemma vq (m:ℕ) (x:ℝ) (hx:0<x):
  |∑' k:ℕ,(-(x^2)/4)^k/((k.factorial:ℝ)*(ascPochhammer ℝ k).eval ((m:ℝ)/2+1))|
   ≤Real.Gamma ((m:ℝ)/2+1)*(2/x)^((m:ℝ)/2):=by
 let a:=(m:ℝ)/2
 let F (t:ℝ):=∑' k:ℕ,(-1:ℝ)^k*(x*Real.cos t)^(m+2*k)/
  ((k.factorial:ℝ)*(m+k).factorial)
 have hf (t:ℝ): |F t| ≤1:=by
  simpa only [F,Nat.add_comm m] using OMA.bf.jh (x*Real.cos t) m
 have hint: |∫ t in (0:ℝ)..Real.pi/2,F t| ≤1*|Real.pi/2-0| :=by
  simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
   (a:=0) (b:=Real.pi/2) (C:=1) (f:=F) (fun t _=>by simpa only [Real.norm_eq_abs] using hf t)
 have hb:(qw a (x/2))^2≤1:=by
  rw [jM m x hx];change 2/Real.pi*(∫ t in (0:ℝ)..Real.pi/2,F t)≤1;rw [sub_zero,abs_of_pos (by positivity:0<Real.pi/2),one_mul] at hint
  calc
   _≤2/Real.pi*(Real.pi/2):=by
    apply mul_le_mul_of_nonneg_left ((le_abs_self _).trans hint) (by positivity)
   _=1:=by field_simp
 have Gf:=(sq_le_one_iff_abs_le_one _).mp hb
 rw [zu _ _ (by dsimp [a];positivity),abs_mul,abs_of_pos
  (div_pos (Real.rpow_pos_of_pos (by linarith:0<x/2) a) (Real.Gamma_pos_of_pos (by dsimp [a];positivity)))] at Gf
 have hG:0<Real.Gamma (a+1):=Real.Gamma_pos_of_pos (by dsimp [a];positivity)
 have hpow:0<(x/2)^a:=Real.rpow_pos_of_pos (by linarith) _
 have inv:(2/x)^a=((x/2)^a)⁻¹:=by
  rw [show 2/x=(x/2)⁻¹ by ring,Real.inv_rpow (by linarith:0≤x/2)]
 change _≤Real.Gamma (a+1)*(2/x)^a
 rw [inv,← div_eq_mul_inv]
 apply (le_div_iff₀ hpow).mpr
 rw [div_mul_eq_mul_div] at Gf
 have h:=(div_le_iff₀ hG).mp Gf
 linarith only [h]
end OMA.bX
lemma dn.IW:OMA.eM.H1:=by
 apply bS.main _ bS.iK;refine ⟨5,?_⟩;intro d hd x hx;have h:((d-2:ℕ):ℝ)/2=(d:ℝ)/2-1:=by
  rw [Nat.cast_sub (by omega:2≤d)];push_cast;ring
 simpa only [h] using OMA.bX.vq (d-2) x hx
end
section
namespace dI
open Filter MeasureTheory Real Set Topology
open scoped BigOperators Classical ENNReal
def w (a:ℝ):ℝ:=
 1/(4*a^((3:ℝ)/2))
def nI (t:ℝ):ℝ:=
 Real.sqrt (1-t)/(2*Real.pi*t^((3:ℝ)/2))
def kz:Measure ℝ:=
 (volume.restrict (Set.Icc (1/4:ℝ) 1)).withDensity (fun a=>ENNReal.ofReal (w a))
def aG:Measure ℝ:=
 (volume.restrict (Set.Icc (0:ℝ) Real.pi)).withDensity (fun _=>ENNReal.ofReal (1/Real.pi))
def Φ (p:ℝ×ℝ):ℝ:=
 (p.1/2)*(1-Real.cos p.2)
def μ:Measure ℝ:=
 (kz.prod aG).map Φ
lemma w_nonneg {a:ℝ} (ha:0≤a):0≤w a:=by
 dsimp [w];positivity
lemma q3:Measurable w:=by
 unfold w;exact measurable_const.div (measurable_const.mul (measurable_id.pow_const _))
lemma kZ:ContinuousOn w (Set.Icc (1/4:ℝ) 1):=by
 unfold w;refine continuousOn_const.div (continuousOn_const.mul ?_) fun a ha=> ?_
 ·exact ContinuousOn.rpow_const continuousOn_id fun a ha=>Or.inl (by linarith [ha.1])
 ·have KH:0<a:=by linarith [ha.1]
  positivity
lemma d1:(1/4:ℝ)^(-(1/2:ℝ))=2:=by
 rw [Real.rpow_neg (by norm_num),<-Real.sqrt_eq_rpow];have nZ:Real.sqrt (1/4:ℝ)=1/2:=by
  rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)];norm_num
 rw [nZ];norm_num
lemma vr:∫ a in (1/4:ℝ)..1,w a=1/2:=by
 let F:ℝ->ℝ:=fun a=>-(1/2)*a^(-(1/2:ℝ))
 have iL:∀ a∈Set.uIcc (1/4:ℝ) 1,HasDerivAt F (w a) a:=by
  intro a ha;rw [Set.uIcc_of_le (by norm_num:(1/4:ℝ)≤1)] at ha;have aw:0<a:=by linarith [ha.1]
  have h1:HasDerivAt (fun x:ℝ=>x^(-(1/2:ℝ)))
    ((-(1/2:ℝ))*a^(-(1/2:ℝ)-1)) a:=
   Real.hasDerivAt_rpow_const (Or.inl aw.ne')
  have h2:HasDerivAt F (-(1/2)*((-(1/2:ℝ))*a^(-(1/2:ℝ)-1))) a:=
   h1.const_mul (-(1/2))
  convert h2 using 1;dsimp [w];rw [show (-(1/2:ℝ)-1:ℝ)=-((3:ℝ)/2) by norm_num,Real.rpow_neg aw.le];ring
 have hint:IntervalIntegrable w volume (1/4:ℝ) 1:=
  kZ.intervalIntegrable_of_Icc (by norm_num)
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt iL hint];dsimp [F];rw [Real.one_rpow,d1];norm_num
lemma gC:
  ∫ a in (1/4:ℝ)..1,Real.log (a/4)*w a=1-3*Real.log 2:=by
 let F:ℝ->ℝ:=fun a=>-(1/2)*a^(-(1/2:ℝ))*(Real.log (a/4)+2)
 have iL:∀ a∈Set.uIcc (1/4:ℝ) 1,
   HasDerivAt F (Real.log (a/4)*w a) a:=by
  intro a ha
  rw [Set.uIcc_of_le (by norm_num:(1/4:ℝ)≤1)] at ha
  have aw:0<a:=by linarith [ha.1]
  have h1:HasDerivAt (fun x:ℝ=>-(1/2)*x^(-(1/2:ℝ))) (w a) a:=by
   have hr:HasDerivAt (fun x:ℝ=>-(1/2)*x^(-(1/2:ℝ)))
     (-(1/2)*((-(1/2:ℝ))*a^(-(1/2:ℝ)-1))) a:=
    (Real.hasDerivAt_rpow_const (p:=-(1/2:ℝ)) (Or.inl aw.ne')).const_mul (-(1/2))
   have heq:-(1/2)*((-(1/2:ℝ))*a^(-(1/2:ℝ)-1))=w a:=by
    dsimp [w];rw [show (-(1/2:ℝ)-1:ℝ)=-((3:ℝ)/2) by norm_num,Real.rpow_neg aw.le];ring
   rwa [heq] at hr
  have h2:HasDerivAt (fun x:ℝ=>Real.log (x/4)+2) (a⁻¹) a:=by
   have hdiv:HasDerivAt (fun x:ℝ=>x/4) (1/4) a:=by
    simpa using (hasDerivAt_id a).div_const 4
   have iF:HasDerivAt (fun x:ℝ=>Real.log (x/4)+2) ((1/4)/(a/4)) a:=
    (hdiv.log (by positivity)).add_const (2:ℝ)
   have heq:(1/4:ℝ)/(a/4)=a⁻¹:=by field_simp [aw.ne']
   rwa [heq] at iF
  have oG:=h1.mul h2
  have hpow:a^(-(1/2:ℝ))*a⁻¹=(a^((3:ℝ)/2))⁻¹:=by
   rw [← Real.rpow_neg_one a,<-Real.rpow_add aw,<-Real.rpow_neg aw.le];congr 1;norm_num
  have heq:w a*(Real.log (a/4)+2)+-(1/2)*a^(-(1/2:ℝ))*a⁻¹=
    Real.log (a/4)*w a:=by
   dsimp [w]
   rw [mul_assoc (-(1/2:ℝ)),hpow]
   ring
  rwa [heq] at oG
 have nF:ContinuousOn (fun a=>Real.log (a/4)*w a) (Set.Icc (1/4:ℝ) 1):=by
  refine ContinuousOn.mul ?_ kZ;exact ContinuousOn.log (continuousOn_id.div_const 4) fun a ha=>by linarith [ha.1]
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt iL (nF.intervalIntegrable_of_Icc (by norm_num))]
 dsimp [F]
 rw [Real.one_rpow,d1]
 have Nk:Real.log ((1:ℝ)/4)=-(2*Real.log 2):=by
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_one,zero_sub,
   show (4:ℝ)=(2:ℝ)^(2:ℕ) by norm_num,Real.log_pow]
  push_cast;ring
 have MG:Real.log ((1/4:ℝ)/4)=-(4*Real.log 2):=by
  rw [show ((1/4:ℝ)/4)=1/(2:ℝ)^(4:ℕ) by norm_num,
   Real.log_div (by norm_num) (by positivity),Real.log_one,zero_sub,Real.log_pow]
  push_cast;ring
 rw [Nk,MG]
 ring
lemma aS:Continuous Φ:=by
 unfold Φ;exact (continuous_fst.div_const 2).mul (continuous_const.sub (Real.continuous_cos.comp continuous_snd))
lemma tB:kz Set.univ=ENNReal.ofReal (1/2):=by
 rw [kz,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ];have dq:0≤ᵐ[volume.restrict (Set.Icc (1/4:ℝ) 1)] w:=by
  filter_upwards [ae_restrict_mem measurableSet_Icc] with a ha
  exact w_nonneg (by linarith [ha.1])
 have hint:IntegrableOn w (Set.Icc (1/4:ℝ) 1) volume:=
  kZ.integrableOn_compact isCompact_Icc
 rw [← ofReal_integral_eq_lintegral_ofReal hint dq,
  MeasureTheory.integral_Icc_eq_integral_Ioc,<-intervalIntegral.integral_of_le (by norm_num),
  vr]
lemma rt:aG Set.univ=1:=by
 rw [aG,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
  setLIntegral_const,Real.volume_Icc,sub_zero,<-ENNReal.ofReal_mul (by positivity)]
 have uC:Real.pi≠0:=Real.pi_ne_zero;rw [show (1/Real.pi)*Real.pi=1 by field_simp [uC],ENNReal.ofReal_one]
instance Bu:IsFiniteMeasure kz:=
 ⟨by rw [tB];exact ENNReal.ofReal_lt_top⟩
instance xZ:IsProbabilityMeasure aG:=
 ⟨rt⟩
instance BG:IsFiniteMeasure μ:=by
 refine ⟨?_⟩;rw [μ,Measure.map_apply aS.measurable MeasurableSet.univ,Set.preimage_univ,
  <-Set.univ_prod_univ,Measure.prod_prod,tB,rt,mul_one]
 exact ENNReal.ofReal_lt_top
lemma bk:kz (Set.Icc (1/4:ℝ) 1)ᶜ =0:=by
 rw [kz,withDensity_apply _ measurableSet_Icc.compl,
  Measure.restrict_restrict measurableSet_Icc.compl,Set.compl_inter_self,
  Measure.restrict_empty,lintegral_zero_measure]
lemma bC:aG (Set.Icc (0:ℝ) Real.pi)ᶜ =0:=by
 rw [aG,withDensity_apply _ measurableSet_Icc.compl,
  Measure.restrict_restrict measurableSet_Icc.compl,Set.compl_inter_self,
  Measure.restrict_empty,lintegral_zero_measure]
lemma iM:μ (Set.Icc (0:ℝ) 1)ᶜ =0:=by
 rw [μ,Measure.map_apply aS.measurable measurableSet_Icc.compl];have eE:Φ ⁻¹' (Set.Icc (0:ℝ) 1)ᶜ ⊆
   ((Set.Icc (1/4:ℝ) 1)ᶜ ×ˢ Set.univ)∪(Set.univ×ˢ (Set.Icc (0:ℝ) Real.pi)ᶜ):=by
  rintro ⟨a,θ⟩ k5
  by_contra hnot
  simp only [Set.mem_union,Set.mem_prod,Set.mem_compl_iff,Set.mem_univ,and_true,true_and,
   not_or,not_not] at hnot
  rcases hnot with ⟨ha,VW⟩
  have Vj:-1≤Real.cos θ:=Real.neg_one_le_cos θ
  have Vk:Real.cos θ≤1:=Real.cos_le_one θ
  have Gg:0≤Φ (a,θ):=by dsimp [Φ];nlinarith [ha.1]
  have Gh:Φ (a,θ)≤1:=by dsimp [Φ];nlinarith [ha.1,ha.2]
  exact k5 ⟨Gg,Gh⟩
 have h1:(kz.prod aG) ((Set.Icc (1/4:ℝ) 1)ᶜ ×ˢ Set.univ)=0:=by
  rw [Measure.prod_prod,bk,zero_mul]
 have h2:(kz.prod aG) (Set.univ×ˢ (Set.Icc (0:ℝ) Real.pi)ᶜ)=0:=by
  rw [Measure.prod_prod,bC,mul_zero]
 exact measure_mono_null eE (measure_union_null h1 h2)
lemma vt:μ (Set.Icc (0:ℝ) 1)=ENNReal.ofReal (1/2):=by
 have MH:μ Set.univ=ENNReal.ofReal (1/2):=by
  rw [μ,Measure.map_apply aS.measurable MeasurableSet.univ,Set.preimage_univ,
   <-Set.univ_prod_univ,Measure.prod_prod,tB,rt,mul_one]
 have tk:=measure_add_measure_compl (μ:=μ) (s:=Set.Icc (0:ℝ) 1) measurableSet_Icc;rw [iM,add_zero,MH] at tk;exact tk
lemma jz (g:ℝ->ℝ):
  ∫ a,g a ∂kz=∫ a in (1/4:ℝ)..1,g a*w a:=by
 rw [kz,integral_withDensity_eq_integral_toReal_smul
  (q3.ennreal_ofReal) (ae_of_all _ fun _=>ENNReal.ofReal_lt_top),
  MeasureTheory.integral_Icc_eq_integral_Ioc,<-intervalIntegral.integral_of_le (by norm_num)]
 refine intervalIntegral.integral_congr_ae ?_
 filter_upwards with a ha
 rw [Set.uIoc_of_le (by norm_num:(1/4:ℝ)≤1)] at ha
 rw [ENNReal.toReal_ofReal (w_nonneg (by linarith [ha.1])),smul_eq_mul,mul_comm]
lemma tC (h:ℝ->ℝ):
  ∫ θ,h θ ∂aG=(1/Real.pi)*∫ θ in (0:ℝ)..Real.pi,h θ:=by
 rw [aG,integral_withDensity_eq_integral_toReal_smul
  measurable_const (ae_of_all _ fun _=>ENNReal.ofReal_lt_top),
  MeasureTheory.integral_Icc_eq_integral_Ioc,<-intervalIntegral.integral_of_le Real.pi_pos.le,
  ENNReal.toReal_ofReal (by positivity)]
 simp only [smul_eq_mul,intervalIntegral.integral_const_mul]
lemma s0 {u v:ℝ} (h0:0≤u) (uC:v≤Real.pi):
  aG (Set.Icc u v)=ENNReal.ofReal ((v-u)/Real.pi):=by
 rw [aG,withDensity_apply _ measurableSet_Icc,
  Measure.restrict_restrict measurableSet_Icc,
  Set.inter_eq_left.mpr (Set.Icc_subset_Icc h0 uC),
  setLIntegral_const,Real.volume_Icc,<-ENNReal.ofReal_mul (by positivity)]
 congr 1
 ring
lemma mG {u θ:ℝ} (hu:u∈Set.Icc (-1:ℝ) 1)
  (kH:θ∈Set.Icc (0:ℝ) Real.pi):
  u≤Real.cos θ↔θ≤Real.arccos u:=by
 constructor
 ·intro h
  have h1:=Real.arccos_le_arccos h;rwa [Real.arccos_cos kH.1 kH.2] at h1
 ·intro h
  have h1:=Real.strictAntiOn_cos.antitoneOn
   kH ⟨Real.arccos_nonneg u,Real.arccos_le_pi u⟩ h
  rwa [Real.cos_arccos hu.1 hu.2] at h1
lemma mH {u θ:ℝ} (hu:u∈Set.Icc (-1:ℝ) 1)
  (kH:θ∈Set.Icc (0:ℝ) Real.pi):
  Real.cos θ≤u↔Real.arccos u≤θ:=by
 constructor
 ·intro h
  have h1:=Real.arccos_le_arccos h;rwa [Real.arccos_cos kH.1 kH.2] at h1
 ·intro h
  have h1:=Real.strictAntiOn_cos.antitoneOn
   ⟨Real.arccos_nonneg u,Real.arccos_le_pi u⟩ kH h
  rwa [Real.cos_arccos hu.1 hu.2] at h1
lemma dP {t:ℝ} (ht:t∈Set.Icc (0:ℝ) (1/4)):
  (μ (Set.Icc (0:ℝ) t)).toReal=
   ∫ a in (1/4:ℝ)..1,(Real.arccos (1-2*t/a)/Real.pi)*w a:=by
 have tD:μ (Set.Icc (0:ℝ) t)=
   ∫⁻ a,aG (Prod.mk a ⁻¹' (Φ ⁻¹' Set.Icc (0:ℝ) t)) ∂kz:=by
  rw [μ,Measure.map_apply aS.measurable measurableSet_Icc,
   Measure.prod_apply (measurableSet_Icc.preimage aS.measurable)]
 have rz:∀ᵐ a ∂kz,
   aG (Prod.mk a ⁻¹' (Φ ⁻¹' Set.Icc (0:ℝ) t))=
    ENNReal.ofReal (Real.arccos (1-2*t/a)/Real.pi):=by
  have cZ:∀ᵐ a ∂kz,a∈Set.Icc (1/4:ℝ) 1:=by
   rw [ae_iff];exact bk
  filter_upwards [cZ] with a ha
  have aw:0<a:=by linarith [ha.1]
  have hu:1-2*t/a∈Set.Icc (-1:ℝ) 1:=by
   have L8:0≤2*t/a:=div_nonneg (by linarith [ht.1]) aw.le;have RO:2*t/a≤2:=by
    rw [div_le_iff₀ aw];linarith [ht.2,ha.1]
   exact ⟨by linarith,by linarith⟩
  have yo:(Prod.mk a ⁻¹' (Φ ⁻¹' Set.Icc (0:ℝ) t))=ᵐ[aG]
    Set.Icc (0:ℝ) (Real.arccos (1-2*t/a)):=by
   have vu:∀ᵐ θ ∂aG,θ∈Set.Icc (0:ℝ) Real.pi:=by
    rw [ae_iff];exact bC
   filter_upwards [vu] with θ kH
   apply propext
   change (0≤(a/2)*(1-Real.cos θ)∧(a/2)*(1-Real.cos θ)≤t)↔
    (0≤θ∧θ≤Real.arccos (1-2*t/a))
   have h0:0≤(a/2)*(1-Real.cos θ):=by
    nlinarith [Real.cos_le_one θ,aw]
   have hle:(a/2)*(1-Real.cos θ)≤t↔1-2*t/a≤Real.cos θ:=by
    have:(a/2)*(1-Real.cos θ)≤t↔1-Real.cos θ≤2*t/a:=by
     rw [le_div_iff₀ aw];constructor<;>intro h<;>linarith
    rw [this];constructor<;>intro h<;>linarith
   rw [hle,mG hu kH]
   exact ⟨fun h=>⟨kH.1,h.2⟩,fun h=>⟨h0,h.2⟩⟩
  rw [measure_congr yo,s0 le_rfl (Real.arccos_le_pi _),
   sub_zero]
 have nF:ContinuousOn (fun a=>(Real.arccos (1-2*t/a)/Real.pi)*w a)
   (Set.Icc (1/4:ℝ) 1):=by
  refine ContinuousOn.mul ?_ kZ
  refine ContinuousOn.div_const ?_ Real.pi
  exact Real.continuous_arccos.comp_continuousOn
   (continuousOn_const.sub (continuousOn_const.div continuousOn_id fun a ha=>by linarith [ha.1]))
 have hint:Integrable (fun a=>Real.arccos (1-2*t/a)/Real.pi) kz:=by
  rw [kz,integrable_withDensity_iff_integrable_smul₀' (q3.ennreal_ofReal.aemeasurable)
   (ae_of_all _ fun _=>ENNReal.ofReal_lt_top)]
  have heq:(fun a=>(ENNReal.ofReal (w a)).toReal•(Real.arccos (1-2*t/a)/Real.pi))=ᵐ[volume.restrict (Set.Icc (1/4:ℝ) 1)]
    (fun a=>(Real.arccos (1-2*t/a)/Real.pi)*w a):=by
   filter_upwards [ae_restrict_mem measurableSet_Icc] with a ha
   rw [ENNReal.toReal_ofReal (w_nonneg (by linarith [ha.1])),smul_eq_mul,mul_comm]
  exact (nF.integrableOn_compact isCompact_Icc).congr heq.symm
 have dq:0≤ᵐ[kz] fun a=>Real.arccos (1-2*t/a)/Real.pi:=
  ae_of_all _ fun a=>div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le
 rw [tD,lintegral_congr_ae rz,
  <-ofReal_integral_eq_lintegral_ofReal hint dq,
  ENNReal.toReal_ofReal (integral_nonneg_of_ae dq),jz]
lemma iN:(μ (Set.Icc (0:ℝ) 0)).toReal=0:=by
 rw [dP ⟨le_rfl,by norm_num⟩];simp [Real.arccos_one]
lemma rA {t₁ t₂ :ℝ} (h0:0≤t₁) (oM:t₁ ≤t₂) (h2:t₂ ≤1/4):
  (t₂ -t₁)/(2*Real.pi)≤(μ (Set.Icc (0:ℝ) t₂)).toReal-(μ (Set.Icc (0:ℝ) t₁)).toReal:=by
 rw [dP ⟨le_trans h0 oM,h2⟩,dP ⟨h0,le_trans oM h2⟩]
 have nF (t:ℝ):ContinuousOn (fun a=>(Real.arccos (1-2*t/a)/Real.pi)*w a)
   (Set.Icc (1/4:ℝ) 1):=by
  refine ContinuousOn.mul ?_ kZ
  refine ContinuousOn.div_const ?_ Real.pi
  exact Real.continuous_arccos.comp_continuousOn
   (continuousOn_const.sub (continuousOn_const.div continuousOn_id fun a ha=>by linarith [ha.1]))
 rw [← intervalIntegral.integral_sub
  ((nF t₂).intervalIntegrable_of_Icc (by norm_num))
  ((nF t₁).intervalIntegrable_of_Icc (by norm_num))]
 have Ew:∀ a∈Set.Icc (1/4:ℝ) 1,
   ((2*(t₂ -t₁))/Real.pi)*w a≤
    (Real.arccos (1-2*t₂ /a)/Real.pi)*w a-
     (Real.arccos (1-2*t₁ /a)/Real.pi)*w a:=by
  intro a ha
  have aw:0<a:=by linarith [ha.1]
  set u₁ :=1-2*t₁ /a
  set u₂ :=1-2*t₂ /a
  have HO:u₁ ∈Set.Icc (-1:ℝ) 1:=by
   have:0≤2*t₁ /a:=div_nonneg (by linarith) aw.le;have:2*t₁ /a≤2:=by rw [div_le_iff₀ aw];linarith [ha.1]
   exact ⟨by dsimp [u₁];linarith,by dsimp [u₁];linarith⟩
  have HP:u₂ ∈Set.Icc (-1:ℝ) 1:=by
   have:0≤2*t₂ /a:=div_nonneg (by linarith) aw.le;have:2*t₂ /a≤2:=by rw [div_le_iff₀ aw];linarith [ha.1]
   exact ⟨by dsimp [u₂];linarith,by dsimp [u₂];linarith⟩
  have MJ:u₂ ≤u₁ :=by
   dsimp [u₁,u₂];have:2*t₁ /a≤2*t₂ /a:=div_le_div_of_nonneg_right (by linarith) aw.le;linarith
  have RP:Real.arccos u₁ ≤Real.arccos u₂ :=Real.arccos_le_arccos MJ
  have Qj:u₁ -u₂ ≤Real.arccos u₂ -Real.arccos u₁ :=by
   have uX: |Real.cos (Real.arccos u₁)-Real.cos (Real.arccos u₂)| ≤
     |Real.arccos u₁ -Real.arccos u₂| :=by
    simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul (Real.arccos u₁) (Real.arccos u₂)
   rw [Real.cos_arccos HO.1 HO.2,Real.cos_arccos HP.1 HP.2,
    abs_of_nonneg (by linarith),abs_of_nonpos (by linarith)] at uX
   linarith
  have cY:2*(t₂ -t₁)≤u₁ -u₂ :=by
   have heq:u₁ -u₂ =(2*(t₂ -t₁))/a:=by dsimp [u₁,u₂];ring
   rw [heq,le_div_iff₀ aw];nlinarith [ha.2]
  have nS:2*(t₂ -t₁)/Real.pi≤
    Real.arccos u₂ /Real.pi-Real.arccos u₁ /Real.pi:=by
   rw [← sub_div]
   exact div_le_div_of_nonneg_right (le_trans cY Qj) Real.pi_pos.le
  have MK:0≤w a:=w_nonneg aw.le
  have:=mul_le_mul_of_nonneg_right nS MK
  linarith
 have hmono:=intervalIntegral.integral_mono_on (by norm_num:(1/4:ℝ)≤1)
  ((continuousOn_const.mul kZ).intervalIntegrable_of_Icc (μ:=volume) (by norm_num))
  (((nF t₂).sub (nF t₁)).intervalIntegrable_of_Icc (μ:=volume) (by norm_num))
  Ew
 simp only [Pi.mul_apply,Pi.sub_apply] at hmono
 rw [intervalIntegral.integral_const_mul,vr] at hmono
 have hbound:(t₂ -t₁)/(2*Real.pi)≤(2*(t₂ -t₁)/Real.pi)*(1/2):=by
  have qX:0≤t₂ -t₁ :=by linarith
  have uC:0<Real.pi:=Real.pi_pos;rw [show (2*(t₂ -t₁)/Real.pi)*(1/2)=(t₂ -t₁)/Real.pi by ring];rw [div_le_div_iff₀ (by positivity) uC];nlinarith
 exact le_trans hbound hmono
lemma ji:0<(μ (Set.Icc (0:ℝ) (1/4))).toReal:=by
 have h:=rA (t₁ :=0) (t₂ :=1/4) le_rfl (by norm_num) le_rfl;rw [iN,sub_zero,sub_zero] at h;have kg:(0:ℝ)<(1/4:ℝ)/(2*Real.pi):=by positivity
 linarith
lemma pM:
  ContinuousOn (fun t:ℝ=>(μ (Set.Icc (0:ℝ) t)).toReal) (Set.Icc (0:ℝ) (1/4)):=by
 have Ex:ContinuousOn
   (fun t:ℝ=>∫ a in (1/4:ℝ)..1,(Real.arccos (1-2*t/a)/Real.pi)*w a)
   (Set.Icc (0:ℝ) (1/4)):=by
  intro yq ML
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have KI:ContinuousOn
    (fun p:ℝ×ℝ=>(Real.arccos (1-2*p.1/p.2)/Real.pi)*w p.2)
    (Set.Icc (0:ℝ) (1/4)×ˢ Set.Icc (1/4:ℝ) 1):=by
   refine ContinuousOn.mul ?_ (kZ.comp continuousOn_snd fun _ hp=>hp.2)
   refine ContinuousOn.div_const ?_ Real.pi
   exact Real.continuous_arccos.comp_continuousOn
    (continuousOn_const.sub ((continuousOn_const.mul continuousOn_fst).div continuousOn_snd
      fun p hp=>by linarith [hp.2.1]))
  have za:=(isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous KI
  rw [Metric.uniformContinuousOn_iff] at za
  obtain ⟨δ,sA,kQ⟩:=za (ε/2) (by linarith)
  refine ⟨δ,sA,fun t ht mB=> ?_⟩
  have wN (s:ℝ):ContinuousOn (fun a=>(Real.arccos (1-2*s/a)/Real.pi)*w a)
    (Set.Icc (1/4:ℝ) 1):=by
   refine ContinuousOn.mul ?_ kZ
   refine ContinuousOn.div_const ?_ Real.pi
   exact Real.continuous_arccos.comp_continuousOn
    (continuousOn_const.sub (continuousOn_const.div continuousOn_id fun a ha=>by linarith [ha.1]))
  rw [Real.dist_eq,<-intervalIntegral.integral_sub
   ((wN t).intervalIntegrable_of_Icc (by norm_num))
   ((wN yq).intervalIntegrable_of_Icc (by norm_num))]
  calc
     |∫ a in (1/4:ℝ)..1,((Real.arccos (1-2*t/a)/Real.pi)*w a-
       (Real.arccos (1-2*yq/a)/Real.pi)*w a)|
    ≤∫ a in (1/4:ℝ)..1, |(Real.arccos (1-2*t/a)/Real.pi)*w a-
       (Real.arccos (1-2*yq/a)/Real.pi)*w a| :=
      intervalIntegral.abs_integral_le_integral_abs (by norm_num)
   _≤∫ _a in (1/4:ℝ)..1,(ε/2):=by
      refine intervalIntegral.integral_mono_on (by norm_num)
       (((wN t).sub (wN yq)).abs.intervalIntegrable_of_Icc (by norm_num))
       (continuousOn_const.intervalIntegrable_of_Icc (by norm_num)) fun a ha=> ?_
      have vm:dist (t,a) (yq,a)<δ:=by
       rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg];exact mB
      have bw:=kQ (t,a) ⟨ht,ha⟩ (yq,a) ⟨ML,ha⟩ vm;rw [Real.dist_eq] at bw;exact bw.le
   _=(3/4)*(ε/2):=by rw [intervalIntegral.integral_const];norm_num
   _<ε:=by linarith
 exact Ex.congr fun t ht=>dP ht
lemma cC {s:ℕ->Set ℝ} (hmono:Monotone s)
  (hs:∀ n,MeasurableSet (s n)) {f:ℝ->ℝ≥0∞} (hf:Measurable f):
  Tendsto (fun n=>∫⁻ x in s n,f x ∂volume) atTop (𝓝 (∫⁻ x in ⋃ n,s n,f x ∂volume)):=by
 have h1:(∫⁻ x in ⋃ n,s n,f x ∂volume)=⨆ n,∫⁻ x in s n,f x ∂volume:=by
  rw [← lintegral_indicator (MeasurableSet.iUnion hs)];have heq:(⋃ n,s n).indicator f=fun x=>⨆ n,(s n).indicator f x:=by
   ext x;by_cases hx:x∈⋃ n,s n
   ·rw [Set.indicator_of_mem hx]
    obtain ⟨k,hk⟩:=Set.mem_iUnion.mp hx;apply le_antisymm
    ·exact le_iSup_of_le k (by rw [Set.indicator_of_mem hk])
    ·exact iSup_le fun n=>Set.indicator_le_self (s n) f x
   ·rw [Set.indicator_of_notMem hx]
    symm;exact iSup_eq_bot.mpr fun n=>by
     rw [Set.indicator_of_notMem (fun hn=>hx (Set.mem_iUnion.mpr ⟨n,hn⟩))];rfl
  rw [heq,lintegral_iSup (fun n=>hf.indicator (hs n))
   (fun m n jA x=>Set.indicator_le_indicator_of_subset (hmono jA) (fun _=>zero_le) x)]
  congr 1;ext n;exact lintegral_indicator (hs n) f
 rw [h1]
 exact tendsto_atTop_iSup fun m n jA=>lintegral_mono_set (hmono jA)
lemma jj {x a:ℝ} (hx:0<x) (w2:x<a):
  ∫⁻ t in Set.Ioo x a,ENNReal.ofReal (1/Real.sqrt (t *(a-t)))=
   ENNReal.ofReal (Real.pi-Real.arccos (1-2*x/a)):=by
 have aw:0<a:=lt_trans hx w2
 let b:ℕ->ℝ:=fun n=>a-(a-x)/((n:ℝ)+2)
 have IX:Monotone b:=by
  intro m n jA;dsimp [b];have hle:(a-x)/((n:ℝ)+2)≤(a-x)/((m:ℝ)+2):=
   div_le_div_of_nonneg_left (by linarith) (by positivity) (by exact_mod_cast (by omega:m+2≤n+2))
  linarith
 have C5:∀ n,x<b n:=by
  intro n;dsimp [b];have bw:(a-x)/((n:ℝ)+2)<a-x:=by
   rw [div_lt_iff₀ (by positivity)];nlinarith
  linarith
 have C6:∀ n,b n<a:=by
  intro n;dsimp [b];have:0<(a-x)/((n:ℝ)+2):=div_pos (by linarith) (by positivity);linarith
 have xA:Tendsto b atTop (𝓝 a):=by
  have h0:Tendsto (fun n:ℕ=>(a-x)/((n:ℝ)+2)) atTop (𝓝 0):=
   tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa [b] using tendsto_const_nhds.sub h0
 have bO:(⋃ n:ℕ,Set.Ioc x (b n))=Set.Ioo x a:=by
  ext t;simp only [Set.mem_iUnion,Set.mem_Ioc,Set.mem_Ioo];constructor
  ·rintro ⟨n,h1,h2⟩;exact ⟨h1,lt_of_le_of_lt h2 (C6 n)⟩
  ·rintro ⟨h1,h2⟩
   have Aw:=xA.eventually (Ioi_mem_nhds h2);obtain ⟨n,hn⟩:=Aw.exists;exact ⟨n,h1,hn.le⟩
 have nS:∀ n:ℕ,
   ∫⁻ t in Set.Ioc x (b n),ENNReal.ofReal (1/Real.sqrt (t *(a-t)))=
    ENNReal.ofReal (Real.arccos (1-2*b n/a)-Real.arccos (1-2*x/a)):=by
  intro n
  have iL:∀ t∈Set.uIcc x (b n),
    HasDerivAt (fun s=>Real.arccos (1-2*s/a)) (1/Real.sqrt (t *(a-t))) t:=by
   intro t ht
   rw [Set.uIcc_of_le (C5 n).le] at ht
   have cN:0<t:=lt_of_lt_of_le hx ht.1
   have yr:0<a-t:=by linarith [ht.2,C6 n]
   have Gi:1-2*t/a≠1:=by
    intro h;have:2*t/a=0:=by linarith
    have:2*t=0:=(div_eq_zero_iff.mp this).resolve_right aw.ne';linarith
   have Ey:1-2*t/a≠-1:=by
    intro h;have:2*t/a=2:=by linarith
    have:2*t=2*a:=(div_eq_iff aw.ne').mp this;linarith
   have Qk:HasDerivAt (fun s=>1-2*s/a) (-(2/a)) t:=by
    have h1:HasDerivAt (fun s=>2*s/a) (2*1/a) t:=
     ((hasDerivAt_id t).const_mul 2).div_const a
    have h2:=h1.const_sub 1;have heq:-(2*1/a)=-(2/a):=by ring
    rwa [heq] at h2
   have uV:HasDerivAt (Real.arccos∘fun s=>1-2*s/a)
     (-(1/Real.sqrt (1-(1-2*t/a)^2))*-(2/a)) t:=
    (Real.hasDerivAt_arccos Ey Gi).comp t Qk
   have hval:-(1/Real.sqrt (1-(1-2*t/a)^2))*-(2/a)=
     1/Real.sqrt (t *(a-t)):=by
    have nZ:1-(1-2*t/a)^2=(2/a)^2*(t *(a-t)):=by
     field_simp [aw.ne'];ring
    rw [nZ,Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]
    have KJ:Real.sqrt (t *(a-t))≠0:=(Real.sqrt_pos.mpr (mul_pos cN yr)).ne'
    field_simp [aw.ne',KJ]
   rw [hval] at uV
   exact uV
  have nF:ContinuousOn (fun t=>1/Real.sqrt (t *(a-t))) (Set.Icc x (b n)):=by
   refine continuousOn_const.div ?_ fun t ht=> ?_
   ·exact Real.continuous_sqrt.comp_continuousOn
     (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))
   ·have cN:0<t:=lt_of_lt_of_le hx ht.1
    have yr:0<a-t:=by linarith [ht.2,C6 n]
    exact (Real.sqrt_pos.mpr (mul_pos cN yr)).ne'
  have hint:IntegrableOn (fun t=>1/Real.sqrt (t *(a-t))) (Set.Ioc x (b n)) volume:=
   (nF.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have dq:0≤ᵐ[volume.restrict (Set.Ioc x (b n))] (fun t=>1/Real.sqrt (t *(a-t))):=
   ae_of_all _ fun _=>by positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hint dq,
   <-intervalIntegral.integral_of_le (C5 n).le,
   intervalIntegral.integral_eq_sub_of_hasDerivAt iL
    (nF.intervalIntegrable_of_Icc (C5 n).le)]
 have iO:Tendsto
   (fun n:ℕ=>∫⁻ t in Set.Ioc x (b n),ENNReal.ofReal (1/Real.sqrt (t *(a-t))))
   atTop (𝓝 (∫⁻ t in Set.Ioo x a,ENNReal.ofReal (1/Real.sqrt (t *(a-t))))):=by
  have rB:Monotone (fun n:ℕ=>Set.Ioc x (b n)):=
   fun m n jA=>Set.Ioc_subset_Ioc_right (IX jA)
  rw [← bO]
  have yt:Measurable (fun t=>ENNReal.ofReal (1/Real.sqrt (t *(a-t)))):=
   ENNReal.measurable_ofReal.comp
    (measurable_const.div (Real.continuous_sqrt.measurable.comp
     (measurable_id.mul (measurable_const.sub measurable_id))))
  exact cC rB (fun _=>measurableSet_Ioc) yt
 have tE:Tendsto
   (fun n:ℕ=>ENNReal.ofReal (Real.arccos (1-2*b n/a)-Real.arccos (1-2*x/a)))
   atTop (𝓝 (ENNReal.ofReal (Real.pi-Real.arccos (1-2*x/a)))):=by
  refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
  have h1:Tendsto (fun n:ℕ=>1-2*b n/a) atTop (𝓝 (-1:ℝ)):=by
   have h:=(xA.const_mul 2).div_const a;have h' :=tendsto_const_nhds (x:=(1:ℝ)).sub h;convert h' using 1;field_simp [aw.ne'];ring
  have h2:=(Real.continuous_arccos.continuousAt.tendsto.comp h1).sub_const
   (Real.arccos (1-2*x/a))
  rwa [Real.arccos_neg_one] at h2
 simp_rw [nS] at iO
 exact tendsto_nhds_unique iO tE
lemma iu {t:ℝ} (q2:0<t) (WU:t<1):
  ∫⁻ a in Set.Ioc t 1,ENNReal.ofReal (1/(a^((3:ℝ)/2)*Real.sqrt (a-t)))=
   ENNReal.ofReal (2*Real.sqrt (1-t)/t):=by
 let c:ℕ->ℝ:=fun n=>t+(1-t)/((n:ℝ)+2)
 have IY:Antitone c:=by
  intro m n jA;dsimp [c];have hle:(1-t)/((n:ℝ)+2)≤(1-t)/((m:ℝ)+2):=
   div_le_div_of_nonneg_left (by linarith) (by positivity)
    (by exact_mod_cast (by omega:m+2≤n+2))
  linarith
 have uY:∀ n,t<c n:=by
  intro n;dsimp [c];have:0<(1-t)/((n:ℝ)+2):=div_pos (by linarith) (by positivity);linarith
 have C7:∀ n,c n<1:=by
  intro n;dsimp [c];have bw:(1-t)/((n:ℝ)+2)<1-t:=by
   rw [div_lt_iff₀ (by positivity)];nlinarith
  linarith
 have vv:Tendsto c atTop (𝓝 t):=by
  have h0:Tendsto (fun n:ℕ=>(1-t)/((n:ℝ)+2)) atTop (𝓝 0):=
   tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa [c] using tendsto_const_nhds.add h0
 have bO:(⋃ n:ℕ,Set.Ioc (c n) 1)=Set.Ioc t 1:=by
  ext a;simp only [Set.mem_iUnion,Set.mem_Ioc];constructor
  ·rintro ⟨n,h1,h2⟩;exact ⟨lt_trans (uY n) h1,h2⟩
  ·rintro ⟨h1,h2⟩
   have Aw:=vv.eventually (Iio_mem_nhds h1);obtain ⟨n,hn⟩:=Aw.exists;exact ⟨n,hn,h2⟩
 have nS:∀ n:ℕ,
   ∫⁻ a in Set.Ioc (c n) 1,ENNReal.ofReal (1/(a^((3:ℝ)/2)*Real.sqrt (a-t)))=
    ENNReal.ofReal (2*Real.sqrt (1-t)/t-2*Real.sqrt (1-t/c n)/t):=by
  intro n
  have iL:∀ a∈Set.uIcc (c n) 1,
    HasDerivAt (fun s=>2*Real.sqrt (1-t/s)/t)
     (1/(a^((3:ℝ)/2)*Real.sqrt (a-t))) a:=by
   intro a ha
   rw [Set.uIcc_of_le (C7 n).le] at ha
   have aw:0<a:=lt_of_lt_of_le (lt_trans q2 (uY n)) ha.1
   have yu:0<a-t:=by linarith [uY n,ha.1]
   have Gj:0<1-t/a:=by
    rw [sub_pos,div_lt_one aw];linarith
   have hdiv:HasDerivAt (fun s=>1-t/s) (t/a^2) a:=by
    have hinv:HasDerivAt (fun s=>s⁻¹) (-(a^2)⁻¹) a:=hasDerivAt_inv aw.ne';have eE:HasDerivAt (fun s=>1-t *s⁻¹) (-(t *-(a^2)⁻¹)) a:=
     (hinv.const_mul t).const_sub 1
    have tF:(fun s=>1-t *s⁻¹)=(fun s=>1-t/s):=by
     ext s;rw [div_eq_mul_inv]
    have hval:-(t *-(a^2)⁻¹)=t/a^2:=by ring
    rwa [tF,hval] at eE
   have MM:=hdiv.sqrt Gj.ne'
   have MN:=(MM.const_mul 2).div_const t
   have hval:2*(t/a^2/(2*Real.sqrt (1-t/a)))/t=
     1/(a^((3:ℝ)/2)*Real.sqrt (a-t)):=by
    have nZ:1-t/a=(a-t)/a:=by field_simp [aw.ne']
    rw [nZ,Real.sqrt_div yu.le]
    have hpow:a^((3:ℝ)/2)=a*Real.sqrt a:=by
     rw [show ((3:ℝ)/2)=1+1/2 by norm_num,Real.rpow_add aw,Real.rpow_one,
      Real.sqrt_eq_rpow]
    rw [hpow]
    have SY:Real.sqrt a≠0:=(Real.sqrt_pos.mpr aw).ne'
    have Ql:Real.sqrt (a-t)≠0:=(Real.sqrt_pos.mpr yu).ne'
    have Ti:Real.sqrt a^2=a:=Real.sq_sqrt aw.le
    field_simp [q2.ne',aw.ne',SY,Ql]
    nlinarith [Ti]
   rwa [hval] at MN
  have nF:ContinuousOn (fun a=>1/(a^((3:ℝ)/2)*Real.sqrt (a-t)))
    (Set.Icc (c n) 1):=by
   refine continuousOn_const.div (ContinuousOn.mul ?_ ?_) fun a ha=> ?_
   ·exact ContinuousOn.rpow_const continuousOn_id fun a ha=>
     Or.inl (lt_of_lt_of_le (lt_trans q2 (uY n)) ha.1).ne'
   ·exact Real.continuous_sqrt.comp_continuousOn (continuousOn_id.sub continuousOn_const)
   ·have aw:0<a:=lt_of_lt_of_le (lt_trans q2 (uY n)) ha.1
    have yu:0<a-t:=by linarith [uY n,ha.1]
    positivity
  have hint:IntegrableOn (fun a=>1/(a^((3:ℝ)/2)*Real.sqrt (a-t)))
    (Set.Ioc (c n) 1) volume:=
   (nF.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have dq:0≤ᵐ[volume.restrict (Set.Ioc (c n) 1)]
    (fun a=>1/(a^((3:ℝ)/2)*Real.sqrt (a-t))):=by
   filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
   have aw:0<a:=lt_trans (lt_trans q2 (uY n)) ha.1
   positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hint dq,
   <-intervalIntegral.integral_of_le (C7 n).le,
   intervalIntegral.integral_eq_sub_of_hasDerivAt iL
    (nF.intervalIntegrable_of_Icc (C7 n).le)]
  simp
 have iO:Tendsto
   (fun n:ℕ=>∫⁻ a in Set.Ioc (c n) 1,
    ENNReal.ofReal (1/(a^((3:ℝ)/2)*Real.sqrt (a-t))))
   atTop (𝓝 (∫⁻ a in Set.Ioc t 1,
    ENNReal.ofReal (1/(a^((3:ℝ)/2)*Real.sqrt (a-t))))):=by
  have rB:Monotone (fun n:ℕ=>Set.Ioc (c n) 1):=
   fun m n jA=>Set.Ioc_subset_Ioc_left (IY jA)
  rw [← bO]
  have yt:Measurable (fun a=>ENNReal.ofReal (1/(a^((3:ℝ)/2)*Real.sqrt (a-t)))):=
   ENNReal.measurable_ofReal.comp
    (measurable_const.div ((measurable_id.pow_const _).mul
     (Real.continuous_sqrt.measurable.comp (measurable_id.sub measurable_const))))
  exact cC rB (fun _=>measurableSet_Ioc) yt
 have tE:Tendsto
   (fun n:ℕ=>ENNReal.ofReal (2*Real.sqrt (1-t)/t-2*Real.sqrt (1-t/c n)/t))
   atTop (𝓝 (ENNReal.ofReal (2*Real.sqrt (1-t)/t))):=by
  refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
  have h1:Tendsto (fun n:ℕ=>1-t/c n) atTop (𝓝 (0:ℝ)):=by
   have hdiv:Tendsto (fun n:ℕ=>t/c n) atTop (𝓝 (t/t)):=
    tendsto_const_nhds.div vv q2.ne'
   rw [div_self q2.ne'] at hdiv;simpa using tendsto_const_nhds (x:=(1:ℝ)).sub hdiv
  have h2:Tendsto (fun n:ℕ=>2*Real.sqrt (1-t/c n)/t) atTop (𝓝 0):=by
   have nZ:=Real.continuous_sqrt.continuousAt.tendsto.comp h1;rw [Real.sqrt_zero] at nZ;simpa using (nZ.const_mul 2).div_const t
  simpa using tendsto_const_nhds.sub h2
 simp_rw [nS] at iO
 exact tendsto_nhds_unique iO tE
def aX:Measure ℝ:=
 (volume.restrict (Set.Icc (1/4:ℝ) 1)).withDensity (fun t=>ENNReal.ofReal (nI t))
lemma rC:Measurable nI:=by
 unfold nI;exact (Real.continuous_sqrt.measurable.comp (measurable_const.sub measurable_id)).div
  (measurable_const.mul (measurable_id.pow_const _))
lemma mI:ContinuousOn nI (Set.Icc (1/4:ℝ) 1):=by
 unfold nI;refine ContinuousOn.div ?_ (continuousOn_const.mul ?_) fun t ht=> ?_
 ·exact Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub continuousOn_id)
 ·exact ContinuousOn.rpow_const continuousOn_id fun t ht=>Or.inl (by linarith [ht.1])
 ·have cN:0<t:=by linarith [ht.1]
  positivity
lemma rD {x:ℝ} (hx:x∈Set.Icc (1/4:ℝ) 1):
  μ (Set.Icc x 1)=aX (Set.Icc x 1):=by
 have gA:0<x:=by linarith [hx.1]
 have Qm:μ (Set.Icc x 1)=
   ∫⁻ a in Set.Ioo x 1,
    ENNReal.ofReal (((Real.pi-Real.arccos (1-2*x/a))/Real.pi)*w a):=by
  rw [μ,Measure.map_apply aS.measurable measurableSet_Icc,
   Measure.prod_apply (measurableSet_Icc.preimage aS.measurable)]
  have rz:∀ᵐ a ∂kz,
    aG (Prod.mk a ⁻¹' (Φ ⁻¹' Set.Icc x 1))=
     (Set.Ioo x 1).indicator
      (fun a=>ENNReal.ofReal ((Real.pi-Real.arccos (1-2*x/a))/Real.pi)) a:=by
   have Qn:∀ᵐ a ∂kz,a∈Set.Icc (1/4:ℝ) 1:=by rw [ae_iff];exact bk
   have IZ:kz {x}=0:=by
    rw [kz,withDensity_apply _ (measurableSet_singleton x),
     Measure.restrict_restrict (measurableSet_singleton x)]
    exact setLIntegral_measure_zero _ _ (measure_mono_null Set.inter_subset_left Real.volume_singleton)
   have I0:kz {1}=0:=by
    rw [kz,withDensity_apply _ (measurableSet_singleton 1),
     Measure.restrict_restrict (measurableSet_singleton 1)]
    exact setLIntegral_measure_zero _ _ (measure_mono_null Set.inter_subset_left Real.volume_singleton)
   have KL:∀ᵐ a ∂kz,a≠x∧a≠1:=by
    rw [ae_iff];have eE:{a:ℝ | ¬ (a≠x∧a≠1)}⊆{x}∪{1}:=by
     intro a ha;simp only [Set.mem_ofPred_eq,not_and_or,not_not] at ha;exact ha
    exact measure_mono_null eE (measure_union_null IZ I0)
   filter_upwards [Qn,KL] with a ha ⟨HQ,Ax⟩
   by_cases w2:x<a
   ·have MO:a∈Set.Ioo x 1:=⟨w2,lt_of_le_of_ne ha.2 Ax⟩
    rw [Set.indicator_of_mem MO];have aw:0<a:=lt_trans gA w2;have hu:1-2*x/a∈Set.Icc (-1:ℝ) 1:=by
     have h1:0≤2*x/a:=by positivity
     have h2:2*x/a≤2:=by rw [div_le_iff₀ aw];linarith
     exact ⟨by linarith,by linarith⟩
    have yo:(Prod.mk a ⁻¹' (Φ ⁻¹' Set.Icc x 1))=ᵐ[aG]
      Set.Icc (Real.arccos (1-2*x/a)) Real.pi:=by
     have vu:∀ᵐ θ ∂aG,θ∈Set.Icc (0:ℝ) Real.pi:=by rw [ae_iff];exact bC
     filter_upwards [vu] with θ kH
     apply propext
     change (x≤(a/2)*(1-Real.cos θ)∧(a/2)*(1-Real.cos θ)≤1)↔
      (Real.arccos (1-2*x/a)≤θ∧θ≤Real.pi)
     have ra:(a/2)*(1-Real.cos θ)≤1:=by
      nlinarith [Real.neg_one_le_cos θ,Real.cos_le_one θ,ha.1,ha.2]
     have Ag:x≤(a/2)*(1-Real.cos θ)↔Real.cos θ≤1-2*x/a:=by
      have:x≤(a/2)*(1-Real.cos θ)↔2*x/a≤1-Real.cos θ:=by
       rw [div_le_iff₀ aw];constructor<;>intro h<;>linarith
      rw [this];constructor<;>intro h<;>linarith
     rw [Ag,mH hu kH]
     exact ⟨fun h=>⟨h.1,kH.2⟩,fun h=>⟨h.1,ra⟩⟩
    rw [measure_congr yo,s0 (Real.arccos_nonneg _) le_rfl]
   ·have hnot:a∉Set.Ioo x 1:=fun h=>w2 h.1
    rw [Set.indicator_of_notMem hnot];have bw:a<x:=lt_of_le_of_ne (not_lt.mp w2) HQ;have bo:(Prod.mk a ⁻¹' (Φ ⁻¹' Set.Icc x 1))=∅:=by
     ext θ;simp only [Set.mem_preimage,Set.mem_Icc,Set.mem_empty_iff_false,iff_false];rintro ⟨h1,_⟩;have hle:Φ (a,θ)≤a:=by
      dsimp [Φ];nlinarith [Real.neg_one_le_cos θ,Real.cos_le_one θ,ha.1]
     linarith
    rw [bo,measure_empty]
  have Ez:Measurable ((Set.Ioo x 1).indicator
    (fun a=>ENNReal.ofReal ((Real.pi-Real.arccos (1-2*x/a))/Real.pi))):=
   (ENNReal.measurable_ofReal.comp
    ((measurable_const.sub (Real.continuous_arccos.measurable.comp
     (measurable_const.sub (measurable_const.div measurable_id)))).div_const _)).indicator
    measurableSet_Ioo
  rw [lintegral_congr_ae rz,kz,
   lintegral_withDensity_eq_lintegral_mul _ q3.ennreal_ofReal Ez]
  have Gk:
    ((fun a=>ENNReal.ofReal (w a))*
     (Set.Ioo x 1).indicator (fun a=>ENNReal.ofReal ((Real.pi-Real.arccos (1-2*x/a))/Real.pi)))=
    (Set.Ioo x 1).indicator (fun a=>
     ENNReal.ofReal (((Real.pi-Real.arccos (1-2*x/a))/Real.pi)*w a)):=by
   ext a
   by_cases ha:a∈Set.Ioo x 1
   ·simp only [Pi.mul_apply,Set.indicator_of_mem ha]
    rw [← ENNReal.ofReal_mul (w_nonneg (lt_trans gA ha.1).le),mul_comm]
   ·simp only [Pi.mul_apply,Set.indicator_of_notMem ha,mul_zero]
  rw [Gk,lintegral_indicator measurableSet_Ioo,
   Measure.restrict_restrict measurableSet_Ioo,
   Set.inter_eq_left.mpr (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc hx.1 le_rfl))]
 have Qo:aX (Set.Icc x 1)=
   ∫⁻ t in Set.Ioo x 1,ENNReal.ofReal (nI t):=by
  rw [aX,withDensity_apply _ measurableSet_Icc,
   Measure.restrict_restrict measurableSet_Icc,
   Set.inter_eq_left.mpr (Set.Icc_subset_Icc hx.1 le_rfl)]
  exact setLIntegral_congr Ioo_ae_eq_Icc.symm
 rw [Qm,Qo]
 let K:ℝ×ℝ->ℝ≥0∞:=fun p=>
  if x<p.1∧p.1<p.2∧p.2<1 then
   ENNReal.ofReal (1/(4*Real.pi*p.2^((3:ℝ)/2)*Real.sqrt (p.1*(p.2-p.1))))
  else 0
 have Ce:Measurable K:=by
  let S:Set (ℝ×ℝ):=
   {p | x<p.1}∩({p | p.1<p.2}∩{p | p.2<1})
  have hS:MeasurableSet S:=
   (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_fst measurable_snd).inter
     (measurableSet_lt measurable_snd measurable_const))
  have hf:Measurable fun p:ℝ×ℝ=>
    ENNReal.ofReal (1/(4*Real.pi*p.2^((3:ℝ)/2)*Real.sqrt (p.1*(p.2-p.1)))):=by
   refine ENNReal.measurable_ofReal.comp ?_
   refine measurable_const.div (Measurable.mul ?_ ?_)
   ·exact measurable_const.mul (measurable_snd.pow_const _)
   ·exact Real.continuous_sqrt.measurable.comp
     (measurable_fst.mul (measurable_snd.sub measurable_fst))
  have heq:K=S.indicator (fun p:ℝ×ℝ=>
    ENNReal.ofReal (1/(4*Real.pi*p.2^((3:ℝ)/2)*Real.sqrt (p.1*(p.2-p.1))))):=by
   ext ⟨t,a⟩;simp [K,S,Set.indicator]
  rw [heq];exact hf.indicator hS
 have Gl:(∫⁻ a,∫⁻ t,K (t,a) ∂volume ∂volume)=∫⁻ t,∫⁻ a,K (t,a) ∂volume ∂volume:=by
  rw [← lintegral_prod_symm K Ce.aemeasurable,lintegral_prod K Ce.aemeasurable]
 have I1:(∫⁻ a,∫⁻ t,K (t,a) ∂volume ∂volume)=
   ∫⁻ a in Set.Ioo x 1,
    ENNReal.ofReal (((Real.pi-Real.arccos (1-2*x/a))/Real.pi)*w a):=by
  rw [← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun a=> ?_
  by_cases ha:a∈Set.Ioo x 1
  ·rw [Set.indicator_of_mem ha]
   have aw:0<a:=lt_trans gA ha.1;have rE:(fun t=>K (t,a))=
     (Set.Ioo x a).indicator (fun t=>
      ENNReal.ofReal (w a/Real.pi)*ENNReal.ofReal (1/Real.sqrt (t *(a-t)))):=by
    ext t
    by_cases ht:t∈Set.Ioo x a
    ·rw [Set.indicator_of_mem ht]
     simp only [K,ht.1,ht.2,ha.2,and_self,↓reduceIte];rw [← ENNReal.ofReal_mul (by dsimp [w];positivity)];congr 1;dsimp [w];ring
    ·rw [Set.indicator_of_notMem ht]
     simp only [K,Set.mem_Ioo,not_and_or] at ht ⊢;split_ifs with h
     ·rcases ht with h1 | h2
      ·exact absurd h.1 h1
      ·exact absurd h.2.1 h2
     ·rfl
   have I2:Measurable (fun t=>ENNReal.ofReal (1/Real.sqrt (t *(a-t)))):=
    ENNReal.measurable_ofReal.comp
     (measurable_const.div (Real.continuous_sqrt.measurable.comp
      (measurable_id.mul (measurable_const.sub measurable_id))))
   rw [rE,lintegral_indicator measurableSet_Ioo,lintegral_const_mul _ I2,
    jj gA ha.1,<-ENNReal.ofReal_mul (by dsimp [w];positivity)]
   congr 1;ring
  ·rw [Set.indicator_of_notMem ha]
   have hzero:∀ t,K (t,a)=0:=by
    intro t;simp only [K,ite_eq_right_iff];rintro ⟨h1,h2,h3⟩;exact absurd ⟨lt_trans h1 h2,h3⟩ ha
   simp [hzero]
 have I3:(∫⁻ t,∫⁻ a,K (t,a) ∂volume ∂volume)=
   ∫⁻ t in Set.Ioo x 1,ENNReal.ofReal (nI t):=by
  rw [← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun t=> ?_
  by_cases ht:t∈Set.Ioo x 1
  ·rw [Set.indicator_of_mem ht]
   have cN:0<t:=lt_trans gA ht.1;have rE:(fun a=>K (t,a))=
     (Set.Ioo t 1).indicator (fun a=>
      ENNReal.ofReal (1/(4*Real.pi*Real.sqrt t))*
       ENNReal.ofReal (1/(a^((3:ℝ)/2)*Real.sqrt (a-t)))):=by
    ext a
    by_cases ha:a∈Set.Ioo t 1
    ·rw [Set.indicator_of_mem ha]
     simp only [K,ht.1,ha.1,ha.2,and_self,↓reduceIte];rw [← ENNReal.ofReal_mul (by positivity)];congr 1;rw [Real.sqrt_mul cN.le];ring
    ·rw [Set.indicator_of_notMem ha]
     simp only [K,Set.mem_Ioo,not_and_or] at ha ⊢;split_ifs with h
     ·rcases ha with h1 | h2
      ·exact absurd h.2.1 h1
      ·exact absurd h.2.2 h2
     ·rfl
   have BH:
     ∫⁻ a in Set.Ioo t 1,ENNReal.ofReal (1/(a^((3:ℝ)/2)*Real.sqrt (a-t)))=
     ∫⁻ a in Set.Ioc t 1,ENNReal.ofReal (1/(a^((3:ℝ)/2)*Real.sqrt (a-t))):=
    setLIntegral_congr Ioo_ae_eq_Ioc
   have I4:Measurable (fun a=>ENNReal.ofReal (1/(a^((3:ℝ)/2)*Real.sqrt (a-t)))):=
    ENNReal.measurable_ofReal.comp
     (measurable_const.div ((measurable_id.pow_const _).mul
      (Real.continuous_sqrt.measurable.comp (measurable_id.sub measurable_const))))
   rw [rE,lintegral_indicator measurableSet_Ioo,lintegral_const_mul _ I4,
    BH,iu cN ht.2,<-ENNReal.ofReal_mul (by positivity)]
   congr 1;dsimp [nI];have hpow:t^((3:ℝ)/2)=t *Real.sqrt t:=by
    rw [show ((3:ℝ)/2)=1+1/2 by norm_num,Real.rpow_add cN,Real.rpow_one,
     Real.sqrt_eq_rpow]
   rw [hpow];have SZ:Real.sqrt t≠0:=(Real.sqrt_pos.mpr cN).ne';field_simp [Real.pi_ne_zero,cN.ne',SZ];ring
  ·rw [Set.indicator_of_notMem ht]
   have hzero:∀ a,K (t,a)=0:=by
    intro a;simp only [K,ite_eq_right_iff];rintro ⟨h1,h2,h3⟩;exact absurd ⟨h1,lt_trans h2 h3⟩ ht
   simp [hzero]
 rw [← I1,Gl,I3]
lemma nx {x:ℝ} (hx:x∈Set.Icc (1/4:ℝ) 1):
  μ {x}=0:=by
 have gA:0<x:=by linarith [hx.1]
 rw [μ,Measure.map_apply aS.measurable (measurableSet_singleton x),
  Measure.prod_apply ((measurableSet_singleton x).preimage aS.measurable)]
 have hzero:∀ᵐ a ∂kz,aG (Prod.mk a ⁻¹' (Φ ⁻¹' {x}))=0:=by
  have cZ:∀ᵐ a ∂kz,a∈Set.Icc (1/4:ℝ) 1:=by rw [ae_iff];exact bk
  filter_upwards [cZ] with a ha
  have aw:0<a:=by linarith [ha.1]
  by_cases w2:x≤a
  ·have hu:1-2*x/a∈Set.Icc (-1:ℝ) 1:=by
    have h1:0≤2*x/a:=by positivity
    have h2:2*x/a≤2:=by rw [div_le_iff₀ aw];linarith
    exact ⟨by linarith,by linarith⟩
   have eE:(Prod.mk a ⁻¹' (Φ ⁻¹' {x}))∩Set.Icc (0:ℝ) Real.pi⊆
     {Real.arccos (1-2*x/a)}:=by
    rintro θ ⟨Cf,kH⟩
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Φ] at Cf ⊢
    have uX:Real.cos θ=1-2*x/a:=by
     have:a*(1-Real.cos θ)=2*x:=by linarith
     field_simp [aw.ne'];linarith
    rw [← uX,Real.arccos_cos kH.1 kH.2]
   have C8:aG {Real.arccos (1-2*x/a)}=0:=by
    rw [aG,withDensity_apply _ (measurableSet_singleton _),
     Measure.restrict_restrict (measurableSet_singleton _)]
    exact setLIntegral_measure_zero _ _ (measure_mono_null Set.inter_subset_left Real.volume_singleton)
   have Ay:aG (Prod.mk a ⁻¹' (Φ ⁻¹' {x}))≤aG {Real.arccos (1-2*x/a)}:=by
    calc
       aG (Prod.mk a ⁻¹' (Φ ⁻¹' {x}))
      ≤aG (((Prod.mk a ⁻¹' (Φ ⁻¹' {x}))∩Set.Icc (0:ℝ) Real.pi)∪
         (Set.Icc (0:ℝ) Real.pi)ᶜ):=
        measure_mono (fun θ kH=>by
         by_cases h:θ∈Set.Icc (0:ℝ) Real.pi
         ·exact Or.inl ⟨kH,h⟩
         ·exact Or.inr h)
     _≤aG ((Prod.mk a ⁻¹' (Φ ⁻¹' {x}))∩Set.Icc (0:ℝ) Real.pi)+
         aG (Set.Icc (0:ℝ) Real.pi)ᶜ :=measure_union_le _ _
     _≤aG {Real.arccos (1-2*x/a)}+0:=by
        rw [bC];exact add_le_add (measure_mono eE) le_rfl
     _=aG {Real.arccos (1-2*x/a)}:=add_zero _
   exact le_antisymm (Ay.trans C8.le) zero_le
  ·have bo:Prod.mk a ⁻¹' (Φ ⁻¹' {x})=∅:=by
    ext θ;simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_empty_iff_false,iff_false];intro Cf;have hle:Φ (a,θ)≤a:=by
     dsimp [Φ];nlinarith [Real.neg_one_le_cos θ,Real.cos_le_one θ,ha.1]
    linarith
   rw [bo,measure_empty]
 rw [lintegral_congr_ae hzero,lintegral_zero]
lemma mJ:μ.restrict (Set.Icc (1/4:ℝ) 1)=aX:=by
 have MP:IsFiniteMeasure aX:=by
  refine ⟨?_⟩;rw [aX,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ];have hint:IntegrableOn nI (Set.Icc (1/4:ℝ) 1) volume:=
   mI.integrableOn_compact isCompact_Icc
  have qX:0≤ᵐ[volume.restrict (Set.Icc (1/4:ℝ) 1)] nI:=by
   filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
   dsimp [nI];have cN:0<t:=by linarith [ht.1]
   positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hint qX];exact ENNReal.ofReal_lt_top
 have I5:∀ u v:ℝ,u<v→
   (μ.restrict (Set.Icc (1/4:ℝ) 1)) (Set.Ioc u v)=aX (Set.Ioc u v):=by
  intro u v s4
  have EA:aX (Set.Icc (1/4:ℝ) 1)ᶜ =0:=by
   rw [aX,withDensity_apply _ measurableSet_Icc.compl,
    Measure.restrict_restrict measurableSet_Icc.compl,Set.compl_inter_self,
    Measure.restrict_empty,lintegral_zero_measure]
  have Af:aX (Set.Ioc u v)=aX (Set.Ioc u v∩Set.Icc (1/4:ℝ) 1):=by
   have h1:=measure_inter_add_sdiff (μ:=aX) (Set.Ioc u v)
    (t:=Set.Icc (1/4:ℝ) 1) measurableSet_Icc
   have cY:aX (Set.Ioc u v \ Set.Icc (1/4:ℝ) 1)=0:=
    measure_mono_null (fun x hx=>hx.2) EA
   rw [cY,add_zero] at h1;exact h1.symm
  rw [Measure.restrict_apply measurableSet_Ioc,Af]
  by_cases hle:v≤1/4∨1≤u
  ·rcases hle with hv | hu
   ·have eE:Set.Ioc u v∩Set.Icc (1/4:ℝ) 1⊆{(1/4:ℝ)}:=by
     rintro x ⟨⟨_,OL⟩,⟨Hy,_⟩⟩;simp only [Set.mem_singleton_iff];linarith
    have h1:μ (Set.Ioc u v∩Set.Icc (1/4:ℝ) 1)=0:=
     measure_mono_null eE (nx ⟨le_rfl,by norm_num⟩)
    have h2:aX (Set.Ioc u v∩Set.Icc (1/4:ℝ) 1)=0:=by
     refine measure_mono_null eE ?_;rw [aX,withDensity_apply _ (measurableSet_singleton _),
      Measure.restrict_restrict (measurableSet_singleton _)]
     exact setLIntegral_measure_zero _ _ (measure_mono_null Set.inter_subset_left Real.volume_singleton)
    rw [h1,h2]
   ·have bo:Set.Ioc u v∩Set.Icc (1/4:ℝ) 1=∅:=by
     ext x;simp only [Set.mem_inter_iff,Set.mem_Ioc,Set.mem_Icc,Set.mem_empty_iff_false,
      iff_false];intro h;linarith
    rw [bo,measure_empty,measure_empty]
  ·push Not at hle
   rcases hle with ⟨HR,z1⟩
   let a:=max u (1/4:ℝ);let b:=min v 1;have Az:a∈Set.Icc (1/4:ℝ) 1:=⟨le_max_right _ _,max_le z1.le (by norm_num)⟩;have lA:b∈Set.Icc (1/4:ℝ) 1:=⟨le_min HR.le (by norm_num),min_le_right _ _⟩;have hab:a≤b:=max_le (le_min s4.le z1.le) (le_min HR.le (by norm_num));have I6:Set.Ioc u v∩Set.Icc (1/4:ℝ) 1=
     if u<1/4 then Set.Icc a b else Set.Ioc a b:=by
    split_ifs with VY
    ·ext x;simp only [Set.mem_inter_iff,Set.mem_Ioc,Set.mem_Icc,a,b,max_le_iff,
      le_min_iff]
     constructor
     ·rintro ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩;exact ⟨⟨by linarith,h3⟩,⟨h2,h4⟩⟩
     ·rintro ⟨⟨_,h3⟩,⟨h2,h4⟩⟩;exact ⟨⟨by linarith,h2⟩,⟨h3,h4⟩⟩
    ·ext x;simp only [Set.mem_inter_iff,Set.mem_Ioc,Set.mem_Icc,a,b,max_lt_iff,
      le_min_iff]
     constructor
     ·rintro ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩;exact ⟨⟨h1,by linarith⟩,⟨h2,h4⟩⟩
     ·rintro ⟨⟨h1,h3⟩,⟨h2,h4⟩⟩;exact ⟨⟨h1,h2⟩,⟨h3.le,h4⟩⟩
   have Cg:∀ (M:Measure ℝ) [IsFiniteMeasure M],
     (∀ y∈Set.Icc (1/4:ℝ) 1,M {y}=0)→
     M (Set.Ico a b)+M (Set.Icc b 1)=M (Set.Icc a 1):=by
    intro M _ _
    have fh:Disjoint (Set.Ico a b) (Set.Icc b 1):=
     Set.disjoint_left.mpr fun x h1 h2=>not_lt_of_ge h2.1 h1.2
    have bO:Set.Ico a b∪Set.Icc b 1=Set.Icc a 1:=
     Set.Ico_union_Icc_eq_Icc hab lA.2
    rw [← measure_union fh measurableSet_Icc,bO]
   have uZ:∀ y∈Set.Icc (1/4:ℝ) 1,aX {y}=0:=by
    intro y _;rw [aX,withDensity_apply _ (measurableSet_singleton _),
     Measure.restrict_restrict (measurableSet_singleton _)]
    exact setLIntegral_measure_zero _ _ (measure_mono_null Set.inter_subset_left Real.volume_singleton)
   have KM:μ (Set.Ico a b)=aX (Set.Ico a b):=by
    have h1:=Cg μ (fun y hy=>nx hy);have h2:=Cg aX uZ;rw [rD Az,rD lA] at h1;exact (ENNReal.add_left_inj (measure_ne_top aX _)).mp (h1.trans h2.symm)
   have jN:∀ (M:Measure ℝ),M {b}=0->M (Set.Icc a b)=M (Set.Ico a b):=by
    intro M Ar;have bO:Set.Ico a b∪{b}=Set.Icc a b:=Set.Ico_union_right hab;have fh:Disjoint (Set.Ico a b) {b}:=
     Set.disjoint_singleton_right.mpr fun h=>lt_irrefl b h.2
    rw [← bO,measure_union fh (measurableSet_singleton b),Ar,add_zero]
   have s5:∀ (M:Measure ℝ),M {a}=0->M {b}=0->M (Set.Ioc a b)=M (Set.Ico a b):=by
    intro M EB Ar;have h1:M (Set.Icc a b)=M (Set.Ico a b):=jN M Ar;have bO:{a}∪Set.Ioc a b=Set.Icc a b:=by
     ext z;simp only [Set.mem_union,Set.mem_singleton_iff,Set.mem_Ioc,Set.mem_Icc];constructor
     ·rintro (rfl | ⟨h1,h2⟩)
      ·exact ⟨le_rfl,hab⟩
      ·exact ⟨h1.le,h2⟩
     ·rintro ⟨h1,h2⟩
      rcases eq_or_lt_of_le h1 with rfl | bw
      ·exact Or.inl rfl
      ·exact Or.inr ⟨bw,h2⟩
    have fh:Disjoint ({a}:Set ℝ) (Set.Ioc a b):=
     Set.disjoint_singleton_left.mpr fun h=>lt_irrefl a h.1
    rw [← bO,measure_union fh measurableSet_Ioc,EB,zero_add] at h1;exact h1
   rw [I6];split_ifs
   ·rw [jN μ (nx lA),jN aX (uZ b lA),KM]
   ·rw [s5 μ (nx Az) (nx lA),
     s5 aX (uZ a Az) (uZ b lA),KM]
 exact Measure.ext_of_Ioc (μ.restrict (Set.Icc (1/4:ℝ) 1)) aX I5
lemma sJ (f:ℝ->ℝ) (SW:Continuous f):
  ∫ t in Set.Icc (1/4:ℝ) 1,f t ∂μ=
   ∫ t in (1/4:ℝ)..1,f t *(Real.sqrt (1-t)/(2*Real.pi*t^((3:ℝ)/2))):=by
 rw [mJ,aX,
  integral_withDensity_eq_integral_toReal_smul rC.ennreal_ofReal
   (ae_of_all _ fun _=>ENNReal.ofReal_lt_top),
  MeasureTheory.integral_Icc_eq_integral_Ioc,<-intervalIntegral.integral_of_le (by norm_num)]
 refine intervalIntegral.integral_congr_ae ?_
 filter_upwards with t ht
 rw [Set.uIoc_of_le (by norm_num:(1/4:ℝ)≤1)] at ht
 have cN:0<t:=by linarith [ht.1]
 have qX:0≤nI t:=by dsimp [nI];positivity
 rw [ENNReal.toReal_ofReal qX,smul_eq_mul,mul_comm]
 rfl
lemma e4:
  IntervalIntegrable (fun u=>Real.log (Real.sin u)) volume 0 (Real.pi/2):=by
 rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)]
 have FZ:IntegrableOn (fun u:ℝ=> |Real.log (2/Real.pi)| +2*u^(-(1/2:ℝ)))
   (Set.Ioo (0:ℝ) (Real.pi/2)) volume:=by
  refine IntegrableOn.add (integrableOn_const (by rw [Real.volume_Ioo];exact ENNReal.ofReal_lt_top.ne)) ?_
  have hr:=intervalIntegral.intervalIntegrable_rpow' (r:=-(1/2:ℝ)) (a:=0) (b:=Real.pi/2)
   (by norm_num)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)] at hr
  exact hr.const_mul 2
 refine FZ.mono' (Real.measurable_log.comp Real.continuous_sin.measurable).aestronglyMeasurable ?_
 filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
 have vw:0<u:=hu.1
 have Gm:0<Real.sin u:=Real.sin_pos_of_pos_of_lt_pi vw (by linarith [hu.2,Real.pi_pos])
 have Gn:Real.sin u≤1:=Real.sin_le_one u
 have I7:2/Real.pi*u≤Real.sin u:=Real.mul_le_sin vw.le hu.2.le
 have Gp:Real.log (Real.sin u)≤0:=Real.log_nonpos Gm.le Gn
 have RQ:Real.log (2/Real.pi)+Real.log u≤Real.log (Real.sin u):=by
  rw [← Real.log_mul (by positivity) vw.ne'];exact Real.log_le_log (by positivity) I7
 have MQ:-Real.log u≤2*u^(-(1/2:ℝ)):=by
  by_cases S0:u≤1
  ·have h1:-Real.log u=2*Real.log (u^(-(1/2:ℝ))):=by
    rw [Real.log_rpow vw];ring
   have h2:Real.log (u^(-(1/2:ℝ)))≤u^(-(1/2:ℝ)):=
    le_trans (Real.log_le_sub_one_of_pos (by positivity)) (by linarith)
   linarith
  ·have Qp:0≤Real.log u:=Real.log_nonneg (le_of_not_ge S0)
   have qX:0≤2*u^(-(1/2:ℝ)):=by positivity
   linarith
 rw [Real.norm_eq_abs,abs_of_nonpos Gp]
 linarith [neg_abs_le (Real.log (2/Real.pi))]
lemma iQ:
  ∫ u in (0:ℝ)..(Real.pi/2),Real.log (Real.sin u)=-(Real.pi/2)*Real.log 2:=by
 set I:=∫ u in (0:ℝ)..(Real.pi/2),Real.log (Real.sin u)
 have uX:∫ u in (0:ℝ)..(Real.pi/2),Real.log (Real.cos u)=I:=by
  have eE:=intervalIntegral.integral_comp_sub_left (fun u=>Real.log (Real.sin u)) (Real.pi/2)
   (a:=0) (b:=Real.pi/2)
  simp only [sub_zero,sub_self,Real.sin_pi_div_two_sub] at eE;exact eE
 have mL:IntervalIntegrable (fun u=>Real.log (Real.cos u)) volume 0 (Real.pi/2):=by
  have h:=(e4.comp_sub_left (Real.pi/2)).symm;simpa only [sub_zero,sub_self,Real.sin_pi_div_two_sub] using h
 have tk:2*I=∫ u in (0:ℝ)..(Real.pi/2),(Real.log (Real.sin u)+Real.log (Real.cos u)):=by
  rw [intervalIntegral.integral_add e4 mL,uX];ring
 have RR:∫ u in (0:ℝ)..(Real.pi/2),(Real.log (Real.sin u)+Real.log (Real.cos u))=
   (∫ u in (0:ℝ)..(Real.pi/2),Real.log (Real.sin (2*u)))-(Real.pi/2)*Real.log 2:=by
  have cZ:∀ᵐ u ∂volume,u∈Set.uIoc (0:ℝ) (Real.pi/2)→
    Real.log (Real.sin u)+Real.log (Real.cos u)=Real.log (Real.sin (2*u))-Real.log 2:=by
   have h7:∀ᵐ u ∂volume,u≠Real.pi/2:=by
    rw [ae_iff];simp
   filter_upwards [h7] with u Qr hu
   rw [Set.uIoc_of_le (by positivity)] at hu
   have z1:u<Real.pi/2:=lt_of_le_of_ne hu.2 Qr
   have hs:0<Real.sin u:=Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [Real.pi_pos])
   have hc:0<Real.cos u:=Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos,hu.1],z1⟩
   rw [← Real.log_mul hs.ne' hc.ne',
    show Real.sin u*Real.cos u=Real.sin (2*u)/2 by rw [Real.sin_two_mul];ring,
    Real.log_div (by rw [Real.sin_two_mul];positivity) (by norm_num)]
  rw [intervalIntegral.integral_congr_ae cZ]
  have C9:IntervalIntegrable (fun u=>Real.log (Real.sin (2*u))) volume 0 (Real.pi/2):=by
   have heq:(fun u=>Real.log (Real.sin (2*u)))=ᵐ[volume.restrict (Set.uIoc 0 (Real.pi/2))]
     (fun u=>(Real.log (Real.sin u)+Real.log (Real.cos u))+Real.log 2):=by
    change ∀ᵐ u ∂volume.restrict (Set.uIoc 0 (Real.pi/2)),_
    rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [cZ] with u hu k5
    linarith [hu k5]
   exact ((e4.add mL).add intervalIntegrable_const).congr_ae heq.symm
  rw [intervalIntegral.integral_sub C9 intervalIntegrable_const,intervalIntegral.integral_const,
   sub_zero,smul_eq_mul]
 have uC:∫ v in (0:ℝ)..Real.pi,Real.log (Real.sin v)=2*I:=by
  have Gq:∫ v in (Real.pi/2)..Real.pi,Real.log (Real.sin v)=I:=by
   have eE:=intervalIntegral.integral_comp_sub_left (fun v=>Real.log (Real.sin v)) Real.pi
    (a:=Real.pi/2) (b:=Real.pi)
   simp only [sub_self,show Real.pi-Real.pi/2=Real.pi/2 by ring,Real.sin_pi_sub] at eE;exact eE
  have mM:IntervalIntegrable (fun v=>Real.log (Real.sin v)) volume (Real.pi/2) Real.pi:=by
   have h:=(e4.comp_sub_left Real.pi).symm;simpa only [sub_zero,show Real.pi-Real.pi/2=Real.pi/2 by ring,Real.sin_pi_sub] using h
  rw [← intervalIntegral.integral_add_adjacent_intervals e4 mM,Gq];ring
 have hcomp:∫ u in (0:ℝ)..(Real.pi/2),Real.log (Real.sin (2*u))=I:=by
  have h:=intervalIntegral.integral_comp_mul_left (fun v=>Real.log (Real.sin v))
   (a:=0) (b:=Real.pi/2) (c:=2) (by norm_num)
  simp only [mul_zero,show 2*(Real.pi/2)=Real.pi by ring,smul_eq_mul] at h;rw [h,uC];ring
 linarith
lemma nk (a b:ℝ):
  IntervalIntegrable (fun u=>Real.log |Real.sin u|) volume a b:=by
 have Qs:IntervalIntegrable (fun u=>Real.log |Real.sin u|) volume 0 Real.pi:=by
  have h1:IntervalIntegrable (fun u=>Real.log |Real.sin u|) volume 0 (Real.pi/2):=by
   refine e4.congr_ae ?_;change ∀ᵐ u ∂volume.restrict (Set.uIoc 0 (Real.pi/2)),_;rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc];filter_upwards with u hu
   rw [Set.uIoc_of_le (by positivity)] at hu;rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hu.1.le (by linarith [hu.2,Real.pi_pos]))]
  have h2:IntervalIntegrable (fun u=>Real.log |Real.sin u|) volume (Real.pi/2) Real.pi:=by
   have h:=(h1.comp_sub_left Real.pi).symm;simpa only [sub_zero,show Real.pi-Real.pi/2=Real.pi/2 by ring,Real.sin_pi_sub] using h
  exact h1.trans h2
 have uz:Function.Periodic (fun u=>Real.log |Real.sin u|) Real.pi:=by
  intro u;simp [Real.sin_add_pi]
 have KN:∀ k:ℤ,IntervalIntegrable (fun u=>Real.log |Real.sin u|) volume
   ((k:ℝ)*Real.pi) (((k+1:ℤ):ℝ)*Real.pi):=by
  intro k
  have h:=Qs.comp_sub_right ((k:ℝ)*Real.pi)
  have eE:(fun u=>Real.log |Real.sin (u-(k:ℝ)*Real.pi)|)=
    (fun u=>Real.log |Real.sin u|):=by
   ext u
   have hp:=uz.int_mul (-k) u
   simpa [sub_eq_add_neg,add_comm] using hp
  rw [eE] at h
  simpa [add_mul,one_mul,add_comm] using h
 have hbound:∀ m n:ℤ,m≤n→
   IntervalIntegrable (fun u=>Real.log |Real.sin u|) volume
    ((m:ℝ)*Real.pi) ((n:ℝ)*Real.pi):=by
  intro m n jA
  obtain ⟨d,rfl⟩:=Int.exists_add_of_le jA
  induction d with
  | zero=>simp
  | succ k ih=>
   have nS:=KN (m+(k:ℤ))
   have Gr:((m+((k+1:ℕ):ℤ):ℤ):ℝ)*Real.pi=
     (((m+(k:ℤ))+1:ℤ):ℝ)*Real.pi:=by push_cast;ring
   rw [Gr]
   exact (ih (by omega)).trans nS
 let m:ℤ:=⌊min a b/Real.pi⌋
 let n:ℤ:=⌈max a b/Real.pi⌉
 have jA:m≤n:=by
  have hm:(m:ℝ)≤ min a b/Real.pi:=Int.floor_le _;have hn:max a b/Real.pi≤(n:ℝ):=Int.le_ceil _;have hle:min a b/Real.pi≤ max a b/Real.pi:=
   div_le_div_of_nonneg_right (min_le_max) Real.pi_pos.le
  exact_mod_cast (hm.trans (hle.trans hn))
 have zY:(m:ℝ)*Real.pi≤ min a b:=
  (le_div_iff₀ Real.pi_pos).mp (Int.floor_le _)
 have HS:max a b≤(n:ℝ)*Real.pi:=
  (div_le_iff₀ Real.pi_pos).mp (Int.le_ceil _)
 have EC:(m:ℝ)*Real.pi≤(n:ℝ)*Real.pi:=
  mul_le_mul_of_nonneg_right (by exact_mod_cast jA) Real.pi_pos.le
 refine (hbound m n jA).mono_set (Set.uIcc_subset_uIcc ?_ ?_)
 ·rw [Set.uIcc_of_le EC]
  exact ⟨le_trans zY (min_le_left _ _),le_trans (le_max_left _ _) HS⟩
 ·rw [Set.uIcc_of_le EC]
  exact ⟨le_trans zY (min_le_right _ _),le_trans (le_max_right _ _) HS⟩
lemma jk:
  ∫ u in (0:ℝ)..Real.pi,Real.log |Real.sin u| =-Real.pi*Real.log 2:=by
 have cZ:∀ᵐ u ∂volume,u∈Set.uIoc (0:ℝ) Real.pi→
   Real.log |Real.sin u| =Real.log (Real.sin u):=by
  filter_upwards with u hu
  rw [Set.uIoc_of_le Real.pi_pos.le] at hu
  rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hu.1.le hu.2)]
 rw [intervalIntegral.integral_congr_ae cZ]
 have Gq:∫ v in (Real.pi/2)..Real.pi,Real.log (Real.sin v)=
   ∫ u in (0:ℝ)..(Real.pi/2),Real.log (Real.sin u):=by
  have eE:=intervalIntegral.integral_comp_sub_left (fun v=>Real.log (Real.sin v)) Real.pi
   (a:=Real.pi/2) (b:=Real.pi)
  simp only [sub_self,show Real.pi-Real.pi/2=Real.pi/2 by ring,Real.sin_pi_sub] at eE
  exact eE
 have mM:IntervalIntegrable (fun v=>Real.log (Real.sin v)) volume (Real.pi/2) Real.pi:=by
  have h:=(e4.comp_sub_left Real.pi).symm;simpa only [sub_zero,show Real.pi-Real.pi/2=Real.pi/2 by ring,Real.sin_pi_sub] using h
 rw [← intervalIntegral.integral_add_adjacent_intervals e4 mM,
  Gq,iQ]
 ring
lemma bh (φ:ℝ):
  IntervalIntegrable (fun θ=>Real.log |Real.sin ((θ+φ)/2)|) volume 0 Real.pi∧
  IntervalIntegrable (fun θ=>Real.log |Real.sin ((θ-φ)/2)|) volume 0 Real.pi:=by
 constructor
 ·have h:=IntervalIntegrable.comp_mul_left (nk (φ/2) ((Real.pi+φ)/2))
   (c:=(1/2:ℝ))
  have h2:=IntervalIntegrable.comp_add_right h φ;have heq:(fun θ=>Real.log |Real.sin ((1/2:ℝ)*(θ+φ))|)=
    (fun θ=>Real.log |Real.sin ((θ+φ)/2)|):=by ext θ;congr 2;ring
  have Ax:(φ/2)/(1/2:ℝ)-φ=0:=by ring
  have KO:((Real.pi+φ)/2)/(1/2:ℝ)-φ=Real.pi:=by ring
  rwa [heq,Ax,KO] at h2
 ·have h:=IntervalIntegrable.comp_mul_left (nk ((-φ)/2) ((Real.pi-φ)/2))
   (c:=(1/2:ℝ))
  have h2:=IntervalIntegrable.comp_sub_right h φ;have heq:(fun θ=>Real.log |Real.sin ((1/2:ℝ)*(θ-φ))|)=
    (fun θ=>Real.log |Real.sin ((θ-φ)/2)|):=by ext θ;congr 2;ring
  have Ax:((-φ)/2)/(1/2:ℝ)+φ=0:=by ring
  have KO:((Real.pi-φ)/2)/(1/2:ℝ)+φ=Real.pi:=by ring
  rwa [heq,Ax,KO] at h2
lemma fX (φ:ℝ):
  ∫ θ in (0:ℝ)..Real.pi,Real.log |Real.cos φ-Real.cos θ| =-Real.pi*Real.log 2:=by
 obtain ⟨h1,h2⟩:=bh φ
 have cZ:∀ᵐ θ ∂volume,θ∈Set.uIoc (0:ℝ) Real.pi→
   Real.log |Real.cos φ-Real.cos θ| =
    Real.log 2+Real.log |Real.sin ((θ+φ)/2)| +Real.log |Real.sin ((θ-φ)/2)| :=by
  have jL:(volume {θ:ℝ | Real.sin ((θ+φ)/2)=0∨Real.sin ((θ-φ)/2)=0})=0:=by
   have xB:({θ:ℝ | Real.sin ((θ+φ)/2)=0}).Countable:=by
    have eE:{θ:ℝ | Real.sin ((θ+φ)/2)=0}⊆Set.range (fun k:ℤ=>2*(k:ℝ)*Real.pi-φ):=by
     intro θ kH;rw [Set.mem_ofPred_eq,Real.sin_eq_zero_iff] at kH;obtain ⟨k,hk⟩:=kH;exact ⟨k,by linarith⟩
    exact (Set.countable_range _).mono eE
   have vx:({θ:ℝ | Real.sin ((θ-φ)/2)=0}).Countable:=by
    have eE:{θ:ℝ | Real.sin ((θ-φ)/2)=0}⊆Set.range (fun k:ℤ=>2*(k:ℝ)*Real.pi+φ):=by
     intro θ kH;rw [Set.mem_ofPred_eq,Real.sin_eq_zero_iff] at kH;obtain ⟨k,hk⟩:=kH;exact ⟨k,by linarith⟩
    exact (Set.countable_range _).mono eE
   exact (xB.union vx).measure_zero volume
  have h7:∀ᵐ θ ∂volume,Real.sin ((θ+φ)/2)≠0∧Real.sin ((θ-φ)/2)≠0:=by
   rw [ae_iff];have tG:{θ:ℝ | ¬ (Real.sin ((θ+φ)/2)≠0∧Real.sin ((θ-φ)/2)≠0)}=
     {θ:ℝ | Real.sin ((θ+φ)/2)=0∨Real.sin ((θ-φ)/2)=0}:=by
    ext θ;simp only [Set.mem_ofPred_eq,not_and_or,not_not]
   rw [tG];exact jL
  filter_upwards [h7] with θ ⟨pC,lu⟩ _
  have sB:Real.cos φ-Real.cos θ=2*Real.sin ((θ+φ)/2)*Real.sin ((θ-φ)/2):=by
   have h:=Real.cos_sub_cos φ θ;have kj:Real.sin ((φ-θ)/2)=-Real.sin ((θ-φ)/2):=by
    rw [← Real.sin_neg];congr 1;ring
   have vy:(φ+θ)/2=(θ+φ)/2:=by ring
   rw [h,vy,kj];ring
  rw [sB,abs_mul,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2),
   Real.log_mul (by positivity) (abs_ne_zero.mpr lu),
   Real.log_mul (by norm_num) (abs_ne_zero.mpr pC)]
 rw [intervalIntegral.integral_congr_ae cZ,
  intervalIntegral.integral_add (intervalIntegrable_const.add h1) h2,
  intervalIntegral.integral_add intervalIntegrable_const h1,
  intervalIntegral.integral_const,sub_zero,smul_eq_mul]
 have Nl:∫ θ in (0:ℝ)..Real.pi,Real.log |Real.sin ((θ+φ)/2)| =
   2*∫ u in (φ/2)..((Real.pi+φ)/2),Real.log |Real.sin u| :=by
  have hcomp:=intervalIntegral.integral_comp_mul_left (fun u=>Real.log |Real.sin u|)
   (a:=φ) (b:=Real.pi+φ) (c:=(1/2:ℝ)) (by norm_num)
  have c4:=intervalIntegral.integral_comp_add_right
   (fun θ=>Real.log |Real.sin ((1/2:ℝ)*θ)|) φ (a:=0) (b:=Real.pi)
  simp only [zero_add] at c4
  have heq:(fun θ=>Real.log |Real.sin ((θ+φ)/2)|)=
    (fun θ=>Real.log |Real.sin ((1/2:ℝ)*(θ+φ))|):=by ext θ;congr 2;ring
  rw [heq,c4,hcomp]
  simp only [one_div,inv_inv,smul_eq_mul,inv_mul_eq_div]
 have C9:∫ θ in (0:ℝ)..Real.pi,Real.log |Real.sin ((θ-φ)/2)| =
   2*∫ u in ((φ-Real.pi)/2)..(φ/2),Real.log |Real.sin u| :=by
  have hcomp:=intervalIntegral.integral_comp_mul_left (fun u=>Real.log |Real.sin u|)
   (a:=-φ) (b:=Real.pi-φ) (c:=(1/2:ℝ)) (by norm_num)
  have c4:=intervalIntegral.integral_comp_sub_right
   (fun θ=>Real.log |Real.sin ((1/2:ℝ)*θ)|) φ (a:=0) (b:=Real.pi)
  simp only [zero_sub] at c4
  have heq:(fun θ=>Real.log |Real.sin ((θ-φ)/2)|)=
    (fun θ=>Real.log |Real.sin ((1/2:ℝ)*(θ-φ))|):=by ext θ;congr 2;ring
  rw [heq,c4,hcomp]
  simp only [one_div,inv_inv,smul_eq_mul,inv_mul_eq_div]
  congr 1
  have oz:=intervalIntegral.integral_comp_neg (fun u=>Real.log |Real.sin u|)
   (a:=(-φ)/2) (b:=(Real.pi-φ)/2)
  have Nm:(fun u=>Real.log |Real.sin (-u)|)=(fun u=>Real.log |Real.sin u|):=by
   ext u;simp [Real.sin_neg]
  rw [Nm] at oz
  rw [oz]
  congr 1<;>ring
 rw [Nl,C9,add_assoc,<-mul_add,add_comm (∫ u in (φ/2)..((Real.pi+φ)/2),_),
  intervalIntegral.integral_add_adjacent_intervals
   (nk _ _) (nk _ _)]
 have uz:Function.Periodic (fun u=>Real.log |Real.sin u|) Real.pi:=by
  intro u;simp [Real.sin_add_pi]
 have AA:=uz.intervalIntegral_add_eq ((φ-Real.pi)/2) 0
 rw [zero_add,show (φ-Real.pi)/2+Real.pi=(Real.pi+φ)/2 by ring] at AA
 rw [AA,jk]
 ring
lemma d2 {y a:ℝ} (hy:y∈Set.Icc (0:ℝ) (1/4))
  (ha:a∈Set.Icc (1/4:ℝ) 1):
  ∫ θ,Real.log |y-Φ (a,θ)| ∂aG=Real.log (a/4):=by
 have aw:0<a:=by linarith [ha.1]
 have hu:1-2*y/a∈Set.Icc (-1:ℝ) 1:=by
  have h1:0≤2*y/a:=div_nonneg (by linarith [hy.1]) aw.le;have h2:2*y/a≤2:=by rw [div_le_iff₀ aw];linarith [hy.2,ha.1]
  exact ⟨by linarith,by linarith⟩
 set φ:=Real.arccos (1-2*y/a)
 have Da:y=(a/2)*(1-Real.cos φ):=by
  rw [Real.cos_arccos hu.1 hu.2];field_simp [aw.ne'];ring
 have yv:∀ θ,y-Φ (a,θ)=(a/2)*(Real.cos θ-Real.cos φ):=by
  intro θ;dsimp [Φ];rw [Da];ring
 rw [tC]
 have cZ:∀ᵐ θ ∂volume,θ∈Set.uIoc (0:ℝ) Real.pi→
   Real.log |y-Φ (a,θ)| =Real.log (a/2)+Real.log |Real.cos φ-Real.cos θ| :=by
  have jL:(volume {θ:ℝ | Real.cos φ-Real.cos θ=0})=0:=by
   have Qt:({θ:ℝ | Real.cos φ-Real.cos θ=0}).Countable:=by
    have eE:{θ:ℝ | Real.cos φ-Real.cos θ=0}⊆
      (Set.range (fun k:ℤ=>φ+2*(k:ℝ)*Real.pi))∪
      (Set.range (fun k:ℤ=>-φ+2*(k:ℝ)*Real.pi)):=by
     intro θ kH
     rw [Set.mem_ofPred_eq,sub_eq_zero] at kH
     have h:=Real.cos_eq_cos_iff.mp kH
     rcases h with ⟨k,hk | hk⟩
     ·exact Or.inl ⟨k,by linarith⟩
     ·exact Or.inr ⟨k,by linarith⟩
    exact ((Set.countable_range _).union (Set.countable_range _)).mono eE
   exact Qt.measure_zero volume
  have h7:∀ᵐ θ ∂volume,Real.cos φ-Real.cos θ≠0:=by
   rw [ae_iff];have tG:{θ:ℝ | ¬ Real.cos φ-Real.cos θ≠0}={θ:ℝ | Real.cos φ-Real.cos θ=0}:=by
    ext θ;simp
   rw [tG];exact jL
  filter_upwards [h7] with θ h7 _
  rw [yv θ,abs_mul,abs_of_pos (by positivity:0<a/2),abs_sub_comm,
   Real.log_mul (by positivity) (abs_ne_zero.mpr h7)]
 have mL:IntervalIntegrable (fun θ=>Real.log |Real.cos φ-Real.cos θ|) volume 0 Real.pi:=by
  obtain ⟨h1,h2⟩:=bh φ;have jL:(volume {θ:ℝ | Real.sin ((θ+φ)/2)=0∨Real.sin ((θ-φ)/2)=0})=0:=by
   have xB:({θ:ℝ | Real.sin ((θ+φ)/2)=0}).Countable:=by
    have eE:{θ:ℝ | Real.sin ((θ+φ)/2)=0}⊆Set.range (fun k:ℤ=>2*(k:ℝ)*Real.pi-φ):=by
     intro θ kH;rw [Set.mem_ofPred_eq,Real.sin_eq_zero_iff] at kH;obtain ⟨k,hk⟩:=kH;exact ⟨k,by linarith⟩
    exact (Set.countable_range _).mono eE
   have vx:({θ:ℝ | Real.sin ((θ-φ)/2)=0}).Countable:=by
    have eE:{θ:ℝ | Real.sin ((θ-φ)/2)=0}⊆Set.range (fun k:ℤ=>2*(k:ℝ)*Real.pi+φ):=by
     intro θ kH;rw [Set.mem_ofPred_eq,Real.sin_eq_zero_iff] at kH;obtain ⟨k,hk⟩:=kH;exact ⟨k,by linarith⟩
    exact (Set.countable_range _).mono eE
   exact (xB.union vx).measure_zero volume
  have h7:∀ᵐ θ ∂volume,Real.sin ((θ+φ)/2)≠0∧Real.sin ((θ-φ)/2)≠0:=by
   rw [ae_iff];have tG:{θ:ℝ | ¬ (Real.sin ((θ+φ)/2)≠0∧Real.sin ((θ-φ)/2)≠0)}=
     {θ:ℝ | Real.sin ((θ+φ)/2)=0∨Real.sin ((θ-φ)/2)=0}:=by
    ext θ;simp only [Set.mem_ofPred_eq,not_and_or,not_not]
   rw [tG];exact jL
  refine (((intervalIntegrable_const (c:=Real.log 2)).add h1).add h2).congr_ae ?_;change ∀ᵐ θ ∂volume.restrict (Set.uIoc 0 Real.pi),_;rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc];filter_upwards [h7] with θ ⟨pC,lu⟩ _
  have sB:Real.cos φ-Real.cos θ=2*Real.sin ((θ+φ)/2)*Real.sin ((θ-φ)/2):=by
   have h:=Real.cos_sub_cos φ θ;have kj:Real.sin ((φ-θ)/2)=-Real.sin ((θ-φ)/2):=by
    rw [← Real.sin_neg];congr 1;ring
   have vy:(φ+θ)/2=(θ+φ)/2:=by ring
   rw [h,vy,kj];ring
  rw [sB,abs_mul,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2),
   Real.log_mul (by positivity) (abs_ne_zero.mpr lu),
   Real.log_mul (by norm_num) (abs_ne_zero.mpr pC)]
 rw [intervalIntegral.integral_congr_ae cZ,
  intervalIntegral.integral_add intervalIntegrable_const mL,
  intervalIntegral.integral_const,sub_zero,smul_eq_mul,fX φ]
 have uC:Real.pi≠0:=Real.pi_ne_zero
 have iF:Real.log (a/4)=Real.log (a/2)-Real.log 2:=by
  rw [← Real.log_div (by positivity) (by norm_num)];congr 1;ring
 rw [iF]
 field_simp [uC]
 ring
lemma pN {y:ℝ} (hy:y∈Set.Icc (0:ℝ) (1/4))
  {ε:ℝ} (hε:0<ε):
  ∃ M:ℝ,0<M∧
   ∫ t in Set.Icc (0:ℝ) 1,Real.log (max |y-t| (Real.exp (-M))) ∂μ≤
    1-3*Real.log 2+ε:=by
 let g:ℕ->ℝ×ℝ->ℝ:=fun n p=>Real.log (max |y-Φ p| (Real.exp (-((n:ℝ)+1))))
 let cH:ℝ×ℝ->ℝ:=fun p=>Real.log |y-Φ p|
 have vz:∀ᵐ p ∂(kz.prod aG), |y-Φ p| ≤1:=by
  have cZ:∀ᵐ p ∂(kz.prod aG),p.1∈Set.Icc (1/4:ℝ) 1∧p.2∈Set.Icc (0:ℝ) Real.pi:=by
   have h1:(kz.prod aG) ((Set.Icc (1/4:ℝ) 1)ᶜ ×ˢ Set.univ)=0:=by
    rw [Measure.prod_prod,bk,zero_mul]
   have h2:(kz.prod aG) (Set.univ×ˢ (Set.Icc (0:ℝ) Real.pi)ᶜ)=0:=by
    rw [Measure.prod_prod,bC,mul_zero]
   rw [ae_iff];have eE:{p:ℝ×ℝ | ¬ (p.1∈Set.Icc (1/4:ℝ) 1∧p.2∈Set.Icc (0:ℝ) Real.pi)}⊆
     ((Set.Icc (1/4:ℝ) 1)ᶜ ×ˢ Set.univ)∪(Set.univ×ˢ (Set.Icc (0:ℝ) Real.pi)ᶜ):=by
    rintro ⟨a,θ⟩ h;simp only [Set.mem_ofPred_eq,not_and_or] at h
    rcases h with ha | kH
    ·exact Or.inl ⟨ha,trivial⟩
    ·exact Or.inr ⟨trivial,kH⟩
   exact measure_mono_null eE (measure_union_null h1 h2)
  filter_upwards [cZ] with ⟨a,θ⟩ ⟨ha,_⟩
  have Gg:0≤Φ (a,θ):=by dsimp [Φ];nlinarith [Real.cos_le_one θ,ha.1]
  have Gh:Φ (a,θ)≤1:=by dsimp [Φ];nlinarith [Real.neg_one_le_cos θ,ha.1,ha.2]
  rw [abs_le];constructor<;>linarith [hy.1,hy.2]
 have ED:∀ᵐ p ∂(kz.prod aG),y-Φ p≠0:=by
  rw [ae_iff];have eE:{p:ℝ×ℝ | ¬ (y-Φ p≠0)}⊆Φ ⁻¹' {y}:=by
   intro p hp;simp only [Set.mem_ofPred_eq,not_not,sub_eq_zero] at hp;exact hp.symm
  have Db:(kz.prod aG) (Φ ⁻¹' {y})=0:=by
   rw [Measure.prod_apply ((measurableSet_singleton y).preimage aS.measurable)];have rz:∀ᵐ a ∂kz,aG (Prod.mk a ⁻¹' (Φ ⁻¹' {y}))=0:=by
    have cZ:∀ᵐ a ∂kz,a∈Set.Icc (1/4:ℝ) 1:=by rw [ae_iff];exact bk
    filter_upwards [cZ] with a ha
    have aw:0<a:=by linarith [ha.1]
    have MR:(Prod.mk a ⁻¹' (Φ ⁻¹' {y}))∩Set.Icc (0:ℝ) Real.pi⊆
      {Real.arccos (1-2*y/a)}:=by
     rintro θ ⟨Cf,kH⟩
     simp only [Set.mem_preimage,Set.mem_singleton_iff,Φ] at Cf ⊢
     have uX:Real.cos θ=1-2*y/a:=by
      have:a*(1-Real.cos θ)=2*y:=by linarith
      field_simp [aw.ne'];linarith
     rw [← uX,Real.arccos_cos kH.1 kH.2]
    have C8:aG {Real.arccos (1-2*y/a)}=0:=by
     rw [aG,withDensity_apply _ (measurableSet_singleton _),
      Measure.restrict_restrict (measurableSet_singleton _)]
     exact setLIntegral_measure_zero _ _ (measure_mono_null Set.inter_subset_left Real.volume_singleton)
    have Ay:aG (Prod.mk a ⁻¹' (Φ ⁻¹' {y}))≤aG {Real.arccos (1-2*y/a)}:=by
     calc
        aG (Prod.mk a ⁻¹' (Φ ⁻¹' {y}))
       ≤aG (((Prod.mk a ⁻¹' (Φ ⁻¹' {y}))∩Set.Icc (0:ℝ) Real.pi)∪
          (Set.Icc (0:ℝ) Real.pi)ᶜ):=
         measure_mono (fun θ kH=>by
          by_cases h:θ∈Set.Icc (0:ℝ) Real.pi
          ·exact Or.inl ⟨kH,h⟩
          ·exact Or.inr h)
      _≤aG ((Prod.mk a ⁻¹' (Φ ⁻¹' {y}))∩Set.Icc (0:ℝ) Real.pi)+
          aG (Set.Icc (0:ℝ) Real.pi)ᶜ :=measure_union_le _ _
      _≤aG {Real.arccos (1-2*y/a)}+0:=by
         rw [bC];exact add_le_add (measure_mono MR) le_rfl
      _=aG {Real.arccos (1-2*y/a)}:=add_zero _
    exact le_antisymm (Ay.trans C8.le) zero_le
   rw [lintegral_congr_ae rz,lintegral_zero]
  exact measure_mono_null eE Db
 have vA:Measurable cH:=
  Real.measurable_log.comp (continuous_abs.measurable.comp (measurable_const.sub aS.measurable))
 have zg:Integrable cH (kz.prod aG):=by
  have I8:∀ᵐ p ∂(kz.prod aG),cH p≤0:=by
   filter_upwards [vz] with p hp
   exact Real.log_nonpos (abs_nonneg _) hp
  have I9:∫⁻ p,ENNReal.ofReal (-cH p) ∂(kz.prod aG)<⊤:=by
   rw [lintegral_prod (fun p=>ENNReal.ofReal (-cH p))
    (ENNReal.measurable_ofReal.comp vA.neg).aemeasurable]
   have rE:∀ᵐ a ∂kz,
     (∫⁻ θ,ENNReal.ofReal (-cH (a,θ)) ∂aG)=ENNReal.ofReal (-Real.log (a/4)):=by
    have cZ:∀ᵐ a ∂kz,a∈Set.Icc (1/4:ℝ) 1:=by rw [ae_iff];exact bk
    filter_upwards [cZ] with a ha
    have aw:0<a:=by linarith [ha.1]
    have hu:1-2*y/a∈Set.Icc (-1:ℝ) 1:=by
     have h1:0≤2*y/a:=div_nonneg (by linarith [hy.1]) aw.le;have h2:2*y/a≤2:=by rw [div_le_iff₀ aw];linarith [hy.2,ha.1]
     exact ⟨by linarith,by linarith⟩
    set φ:=Real.arccos (1-2*y/a)
    have Dc:Integrable (fun θ=>-cH (a,θ)) aG:=by
     rw [aG,integrable_withDensity_iff_integrable_smul₀' measurable_const.aemeasurable
      (ae_of_all _ fun _=>ENNReal.ofReal_lt_top)]
     obtain ⟨h1,h2⟩:=bh φ;have KP:IntervalIntegrable (fun θ=>Real.log |y-Φ (a,θ)|) volume 0 Real.pi:=by
      have Da:y=(a/2)*(1-Real.cos φ):=by
       rw [Real.cos_arccos hu.1 hu.2];field_simp [aw.ne'];ring
      have jL:(volume {θ:ℝ | Real.sin ((θ+φ)/2)=0∨Real.sin ((θ-φ)/2)=0})=0:=by
       have xB:({θ:ℝ | Real.sin ((θ+φ)/2)=0}).Countable:=by
         have eE:{θ:ℝ | Real.sin ((θ+φ)/2)=0}⊆Set.range (fun k:ℤ=>2*(k:ℝ)*Real.pi-φ):=by
          intro θ kH;rw [Set.mem_ofPred_eq,Real.sin_eq_zero_iff] at kH;obtain ⟨k,hk⟩:=kH;exact ⟨k,by linarith⟩
         exact (Set.countable_range _).mono eE
       have vx:({θ:ℝ | Real.sin ((θ-φ)/2)=0}).Countable:=by
         have eE:{θ:ℝ | Real.sin ((θ-φ)/2)=0}⊆Set.range (fun k:ℤ=>2*(k:ℝ)*Real.pi+φ):=by
          intro θ kH;rw [Set.mem_ofPred_eq,Real.sin_eq_zero_iff] at kH;obtain ⟨k,hk⟩:=kH;exact ⟨k,by linarith⟩
         exact (Set.countable_range _).mono eE
       exact (xB.union vx).measure_zero volume
      have h7:∀ᵐ θ ∂volume,Real.sin ((θ+φ)/2)≠0∧Real.sin ((θ-φ)/2)≠0:=by
       rw [ae_iff];have tG:{θ:ℝ | ¬ (Real.sin ((θ+φ)/2)≠0∧Real.sin ((θ-φ)/2)≠0)}=
          {θ:ℝ | Real.sin ((θ+φ)/2)=0∨Real.sin ((θ-φ)/2)=0}:=by
         ext θ;simp only [Set.mem_ofPred_eq,not_and_or,not_not]
       rw [tG];exact jL
      refine (((intervalIntegrable_const (c:=Real.log (a/2)+Real.log 2)).add h1).add h2).congr_ae ?_;change ∀ᵐ θ ∂volume.restrict (Set.uIoc 0 Real.pi),_;rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc];filter_upwards [h7] with θ ⟨pC,lu⟩ _
      have yv:y-Φ (a,θ)=(a/2)*(Real.cos θ-Real.cos φ):=by
       dsimp [Φ];rw [Da];ring
      have sB:Real.cos φ-Real.cos θ=2*Real.sin ((θ+φ)/2)*Real.sin ((θ-φ)/2):=by
       have h:=Real.cos_sub_cos φ θ;have kj:Real.sin ((φ-θ)/2)=-Real.sin ((θ-φ)/2):=by
         rw [← Real.sin_neg];congr 1;ring
       have vy:(φ+θ)/2=(θ+φ)/2:=by ring
       rw [h,vy,kj];ring
      have Gs:Real.cos φ-Real.cos θ≠0:=by
       rw [sB];exact mul_ne_zero (mul_ne_zero (by norm_num) pC) lu
      rw [yv,abs_mul,abs_of_pos (by positivity:0<a/2),abs_sub_comm,
       Real.log_mul (by positivity) (abs_ne_zero.mpr Gs),
       sB,abs_mul,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2),
       Real.log_mul (by positivity) (abs_ne_zero.mpr lu),
       Real.log_mul (by norm_num) (abs_ne_zero.mpr pC)]
      ring
     rw [intervalIntegrable_iff_integrableOn_Icc_of_le Real.pi_pos.le] at KP;have MS:=KP.neg.const_mul (ENNReal.ofReal (1/Real.pi)).toReal;simpa only [smul_eq_mul,cH,Pi.neg_apply] using MS
    have EE:0≤ᵐ[aG] fun θ=>-cH (a,θ):=by
     have vu:∀ᵐ θ ∂aG,θ∈Set.Icc (0:ℝ) Real.pi:=by rw [ae_iff];exact bC
     filter_upwards [vu] with θ _
     have Gg:0≤Φ (a,θ):=by dsimp [Φ];nlinarith [Real.cos_le_one θ,ha.1]
     have Gh:Φ (a,θ)≤1:=by dsimp [Φ];nlinarith [Real.neg_one_le_cos θ,ha.1,ha.2]
     have ra: |y-Φ (a,θ)| ≤1:=by rw [abs_le];constructor<;>linarith [hy.1,hy.2]
     exact neg_nonneg.mpr (Real.log_nonpos (abs_nonneg _) ra)
    rw [← ofReal_integral_eq_lintegral_ofReal Dc EE,integral_neg,
     d2 hy ha]
   rw [lintegral_congr_ae rE];have EG:∀ᵐ a ∂kz,ENNReal.ofReal (-Real.log (a/4))≤ENNReal.ofReal (Real.log 16):=by
    have cZ:∀ᵐ a ∂kz,a∈Set.Icc (1/4:ℝ) 1:=by rw [ae_iff];exact bk
    filter_upwards [cZ] with a ha
    apply ENNReal.ofReal_le_ofReal;have h1:(1/16:ℝ)≤a/4:=by linarith [ha.1]
    have iF:=Real.log_le_log (by norm_num:(0:ℝ)<1/16) h1;rw [Real.log_div (by norm_num) (by norm_num),Real.log_one,zero_sub] at iF;linarith
   calc ∫⁻ a,ENNReal.ofReal (-Real.log (a/4)) ∂kz
     ≤∫⁻ _a,ENNReal.ofReal (Real.log 16) ∂kz:=lintegral_mono_ae EG
    _=ENNReal.ofReal (Real.log 16)*kz Set.univ:=lintegral_const _
    _<⊤:=ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top kz _)
  refine ⟨vA.aestronglyMeasurable, ?_⟩;show ∫⁻ p,‖cH p‖ₑ ∂(kz.prod aG)<⊤;have Ak:∀ᵐ p ∂(kz.prod aG),‖cH p‖ₑ =ENNReal.ofReal (-cH p):=by
   filter_upwards [I8] with p hp
   rw [← ofReal_norm,Real.norm_eq_abs,abs_of_nonpos hp]
  rw [lintegral_congr_ae Ak];exact I9
 have Gt:∫ p,cH p ∂(kz.prod aG)=1-3*Real.log 2:=by
  rw [integral_prod cH zg];have cZ:∀ᵐ a ∂kz,(∫ θ,cH (a,θ) ∂aG)=Real.log (a/4):=by
   have Ax:∀ᵐ a ∂kz,a∈Set.Icc (1/4:ℝ) 1:=by rw [ae_iff];exact bk
   filter_upwards [Ax] with a ha
   exact d2 hy ha
  rw [integral_congr_ae cZ,jz,gC]
 have Gu:Tendsto (fun n:ℕ=>∫ p,g n p ∂(kz.prod aG)) atTop (𝓝 (1-3*Real.log 2)):=by
  rw [← Gt];refine tendsto_integral_of_dominated_convergence (bound:=fun p=>‖cH p‖) ?_ ?_ ?_ ?_
  ·intro n
   refine (Real.measurable_log.comp ?_).aestronglyMeasurable;exact (continuous_abs.measurable.comp (measurable_const.sub aS.measurable)).max
    measurable_const
  ·exact zg.norm
  ·intro n
   filter_upwards [vz,ED] with p sY yw
   have iR:0< |y-Φ p| :=abs_pos.mpr yw
   have Gv:Real.exp (-((n:ℝ)+1))≤1:=
    Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])
   have Gw:max |y-Φ p| (Real.exp (-((n:ℝ)+1)))≤1:=max_le sY Gv
   have Ch: |y-Φ p| ≤ max |y-Φ p| (Real.exp (-((n:ℝ)+1))):=le_max_left _ _
   have EH:g n p≤0:=Real.log_nonpos (lt_of_lt_of_le iR Ch).le Gw;have Vl:cH p≤g n p:=Real.log_le_log iR Ch;have BI:cH p≤0:=Real.log_nonpos iR.le sY;rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonpos EH,abs_of_nonpos BI];linarith
  ·filter_upwards [ED] with p yw
   have iR:0< |y-Φ p| :=abs_pos.mpr yw
   have MT:Tendsto (fun n:ℕ=>Real.exp (-((n:ℝ)+1))) atTop (𝓝 0):=by
    have oz:Tendsto (fun n:ℕ=>-((n:ℝ)+1)) atTop atBot:=
     tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact Real.tendsto_exp_atBot.comp oz
   have Aw:∀ᶠ n:ℕ in atTop,Real.exp (-((n:ℝ)+1))≤ |y-Φ p| :=
    MT.eventually (Iic_mem_nhds iR)
   refine tendsto_const_nhds.congr' ?_;filter_upwards [Aw] with n hn
   dsimp [g,cH];rw [max_eq_left hn]
 have Aw:=Gu.eventually (Iio_mem_nhds (show 1-3*Real.log 2<1-3*Real.log 2+ε by linarith))
 obtain ⟨n,hn⟩:=Aw.exists
 refine ⟨(n:ℝ)+1,by positivity, ?_⟩
 have Gx:∫ t in Set.Icc (0:ℝ) 1,Real.log (max |y-t| (Real.exp (-((n:ℝ)+1)))) ∂μ=
   ∫ p,g n p ∂(kz.prod aG):=by
  have Ja:(Set.Icc (0:ℝ) 1:Set ℝ)=ᵐ[μ] Set.univ:=by
   rw [ae_eq_set];exact ⟨measure_mono_null (fun _ h=>h.2 trivial) measure_empty,
    measure_mono_null (fun _ h=>h.2) iM⟩
  rw [setIntegral_congr_set Ja,Measure.restrict_univ,μ]
  have Jb:Continuous (fun t:ℝ=>Real.log (max |y-t| (Real.exp (-((n:ℝ)+1))))):=by
   refine Continuous.log ?_ fun t=>(lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)).ne'
   exact (continuous_abs.comp (continuous_const.sub continuous_id)).max continuous_const
  exact integral_map aS.measurable.aemeasurable Jb.aestronglyMeasurable
 rw [Gx]
 exact hn.le
end dI
open Filter MeasureTheory Real Set Topology dI
open scoped BigOperators Classical ENNReal
lemma dn.Jc:OMA.eM.H2:=
 ⟨μ,inferInstance,vt,iM,sJ,pM,
  iN,ji,fun _ _ h0 oM h2=>rA h0 oM h2,
  fun _ hy _ hε=>pN hy hε⟩
end
section
section
section
open Finset
namespace ag
def eo (d:ℕ) (t:ℝ):ℝ:=
 (∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*t*u)*(1-u^2)^(((d:ℝ)-3)/2))/
 (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))
end ag
open MeasureTheory Finset Polynomial
open scoped InnerProductSpace
namespace aY
lemma zx (k:ℕ):
  ((2*(k+1)).choose 2:ℝ)=(k+1:ℝ)*(2*k+1):=by
 have h:(2*(k+1)).choose 2=(k+1)*(2*k+1):=by
  rw [Nat.choose_two_right,show 2*(k+1)-1=2*k+1 by omega];have h' :2*(k+1)*(2*k+1)=(k+1)*(2*k+1)*2:=by ring
  rw [h',Nat.mul_div_cancel];decide
 exact_mod_cast h
lemma AF {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
  (a b:Ω->ℝ) (k:ℕ)
  (hi:∀ u v:ℕ,Integrable (fun x=>b x^u*a x^v) μ)
  (rad:∀ t:ℝ,(∫ x,(a x+t*b x)^(2*(k+1)) ∂μ)=
   (1+t^2)^(k+1)*∫ x,a x^(2*(k+1)) ∂μ):
  (2*k+1:ℝ)*(∫ x,a x^(2*k)*b x^2 ∂μ)=∫ x,a x^(2*(k+1)) ∂μ:=by
 let m:=2*(k+1)
 let A:=∫ x,a x^m ∂μ
 let I (i:ℕ):=∫ x,b x^i*a x^(m-i) ∂μ
 let P:ℝ[X]:=∑ i∈range (m+1),C ((m.choose i:ℝ)*I i)*X^i
 let Q:ℝ[X]:=∑ i∈range (k+2),C (((k+1).choose i:ℝ)*A)*X^(2*i)
 have heval (t:ℝ):P.eval t=∫ x,(a x+t*b x)^m ∂μ:=by
  have tF:(fun x=>(a x+t*b x)^m)=fun x=>∑ i∈range (m+1),
    (((m.choose i:ℝ)*t^i)*(b x^i*a x^(m-i))):=by
   funext x
   rw [add_comm (a x),add_pow]
   apply sum_congr rfl
   intro i _
   rw [mul_pow]
   ring
  rw [tF,integral_finsetSum _ (fun i _=>(hi i _).const_mul _)];simp only [P,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,integral_const_mul];apply sum_congr rfl;intro i _;dsimp [I];ring
 have hq (t:ℝ):Q.eval t=(1+t^2)^(k+1)*A:=by
  rw [add_comm 1,add_pow,sum_mul];simp only [Q,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,one_pow,mul_one];apply sum_congr rfl;intro i _;rw [pow_mul];ring
 have he:P=Q:=Polynomial.funext fun t=>(heval t).trans ((rad t).trans (hq t).symm)
 have hc:=congrArg (fun p:ℝ[X]=>p.coeff 2) he
 simp only [P,Q,finsetSum_coeff,coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero] at hc
 have q0:(∑ i∈range (m+1),if 2=i then (m.choose i:ℝ)*I i else 0)=
   (m.choose 2:ℝ)*I 2:=by simp [m]
 have S2:(∑ i∈range (k+2),if 2=2*i then ((k+1).choose i:ℝ)*A else 0)=
   (k+1:ℝ)*A:=by
  simp only [show ∀ i:ℕ,(2=2*i)↔i=1 by intro i;omega]
  simp
 rw [q0,S2] at hc
 dsimp [m,I,A] at hc ⊢
 rw [zx,show 2*(k+1)-2=2*k by omega] at hc
 rw [show (fun x=>b x^2*a x^(2*k))=fun x=>a x^(2*k)*b x^2 by funext x;ring] at hc
 nlinarith [show 0<(k:ℝ)+1 by positivity]
lemma iS {d:ℕ} (j:Fin d)
  (μ:Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
  (n0:∀ᵐ x ∂μ,‖x‖=1)
  (hinv:∀ e:EuclideanSpace ℝ (Fin d)≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
   MeasurePreserving e μ μ) (k:ℕ):
  ((d:ℝ)+2*k)*(∫ x,(x j)^(2*(k+1)) ∂μ)=
   (2*k+1:ℝ)*∫ x,(x j)^(2*k) ∂μ:=by
 let M:=∫ x,(x j)^(2*(k+1)) ∂μ
 let L (i:Fin d):=∫ x,(x j)^(2*k)*(x i)^2 ∂μ
 have xC {x:(EuclideanSpace ℝ (Fin d))} (hx:‖x‖=1) (i:Fin d): |x i| ≤1:=by
  simpa [Real.norm_eq_abs,hx] using PiLp.norm_apply_le x i
 have qL (i i' :Fin d) (u v:ℕ):
   Integrable (fun x:(EuclideanSpace ℝ (Fin d))=>(x i)^u*(x i')^v) μ:=by
  apply (integrable_const (μ:=μ) (1:ℝ)).mono' (by fun_prop)
  filter_upwards [n0] with x hx
  rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_pow]
  exact mul_le_one₀ (pow_le_one₀ (abs_nonneg _) (xC hx _))
   (by positivity) (pow_le_one₀ (abs_nonneg _) (xC hx _))
 have hL (i:Fin d) (hij:i≠j):(2*k+1:ℝ)*L i=M:=by
  apply AF μ (fun x:(EuclideanSpace ℝ (Fin d))=>x j) (fun x:(EuclideanSpace ℝ (Fin d))=>x i) k (qL i j);intro t;let v:(EuclideanSpace ℝ (Fin d)):=EuclideanSpace.single j 1+t•EuclideanSpace.single i 1;let w:(EuclideanSpace ℝ (Fin d)):=‖v‖•EuclideanSpace.single j 1;have he:‖v‖=‖w‖:=by simp [w,norm_smul,EuclideanSpace.single,PiLp.norm_single]
  let g:=(ℝ ∙ (v-w))ᗮ.reflection;have hg:g v=w:=Submodule.reflection_sub he;have hv (x:(EuclideanSpace ℝ (Fin d))):inner ℝ v x=x j+t*x i:=by
   simp [v,inner_add_left,real_inner_smul_left,EuclideanSpace.inner_single_left]
  have hw (x:(EuclideanSpace ℝ (Fin d))):inner ℝ w x=‖v‖*x j:=by
   simp [w,real_inner_smul_left,EuclideanSpace.inner_single_left]
  have bB:‖v‖^2=1+t^2:=by
   rw [← real_inner_self_eq_norm_sq,hv];simp [v,EuclideanSpace.single,PiLp.add_apply,PiLp.smul_apply,hij,hij.symm];ring
  have tD:=(hinv g).integral_comp g.toHomeomorph.measurableEmbedding
   (fun x:(EuclideanSpace ℝ (Fin d))=>(inner ℝ w x)^(2*(k+1)))
  simp only [← hg,g.inner_map_map] at tD
  calc
    (∫ x,(x j+t*x i)^(2*(k+1)) ∂μ)=
     ∫ x,(inner ℝ v x)^(2*(k+1)) ∂μ:=by simp_rw [hv]
    _=∫ x,(inner ℝ w x)^(2*(k+1)) ∂μ:=by simpa only [hg] using tD
    _=(1+t^2)^(k+1)*∫ x,(x j)^(2*(k+1)) ∂μ:=by
      simp_rw [hw,mul_pow];rw [integral_const_mul,pow_mul ‖v‖,bB]
 have MV:L j=M:=by
  dsimp [L,M];simp_rw [← pow_add,show 2*k+2=2*(k+1) by omega]
 have hsum:∑ i,L i=∫ x,(x j)^(2*k) ∂μ:=by
  dsimp [L];rw [← integral_finsetSum _ (fun i _=>qL j i (2*k) 2)];apply integral_congr_ae;filter_upwards [n0] with x hx
  rw [← mul_sum,<-EuclideanSpace.real_norm_sq_eq,hx];ring
 have Nn:(∑ i∈(univ.erase j),(2*k+1:ℝ)*L i)=(d-1:ℕ)*M:=by
  calc
    _=∑ _i∈(univ.erase j),M:=by
       apply sum_congr rfl;exact fun i hi=>hL i (mem_erase.mp hi).1
    _=_:=by simp
 have heq:=sum_erase_add univ (fun i=>(2*k+1:ℝ)*L i) (mem_univ j)
 rw [Nn,MV,← mul_sum,hsum] at heq
 have hd:1≤d:=by have:=j.isLt;omega
 rw [Nat.cast_sub hd,Nat.cast_one] at heq
 change ((d:ℝ)+2*k)*M=_
 linarith
lemma gD {d:ℕ} (j:Fin d)
  (μ:Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
  (n0:∀ᵐ x ∂μ,‖x‖=1)
  (hinv:∀ e:EuclideanSpace ℝ (Fin d)≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
   MeasurePreserving e μ μ) (W:ℕ->ℝ)
  (hW:∀ k:ℕ,((d:ℝ)+2*k)*W (k+1)=(2*k+1:ℝ)*W k) (k:ℕ):
  (∫ x,(x j)^(2*k) ∂μ)*W 0=W k:=by
 induction k with
 | zero=>simp
 | succ k ih=>
  have h:=iS j μ n0 hinv k
  have OS:0<d:=by have:=j.isLt;omega
  have hd:(d:ℝ)+2*k≠0:=by positivity
  apply mul_left_cancel₀ hd
  calc
    ((d:ℝ)+2*k)*((∫ x,(x j)^(2*(k+1)) ∂μ)*W 0)=
     (2*k+1)*((∫ x,(x j)^(2*k) ∂μ)*W 0):=by
      rw [← mul_assoc,h,mul_assoc]
    _=((d:ℝ)+2*k)*W (k+1):=by rw [ih,hW]
end aY
open MeasureTheory Set Finset Filter
open scoped InnerProductSpace
namespace aY
lemma lB {d:ℕ} (j:Fin d)
  (μ:Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
  (n0:∀ᵐ x ∂μ,‖x‖=1) (t:ℝ):
  HasSum (fun n:ℕ=>((-1:ℝ)^n*t^(2*n)/(2*n).factorial)*∫ x,(x j)^(2*n) ∂μ)
   (∫ x,Real.cos (t*x j) ∂μ):=by
 let F (n:ℕ) (x:EuclideanSpace ℝ (Fin d)):=(-1:ℝ)^n*(t*x j)^(2*n)/(2*n).factorial
 let B (n:ℕ):= |t|^(2*n)/(2*n).factorial
 have hB:HasSum B (Real.cosh |t|):=Real.hasSum_cosh |t|
 have hsum:HasSum (fun n=>∫ x,F n x ∂μ) (∫ x,Real.cos (t*x j) ∂μ):=by
  apply MeasureTheory.hasSum_integral_of_dominated_convergence (fun n _=>B n)
  ·intro n
   dsimp [F];fun_prop
  ·intro n
   filter_upwards [n0] with x hx
   have oi: |x j| ≤1:=by simpa [Real.norm_eq_abs,hx] using PiLp.norm_apply_le x j
   simp only [F,B,Real.norm_eq_abs,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _)]
   gcongr;exact mul_le_of_le_one_right (abs_nonneg _) oi
  ·exact Eventually.of_forall (fun _=>hB.summable)
  ·simp only [hB.tsum_eq]
   exact integrable_const _
  ·exact Eventually.of_forall (fun x=>Real.hasSum_cos (t*x j))
 convert hsum using 1
 funext n
 dsimp only [F]
 rw [← integral_const_mul]
 apply integral_congr_ae
 filter_upwards with x
 rw [mul_pow]
 ring
set_option maxHeartbeats 1500000 in
lemma jO {d:ℕ} (j:Fin d) (hd:3≤d)
  (μ:Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
  (n0:∀ᵐ x ∂μ,‖x‖=1)
  (hinv:∀ e:EuclideanSpace ℝ (Fin d)≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
   MeasurePreserving e μ μ) (t:ℝ):
  (∫ x,Real.cos (t*x j) ∂μ)=
   (∫ u in (-1:ℝ)..1,Real.cos (t*u)*(1-u^2)^(((d:ℝ)-3)/2))/
   (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2)):=by
 let moment (a:ℝ) (n:ℕ):ℝ:=
  ∫ u in (-1:ℝ)..1,u^(2*n)*(1-u^2)^a
 have bI (a:ℝ) (ha:0≤a) (n:ℕ):
   (2*n+2*a+3)*moment a (n+1)=(2*n+1)*moment a n:=by
  let w (u:ℝ):=(1-u^2)^a
  have wc:Continuous w:=
   (Real.continuous_rpow_const ha).comp (by fun_prop:Continuous (fun u:ℝ=>1-u^2))
  let f (u:ℝ):=u^(2*n+1)*(1-u^2)^(a+1)
  let df (u:ℝ):=(2*(n:ℝ)+1)*(u^(2*n)*w u)-
   (2*(n:ℝ)+2*a+3)*(u^(2*(n+1))*w u)
  have fc:Continuous f:=by
   exact (continuous_id.pow _).mul ((Real.continuous_rpow_const (by linarith:0≤a+1)).comp
    (by fun_prop:Continuous (fun u:ℝ=>1-u^2)))
  have deriv (u:ℝ) (hu:u∈Ioo (-1:ℝ) 1):HasDerivAt f (df u) u:=by
   have lz:0<1-u^2:=by nlinarith [hu.1,hu.2,mul_pos (sub_pos.mpr hu.2) (show 0<u+1 by linarith [hu.1])]
   have fj:=(hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_pow 2 u);have hpow:=(Real.hasDerivAt_rpow_const (Or.inl lz.ne') (p:=a+1)).comp u fj;convert (hasDerivAt_pow (2*n+1) u).mul hpow using 1;all_goals try rfl
   simp only [df,w,Function.comp_apply,Pi.sub_apply];rw [show a+1-1=a by ring,Real.rpow_add_one lz.ne'];simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,
    pow_add,pow_one,Nat.reduceSub,zero_sub,Nat.mul_add,Nat.mul_one]
   ring
  have dc:Continuous df:=by dsimp [df];fun_prop
  have h:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num:(-1:ℝ)≤1)
   fc.continuousOn deriv (dc.intervalIntegrable _ _)
  have zero:f 1-f (-1)=0:=by
   have hp:a+1≠0:=by linarith
   simp [f,Real.zero_rpow hp]
  rw [zero] at h
  dsimp only [df] at h
  rw [intervalIntegral.integral_sub,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  ·exact (sub_eq_zero.mp h).symm
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
 have oa (a:ℝ) (ha:0≤a):0< moment a 0:=by
  simp only [moment,mul_zero,pow_zero,one_mul];apply intervalIntegral.intervalIntegral_pos_of_pos_on
  ·exact ((Real.continuous_rpow_const ha).comp
    (by fun_prop:Continuous (fun u:ℝ=>1-u^2))).intervalIntegrable _ _
  ·intro u hu
   apply Real.rpow_pos_of_pos;nlinarith [mul_pos (sub_pos.mpr hu.2) (show 0<u+1 by linarith [hu.1])]
  ·norm_num
 have o8 (a x:ℝ) (ha:0≤a):
   HasSum (fun n:ℕ=>((-1:ℝ)^n*x^(2*n)/(2*n).factorial)*moment a n)
    (∫ u in (-1:ℝ)..1,Real.cos (x*u)*(1-u^2)^a):=by
  let w (u:ℝ):=(1-u^2)^a
  have wc:Continuous w:=(Real.continuous_rpow_const ha).comp
   (by fun_prop:Continuous (fun u:ℝ=>1-u^2))
  let F (n:ℕ) (u:ℝ):=((-1:ℝ)^n*(x*u)^(2*n)/(2*n).factorial)*w u
  let b (n:ℕ) (u:ℝ):=(|x|^(2*n)/(2*n).factorial)*w u
  have hb (u:ℝ):HasSum (fun n=>b n u) (Real.cosh |x| *w u):=
   (Real.hasSum_cosh |x|).mul_right _
  have hsum:HasSum (fun n=>∫ u in (-1:ℝ)..1,F n u)
    (∫ u in (-1:ℝ)..1,Real.cos (x*u)*w u):=by
   apply intervalIntegral.hasSum_integral_of_dominated_convergence b
   ·intro n
    exact (by dsimp [F];fun_prop:Continuous (F n)).aestronglyMeasurable
   ·intro n
    filter_upwards [] with u hu
    rw [Set.uIoc_of_le (by norm_num:(-1:ℝ)≤1)] at hu;have lz: |u| ≤1:=abs_le.mpr ⟨hu.1.le,hu.2⟩
    have fj:0≤1-u^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (show 0≤u+1 by linarith [hu.1])]
    have hw:0≤w u:=Real.rpow_nonneg fj _;simp only [F,b,Real.norm_eq_abs,abs_mul,abs_div,abs_pow,abs_neg,abs_one,one_pow,one_mul,
     abs_of_nonneg hw,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (2*n).factorial)]
    gcongr;exact mul_le_of_le_one_right (abs_nonneg _) lz
   ·exact Filter.Eventually.of_forall (fun u _=>(hb u).summable)
   ·convert (wc.intervalIntegrable (μ:=volume) (-1:ℝ) 1).const_mul (Real.cosh |x|) using 1
    exact funext (fun u=>(hb u).tsum_eq)
   ·exact Filter.Eventually.of_forall (fun u _=>(Real.hasSum_cos (x*u)).mul_right (w u))
  convert hsum using 1
  funext n
  dsimp only [F,moment]
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext u
  dsimp [w]
  rw [mul_pow]
  ring
 let a:=((d:ℝ)-3)/2
 have vj:3≤(d:ℝ):=by exact_mod_cast hd
 have ha:0≤a:=by dsimp [a];linarith
 have hw:=(o8 a t ha).div_const (moment a 0)
 have hc:=lB j μ n0 t
 have hm (k:ℕ):(∫ x,(x j)^(2*k) ∂μ)=moment a k/moment a 0:=by
  apply (eq_div_iff (oa a ha).ne').mpr;apply gD j μ n0 hinv;intro n;rw [show (d:ℝ)+2*(n:ℝ)=2*n+2*a+3 by dsimp [a];ring];exact bI a ha n
 have hx:HasSum (fun n:ℕ=>((-1:ℝ)^n*t^(2*n)/(2*n).factorial*moment a n)/moment a 0)
   (∫ x,Real.cos (t*x j) ∂μ):=by
  convert hc using 1
  funext n
  rw [hm,mul_div_assoc]
 simpa [moment,a] using hx.unique hw
lemma a4 {d:ℕ} (j:Fin d) (hd:3≤d)
  (μ:Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
  (n0:∀ᵐ x ∂μ,‖x‖=1)
  (hinv:∀ e:EuclideanSpace ℝ (Fin d)≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
   MeasurePreserving e μ μ) (t:ℝ) (v:EuclideanSpace ℝ (Fin d)):
  (∫ x,Real.cos (t*inner ℝ v x) ∂μ)=
   (∫ u in (-1:ℝ)..1,Real.cos ((t*‖v‖)*u)*(1-u^2)^(((d:ℝ)-3)/2))/
   (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2)):=by
 let w:EuclideanSpace ℝ (Fin d):=‖v‖•EuclideanSpace.single j 1
 have he:‖v‖=‖w‖:=by simp [w,norm_smul,EuclideanSpace.single,PiLp.norm_single]
 let g:=(ℝ ∙ (v-w))ᗮ.reflection
 have hg:g v=w:=Submodule.reflection_sub he
 have tD:=(hinv g).integral_comp g.toHomeomorph.measurableEmbedding
  (fun x=>Real.cos (t*inner ℝ w x))
 simp only [← hg,g.inner_map_map] at tD
 calc
    (∫ x,Real.cos (t*inner ℝ v x) ∂μ)=∫ x,Real.cos (t*inner ℝ w x) ∂μ:=by
     simpa only [hg] using tD
    _=∫ x,Real.cos ((t*‖v‖)*x j) ∂μ:=by
     simp [w,real_inner_smul_left,EuclideanSpace.inner_single_left,mul_assoc]
    _=_:=jO j hd μ n0 hinv _
end aY
open Matrix Set Filter Topology Submodule EuclideanSpace WithLp
open scoped InnerProductSpace
namespace rF
abbrev xb (d:ℕ):=EuclideanSpace ℝ (Fin d)
abbrev Dd (d:ℕ):=Matrix.unitaryGroup (Fin d) ℝ
def eV (d:ℕ):(xb d≃ₗᵢ[ℝ] xb d)≃*Dd d:=
 let h:=(Matrix.toEuclideanCLM (𝕜:=ℝ) (n:=Fin d)).symm
 let s:(xb d→L[ℝ] xb d)≃⋆*Matrix (Fin d) (Fin d) ℝ:=
  {h.toAlgEquiv.toRingEquiv.toMulEquiv with map_star' :=fun x=>h.map_star' x}
 Unitary.linearIsometryEquiv.symm.trans (Unitary.mapEquiv s).toMulEquiv
lemma kb (d:ℕ) (e:xb d≃ₗᵢ[ℝ] xb d) (x:xb d):
  Matrix.toEuclideanCLM (𝕜:=ℝ) ((eV d e).val) x=e x:=by
 let h:=Matrix.toEuclideanCLM (𝕜:=ℝ) (n:=Fin d)
 change h (h.symm _) x=_
 rw [StarAlgEquiv.apply_symm_apply]
 rfl
open MeasureTheory
lemma fY (d:ℕ) [MeasurableSpace (Matrix.unitaryGroup (Fin d) ℝ)]
  [BorelSpace (Matrix.unitaryGroup (Fin d) ℝ)]
  (μ:Measure (Matrix.unitaryGroup (Fin d) ℝ)) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
  (u:EuclideanSpace ℝ (Fin d)) (hu:‖u‖=1):
  let orbit:=fun A:Matrix.unitaryGroup (Fin d) ℝ=>Matrix.toEuclideanCLM (𝕜:=ℝ) A.val u
  let ν:=μ.map orbit
  IsProbabilityMeasure ν∧(∀ᵐ x ∂ν,‖x‖=1)∧
   ∀ e:EuclideanSpace ℝ (Fin d)≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),MeasurePreserving e ν ν:=by
 let orbit (A:Dd d):=Matrix.toEuclideanCLM (𝕜:=ℝ) A.val u
 change IsProbabilityMeasure (μ.map orbit)∧_∧_
 have hc:Continuous orbit:=
  (PiLp.continuous_toLp 2 _).comp (continuous_subtype_val.matrix_mulVec continuous_const)
 have hm:=hc.measurable
 refine ⟨Measure.isProbabilityMeasure_map hm.aemeasurable, ?_, ?_⟩
 ·apply (ae_map_iff hm.aemeasurable (by exact measurableSet_eq_fun (by fun_prop) (by fun_prop))).mpr
  apply ae_of_all;intro A;obtain ⟨e,rfl⟩:=(eV d).surjective A;change ‖Matrix.toEuclideanCLM (𝕜:=ℝ) _ u‖=1;rw [kb,e.norm_map,hu]
 ·intro e
  let A:=eV d e;have jP (B:Dd d):e (orbit B)= orbit (A*B):=by
   change e _=Matrix.toEuclideanCLM (𝕜:=ℝ) (A.val*B.val) u;rw [map_mul];change e _=Matrix.toEuclideanCLM (𝕜:=ℝ) A.val (orbit B);exact (kb d e _).symm
  refine ⟨e.continuous.measurable, ?_⟩;change Measure.map e (Measure.map orbit μ)=Measure.map orbit μ;rw [Measure.map_map e.continuous.measurable hm];have tF:(e∘orbit)= orbit∘(fun B=>A*B):=funext jP;rw [tF,<-Measure.map_map hm (by fun_prop),map_mul_left_eq_self]
end rF
open MeasureTheory Finset WithLp
open scoped InnerProductSpace
namespace ag
lemma ft {d:ℕ} (j:Fin d):
  ∃ μ:Measure (EuclideanSpace ℝ (Fin d)),IsProbabilityMeasure μ∧
   (∀ᵐ x ∂μ,‖x‖=1)∧∀ e:EuclideanSpace ℝ (Fin d)≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
    MeasurePreserving e μ μ:=by
 let G:=Matrix.unitaryGroup (Fin d) ℝ
 let:MeasurableSpace G:=borel _
 let:BorelSpace G:=⟨rfl⟩
 let:CompactSpace G:=by
  apply isCompact_iff_compactSpace.mp;apply (isCompact_Icc (a:=(-1:ℝ)) (b:=1)).matrix.of_isClosed_subset
  ·exact isClosed_unitary
  ·intro M hM i k
   exact abs_le.mp (by simpa [Real.norm_eq_abs] using entry_norm_bound_of_unitary hM i k)
 let H:Measure G:=Measure.haarMeasure ⊤
 let:IsProbabilityMeasure H:=⟨Measure.haarMeasure_self⟩
 let u:=EuclideanSpace.single j (1:ℝ)
 have hu:‖u‖=1:=by simp [u,EuclideanSpace.single,PiLp.norm_single]
 exact ⟨_,rF.fY d H u hu⟩
lemma jQ {ι:Type*} [Countable ι] {d:ℕ} (hd:3≤d)
  (a:ι->ℝ) (v:ι->Fin d->ℝ) (ha:Summable (fun i=> |a i|))
  (hzero:∀ x:EuclideanSpace ℝ (Fin d),‖x‖=1→
   (∑' i,a i*Real.cos (∑ j,v i j*x j))=0):
  Summable (fun i=>a i*eo d (‖(toLp 2 (v i):EuclideanSpace ℝ (Fin d))‖/(2*Real.pi)))∧
  (∑' i,a i*eo d (‖(toLp 2 (v i):EuclideanSpace ℝ (Fin d))‖/(2*Real.pi)))=0:=by
 let j:Fin d:=⟨0,by omega⟩
 obtain ⟨μ,vB,hS,hI⟩:=ft j
 let:IsProbabilityMeasure μ:=vB
 let f (i:ι) (x:EuclideanSpace ℝ (Fin d)):=a i*Real.cos (∑ j,v i j*x j)
 have bound i x:‖f i x‖≤ |a i| :=by
  rw [Real.norm_eq_abs,abs_mul];simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg (a i))
 have AG (i:ι):Integrable (f i) μ:=
  (integrable_const (|a i|)).mono' (by unfold f;fun_prop) (ae_of_all _ (bound i))
 have AH:Summable (fun i=>∫ x,‖f i x‖ ∂μ):=by
  apply ha.of_nonneg_of_le (fun i=>integral_nonneg (fun _=>norm_nonneg _));intro i;simpa using
   integral_mono (AG i).norm (integrable_const (|a i|)) (bound i)
 have evaluation (i:ι):(∫ x,f i x ∂μ)=
   a i*eo d (‖(toLp 2 (v i):EuclideanSpace ℝ (Fin d))‖/(2*Real.pi)):=by
  let y:EuclideanSpace ℝ (Fin d):=toLp 2 (v i)
  have h:=aY.a4 j hd μ hS hI 1 y
  have dot (x:EuclideanSpace ℝ (Fin d)):inner ℝ y x=∑ k,v i k*x k:=by
   simp [y,PiLp.inner_apply,mul_comm]
  simp only [one_mul,dot] at h
  rw [show (∫ x,f i x ∂μ)=a i*∫ x,Real.cos (∑ k,v i k*x k) ∂μ from integral_const_mul _ _,h]
  unfold eo
  rw [show 2*Real.pi*(‖y‖/(2*Real.pi))=‖y‖ by field_simp]
 have sum:=hasSum_integral_of_summable_integral_norm AG AH
 simp_rw [evaluation] at sum
 have zero:(∫ x,∑' i,f i x ∂μ)=0:=by
  apply integral_eq_zero_of_ae;exact hS.mono (fun x hx=>hzero x hx)
 exact ⟨sum.summable,sum.tsum_eq.trans zero⟩
end ag
open Finset MeasureTheory
namespace ag
lemma jS {ι:Type*} (o:ι) (w H:ι->ℝ) (δ B:ℝ)
  (kQ:0≤δ) (hB:0<B) (hw:∀ i,0≤w i) (ho:w o=δ^2)
  (OT:Summable w) (hs:∑' i,w i≤δ) (hH:H o=1) (hl:∀ i,-B≤H i)
  (oG:Summable (fun i=>w i*H i)) (hz:(∑' i,w i*H i)=0):
  δ≤B/(1+B):=by
 have S:= oG.add (OT.mul_right B)
 have hn (i:ι):0≤w i*H i+w i*B:=by nlinarith [mul_nonneg (hw i) (show 0≤H i+B by linarith [hl i])]
 have h:=S.le_tsum o (fun i _=>hn i)
 rw [ho,hH,mul_one,oG.tsum_add (OT.mul_right B),hz,zero_add,tsum_mul_right] at h
 apply (le_div_iff₀ (by linarith:0<1+B)).mpr
 rcases kQ.eq_or_lt with rfl|kQ
 ·simp [hB.le]
 ·have he:=mul_le_mul_of_nonneg_right hs hB.le
  by_contra! hh;nlinarith [mul_pos kQ (sub_pos.mpr hh)]
end ag
open Finset Filter
open scoped Topology
namespace eF
lemma gR {κ:Type*} (a f:κ->ℝ) (ha:Summable (fun k=> |a k|))
  (hf:∀ k, |f k| ≤1):Summable (fun k=>a k*f k):=
 ha.of_norm_bounded (fun k=>by
  rw [Real.norm_eq_abs,abs_mul];exact (mul_le_mul_of_nonneg_left (hf k) (abs_nonneg _)).trans_eq (mul_one _))
lemma jm {κ:Type*} (a b φ:κ->ℝ)
  (ha:Summable (fun k=> |a k|)) (hb:Summable (fun k=> |a k*b k|))
  (hc:Summable (fun k=> |a k*(b k)^2|))
  (h:(fun t:ℝ=>∑' k,a k*Real.cos (φ k+t*b k))=ᶠ[𝓝 0] 0):
  (∑' k,a k*(b k)^2*Real.cos (φ k))=0:=by
 let g (k:κ) (t:ℝ):=a k*Real.cos (φ k+t*b k)
 let f (k:κ) (t:ℝ):=-(a k*b k)*Real.sin (φ k+t*b k)
 let d (k:κ) (t:ℝ):=-(a k*(b k)^2)*Real.cos (φ k+t*b k)
 have angle (k:κ) (t:ℝ):HasDerivAt (fun t=>φ k+t*b k) (b k) t:=by
  simpa using ((hasDerivAt_id t).mul_const (b k)).const_add (φ k)
 have hg (k:κ) (t:ℝ):HasDerivAt (g k) (f k t) t:=by
  convert ((angle k t).cos.const_mul (a k)) using 1<;>first | rfl | ring
 have hf (k:κ) (t:ℝ):HasDerivAt (f k) (d k t) t:=by
  convert ((angle k t).sin.const_mul (-(a k*b k))) using 1<;>first | rfl | ring
 have Ci (k:κ) (t:ℝ):‖f k t‖≤ |a k*b k| :=by
  simp only [f,Real.norm_eq_abs,abs_mul,abs_neg];simpa only [mul_one] using mul_le_mul_of_nonneg_left
   (Real.abs_sin_le_one (φ k+t*b k)) (mul_nonneg (abs_nonneg (a k)) (abs_nonneg (b k)))
 have Jd (k:κ) (t:ℝ):‖d k t‖≤ |a k*(b k)^2| :=by
  simp only [d,Real.norm_eq_abs,abs_mul,abs_neg];simpa only [mul_one] using mul_le_mul_of_nonneg_left
   (Real.abs_cos_le_one (φ k+t*b k)) (mul_nonneg (abs_nonneg (a k)) (abs_nonneg ((b k)^2)))
 have S3:Summable (fun k=>g k 0):=gR a _ ha (fun _=>Real.abs_cos_le_one _)
 have pC:Summable (fun k=>f k 0):=hb.of_norm_bounded (fun k=>Ci k 0)
 have first (t:ℝ):=hasDerivAt_tsum hb hg Ci S3 t
 have second:=hasDerivAt_tsum hc hf Jd pC 0
 change (fun t=>∑' k,g k t)=ᶠ[𝓝 0] 0 at h
 have EI:(fun t=>∑' k,f k t)=ᶠ[𝓝 0] 0:=by
  filter_upwards [h.deriv] with t ht
  simpa only [(first t).deriv,deriv_zero,Pi.zero_apply] using ht
 have Cj:=EI.deriv_eq
 rw [second.deriv,deriv_zero] at Cj
 simpa [d,neg_mul,tsum_neg] using Cj
lemma mN {ι κ:Type*} [Fintype ι]
  (a:κ->ℝ) (v:κ->ι->ℝ) (U:Set (ι->ℝ)) (hU:IsOpen U)
  (ha:Summable (fun k=> |a k|))
  (hb:∀ j,Summable (fun k=> |a k*v k j|))
  (hc:∀ j,Summable (fun k=> |a k*(v k j)^2|))
  (h:∀ x∈U,(∑' k,a k*Real.cos (∑ i,v k i*x i))=0):
  ∀ x∈U,(∑' k,a k*(∑ i,(v k i)^2)*Real.cos (∑ i,v k i*x i))=0:=by
 classical
 intro x hx
 let φ (k:κ):=∑ i,v k i*x i
 have coord (j:ι):(∑' k,a k*(v k j)^2*Real.cos (φ k))=0:=by
  let line (t:ℝ) (i:ι):=x i+if i=j then t else 0
  have hl:Continuous line:=by
   apply continuous_pi;intro i;by_cases e:i=j<;>simp [line,e]<;>fun_prop
  have hzero:line 0=x:=by ext;simp [line]
  have Np:∀ᶠ t in 𝓝 (0:ℝ),line t∈U:=
   hl.continuousAt.eventually_mem (hU.mem_nhds (hzero▸hx))
  apply jm a (fun k=>v k j) φ ha (hb j) (hc j);filter_upwards [Np] with t ht
  have dot (k:κ):(∑ i,v k i*line t i)=φ k+t*v k j:=by
   simp [line,mul_add,Finset.sum_add_distrib,mul_ite,φ,mul_comm t]
  simpa only [dot,Pi.zero_apply] using h (line t) ht
 have hs (j:ι):Summable (fun k=>a k*(v k j)^2*Real.cos (φ k)):=
  gR _ _ (hc j) (fun _=>Real.abs_cos_le_one _)
 calc
  _=∑' k,∑ j,a k*(v k j)^2*Real.cos (φ k):=by
   apply tsum_congr;intro k;simp only [φ,Finset.mul_sum,Finset.sum_mul]
  _=∑ j,∑' k,a k*(v k j)^2*Real.cos (φ k):=Summable.tsum_finsetSum (fun j _=>hs j)
  _=0:=by simp only [coord,sum_const_zero]
lemma lC {ι κ:Type*} [Fintype ι]
  (a:κ->ℝ) (v:κ->ι->ℝ) (U:Set (ι->ℝ)) (hU:IsOpen U)
  (wO:∀ m:ℕ,Summable (fun k=> |a k| *(1+∑ i,(v k i)^2)^m))
  (zero:∀ x∈U,(∑' k,a k*Real.cos (∑ i,v k i*x i))=0)
  (P:Polynomial ℝ) (x:ι->ℝ) (hx:x∈U):
  (∑' k,a k*P.eval (∑ i,(v k i)^2)*Real.cos (∑ i,v k i*x i))=0:=by
 classical
 let R (k:κ):=∑ i,(v k i)^2
 have hr (k:κ):0≤R k:=Finset.sum_nonneg fun _ _=>sq_nonneg _
 have hpow (m:ℕ) (k:κ): |a k*R k^m| ≤ |a k| *(1+R k)^m:=by
  rw [abs_mul,abs_of_nonneg (pow_nonneg (hr k) _)];exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hr k) (by linarith) m) (abs_nonneg _)
 have sm (m:ℕ):Summable (fun k=> |a k*R k^m|):=
  (wO m).of_norm_bounded fun k=>by simpa only [Real.norm_eq_abs,abs_abs] using hpow m k
 have hs (m:ℕ) (b:κ->ℝ) (hb:∀ k, |b k| ≤1+R k):
   Summable (fun k=> |(a k*R k^m)*b k|):=by
  apply (wO (m+1)).of_norm_bounded
  intro k
  simp only [Real.norm_eq_abs,abs_abs]
  rw [abs_mul,pow_succ,← mul_assoc]
  exact mul_le_mul (hpow m k) (hb k) (abs_nonneg _)
   (mul_nonneg (abs_nonneg _) (pow_nonneg (by linarith [hr k]) _))
 have one (j:ι) (k:κ):(v k j)^2≤R k:=
  Finset.single_le_sum (s:=univ) (fun i _=>sq_nonneg (v k i)) (mem_univ j)
 have mon (m:ℕ):∀ y∈U,
   (∑' k,(a k*R k^m)*Real.cos (∑ i,v k i*y i))=0:=by
  induction m with
  | zero=>simpa only [pow_zero,mul_one] using zero
  | succ m ih=>
   have a1 (j:ι):Summable (fun k=> |a k*R k^m*v k j|):=by
    apply hs m;intro k;nlinarith [sq_nonneg (|v k j| -1),sq_abs (v k j),one j k,hr k]
   have a2 (j:ι):Summable (fun k=> |a k*R k^m*(v k j)^2|):=by
    apply hs m;intro k;rw [abs_of_nonneg (sq_nonneg _)];linarith [one j k]
   simpa only [pow_succ,mul_assoc,R] using
    mN (fun k=>a k*R k^m) v U hU (sm m) a1 a2 ih
 let c (k:κ):=Real.cos (∑ i,v k i*x i)
 have hc (m:ℕ):Summable (fun k=>(a k*R k^m)*c k):=
  gR _ c (sm m) fun _=>Real.abs_cos_le_one _
 calc
  _=∑' k,∑ m∈range (P.natDegree+1),P.coeff m*((a k*R k^m)*c k):=by
   apply tsum_congr;intro k;change a k*P.eval (R k)*c k=_;rw [Polynomial.eval_eq_sum_range,Finset.mul_sum,Finset.sum_mul];apply Finset.sum_congr rfl;intro m _;ring
  _=∑ m∈range (P.natDegree+1),∑' k,P.coeff m*((a k*R k^m)*c k):=
   Summable.tsum_finsetSum (fun m _=>(hc m).mul_left _)
  _=0:=by
   simp only [tsum_mul_left,c,mon _ x hx,mul_zero,Finset.sum_const_zero]
end eF
namespace eF
lemma pO {κ:Type*} (a R:κ->ℝ) (hR:∀ k,0≤R k)
  (h:∀ m:ℕ,Summable (fun k=> |a k| *(1+R k)^m)) (P:Polynomial ℝ):
  Summable (fun k=> |a k*P.eval (R k)|):=by
 induction P using Polynomial.induction_on' with
 | add p q hp hq=>
  apply (hp.add hq).of_norm_bounded
  intro k
  simp only [Polynomial.eval_add,mul_add,Real.norm_eq_abs,abs_abs]
  exact abs_add_le _ _
 | monomial m c=>
  apply ((h m).mul_left |c|).of_norm_bounded
  intro k
  simp only [Polynomial.eval_monomial,Real.norm_eq_abs,abs_abs,abs_mul,
   abs_of_nonneg (pow_nonneg (hR k) m)]
  have hp:=mul_le_mul_of_nonneg_left
   (pow_le_pow_left₀ (hR k) (show R k≤1+R k by linarith) m)
   (mul_nonneg (abs_nonneg c) (abs_nonneg (a k)))
  linarith only [hp]
end eF
open Finset WithLp MeasureTheory
namespace ag
lemma omega_zero {d:ℕ} (hd:3≤d):eo d 0=1:=by
 let j:Fin d:=⟨0,by omega⟩;obtain ⟨μ,vB,hS,hI⟩:=ft j;let:IsProbabilityMeasure μ:=vB;have e:=aY.a4 j hd μ hS hI 0 0;simpa [eo] using e.symm
lemma yx {ι:Type*} [Countable ι] (o:ι) {d:ℕ} (hd:3≤d)
  (w:ι->ℝ) (v:ι->Fin d->ℝ) (δ B:ℝ) (P:Polynomial ℝ)
  (kQ:0≤δ) (hB:0<B) (hP:P.eval 0=1)
  (hc:∀ s:ℝ,0≤ s->-B≤P.eval (s^2)*eo d (s/(2*Real.pi)))
  (wp:∀ k,0≤w k) (wo:w o=δ^2) (vo:v o=0)
  (wm:∑' k,w k≤δ)
  (wO:∀ m:ℕ,Summable (fun k=> |w k| *(1+∑ i,(v k i)^2)^m))
  (U:Set (Fin d->ℝ)) (hU:IsOpen U) (sphere:∀ x,(∑ i,(x i)^2)=1->x∈U)
  (vanish:∀ x∈U,(∑' k,w k*Real.cos (∑ i,v k i*x i))=0):
  δ≤B/(1+B):=by
 let R (k:ι):=∑ i,(v k i)^2
 let s (k:ι):=‖(toLp 2 (v k):EuclideanSpace ℝ (Fin d))‖
 have ss (k:ι):(s k)^2=R k:=EuclideanSpace.real_norm_sq_eq _
 let H (k:ι):=P.eval (R k)*eo d (s k/(2*Real.pi))
 have sw:Summable w:=by
  simpa [abs_of_nonneg,wp] using wO 0
 have lr (k:ι):0≤R k:=sum_nonneg fun _ _=>sq_nonneg _
 have a:=eF.pO w R lr wO P
 have az (x:EuclideanSpace ℝ (Fin d)) (hx:‖x‖=1):
   (∑' k,(w k*P.eval (R k))*Real.cos (∑ i,v k i*x i))=0:=by
  have S4:(∑ i,(x i)^2)=1:=by rw [← EuclideanSpace.real_norm_sq_eq,hx];norm_num
  exact eF.lC w v U hU wO vanish P x.ofLp (sphere x.ofLp S4)
 obtain ⟨sum,zero⟩:=jQ hd _ v a az
 have lo (k:ι):-B≤H k:=by simpa only [H,ss k] using hc (s k) (norm_nonneg _)
 have ho:H o=1:=by simp [H,R,s,vo,hP,omega_zero hd]
 apply jS o w H δ B kQ hB wp wo sw wm ho lo
 ·simpa only [H,s,mul_assoc] using sum
 ·simpa only [H,s,mul_assoc] using zero
end ag
open Set MeasureTheory Function
open scoped Topology ContDiff Manifold
namespace ag
lemma jn {T E:Type*} [TopologicalSpace T] [TopologicalSpace E]
  [T2Space T] [AddGroup T] [IsTopologicalAddGroup T]
  (K:Set T) (D:Set E) (p:E->T) (MW:Continuous p)
  (hK:IsCompact K) (hD:IsCompact D)
  (avoid:∀ k∈K,∀ l∈K,∀ x∈D,k+p x≠l):
  ∃ V:Set T,IsOpen V∧K⊆V∧∃ U:Set E,IsOpen U∧D⊆U∧
   ∀ k∈V,∀ l∈V,∀ x∈U,k+p x≠l:=by
 let B:Set ((T×T)×E):={z | z.1.1+p z.2≠z.1.2}
 have S5:IsOpen B:=(isClosed_eq
  ((continuous_fst.comp continuous_fst).add (MW.comp continuous_snd))
  (continuous_snd.comp continuous_fst)).isOpen_compl
 obtain ⟨W,U,hW,hU,S6,KR,S7⟩:=generalized_tube_lemma (hK.prod hK) hD S5
  (fun z hz=>avoid z.1.1 hz.1.1 z.1.2 hz.1.2 z.2 hz.2)
 obtain ⟨V,V',hV,S9,EJ,Qv,vm⟩:=generalized_tube_lemma hK hK hW S6
 exact ⟨V∩V',hV.inter S9,subset_inter EJ Qv,U,hU,KR,fun k hk l hl x hx=>
  S7 (show ((k,l),x)∈W×ˢ U from ⟨vm (show (k,l)∈V×ˢ V' from ⟨hk.1,hl.2⟩),hx⟩)⟩
abbrev kE (d:ℕ):=Fin d->UnitAddCircle
def kr {d:ℕ} (L:ℝ) (x:Fin d->ℝ):kE d:=
 fun i=>((x i/L:ℝ):UnitAddCircle)
lemma vC {d:ℕ} (K V:Set (kE d)) (hK:IsCompact K)
  (hV:IsOpen V) (EJ:K⊆V):
  ∃ g:kE d->ℝ,Continuous g∧
   ContDiff ℝ ∞ (fun x:Fin d->ℝ=>g (fun i=>(x i:UnitAddCircle)))∧
   (∀ z,0≤g z∧g z≤1)∧(∀ z∈K,g z=1)∧support g⊆V:=by
 classical
 let emb (z:kE d):Fin d->ℂ:=fun i=>(AddCircle.toCircle (z i):ℂ)
 have ec:Continuous emb:=continuous_pi fun i=>
  continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp (continuous_apply i))
 have ei:Injective emb:=by
  intro z w h;funext i;apply AddCircle.injective_toCircle one_ne_zero;apply Subtype.ext;exact congrFun h i
 let W:=(emb '' Vᶜ)ᶜ
 have hW:IsOpen W:=((hV.isClosed_compl.isCompact.image ec).isClosed).isOpen_compl
 have eE:emb '' K⊆W:=by
  rintro _ ⟨z,hz,rfl⟩ ⟨y,hy,he⟩;exact hy ((ei he).symm▸EJ hz)
 obtain ⟨F,hF,Tj,Tk,Tl⟩:=exists_contMDiff_support_eq_eq_one_iff
  (n:=(⊤:ℕ∞)) (𝓘(ℝ,Fin d->ℂ)) hW (hK.image ec).isClosed eE
 have sm:ContDiff ℝ ∞ F:=hF.contDiff
 refine ⟨F∘emb,sm.continuous.comp ec,?_,fun z=>Tj ⟨_,rfl⟩,
  fun z hz=>(Tl _).mp ⟨_,hz,rfl⟩,?_⟩
 ·apply sm.comp
  apply contDiff_pi.mpr;intro i;change ContDiff ℝ ∞ (fun x:Fin d->ℝ=>(AddCircle.toCircle ((x i:ℝ):UnitAddCircle):ℂ));simp only [AddCircle.toCircle_apply_mk,Circle.coe_exp];apply (Complex.contDiff_exp (𝕜:=ℝ)).comp;exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_apply ℝ ℝ i))).mul contDiff_const
 ·intro z hz
  by_contra AI;have ht:emb z∈W:=Tk▸(show emb z∈support F from hz);exact ht ⟨z,AI,rfl⟩
lemma vD {d:ℕ} (L:ℝ) (K:Set (kE d)) (hK:IsCompact K)
  (avoid:∀ k∈K,∀ l∈K,∀ x:Fin d->ℝ,(∑ i,(x i)^2)=1->k+kr L x≠l):
  ∃ (g:kE d->ℝ) (U:Set (Fin d->ℝ)),Continuous g∧
   ContDiff ℝ ∞ (fun x:Fin d->ℝ=>g (fun i=>(x i:UnitAddCircle)))∧
   (∀ z,0≤g z∧g z≤1)∧(∀ z∈K,g z=1)∧IsOpen U∧
   (∀ x:Fin d->ℝ,(∑ i,(x i)^2)=1->x∈U)∧
   ∀ x∈U,∀ z,g z*g (z+kr L x)=0:=by
 let D:Set (Fin d->ℝ):={x | (∑ i,(x i)^2)=1}
 let E:=EuclideanSpace ℝ (Fin d)
 have hD:IsCompact D:=by
  convert (isCompact_sphere (0:E) 1).image (PiLp.continuous_ofLp 2 _) using 1;ext x;simp only [D,mem_ofPred_eq,mem_image,Metric.mem_sphere,dist_zero_right];constructor
  ·intro hx
   have h:=EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x);exact ⟨_,by nlinarith only [h,hx,norm_nonneg (WithLp.toLp 2 x)],rfl⟩
  ·rintro ⟨y,hy,rfl⟩
   rw [← EuclideanSpace.real_norm_sq_eq,hy];norm_num
 have pc:Continuous (kr (d:=d) L):=continuous_pi (fun i=>
  (AddCircle.continuous_mk' (1:ℝ)).comp ((continuous_apply i:Continuous (fun x:Fin d->ℝ=>x i)).div_const L))
 obtain ⟨V,hV,EJ,U,hU,KR,h⟩:=jn K D _ pc hK hD avoid
 obtain ⟨g,gc,gs,gr,gK,gV⟩:=vC K V hK hV EJ
 refine ⟨g,U,gc,gs,gr,gK,hU,fun _=> @KR _,fun x hx z=> ?_⟩
 by_contra! hh
 have hz:=(mul_ne_zero_iff.mp hh)
 exact h z (gV hz.1) _ (gV hz.2) x hx rfl
end ag
open MeasureTheory Finset Complex UnitAddTorus
open scoped ComplexConjugate Real
namespace eF
lemma fu {ι:Type*} [Fintype ι]:(volume:Measure (UnitAddTorus ι))=
  Measure.pi (fun _:ι=>(AddCircle.haarAddCircle:Measure UnitAddCircle)):=by
 change Measure.pi _=Measure.pi _
 congr 1
 funext i
 rw [AddCircle.volume_eq_smul_haarAddCircle]
 simp
lemma rG {ι:Type*} [Fintype ι]
  (n:ι->ℤ) (x y:UnitAddTorus ι):mFourier n (x+y)=mFourier n x*mFourier n y:=by
 simp [mFourier,AddCircle.toCircle_add,Finset.prod_mul_distrib]
lemma cq {ι:Type*} [Fintype ι] (g:UnitAddTorus ι->ℂ)
  (x:UnitAddTorus ι) (n:ι->ℤ):
  mFourierCoeff (fun t=>g (t+x)) n=mFourier n x*mFourierCoeff g n:=by
 have inv:mFourier n x*mFourier (-n) x=1:=by
  rw [← mFourier_add,add_neg_cancel,mFourier_zero,ContinuousMap.one_apply]
 have eq (t:UnitAddTorus ι):
   mFourier (-n) t *g (t+x)=mFourier n x*(mFourier (-n) (t+x)*g (t+x)):=by
  rw [rG]
  calc
   _=(mFourier n x*mFourier (-n) x)*(mFourier (-n) t*g (t+x)):=by rw [inv,one_mul]
   _=_:=by ring
 simp only [mFourierCoeff,smul_eq_mul,eq,integral_const_mul]
 let μ:=Measure.pi (fun _:ι=>(AddCircle.haarAddCircle:Measure UnitAddCircle))
 change (mFourier n) x*(∫ t,(mFourier (-n)) (t+x)*g (t+x) ∂μ)=
  (mFourier n) x*(∫ t,(mFourier (-n)) t*g t ∂μ)
 exact congrArg _ (integral_add_right_eq_self (μ:=μ) (fun t=>mFourier (-n) t *g t) x)
lemma o2 {ι:Type*} [Fintype ι] (g:C(UnitAddTorus ι,ℂ))
  (x:UnitAddTorus ι):
  HasSum (fun n=>((‖mFourierCoeff g n‖^2:ℝ):ℂ)*mFourier n x)
   (∫ t,conj (g t)*g (t+x)):=by
 rw [fu]
 let μ:=Measure.pi (fun _:ι=>(AddCircle.haarAddCircle:Measure UnitAddCircle))
 let G:C(UnitAddTorus ι,ℂ):=⟨fun t=>g (t+x),g.continuous.comp (continuous_id.add continuous_const)⟩
 have h:=hasSum_prod_mFourierCoeff (g.toLp 2 μ ℂ) (G.toLp 2 μ ℂ)
 have hm:(∫ t,conj ((g.toLp 2 μ ℂ) t)*(G.toLp 2 μ ℂ) t ∂μ)=
   ∫ t,conj (g t)*g (t+x) ∂μ:=by
  apply integral_congr_ae
  filter_upwards [g.coeFn_toLp (p:=2) (𝕜:=ℂ) μ,G.coeFn_toLp (p:=2) (𝕜:=ℂ) μ]
   with t hg hG
  rw [hg,hG]
  rfl
 change HasSum _ (∫ t,conj (g t)*g (t+x) ∂μ)
 rw [← hm]
 apply h.congr_fun
 intro n
 have co (f:C(UnitAddTorus ι,ℂ)):
   mFourierCoeff (f.toLp 2 μ ℂ) n=mFourierCoeff f n:=mFourierCoeff_toLp f n
 rw [co g,co G]
 symm
 change conj (mFourierCoeff g n)*mFourierCoeff (fun t=>g (t+x)) n=_
 rw [cq]
 rw [show conj (mFourierCoeff g n)*(mFourier n x*mFourierCoeff g n)=
  (conj (mFourierCoeff g n)*mFourierCoeff g n)*mFourier n x by ring]
 rw [Complex.conj_mul',Complex.ofReal_pow]
lemma cI {ι:Type*} [Fintype ι] (n:ι->ℤ) (x:ι->ℝ):
  mFourier n (fun i=>(x i:UnitAddCircle))=Complex.exp ((↑(∑ i,2*π*(n i:ℝ)*x i):ℂ)*Complex.I):=by
 simp only [UnitAddTorus.mFourier,ContinuousMap.coe_mk,fourier_coe_apply,Complex.ofReal_one,div_one]
 rw [← Complex.exp_sum,Complex.ofReal_sum,Finset.sum_mul]
 congr 1
 apply Finset.sum_congr rfl
 intro i _
 push_cast
 ring
lemma cO {ι:Type*} [Fintype ι] (g:C(UnitAddTorus ι,ℝ))
  (L:ℝ) (x:ι->ℝ):
  HasSum (fun n=>‖mFourierCoeff (fun t=>(g t:ℂ)) n‖^2*
   Real.cos (∑ i,(2*π*(n i:ℝ)/L)*x i))
   (∫ t,g t *g (t+fun i=>((x i/L:ℝ):UnitAddCircle))):=by
 let G:C(UnitAddTorus ι,ℂ):=⟨fun t=>(g t:ℂ),Complex.continuous_ofReal.comp g.continuous⟩
 let u:UnitAddTorus ι:=fun i=>((x i/L:ℝ):UnitAddCircle)
 have h:=RCLike.hasSum_re ℂ (o2 G u)
 have hm:(∫ t,conj (G t)*G (t+u))=(↑(∫ t,g t*g (t+u)):ℂ):=by
  rw [← integral_complex_ofReal];apply integral_congr_ae;exact ae_of_all _ (fun t=>by simp [G])
 change HasSum (fun n=>((↑(‖mFourierCoeff G n‖^2:ℝ):ℂ)*mFourier n u).re)
   (∫ t,conj (G t)*G (t+u)).re at h
 rw [hm,Complex.ofReal_re] at h
 apply h.congr_fun
 intro n
 change ‖mFourierCoeff G n‖^2*_=_
 simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
 rw [show mFourier n u=_ from cI n (fun i=>x i/L),Complex.exp_ofReal_mul_I_re]
 congr 2
 apply Finset.sum_congr rfl
 intro i _
 ring
end eF
open Filter
open scoped Topology ContDiff
namespace eF
lemma jT {ι:Type*} [Fintype ι] (g:UnitAddTorus ι->ℂ)
  (smooth:ContDiff ℝ ∞ (fun y:ι->ℝ=>g (fun i=>(y i:UnitAddCircle)))) (w:ι->ℝ):
  ∃ G:C(UnitAddTorus ι,ℂ),
   ContDiff ℝ ∞ (fun y:ι->ℝ=>G (fun i=>(y i:UnitAddCircle)))∧
   ∀ (x:UnitAddTorus ι) (t:ℝ),
    HasDerivAt (fun s:ℝ=>g (x+fun i=>((s*w i:ℝ):UnitAddCircle)))
     (G (x+fun i=>((t*w i:ℝ):UnitAddCircle))) t:=by
 let kn (y:ι->ℝ):UnitAddTorus ι:=fun i=>(y i:UnitAddCircle)
 let f:=g∘kn
 let G (x:UnitAddTorus ι):=deriv (fun s:ℝ=>g (x+kn (s•w))) 0
 have HT:IsOpenQuotientMap kn:=
  IsOpenQuotientMap.piMap (fun _:ι=>QuotientAddGroup.isOpenQuotientMap_mk)
 have add (y z:ι->ℝ):kn (y+z)=kn y+kn z:=by rfl
 have diff (y:ι->ℝ) (t:ℝ):HasDerivAt (fun s:ℝ=>g (kn y+kn (s•w)))
   (fderiv ℝ f (y+t•w) w) t:=by
  have inner:HasDerivAt (fun s:ℝ=>y+s•w) w t:=by
   simpa only [one_smul] using ((hasDerivAt_id' t).smul_const w).const_add y
  exact ((smooth.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt t inner)
 have eval (y:ι->ℝ):G (kn y)=fderiv ℝ f y w:=by
  simpa only [G,zero_smul,add_zero] using (diff y 0).deriv
 have OU:ContDiff ℝ ∞ (G∘kn):=by
  have hh:ContDiff ℝ ∞ (fun y=>fderiv ℝ f y w):=
   (smooth.fderiv_right (by simp)).clm_apply contDiff_const
  simpa only [Function.comp_def,eval] using hh
 have nF:Continuous G:=HT.continuous_comp_iff.mp OU.continuous
 refine ⟨⟨G,nF⟩,OU,?_⟩
 intro x t
 obtain ⟨y,rfl⟩:=HT.surjective x
 change HasDerivAt (fun s:ℝ=>g (kn y+kn (s•w))) (G (kn y+kn (t•w))) t
 rw [← add,eval]
 exact diff y t
end eF
open Finset MeasureTheory UnitAddTorus Complex
open scoped Topology ContDiff Real
namespace eF
lemma lD {ι:Type*} [Fintype ι] (g G:C(UnitAddTorus ι,ℂ))
  (w:ι->ℝ) (hG:∀ (x:UnitAddTorus ι) (t:ℝ),
   HasDerivAt (fun s:ℝ=>g (x+fun i=>((s*w i:ℝ):UnitAddCircle)))
    (G (x+fun i=>((t*w i:ℝ):UnitAddCircle))) t) (n:ι->ℤ):
  mFourierCoeff G n=(↑(∑ i,2*π*(n i:ℝ)*w i):ℂ)*Complex.I*mFourierCoeff g n:=by
 let μ:=Measure.pi (fun _:ι=>(AddCircle.haarAddCircle:Measure UnitAddCircle))
 let u (s:ℝ):UnitAddTorus ι:=fun i=>((s*w i:ℝ):UnitAddCircle)
 let f (s:ℝ) (x:UnitAddTorus ι):=mFourier (-n) x*g (x+u s)
 let d (s:ℝ) (x:UnitAddTorus ι):=mFourier (-n) x*G (x+u s)
 have HU (s:ℝ):Continuous (f s):=
  (mFourier (-n)).continuous.mul (g.continuous.comp (continuous_id.add continuous_const))
 have MX (s:ℝ):Continuous (d s):=
  (mFourier (-n)).continuous.mul (G.continuous.comp (continuous_id.add continuous_const))
 have KS (s:ℝ) (x:UnitAddTorus ι):‖d s x‖≤‖G‖:=by
  have unit:‖mFourier (-n) x‖=1:=by simp [mFourier,Circle.norm_coe]
  simpa only [d,norm_mul,unit,one_mul] using G.norm_coe_le_norm (x+u s)
 have df:=(hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ)
  (F:=f) (F':=d) (x₀:=(0:ℝ)) (s:=Set.univ) (bound:=fun _=>‖G‖) Filter.univ_mem
  (Filter.Eventually.of_forall fun s=>(HU s).aestronglyMeasurable)
  ((HU 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  (MX 0).aestronglyMeasurable (ae_of_all _ (fun x s _=>KS s x))
  (integrable_const _) (ae_of_all _ (fun x s _=>(hG x s).const_mul _))).2
 let b:ℝ:=∑ i,2*π*(n i:ℝ)*w i
 have shift (s:ℝ):(∫ x,f s x ∂μ)=
   Complex.exp ((s:ℂ)*((b:ℂ)*Complex.I))*mFourierCoeff g n:=by
  change mFourierCoeff (fun x=>g (x+u s)) n=_
  rw [cq,cI n (fun i=>s*w i)]
  congr 2
  have e:(∑ i,2*π*(n i:ℝ)*(s*w i))=s*b:=by
   rw [show s*b=∑ i,s*(2*π*(n i:ℝ)*w i) by simp only [b,Finset.mul_sum]];apply Finset.sum_congr rfl;intro i _;ring
  rw [e,Complex.ofReal_mul,mul_assoc]
 have du:u 0=0:=by ext i;simp [u]
 have Tn:(∫ x,d 0 x ∂μ)=mFourierCoeff G n:=by
  simp only [d,du,add_zero,mFourierCoeff,smul_eq_mul];rfl
 rw [Tn] at df
 simp_rw [shift] at df
 have ex:HasDerivAt (fun s:ℝ=>Complex.exp ((s:ℂ)*((b:ℂ)*Complex.I))*mFourierCoeff g n)
   ((b:ℂ)*Complex.I*mFourierCoeff g n) 0:=by
  have MY:HasDerivAt (fun s:ℝ=>(s:ℂ)) 1 (0:ℝ):=by
   simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one] using! (Complex.ofRealCLM.hasDerivAt (x:=(0:ℝ)))
  simpa using ((MY.mul_const ((b:ℂ)*Complex.I)).cexp.mul_const (mFourierCoeff g n))
 exact df.unique ex
end eF
open MeasureTheory Finset UnitAddTorus
open scoped ContDiff Real
namespace eF
lemma jo {ι:Type*} [Fintype ι] (g:C(UnitAddTorus ι,ℂ)):
  Summable (fun n=>‖mFourierCoeff g n‖^2):=by
 let μ:=Measure.pi (fun _:ι=>(AddCircle.haarAddCircle:Measure UnitAddCircle))
 apply (hasSum_sq_mFourierCoeff (g.toLp 2 μ ℂ)).summable.congr
 intro n
 exact congrArg (fun z:ℂ=>‖z‖^2) (mFourierCoeff_toLp g n)
lemma wt {ι:Type*} [Fintype ι] (L:ℝ) (g:C(UnitAddTorus ι,ℂ))
  (smooth:ContDiff ℝ ∞ (fun y:ι->ℝ=>g (fun i=>(y i:UnitAddCircle)))) (m:ℕ):
  Summable (fun n=>‖mFourierCoeff g n‖^2*(1+∑ i,(2*π*(n i:ℝ)/L)^2)^m):=by
 classical
 induction m generalizing g with
 | zero=>simpa using jo g
 | succ m ih=>
  choose G hs der using fun j:ι=>jT g smooth (Pi.single j (1/L))
  have weight (j:ι) (n:ι->ℤ):
    ‖mFourierCoeff (G j) n‖^2=‖mFourierCoeff g n‖^2*(2*π*(n j:ℝ)/L)^2:=by
   have hh:=lD g (G j) (Pi.single j (1/L)) (der j) n
   have e:(∑ i,2*π*(n i:ℝ)*((Pi.single j (1/L):ι->ℝ) i))=2*π*(n j:ℝ)/L:=by
    rw [Finset.sum_eq_single j]
    ·simp [div_eq_mul_inv]
    ·intro i _ h
     simp [Pi.single_eq_of_ne h]
    ·simp
   rw [e] at hh
   rw [hh]
   simp only [norm_mul,Complex.norm_real,Complex.norm_I,Real.norm_eq_abs,mul_one,mul_pow,sq_abs]
   ring
  let R (n:ι->ℤ):=∑ i,(2*π*(n i:ℝ)/L)^2
  have Qy (S:Finset ι):Summable (fun n=>∑ j∈S,‖mFourierCoeff (G j) n‖^2*(1+R n)^m):=by
   induction S using Finset.induction_on with
   | empty=>simp
   | insert j S hj hi=>
    simpa only [Finset.sum_insert hj] using (ih (G j) (hs j)).add hi
  apply ((ih g smooth).add (Qy Finset.univ)).congr
  intro n
  simp only [weight]
  change _+(∑ j,‖mFourierCoeff g n‖^2*(2*π*(n j:ℝ)/L)^2*(1+R n)^m)=
   ‖mFourierCoeff g n‖^2*(1+R n)^(m+1)
  rw [← Finset.sum_mul,← Finset.mul_sum]
  change ‖mFourierCoeff g n‖^2*(1+R n)^m+‖mFourierCoeff g n‖^2*R n*(1+R n)^m=_
  ring
lemma BJ {ι:Type*} [Fintype ι] (L:ℝ) (g:C(UnitAddTorus ι,ℝ))
  (smooth:ContDiff ℝ ∞ (fun y:ι->ℝ=>g (fun i=>(y i:UnitAddCircle)))) (m:ℕ):
  Summable (fun n=> |‖mFourierCoeff (fun t=>(g t:ℂ)) n‖^2| *
   (1+∑ i,(2*π*(n i:ℝ)/L)^2)^m):=by
 let G:C(UnitAddTorus ι,ℂ):=⟨fun t=>(g t:ℂ),Complex.continuous_ofReal.comp g.continuous⟩
 have h:ContDiff ℝ ∞ (fun y:ι->ℝ=>G (fun i=>(y i:UnitAddCircle))):=
  Complex.ofRealCLM.contDiff.comp smooth
 apply (wt L G h m).congr
 intro n
 rw [abs_of_nonneg (sq_nonneg (‖mFourierCoeff (fun t=>(g t:ℂ)) n‖))]
 rfl
end eF
open MeasureTheory UnitAddTorus
open scoped Real ContDiff
namespace ag
lemma jU {d:ℕ} (hd:3≤d) (L B:ℝ) (P:Polynomial ℝ)
  (hB:0<B) (hP:P.eval 0=1)
  (hc:∀ s:ℝ,0≤ s->-B≤P.eval (s^2)*eo d (s/(2*π)))
  (K:Set (kE d)) (hK:IsCompact K)
  (avoid:∀ k∈K,∀ l∈K,∀ x:Fin d->ℝ,(∑ i,(x i)^2)=1->k+kr L x≠l):
  volume.real K≤B/(1+B):=by
 classical
 obtain ⟨g,U,gc,gs,KT,gK,hU,sphere,off⟩:=vD L K hK avoid
 let G:C(UnitAddTorus (Fin d),ℝ):=⟨g,gc⟩
 let w (n:Fin d->ℤ):=‖mFourierCoeff (fun t=>(g t:ℂ)) n‖^2
 let v (n:Fin d->ℤ) (i:Fin d):=2*π*(n i:ℝ)/L
 let δ:ℝ:=∫ t,g t
 have gpos (t):=(KT t).1
 have gI:Integrable g:=gc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
 have mass:volume.real K≤δ:=by
  rw [← integral_indicator_one hK.measurableSet];apply integral_mono ((integrable_const (1:ℝ)).indicator hK.measurableSet) gI;intro t;by_cases ht:t∈K
  ·simp [ht,gK t ht]
  ·simp [ht,gpos]
 apply mass.trans
 apply yx (0:Fin d->ℤ) hd w v δ B P (integral_nonneg gpos) hB hP hc
  (fun n=>sq_nonneg _) _ _ _ (eF.BJ L G gs) U hU sphere
 ·intro x hx
  have h:=(eF.cO G L x).tsum_eq;have z:(∫ t,g t *g (t+kr L x))=0:=by simp_rw [off x hx];simp
  exact h.trans z
 ·have coeff:mFourierCoeff (fun t=>(g t:ℂ)) (0:Fin d->ℤ)=(δ:ℂ):=by
   simp only [mFourierCoeff,neg_zero,mFourier_zero,ContinuousMap.one_apply,one_smul];change (∫ t,(g t:ℂ) ∂Measure.pi (fun _:Fin d=>(AddCircle.haarAddCircle:Measure UnitAddCircle)))=_;rw [← eF.fu,integral_complex_ofReal]
  change ‖mFourierCoeff (fun t=>(g t:ℂ)) (0:Fin d->ℤ)‖^2=δ^2;rw [coeff,Complex.norm_real,Real.norm_eq_abs,sq_abs]
 ·ext i
  simp [v]
 ·have h:=(eF.cO G L 0).tsum_eq
  have z:(∑' n,w n)=∫ t,g t*g t:=by
   simpa [w,G,show (fun _:Fin d=>(0:UnitAddCircle))=0 from rfl] using h
  rw [z];apply integral_mono ((gc.mul gc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) gI;exact fun t=>mul_le_of_le_one_right (KT t).1 (KT t).2
end ag
open MeasureTheory
namespace ag
end ag
end
section
open Filter Set MeasureTheory
open scoped Topology FourierTransform Real
namespace ag
lemma wu (g:ℝ->ℝ) (hg:Continuous g):
  Tendsto (fun t:ℝ=>∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*t*u)*g u) atTop (𝓝 0):=by
 classical
 let S:=Ioc (-1:ℝ) 1
 let f:ℝ->ℂ:=S.indicator fun u=>(g u:ℂ)
 have hm:MeasurableSet S:=measurableSet_Ioc
 have h:=(Real.tendsto_integral_exp_smul_cocompact f).mono_left atTop_le_cocompact
 have hr:=(Complex.continuous_re.tendsto 0).comp h
 change Tendsto _ atTop (𝓝 (0:ℝ)) at hr
 convert hr using 1
 funext t
 change _=(∫ u:ℝ,Real.fourierChar (-(u*t))•f u).re
 have eq:(fun u:ℝ=>Real.fourierChar (-(u*t))•f u)=
   S.indicator (fun u=>(Complex.exp ((2*Real.pi*(-(u*t)):ℝ)*Complex.I))*(g u:ℂ)):=by
  funext u
  by_cases hu:u∈S<;>simp [f,hu,Circle.smul_def,Real.fourierChar_apply]
 rw [eq,integral_indicator hm,intervalIntegral.integral_of_le (by norm_num)]
 let b (u:ℝ):=Complex.exp ((2*Real.pi*(-(u*t)):ℝ)*Complex.I)*(g u:ℂ)
 have hb:Continuous b:=by dsimp [b];fun_prop
 have hi:IntegrableOn b S:=hb.integrableOn_Icc.mono_set Ioc_subset_Icc_self
 change _=(∫ u in S,b u).re
 change _=RCLike.re (∫ u in S,b u)
 rw [← integral_re hi]
 apply setIntegral_congr_fun hm
 intro u _
 change _=(Complex.exp (↑(2*Real.pi*(-(u*t)))*Complex.I)*(g u:ℂ)).re
 rw [Complex.mul_re,Complex.exp_re]
 simp [mul_left_comm,mul_comm,mul_assoc]
lemma fP {d:ℕ} (hd:3≤d):
  Continuous (eo d)∧(∀ t:ℝ, |eo d t| ≤1)∧
   Tendsto (eo d) atTop (𝓝 0):=by
 let a:ℝ:=((d:ℝ)-3)/2
 have ha:0≤a:=by
  dsimp [a];have h:(3:ℝ)≤(d:ℝ):=by exact_mod_cast hd
  linarith
 let g (u:ℝ):=(1-u^2)^a
 have cg:Continuous g:=
  (Real.continuous_rpow_const ha).comp (by fun_prop:Continuous (fun u:ℝ=>1-u^2))
 let D:=∫ u in (-1:ℝ)..1,g u
 have pd:0<D:=by
  apply intervalIntegral.intervalIntegral_pos_of_pos_on (cg.intervalIntegrable _ _)
  ·intro u hu
   apply Real.rpow_pos_of_pos;nlinarith [mul_pos (sub_pos.mpr hu.2) (show 0<u+1 by linarith [hu.1])]
  ·norm_num
 let F (t u:ℝ):=Real.cos (2*π*t*u)*g u
 have Tq (t:ℝ):eo d t=(∫ u in (-1:ℝ)..1,F t u)/D:=rfl
 refine ⟨?_,?_,?_⟩
 ·change Continuous (fun t=>(∫ u in (-1:ℝ)..1,F t u)/D)
  apply Continuous.div_const;apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous';change Continuous (fun z:ℝ×ℝ=>Real.cos (2*π*z.1*z.2)*g z.2);fun_prop
 ·intro t
  rw [Tq t,abs_div,abs_of_pos pd,div_le_one pd,<-Real.norm_eq_abs];apply intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
   (ae_of_all _ fun u hu=> ?_) (cg.intervalIntegrable _ _)
  have wg:0≤g u:=Real.rpow_nonneg
   (by nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (show 0≤u+1 by linarith [hu.1])]) _
  simp only [F,Real.norm_eq_abs,abs_mul,abs_of_nonneg wg];exact mul_le_of_le_one_left wg (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)
 ·change Tendsto (fun t:ℝ=>(∫ u in (-1:ℝ)..1,Real.cos (2*π*t*u)*g u)/D) atTop (𝓝 0)
  simpa only [zero_div] using (wu g cg).div_const D
end ag
end
section
open Finset
namespace ag
def nC {d:ℕ} (u v:Fin d->ℚ):ℝ:=
 Real.sqrt (∑ i,((v i:ℝ)-(u i:ℝ))^2)
def lE (d:ℕ) (Ω:ℝ->ℝ) (b:ℝ):Prop:=
 ∃ (ℓ:ℕ) (U:Fin ℓ->Finset (Fin d->ℚ))
  (Z:Fin ℓ->(Fin d->ℚ)->(Fin d->ℚ)->ℝ) (z a:ℝ),
  z<b∧
  (∀ q (S:Finset (Fin d->ℚ)),S⊆U q->0≤∑ u∈S,∑ v∈S,Z q u v)∧
  1≤z+a-∑ q,∑ u∈U q,∑ v∈U q,Z q u v∧
  ∀ t:ℝ,0≤t→
   0≤z-(∑ q,∑ u∈U q,Z q u u)+a*Ω t-
    ∑ q,∑ u∈U q,∑ v∈(U q).erase u,Z q u v*Ω (nC u v*t)
def lF (d:ℕ) (Ω:ℝ->ℝ) (b:ℝ):Prop:=
 ∃ (m ℓ:ℕ) (U:Fin ℓ->Finset (Fin d->ℤ))
  (Z:Fin ℓ->(Fin d->ℤ)->(Fin d->ℤ)->ℝ) (z a:ℝ),
  0< m∧z<b∧
  (∀ q (S:Finset (Fin d->ℤ)),S⊆U q->0≤∑ u∈S,∑ v∈S,Z q u v)∧
  1≤z+a-∑ q,∑ u∈U q,∑ v∈U q,Z q u v∧
  ∀ t:ℝ,0≤t→
   0≤z-(∑ q,∑ u∈U q,Z q u u)+a*Ω (m*t)-
    ∑ q,∑ u∈U q,∑ v∈(U q).erase u,
     Z q u v*Ω (Real.sqrt (∑ i,((v i-u i:ℤ):ℝ)^2)*t)
lemma dr {ι:Type*} [Fintype ι] (r:ι->ℚ):
  ∃ D:ℕ,0<D∧∃ v:ι->ℤ,∀ i,(v i:ℚ)=D*r i:=by
 classical
 let D:=∏ i,(r i).den
 have hp:0<D:=Finset.prod_pos (fun i _=>(r i).pos)
 refine ⟨D,hp,fun i=>(r i).num*(D/(r i).den:ℕ),?_⟩
 intro i
 have dT:(r i).den∣D:=Finset.dvd_prod_of_mem _ (mem_univ i)
 have he:(D/(r i).den:ℕ)*(r i).den=D:=Nat.div_mul_cancel dT
 have AJ:=Rat.num_div_den (r i)
 change (↑((r i).num*((D/(r i).den:ℕ):ℤ)):ℚ)=D*r i
 simp only [Int.cast_mul,Int.cast_natCast]
 have eQ:((D/(r i).den:ℕ):ℚ)*((r i).den:ℚ)=D:=by exact_mod_cast he
 have ne:((r i).den:ℚ)≠0:=by exact_mod_cast (r i).den_nz
 calc
  _=(D:ℚ)*(((r i).num:ℚ)/(r i).den):=by field_simp;linear_combination (r i).num*eQ
  _=_:=congrArg (fun x:ℚ=>D*x) AJ
lemma AK {d ℓ:ℕ} (U:Fin ℓ->Finset (Fin d->ℚ)):
  ∃ (m:ℕ) (F:(Fin d->ℚ)->(Fin d->ℤ)),0< m∧
   ∀ q u,u∈U q->∀ i,(F u i:ℚ)=m*u i:=by
 classical
 let W:=univ.biUnion U
 obtain ⟨m,hm,v,hv⟩:=dr (fun j:W×Fin d=>j.1.val j.2)
 refine ⟨m,fun u i=>if h:u∈W then v (⟨u,h⟩,i) else 0,hm,?_⟩
 intro q u hu i
 have hW:u∈W:=mem_biUnion.mpr ⟨q,mem_univ _,hu⟩
 simpa [hW] using hv (⟨u,hW⟩,i)
lemma mO {α β:Type*} [DecidableEq α] [DecidableEq β]
  (A:Finset α) (F:α->β) (inj:Set.InjOn F A) {x:α} (hx:x∈A):
  (A.image F).erase (F x)=(A.erase x).image F:=by
 ext y
 simp only [mem_erase,mem_image]
 constructor
 ·rintro ⟨hy,z,hz,rfl⟩
  exact ⟨z,⟨fun eq=>hy (congrArg F eq),hz⟩,rfl⟩
 ·rintro ⟨z,⟨h7,hz⟩,rfl⟩
  exact ⟨fun h=>h7 (inj hz hx h),z,hz,rfl⟩
lemma Df {d:ℕ} {Ω:ℝ->ℝ} {b:ℝ}
  (h:lE d Ω b):lF d Ω b:=by
 classical
 obtain ⟨ℓ,U,Z,z,a,hb,kg,bB,z7⟩:=h
 obtain ⟨m,F,hm,hF⟩:=AK U
 let G (v:Fin d->ℤ) (i:Fin d):ℚ:=(v i:ℚ)/m
 have Ts:(m:ℚ)≠0:=by exact_mod_cast hm.ne'
 have gf q u (hu:u∈U q):G (F u)=u:=by
  funext i;simp [G,hF q u hu i,Ts]
 have inj q:Set.InjOn F (U q):=by
  intro u hu v hv h;simpa only [gf q u hu,gf q v hv] using congrArg G h
 have fg q v (hv:v∈(U q).image F):F (G v)=v:=by
  obtain ⟨u,hu,rfl⟩:=mem_image.mp hv;rw [gf q u hu]
 have distance q u (hu:u∈U q) v (hv:v∈U q):
   Real.sqrt (∑ i,(((F v i-F u i):ℤ):ℝ)^2)=(m:ℝ)*nC u v:=by
  have eq (i:Fin d):
    (((F v i-F u i):ℤ):ℝ)=(m:ℝ)*((v i:ℝ)-(u i:ℝ)):=by
   have h1:(F v i:ℝ)=(m:ℝ)*(v i:ℝ):=by exact_mod_cast hF q v hv i
   have h2:(F u i:ℝ)=(m:ℝ)*(u i:ℝ):=by exact_mod_cast hF q u hu i
   rw [Int.cast_sub,h1,h2,mul_sub]
  simp only [eq,mul_pow,← mul_sum,nC,Real.sqrt_mul (sq_nonneg (m:ℝ)),Real.sqrt_sq (Nat.cast_nonneg m)]
 refine ⟨m,ℓ,fun q=>(U q).image F,fun q u v=>Z q (G u) (G v),z,a,hm,hb,?_,?_,?_⟩
 ·intro q S hS
  have eE:S.image G⊆U q:=by
   intro u hu;obtain ⟨v,hv,rfl⟩:=mem_image.mp hu;obtain ⟨u,hu,h⟩:=mem_image.mp (hS hv);simpa only [← h,gf q u hu] using hu
  have I:Set.InjOn G S:=by
   intro x hx y hy e;simpa only [fg q x (hS hx),fg q y (hS hy)] using congrArg F e
  have hp:=kg q (S.image G) eE;simpa only [sum_image I] using hp
 ·simp only [sum_image (inj _)]
  convert bB using 1;congr 1;apply sum_congr rfl;intro q _;apply sum_congr rfl;intro u hu;exact sum_congr rfl fun v hv=>by rw [gf q u hu,gf q v hv]
 ·intro t ht
  have hz:=z7 (m*t) (mul_nonneg (Nat.cast_nonneg m) ht);rw [show (∑ q,∑ u∈(U q).image F,Z q (G u) (G u))=
     ∑ q,∑ u∈U q,Z q u u by
   apply sum_congr rfl;intro q _
   rw [sum_image (inj q)]
   exact sum_congr rfl fun u hu=>by rw [gf q u hu]]
  convert hz using 1;congr 1;apply sum_congr rfl;intro q _;rw [sum_image (inj q)];apply sum_congr rfl;intro u hu;dsimp only;rw [gf q u hu,mO _ _ (inj q) hu,
   sum_image (show Set.InjOn F ((U q).erase u) from (inj q).mono (erase_subset _ _))]
  exact sum_congr rfl fun v hv=>by
   have OV:=mem_of_mem_erase hv;rw [gf q v OV,distance q u hu v OV];ring_nf
end ag
end
section
open Function Set Filter Finset MeasureTheory CompactlySupported CompactlySupportedContinuousMap
open scoped Topology
namespace ag
lemma jq {X I:Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] (Ω g:C(X,ℝ)) (R:I->C(X,ℝ)) (b:ℝ)
  (primal:∀ μ:Measure X,IsFiniteMeasure μ->(∫ x,Ω x ∂μ)=0→
   (∀ i,0≤∫ x,R i x ∂μ)->(∫ x,g x ∂μ)≤b*μ.real Set.univ)
  (ε:ℝ) (he:0<ε):
  ∃ (a:ℝ) (c:I→₀ ℝ),(∀ i,0≤c i)∧
   ∀ x,g x≤b+ε+a*Ω x-∑ i∈c.support,c i*R i x:=by
 classical
 let A:=Finsupp.linearCombination ℝ R
 let C:Set C(X,ℝ):={f | ∃ (a:ℝ) (c:I→₀ ℝ),(∀ i,0≤c i)∧f≤a•Ω-A c}
 have cz:(0:C(X,ℝ))∈C:=⟨0,0,fun _=>le_rfl,by simp⟩
 have add {f h:C(X,ℝ)} (hf:f∈C) (hh:h∈C):f+h∈C:=by
  obtain ⟨a,c,hc,fc⟩:=hf;obtain ⟨b,d,hd,hh⟩:=hh;refine ⟨a+b,c+d,fun i=>add_nonneg (hc i) (hd i),?_⟩;rw [add_smul,map_add,add_sub_add_comm];exact add_le_add fc hh
 have AL (r:ℝ) (hr:0≤r) {f:C(X,ℝ)} (hf:f∈C):r•f∈C:=by
  obtain ⟨a,c,hc,fc⟩:=hf;refine ⟨r*a,r•c,fun i=>mul_nonneg hr (hc i),?_⟩;rw [← smul_smul,A.map_smul,← smul_sub];exact fun x=>mul_le_mul_of_nonneg_left (fc x) hr
 have co:Convex ℝ C:=fun _ hf _ hh _ _ hr ht _=>add (AL _ hr hf) (AL _ ht hh)
 let F:=g-ContinuousMap.const X b
 have QA:F∈closure C:=by
  by_contra hn;obtain ⟨Λ,z,hz,hF⟩:=geometric_hahn_banach_closed_point co.closure isClosed_closure hn;have h0:=hz _ (subset_closure cz);rw [map_zero] at h0;have Dh {f:C(X,ℝ)} (hf:f∈C):Λ f≤0:=by
   by_contra! hp;have h:=hz _ (subset_closure (AL (z/Λ f) (div_nonneg h0.le hp.le) hf));rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hp.ne'] at h;exact (lt_irrefl _ h)
  have pos (f:C(X,ℝ)) (hf:0≤f):0≤Λ f:=by
   have hn:-f∈C:=⟨0,0,fun _=>le_rfl,by simpa using neg_nonpos.mpr hf⟩;simpa using Dh hn
  have LO:Λ Ω=0:=by
   have hp:Ω∈C:=⟨1,0,fun _=>le_rfl,by simp⟩;have hm:-Ω∈C:=⟨-1,0,fun _=>le_rfl,by simp⟩;have a:=Dh hp;have b:=Dh hm;rw [map_neg] at b;linarith
  have LR (i:I):0≤Λ (R i):=by
   have h:-(R i)∈C:=by
    refine ⟨0,Finsupp.single i 1,?_,?_⟩
    ·intro j;by_cases e:i=j<;>simp [e]
    ·simp [A]
   simpa using Dh h
  let L:C_c(X,ℝ)→ₚ[ℝ] ℝ:=
   {
    toFun u:=Λ u.toContinuousMap
    map_add' u v:=Λ.map_add _ _
    map_smul' a u:=Λ.map_smul a _
    monotone' :=by
     intro u v s4;have h:=pos (v.toContinuousMap-u.toContinuousMap) (sub_nonneg.mpr s4);rwa [map_sub,sub_nonneg] at h}
  let μ:=RealRMK.rieszMeasure L;have ev (f:C(X,ℝ)):(∫ x,f x ∂μ)=Λ f:=
   RealRMK.integral_rieszMeasure L ⟨f,HasCompactSupport.of_compactSpace _⟩
  have h:=primal μ inferInstance ((ev Ω).trans LO) (fun i=>by rw [ev];exact LR i);rw [ev] at h;have hb:=ev (ContinuousMap.const X b);simp only [ContinuousMap.const_apply,integral_const,smul_eq_mul] at hb;dsimp only [F] at hF;rw [map_sub,← hb] at hF;nlinarith
 obtain ⟨f,⟨a,c,hc,hf⟩,hd⟩:=(Metric.mem_closure_iff.mp QA) ε he
 refine ⟨a,c,hc,fun x=> ?_⟩
 have h:=((ContinuousMap.dist_apply_le_dist x).trans_lt hd).le
 rw [Real.dist_eq] at h
 have hx:=hf x
 change f x≤a*Ω x-A c x at hx
 have HA:A c x=∑ i∈c.support,c i*R i x:=by
  simp [A,Finsupp.linearCombination_apply,Finsupp.sum,ContinuousMap.sum_apply]
 rw [HA] at hx
 change |g x-b-f x| ≤ε at h
 linarith [le_abs_self (g x-b-f x)]
end ag
end
open scoped NNReal in
abbrev ag.eL:=(OnePoint ℝ≥0) ⊕ Unit
local instance L9:MeasurableSpace ag.eL:=borel _
local instance OW:BorelSpace ag.eL:=⟨rfl⟩
section
open MeasureTheory Filter Set Finset
open scoped Topology NNReal OnePoint
namespace ag
abbrev Test (d:ℕ):=Σ U:Finset (Fin d->ℚ),
 {Z:(Fin d->ℚ)->(Fin d->ℚ)->ℝ//
  ∀ S:Finset (Fin d->ℚ),S⊆U->0≤∑ u∈S,∑ v∈S,Z u v}
def mark:C(eL,ℝ):=
 ⟨Sum.elim (fun _=>0) (fun _=>1),continuous_const.sumElim continuous_const⟩
def e8 (Ω:ℝ->ℝ) (hc:Continuous Ω) (ho:Ω 0=1)
  (hf:Tendsto Ω atTop (𝓝 0)) (r:ℝ) (hr:0≤r):C(eL,ℝ):=by
 let f:C(ℝ≥0,ℝ):=⟨fun t=>Ω (r*(t:ℝ)),by fun_prop⟩
 let d:ℝ:=if r=0 then 1 else 0
 have ht:Tendsto f (coclosedCompact ℝ≥0) (𝓝 d):=by
  rw [coclosedCompact_eq_cocompact,cocompact_eq_atTop];rcases hr.eq_or_lt with e|hp
  ·subst r;simp [f,d,ho]
  ·simpa [f,d,hp.ne',Function.comp_def] using hf.comp ((NNReal.tendsto_coe_atTop.mpr tendsto_id).const_mul_atTop hp)
 let F:= OnePoint.continuousMapMk f d ht
 exact ⟨Sum.elim F (fun _=>1),F.continuous.sumElim continuous_const⟩
def fw {d:ℕ} (Ω:ℝ->ℝ) (hc:Continuous Ω) (ho:Ω 0=1)
  (hf:Tendsto Ω atTop (𝓝 0)) (T:Test d):C(eL,ℝ):=
 ∑ u∈T.1,∑ v∈T.1,T.2.val u v•e8 Ω hc ho hf (nC u v) (Real.sqrt_nonneg _)
lemma jV {d:ℕ} (Ω:ℝ->ℝ) (hc:Continuous Ω) (ho:Ω 0=1)
  (hf:Tendsto Ω atTop (𝓝 0)) (b ε:ℝ) (he:0<ε)
  (primal:∀ μ:Measure eL,IsFiniteMeasure μ→
   (∫ x,e8 Ω hc ho hf 1 (by norm_num) x ∂μ)=0→
   (∀ T:Test d,0≤∫ x,fw Ω hc ho hf T x ∂μ)→
   (∫ x,mark x ∂μ)≤b*μ.real univ):lE d Ω (b+ε):=by
 classical
 let k:=e8 Ω hc ho hf
 let T:=fw (d:=d) Ω hc ho hf
 obtain ⟨a,c,hc',all⟩:=jq (k 1 (by norm_num)) mark T b primal (ε/2) (by positivity)
 let E:=Fintype.equivFin ↥c.support
 let t (q:Fin (Fintype.card ↥c.support)):=(E.symm q).val
 let Z (q:Fin (Fintype.card ↥c.support)) (u v:Fin d->ℚ):=c (t q)*(t q).2.val u v
 have coord (x:eL):(∑ T' ∈c.support,c T'*T T' x)=
   ∑ q:Fin (Fintype.card ↥c.support),∑ u∈(t q).1,∑ v∈(t q).1,
    Z q u v*k (nC u v) (Real.sqrt_nonneg _) x:=by
  rw [← sum_attach]
  change (∑ i:↥c.support,c i.val*T i.val x)=_
  rw [← E.symm.sum_comp (fun i:↥c.support=>c i.val*T i.val x)]
  apply sum_congr rfl
  intro q _
  simp [T,t,Z,k,fw,ContinuousMap.sum_apply,Finset.mul_sum,mul_assoc]
 refine ⟨_,fun q=>(t q).1,Z,b+ε/2,a,by linarith,?_,?_,?_⟩
 ·intro q S hS
  have h:=mul_nonneg (hc' (t q)) ((t q).2.property S hS);simpa [Z,mul_sum] using h
 ·have eq:=all (Sum.inr ())
  rw [coord] at eq;simpa [mark,k,e8] using eq
 ·intro τ p8
  let x:eL:=Sum.inl (OnePoint.some (⟨τ,p8⟩:ℝ≥0));have h:=all x;rw [coord] at h;change 0≤b+ε/2+a*Ω (1*τ)-
   ∑ q,∑ u∈(t q).1,∑ v∈(t q).1,Z q u v*Ω (nC u v*τ) at h
  rw [one_mul] at h;have split (q):(∑ u∈(t q).1,∑ v∈(t q).1,Z q u v*Ω (nC u v*τ))=
    (∑ u∈(t q).1,Z q u u)+
    ∑ u∈(t q).1,∑ v∈(t q).1.erase u,Z q u v*Ω (nC u v*τ):=by
   rw [← sum_add_distrib]
   apply sum_congr rfl
   intro u hu
   have e:=(t q).1.add_sum_erase (fun v=>Z q u v*Ω (nC u v*τ)) hu
   simpa [nC,ho] using e.symm
  simp_rw [split] at h;rw [sum_add_distrib] at h;linarith
end ag
end
section
open MeasureTheory Filter Set
open scoped Topology NNReal OnePoint Classical
namespace ag
def aO (Ω:ℝ->ℝ) (hc:Continuous Ω) (ho:Ω 0=1)
  (hf:Tendsto Ω atTop (𝓝 0)) (r:ℝ) (s:eL):ℝ:=
 if s=Sum.inl (∞:OnePoint ℝ≥0) then 0 else e8 Ω hc ho hf |r| (abs_nonneg _) s
def kX (s:eL):ℝ:=
 if s=Sum.inr ()∨s=Sum.inl (OnePoint.some (0:ℝ≥0)) then 1 else 0
lemma AO (Ω:ℝ->ℝ) (hc:Continuous Ω) (ho:Ω 0=1)
  (hf:Tendsto Ω atTop (𝓝 0)) (hb:∀ t, |Ω t|≤1) (μ:Measure eL) [IsFiniteMeasure μ]:
  let F:=fun r:ℝ=>∫ s,aO Ω hc ho hf r s ∂μ
  Continuous F∧Tendsto F atTop (𝓝 (∫ s,kX s ∂μ))∧
  (∫ s,mark s ∂μ)≤∫ s,kX s ∂μ∧0≤F 0∧F 0≤μ.real univ∧
  F 1=∫ s,e8 Ω hc ho hf 1 (by norm_num) s ∂μ∧(∫ s,mark s ∂μ)≤F 0∧(∀ r, |F r| ≤F 0):=by
 classical
 let k:=aO Ω hc ho hf
 let I:eL:=Sum.inl (∞:OnePoint ℝ≥0)
 have Gy (r:ℝ):Measurable (k r):=
  Measurable.ite (measurableSet_singleton I) measurable_const (e8 Ω hc ho hf _ _).continuous.measurable
 have bound (r:ℝ) (s:eL): |k r s| ≤1:=by
  rcases s with s|s
  ·induction s using OnePoint.rec with
   | infty=>simp [k,aO]
   | coe t=>simpa [k,aO,e8,OnePoint.continuousMapMk,Function.comp_def] using hb (|r| *(t:ℝ))
  ·simp [k,aO,e8,OnePoint.continuousMapMk]
 have M (r:ℝ):Integrable (k r) μ:=
  (integrable_const (1:ℝ)).mono' (Gy r).aestronglyMeasurable (ae_of_all _ fun s=>by simpa [Real.norm_eq_abs] using bound r s)
 have cont (s:eL):Continuous (fun r=>k r s):=by
  rcases s with s|s
  ·induction s using OnePoint.rec with
   | infty=>simpa [k,aO] using (continuous_const:Continuous (fun _:ℝ=>(0:ℝ)))
   | coe t=>simpa [k,aO,e8,OnePoint.continuousMapMk,Function.comp_def] using hc.comp (continuous_abs.mul_const (t:ℝ))
  ·simpa [k,aO,e8,OnePoint.continuousMapMk,Function.comp_def] using (continuous_const:Continuous (fun _:ℝ=>(1:ℝ)))
 have lim (s:eL):Tendsto (fun r=>k r s) atTop (𝓝 (kX s)):=by
  rcases s with s|s
  ·induction s using OnePoint.rec with
   | infty=>simp [k,aO,kX]
   | coe t=>
    rcases (show 0≤t from bot_le).eq_or_lt with e|hp
    ·subst t;simp [k,aO,e8,OnePoint.continuousMapMk,kX,ho]
    ·have zh:0<(t:ℝ):=by exact_mod_cast hp
     simpa [k,aO,e8,OnePoint.continuousMapMk,Function.comp_def,kX,hp.ne',Function.comp_def] using
      hf.comp (Filter.tendsto_abs_atTop_atTop.atTop_mul_const zh)
  ·simp [k,aO,e8,OnePoint.continuousMapMk,kX]
 have HV:=mark.continuous.integrable_of_hasCompactSupport (μ:=μ) (HasCompactSupport.of_compactSpace _)
 have Tt:Measurable kX:=Measurable.ite
  ((measurableSet_singleton (Sum.inr ():eL)).union (measurableSet_singleton _))
  measurable_const measurable_const
 have zM:Integrable kX μ:=(integrable_const (1:ℝ)).mono' Tt.aestronglyMeasurable
  (ae_of_all _ fun s=>by simp [kX];split<;>norm_num)
 have aux (s:eL):0≤k 0 s∧mark s≤k 0 s∧mark s≤kX s:=by
  rcases s with s|s
  ·induction s using OnePoint.rec with
   | infty=>simp [mark,k,aO,kX]
   | coe t=>simp [mark,k,aO,e8,OnePoint.continuousMapMk,kX,ho];split<;>norm_num
  ·simp [mark,k,aO,e8,OnePoint.continuousMapMk,kX]
 refine ⟨continuous_of_dominated (fun r=>(Gy r).aestronglyMeasurable)
   (fun r=>ae_of_all _ fun s=>by simpa [Real.norm_eq_abs] using bound r s) (integrable_const (1:ℝ)) (ae_of_all _ cont),
  tendsto_integral_filter_of_dominated_convergence (fun _=>1)
   (Eventually.of_forall fun r=>(Gy r).aestronglyMeasurable)
   (Eventually.of_forall fun r=>ae_of_all _ fun s=>by simpa [Real.norm_eq_abs] using bound r s)
   (integrable_const _) (ae_of_all _ lim),
  integral_mono HV zM (fun s=>(aux s).2.2),integral_nonneg (fun s=>(aux s).1),?_,?_,
  integral_mono HV (M 0) (fun s=>(aux s).2.1),?_⟩
 ·simpa using integral_mono (M 0) (integrable_const (1:ℝ)) (fun s=>(le_abs_self _).trans (bound 0 s))
 ·apply integral_congr_ae
  apply ae_of_all;intro s;by_cases h:s=I
  ·subst s;simp [I,aO,e8,OnePoint.continuousMapMk]
  ·simp [aO,show s≠Sum.inl (∞:OnePoint ℝ≥0) from h]
 ·intro r
  apply (abs_integral_le_integral_abs).trans;apply integral_mono (M r).abs (M 0);intro s;rcases s with s|s
  ·induction s using OnePoint.rec with
   | infty=>simp [k,aO]
   | coe t=>simpa [k,aO,e8,OnePoint.continuousMapMk,Function.comp_def,ho] using hb (|r| *(t:ℝ))
  ·simp [k,aO,e8,OnePoint.continuousMapMk]
end ag
end
section
open Finset Set Filter MeasureTheory WithLp
open scoped Topology Classical
namespace eK
def rep (z:UnitAddCircle):ℝ:=(AddCircle.equivIco 1 0 z).val
def gate (L t:ℝ):=min 1 (max 0 (L*min t (1-t)-1))
def dv (L t:ℝ):=t *min 1 (max 0 (L*min t (1-t)))
def mask {d:ℕ} (L:ℝ) (z:Fin d->UnitAddCircle):=∏ j,gate L (rep (z j))
def point {d:ℕ} (L:ℝ) (z:Fin d->UnitAddCircle):EuclideanSpace ℝ (Fin d):=
 toLp 2 fun j=>L*dv L (rep (z j))
lemma rep_mem (z:UnitAddCircle):rep z∈Ico (0:ℝ) 1:=by
 simpa [rep] using (AddCircle.equivIco 1 0 z).property
lemma u3 (z:UnitAddCircle):(rep z:UnitAddCircle)=z:=AddCircle.coe_equivIco
lemma xD (L:ℝ):Continuous (fun z:UnitAddCircle=>gate L (rep z)):=by
 apply AddCircle.liftIco_zero_continuous (p:=1) (f:=gate L)
 ·simp [gate]
 ·unfold gate;fun_prop
lemma xc (L:ℝ):Continuous (fun z:UnitAddCircle=>dv L (rep z)):=by
 apply AddCircle.liftIco_zero_continuous (p:=1) (f:=dv L)
 ·simp [dv]
 ·unfold dv;fun_prop
lemma ui (d:ℕ) (L:ℝ):Continuous (mask (d:=d) L):=by
 unfold mask;exact continuous_finsetProd _ (fun i _=>(xD L).comp (continuous_apply i))
lemma q4 (d:ℕ) (L:ℝ):Continuous (point (d:=d) L):=by
 apply (PiLp.continuous_toLp 2 _).comp;exact continuous_pi fun i=>continuous_const.mul ((xc L).comp (continuous_apply i))
lemma oD {d:ℕ} (L:ℝ) (x:Fin d->UnitAddCircle):
  0≤ mask L x∧mask L x≤1:=by
 have h (i:Fin d):0≤gate L (rep (x i)):=le_min zero_le_one (le_max_left _ _)
 exact ⟨prod_nonneg fun i _=>h i,Finset.prod_le_one (fun i _=>h i) (fun _ _=>min_le_left _ _)⟩
lemma zi {L t:ℝ} (hL:0<L) (hg:gate L t≠0):
  1/L<t∧t<1-1/L∧dv L t=t:=by
 have pB:0<gate L t:=lt_of_le_of_ne (le_min zero_le_one (le_max_left _ _)) hg.symm
 have hp:=lt_of_lt_of_le pB (min_le_right _ _)
 have QB:1<L*min t (1-t):=by rcases lt_max_iff.mp hp with hn|hn<;>linarith
 have h:=(div_lt_iff₀ hL).mpr (by linarith:1< min t (1-t)*L)
 have hc:min 1 (max 0 (L*min t (1-t)))=1:=min_eq_left (QB.le.trans (le_max_right _ _))
 exact ⟨h.trans_le (min_le_left _ _),by linarith [h.trans_le (min_le_right t (1-t))],by simp [dv,hc]⟩
lemma EK {d:ℕ} (L:ℝ) (hL:0<L) (z:Fin d->UnitAddCircle) (v:Fin d->ℝ)
  (hv:∑ i,(v i)^2=1)
  (hx:mask L z≠0) (hy:mask L (z+fun j=>((v j/L:ℝ):UnitAddCircle))≠0):
  dist (point L z) (point L (z+fun j=>((v j/L:ℝ):UnitAddCircle)))=1:=by
 let y:=z+fun j=>((v j/L:ℝ):UnitAddCircle)
 have oi (j:Fin d):point L y j-point L z j=v j:=by
  have h₁ :=zi hL (Finset.prod_ne_zero_iff.mp hx j (mem_univ _));have h₂ :=zi hL (Finset.prod_ne_zero_iff.mp hy j (mem_univ _));have ha: |v j| ≤1:=by
   have h:=Finset.single_le_sum (s:=univ) (f:=fun i=>(v i)^2) (fun i _=>sq_nonneg _) (mem_univ j);rw [hv] at h;exact abs_le.mpr ⟨by nlinarith [sq_nonneg (v j+1)],by nlinarith [sq_nonneg (v j-1)]⟩
  have hb:rep (z j)+v j/L∈Ico (0:ℝ) (0+1):=by
   obtain ⟨Tw,HK⟩:=abs_le.mp ha;have e1:=div_le_div_of_nonneg_right Tw hL.le;have e2:=div_le_div_of_nonneg_right HK hL.le;rw [neg_div] at e1;exact ⟨by linarith [h₁.1],by linarith [h₁.2.1]⟩
  have Tx:y j=((rep (z j)+v j/L:ℝ):UnitAddCircle):=by
   change z j+_=_;rw [AddCircle.coe_add,u3]
  have Ty:rep (y j)=rep (z j)+v j/L:=by
   rw [Tx];exact AddCircle.equivIco_coe_of_mem hb
  change L*dv L (rep (y j))-L*dv L (rep (z j))=v j;rw [show dv L (rep (y j))=rep (y j) from h₂.2.2,h₁.2.2,Ty];field_simp;ring
 rw [dist_comm,dist_eq_norm,<-Real.sqrt_sq (norm_nonneg _),EuclideanSpace.real_norm_sq_eq]
 change Real.sqrt (∑ i,(point L y i-point L z i)^2)=1
 simp only [oi,hv,Real.sqrt_one]
end eK
end
section
open Set Filter Finset MeasureTheory WithLp
open scoped Topology Classical
namespace eK
lemma lG:NullSingletonClass (volume:Measure UnitAddCircle):=by
 constructor;intro x;simpa using (AddCircle.volume_closedBall (T:=1) (x:=x) 0)
lemma rH:IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
 rw [AddCircle.volume_eq_smul_haarAddCircle];simpa using (inferInstance:IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle))
lemma fx {d:ℕ} (z:Fin d->UnitAddCircle) (hz:∀ j,z j≠0):
  ∀ᶠ L:ℝ in atTop,mask L z=1∧∀ j,dv L (rep (z j))=rep (z j):=by
 have hi (j:Fin d):0< min (rep (z j)) (1-rep (z j)):=by
  have h0:rep (z j)≠0:=fun h=>hz j (by rw [← u3 (z j),h];rfl)
  exact lt_min ((rep_mem _).1.lt_of_ne h0.symm) (sub_pos.mpr (rep_mem _).2)
 have KV (j:Fin d):∀ᶠ L:ℝ in atTop,2≤L*min (rep (z j)) (1-rep (z j)):=
  (tendsto_id.atTop_mul_const (hi j)).eventually_ge_atTop _
 filter_upwards [Filter.eventually_all.mpr KV] with L hL
 constructor
 ·apply Finset.prod_eq_one
  intro j _;change min _ _=_;apply min_eq_left;exact (show (1:ℝ)≤L*min (rep (z j)) (1-rep (z j))-1 by linarith [hL j]).trans (le_max_right _ _)
 ·intro j
  have hh:1≤ max 0 (L*min (rep (z j)) (1-rep (z j))):=
   (show (1:ℝ)≤L*min (rep (z j)) (1-rep (z j)) by linarith [hL j]).trans (le_max_right _ _)
  simp [dv,min_eq_left hh]
lemma yA (d:ℕ):∀ᵐ z:Fin d->UnitAddCircle ∂volume,∀ j,z j≠0:=by
 let:NullSingletonClass (volume:Measure UnitAddCircle):=lG;apply (Filter.eventually_all).mpr;intro j;change ∀ᵐ z ∂Measure.pi (fun _:Fin d=>(volume:Measure UnitAddCircle)),z j≠0;apply compl_mem_ae_iff.mpr;exact Measure.pi_hyperplane _ j 0
def aL {d:ℕ} (F:ℝ->ℝ) (L:ℝ) (x y:Fin d->UnitAddCircle):=
 mask L x*mask L y *F (dist (point L x) (point L y))
lemma oA (d:ℕ) (F:ℝ->ℝ) (hF:Continuous F) (L:ℝ):
  Continuous (fun p:(Fin d->UnitAddCircle)×(Fin d->UnitAddCircle)=>aL F L p.1 p.2):=
 ((ui d L).comp continuous_fst |>.mul ((ui d L).comp continuous_snd)).mul
  (hF.comp (((q4 d L).comp continuous_fst).dist ((q4 d L).comp continuous_snd)))
lemma zA {d:ℕ} [Nonempty (Fin d)] (F:ℝ->ℝ) (c:ℝ)
  (hF:Continuous F) (MZ:F 0=1) (Tz:∀ s,0≤ s-> |F s| ≤1) (qW:Tendsto F atTop (𝓝 c)):
  Tendsto (fun L:ℝ=>∫ z:Fin d->UnitAddCircle,aL F L z z) atTop (𝓝 1)∧
  Tendsto (fun L:ℝ=>∫ z:(Fin d->UnitAddCircle)×(Fin d->UnitAddCircle),aL F L z.1 z.2) atTop (𝓝 c):=by
 let:IsProbabilityMeasure (volume:Measure UnitAddCircle):=rH
 let:NullSingletonClass (volume:Measure UnitAddCircle):=lG
 let T:=Fin d->UnitAddCircle
 have bound (L:ℝ) (x y:T):‖aL F L x y‖≤1:=by
  simp only [aL,Real.norm_eq_abs,abs_mul,abs_of_nonneg (oD _ _).1];exact mul_le_one₀ (mul_le_one₀ (oD _ _).2 (oD _ _).1 (oD _ _).2)
   (abs_nonneg _) (Tz _ dist_nonneg)
 constructor
 ·have h:Tendsto (fun L:ℝ=>∫ z:T,aL F L z z) atTop (𝓝 (∫ _:T,(1:ℝ))):=by
   apply tendsto_integral_filter_of_dominated_convergence (fun _=>(1:ℝ))
   ·exact .of_forall fun L=>((oA d F hF L).comp (continuous_id.prodMk continuous_id)).aestronglyMeasurable
   ·exact .of_forall fun L=>ae_of_all _ fun z=>bound L z z
   ·exact integrable_const _
   ·filter_upwards [yA d] with z hz
    apply tendsto_const_nhds.congr';filter_upwards [fx z hz] with L hL
    simp [aL,hL.1,MZ]
  simpa [T] using h
 ·have h7:∀ᵐ z:T×T ∂(volume:Measure (T×T)),z.1≠z.2:=by
   apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr;exact ae_of_all _ fun x=>(Measure.ae_ne volume x).mono fun _ h=>h.symm
  have h:Tendsto (fun L:ℝ=>∫ z:T×T,aL F L z.1 z.2) atTop (𝓝 (∫ _:T×T,c)):=by
   apply tendsto_integral_filter_of_dominated_convergence (fun _=>(1:ℝ))
   ·exact .of_forall fun L=>(oA d F hF L).aestronglyMeasurable
   ·exact .of_forall fun L=>ae_of_all _ fun z=>bound L z.1 z.2
   ·exact integrable_const _
   ·have OX:∀ᵐ z:T×T ∂volume,∀ j,z.1 j≠0:=Measure.quasiMeasurePreserving_fst.tendsto_ae (yA d)
    have OY:∀ᵐ z:T×T ∂volume,∀ j,z.2 j≠0:=Measure.quasiMeasurePreserving_snd.tendsto_ae (yA d);filter_upwards [h7,OX,OY] with z h7 hx hy
    let v (x:T):EuclideanSpace ℝ (Fin d):=toLp 2 (fun j=>rep (x j));have hd:0<dist (v z.1) (v z.2):=dist_pos.mpr (fun heq=>h7 (by
     funext j;have h:=congrArg (fun x:EuclideanSpace ℝ (Fin d)=>x j) heq;exact (u3 _).symm.trans ((congrArg (fun x:ℝ=>(x:UnitAddCircle)) h).trans (u3 _))))
    apply (qW.comp (tendsto_id.atTop_mul_const hd)).congr';filter_upwards [fx z.1 hx,fx z.2 hy,eventually_ge_atTop (0:ℝ)] with L hl hr hL
    have AQ (x:T) (h:∀ j,dv L (rep (x j))=rep (x j)):point L x=L•v x:=by
     ext j;exact congrArg (fun r:ℝ=>L*r) (h j)
    simp [aL,hl.1,hr.1,AQ _ hl.2,AQ _ hr.2,dist_smul₀,Real.norm_eq_abs,abs_of_nonneg hL]
  simpa [T] using h
end eK
end
section
open Filter Set Finset MeasureTheory
open scoped Topology Classical
namespace eK
lemma wT {d k:ℕ} (L:ℝ) (F:ℝ->ℝ)
  (kg:∀ p:Fin k->EuclideanSpace ℝ (Fin d),∀ B:Fin k->Fin k->ℝ,
   (∀ v:Fin k->ℝ,(∀ i,0≤v i)->0≤∑ i,∑ j,B i j*v i*v j)→
    0≤∑ i,∑ j,B i j*F (dist (p i) (p j)))
  (p:Fin k->(Fin d->UnitAddCircle)) (B:Fin k->Fin k->ℝ)
  (hB:∀ v:Fin k->ℝ,(∀ i,0≤v i)->0≤∑ i,∑ j,B i j*v i*v j):
  0≤∑ i,∑ j,B i j*aL F L (p i) (p j):=by
 let c (i:Fin k):=mask L (p i)
 let Z (i j:Fin k):=B i j*c i*c j
 have hZ (v:Fin k->ℝ) (hv:∀ i,0≤v i):0≤∑ i,∑ j,Z i j*v i*v j:=by
  convert hB (fun i=>c i*v i) (fun i=>mul_nonneg ((oD _ _).1) (hv i)) using 1;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;dsimp only [Z];ring
 simpa only [aL,Z,c,mul_assoc] using kg (fun i=>point L (p i)) Z hZ
lemma rI {d:ℕ} [Nonempty (Fin d)] (F:ℝ->ℝ) (c:ℝ)
  (hF:Continuous F) (h₀ :F 0=1) (h₁ :F 1=0) (hb:∀ t,0≤t-> |F t| ≤1)
  (qW:Tendsto F atTop (𝓝 c))
  (kg:∀ k:ℕ,∀ x:Fin k->EuclideanSpace ℝ (Fin d),∀ B:Fin k->Fin k->ℝ,
   (∀ v:Fin k->ℝ,(∀ i,0≤v i)->0≤∑ i,∑ j,B i j*v i*v j)→
   0≤∑ i,∑ j,B i j*F (dist (x i) (x j))) (ε:ℝ) (he:0<ε):
  ∃ (L:ℝ) (A:C((Fin d->UnitAddCircle)×(Fin d->UnitAddCircle),ℝ)),
   2<L∧(∀ x y,A (x,y)=A (y,x))∧
   (∀ k:ℕ,∀ x:Fin k->(Fin d->UnitAddCircle),∀ B:Fin k->Fin k->ℝ,
    (∀ v:Fin k->ℝ,(∀ i,0≤v i)->0≤∑ i,∑ j,B i j*v i*v j)→
    0≤∑ i,∑ j,B i j*A (x i,x j))∧
   (∀ (z:Fin d->UnitAddCircle) (v:Fin d->ℝ),(∑ i,(v i)^2)=1→
    A (z,z+fun j=>((v j/L:ℝ):UnitAddCircle))=0)∧
   (∫ z:Fin d->UnitAddCircle,A (z,z))=1∧c-ε<∫ z,A z:=by
 let T:=Fin d->UnitAddCircle
 let tr (L:ℝ):=∫ z:T,aL F L z z
 let mass (L:ℝ):=∫ z:T×T,aL F L z.1 z.2
 obtain ⟨ht,hm⟩:=zA (d:=d) F c hF h₀ hb qW
 have Ac:Tendsto (fun L:ℝ=>mass L/tr L) atTop (𝓝 c):=by
  change Tendsto (mass/tr) atTop (𝓝 c);have Ca:Tendsto mass atTop (𝓝 c):=hm;have rJ:Tendsto tr atTop (𝓝 1):=ht;exact (div_one c)▸Ca.div rJ one_ne_zero
 obtain ⟨L,QC,hp,cG⟩:=((eventually_gt_atTop (2:ℝ)).and
  ((ht.eventually (lt_mem_nhds zero_lt_one)).and (Ac.eventually (lt_mem_nhds (sub_lt_self c he))))).exists
 let A:C(T×T,ℝ):=⟨fun p=>aL F L p.1 p.2/tr L,(oA d F hF L).div_const _⟩
 refine ⟨L,A,QC,?_,?_,?_,?_,?_⟩
 ·intro x y
  simp [A,aL,dist_comm,mul_comm]
 ·intro k x B hB
  have h:=div_nonneg (wT L F (kg k) x B hB) hp.le;simpa [A,← mul_div_assoc,Finset.sum_div] using h
 ·intro z v hv
  change mask L z*mask L (z+fun j=>((v j/L:ℝ):UnitAddCircle))*
   F (dist (point L z) (point L (z+fun j=>((v j/L:ℝ):UnitAddCircle))))/tr L=0
  by_cases h:mask L z=0
  ·simp [h]
  by_cases h' :mask L (z+fun j=>((v j/L:ℝ):UnitAddCircle))=0
  ·simp [h']
  rw [EK L (by linarith) z v hv h h',h₁];simp
 ·change (∫ z:T,aL F L z z/tr L)=1
  rw [integral_div];exact div_self hp.ne'
 ·change c-ε<∫ z:T×T,aL F L z.1 z.2/tr L
  rw [integral_div];exact cG
end eK
end
section
open MeasureTheory Filter Finset Set
open scoped Topology
namespace ag
def dU (d:ℕ) (b:ℝ):Prop:=
 ∀ (L:ℝ) (A:C((kE d)×(kE d),ℝ)),2<L→
  (∀ x y,A (x,y)=A (y,x))→
  (∀ k:ℕ,∀ x:Fin k->kE d,∀ B:Fin k->Fin k->ℝ,
   (∀ v:Fin k->ℝ,(∀ i,0≤v i)->0≤∑ i,∑ j,B i j*v i*v j)→
   0≤∑ i,∑ j,B i j*A (x i,x j))→
  (∀ z:kE d,∀ v:Fin d->ℝ,(∑ i,(v i)^2)=1->A (z,z+kr L v)=0)→
  (∫ z:kE d,A (z,z))=1->(∫ z,A z)≤b
lemma jW {d:ℕ} [Nonempty (Fin d)]
  (Ω:ℝ->ℝ) (hc:Continuous Ω) (ho:Ω 0=1) (hf:Tendsto Ω atTop (𝓝 0))
  (hb:∀ t, |Ω t|≤1) (b:ℝ) (yj:0≤b) (M0:dU d b)
  (μ:Measure eL) [IsFiniteMeasure μ] (unit:(∫ x,e8 Ω hc ho hf 1 (by norm_num) x ∂μ)=0)
  (pos:∀ k:ℕ,∀ x:Fin k->EuclideanSpace ℝ (Fin d),∀ Z:Fin k->Fin k->ℝ,
   (∀ u:Fin k->ℝ,(∀ i,0≤u i)->0≤∑ i,∑ j,Z i j*u i*u j)→
   0≤∑ i,∑ j,Z i j*(∫ s,aO Ω hc ho hf (dist (x i) (x j)) s ∂μ)):
  (∫ s,mark s ∂μ)≤b*μ.real univ:=by
 let F (r:ℝ):=∫ s,aO Ω hc ho hf r s ∂μ
 let c:=∫ s,kX s ∂μ
 obtain ⟨cont,lim,mc,h0,bound,e1,m0,range⟩:=AO Ω hc ho hf hb μ
 change Tendsto F atTop (𝓝 c) at lim
 change 0≤F 0 at h0
 change (∫ s,mark s ∂μ)≤F 0 at m0
 rcases h0.eq_or_lt with h|hp
 ·rw [← h] at m0
  exact m0.trans (mul_nonneg yj measureReal_nonneg)
 have Jf (k:ℕ) (x:Fin k->EuclideanSpace ℝ (Fin d)) (Z:Fin k->Fin k->ℝ)
   (hZ:∀ u:Fin k->ℝ,(∀ i,0≤u i)->0≤∑ i,∑ j,Z i j*u i*u j):
   0≤∑ i,∑ j,Z i j*(F (dist (x i) (x j))/F 0):=by
  simpa only [← mul_div_assoc,← sum_div,F] using div_nonneg (pos k x Z hZ) hp.le
 have bc:c/F 0≤b:=by
  by_contra! pB;obtain ⟨L,A,hL,QE,CX,edge,tr,am⟩:=eK.rI (d:=d)
   (fun r=>F r/F 0) (c/F 0) (cont.div_const _) (div_self hp.ne')
   (by rw [show F 1=0 from e1.trans unit,zero_div]) (fun t _=>by
    rw [abs_div,abs_of_pos hp,div_le_one hp];exact range t)
   (lim.div_const _) Jf ((c/F 0-b)/2) (by linarith)
  have ha:=M0 L A hL QE CX edge tr;linarith
 exact mc.trans (((div_le_iff₀ hp).mp bc).trans (mul_le_mul_of_nonneg_left bound yj))
end ag
end
section
open Filter Set Finset WithLp
open scoped Topology
namespace ag
lemma pP {A Y:Type*} [Fintype A]
  (q:A->ℕ->Y) (inj:∀ a,Function.Injective (q a)) (n:ℕ):
  ∃ k:A->ℕ,(∀ a,n≤k a)∧Function.Injective (fun a=>q a (k a)):=by
 classical
 have aux (s:Finset A):∃ k:A->ℕ,(∀ a,n≤k a)∧
   Set.InjOn (fun a=>q a (k a)) (↑s:Set A):=by
  induction s using Finset.induction_on with
  | empty=>exact ⟨fun _=>n,fun _=>le_rfl,by simp⟩
  | insert a s ha ih=>
   obtain ⟨k,large,sep⟩:=ih
   let g (m:ℕ):=q a (n+m)
   have gi:Function.Injective g:=fun i j h=>Nat.add_left_cancel (inj a h)
   obtain ⟨_,⟨m,rfl⟩,QF⟩:=(Set.infinite_range_of_injective gi).exists_notMem_finset
    (s.image (fun i=>q i (k i)))
   refine ⟨Function.update k a (n+m),fun i=> ?_,?_⟩
   ·by_cases h:i=a<;>simp [Function.update,h,large]
   ·rw [Finset.coe_insert]
    have eq (i) (hi:i∈s):Function.update k a (n+m) i=k i:=
     Function.update_of_ne (fun (e:i=a)=>ha (e▸hi)) _ _
    apply (Set.injOn_insert (show a∉(↑s:Set A) from ha)).mpr;constructor
    ·exact sep.congr (fun i hi=>congrArg _ (eq i hi).symm)
    ·rintro ⟨i,hi,h⟩
     apply QF;apply Finset.mem_image.mpr;refine ⟨i,hi,?_⟩;simpa [eq i hi,g] using h
 obtain ⟨k,b,h⟩:=aux univ
 exact ⟨k,b,fun i j=>h (by simp) (by simp)⟩
lemma dV {d:ℕ} (hd:0<d) {A:Type*} [Fintype A]
  (x:A->EuclideanSpace ℝ (Fin d)):
  ∃ y:ℕ->A->Fin d->ℚ,(∀ n,Function.Injective (y n))∧
   ∀ a,Tendsto (fun n=>(toLp 2 (fun j=>(y n a j:ℝ)):EuclideanSpace ℝ (Fin d))) atTop (𝓝 (x a)):=by
 choose q hq using fun a j=>Real.exists_seq_rat_strictMono_tendsto (x a j)
 let v (a:A) (n:ℕ) (j:Fin d):=q a j n
 have vi (a:A):Function.Injective (v a):=fun _ _ e=>
  (hq a ⟨0,hd⟩).1.injective (congrFun e ⟨0,hd⟩)
 choose k hk hi using fun n=>pP v vi n
 refine ⟨fun n a=>v a (k n a),hi,?_⟩
 intro a
 apply (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp
 apply tendsto_pi_nhds.mpr
 intro j
 exact (hq a j).2.2.comp (tendsto_atTop_mono (fun n=>hk n a) tendsto_id)
end ag
open Filter Set Finset WithLp
open scoped Topology
namespace ag
lemma lH {d:ℕ} (hd:0<d)
  (K:EuclideanSpace ℝ (Fin d)->EuclideanSpace ℝ (Fin d)->ℝ)
  (hc:Continuous (Function.uncurry K)) (c:ℝ)
  {I:Type*} [Fintype I] (x:I->EuclideanSpace ℝ (Fin d)) (Z:I->I->ℝ)
  (tests:∀ (N:ℕ) (y:I×Fin N->Fin d->ℚ),Function.Injective y→
   0≤(∑ a:I×Fin N,∑ b:I×Fin N,Z a.1 b.1*
    K (toLp 2 (fun j=>(y a j:ℝ))) (toLp 2 (fun j=>(y b j:ℝ))))+
    c*∑ a:I×Fin N,Z a.1 a.1):
  0≤∑ i,∑ j,Z i j*K (x i) (x j):=by
 classical
 let H:=∑ i,∑ j,Z i j*K (x i) (x j)
 let T:=∑ i,Z i i
 have EL (N:ℕ):
   0≤(N:ℝ)^2*H+c*((N:ℝ)*T):=by
  obtain ⟨q,inj,lim⟩:=dV hd (fun a:I×Fin N=>x a.1)
  let y (n:ℕ) (a:I×Fin N):EuclideanSpace ℝ (Fin d):=toLp 2 (fun j=>(q n a j:ℝ))
  have qW (a b:I×Fin N):Tendsto (fun n=>Z a.1 b.1*K (y n a) (y n b))
    atTop (𝓝 (Z a.1 b.1*K (x a.1) (x b.1))):=
   (hc.continuousAt.tendsto.comp ((lim a).prodMk_nhds (lim b))).const_mul _
  have KW:=tendsto_finsetSum (s:=univ) (fun a _=>
   tendsto_finsetSum (s:=univ) (fun b _=>qW a b))
  have L:=ge_of_tendsto (KW.add_const (c*∑ a:I×Fin N,Z a.1 a.1))
   (.of_forall fun n=>tests N (q n) (inj n))
  simpa [H,T,Fintype.sum_prod_type,← Finset.mul_sum,pow_two,mul_assoc] using L
 have bound (n:ℕ):0≤H+c*T/((n:ℝ)+1):=by
  have hn:0<(n:ℝ)+1:=by positivity
  have h:=EL (n+1);push_cast at h;apply nonneg_of_mul_nonneg_right (a:=((n:ℝ)+1)^2) _ (sq_pos_of_pos hn);field_simp;nlinarith only [h]
 have seq:Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop:=
  tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
 have L:=ge_of_tendsto (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop seq))
  (.of_forall bound)
 simpa using L
end ag
open Set Filter MeasureTheory WithLp
open scoped Topology OnePoint NNReal Classical
namespace ag
lemma qE {E:Type*} [PseudoMetricSpace E]
  (Ω:ℝ->ℝ) (hc:Continuous Ω) (ho:Ω 0=1) (hb:∀ t, |Ω t| ≤1) (hf:Tendsto Ω atTop (𝓝 0))
  (μ:Measure eL) [IsFiniteMeasure μ]:
  Continuous (fun p:E×E=>∫ s,if s=(Sum.inl (∞:OnePoint ℝ≥0):eL) then 0
   else e8 Ω hc ho hf (dist p.1 p.2) dist_nonneg s ∂μ):=by
 let e:eL:=Sum.inl (∞:OnePoint ℝ≥0)
 let f (p:E×E):=e8 Ω hc ho hf (dist p.1 p.2) dist_nonneg
 apply continuous_of_dominated (bound:=fun _=>(1:ℝ)) (fun p=>
  (measurable_const.ite (measurableSet_singleton e) (f p).continuous.measurable).aestronglyMeasurable)
 ·intro p
  apply ae_of_all;intro q;change ‖if q=(Sum.inl (∞:OnePoint ℝ≥0):eL) then 0 else f p q‖≤1
  rcases q with s|b
  ·induction s using OnePoint.rec with
   | infty=>simp
   | coe t=>
    simp only [Sum.inl.injEq,OnePoint.coe_ne_infty,if_false,Real.norm_eq_abs]
    exact hb (dist p.1 p.2*(t:ℝ))
  ·change ‖if (Sum.inr b:eL)=Sum.inl (∞:OnePoint ℝ≥0) then 0 else (1:ℝ)‖≤1
   simp
 ·exact integrable_const _
 ·apply ae_of_all
  intro q;change Continuous (fun p:E×E=>if q=(Sum.inl (∞:OnePoint ℝ≥0):eL) then 0 else f p q);rcases q with s|b
  ·induction s using OnePoint.rec with
   | infty=>simpa using (continuous_const:Continuous (fun _:E×E=>(0:ℝ)))
   | coe t=>
    change Continuous (fun p:E×E=>if Sum.inl (↑t:OnePoint ℝ≥0)=(Sum.inl (∞:OnePoint ℝ≥0):eL) then 0 else Ω (dist p.1 p.2*(t:ℝ)))
    simp only [Sum.inl.injEq,OnePoint.coe_ne_infty,if_false]
    exact hc.comp (continuous_dist.mul continuous_const)
  ·simpa [f,e8] using (continuous_const:Continuous (fun _:E×E=>(1:ℝ)))
lemma mP {d:ℕ} (Ω:ℝ->ℝ) (hc:Continuous Ω) (ho:Ω 0=1) (hf:Tendsto Ω atTop (𝓝 0))
  (μ:Measure eL) [IsFiniteMeasure μ] (x y:EuclideanSpace ℝ (Fin d)):
  (∫ s,e8 Ω hc ho hf (dist x y) dist_nonneg s ∂μ)=
  (∫ s,if s=(Sum.inl (∞:OnePoint ℝ≥0):eL) then 0
   else e8 Ω hc ho hf (dist x y) dist_nonneg s ∂μ)+
  (if x=y then μ.real {Sum.inl (∞:OnePoint ℝ≥0)} else 0):=by
 let e:eL:=Sum.inl (∞:OnePoint ℝ≥0)
 let f:=e8 Ω hc ho hf (dist x y) dist_nonneg
 have mf:Integrable f μ:=f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
 have he:f e=if x=y then 1 else 0:=by
  change (if dist x y=0 then (1:ℝ) else 0)=_;simp only [dist_eq_zero]
 have H:=integral_add_compl (μ:=μ) (s:={e}) (measurableSet_singleton e) mf
 have hi:(∫ s in ({e}:Set eL)ᶜ,f s ∂μ)=
   ∫ s,if s=e then 0 else f s ∂μ:=by
  rw [← integral_indicator (measurableSet_singleton e).compl]
  simp [Set.indicator_apply]
 change (∫ s,f s ∂μ)=(∫ s,if s=e then 0 else f s ∂μ)+(if x=y then μ.real {e} else 0)
 rw [← H,hi,integral_singleton,he]
 by_cases h:x=y<;>simp [h,smul_eq_mul,e,add_comm]
end ag
open Set Filter MeasureTheory Finset WithLp
open scoped Topology OnePoint NNReal Classical
namespace ag
lemma zB {d N:ℕ} {I:Type*} [Fintype I] [Nonempty (I×Fin N)]
  (Z:I->I->ℝ) (hZ:∀ f:I->ℝ,(∀ i,0≤f i)->0≤∑ i,∑ j,Z i j*f i*f j)
  (y:I×Fin N->Fin d->ℚ) (inj:Function.Injective y)
  (Ω:ℝ->ℝ) (hc:Continuous Ω) (ho:Ω 0=1) (hf:Tendsto Ω atTop (𝓝 0))
  (μ:Measure eL) [IsFiniteMeasure μ]
  (ht:∀ T:Test d,0≤∫ s,fw Ω hc ho hf T s ∂μ):
  0≤∑ a:I×Fin N,∑ b:I×Fin N,Z a.1 b.1*
   ∫ s,e8 Ω hc ho hf (nC (y a) (y b)) (Real.sqrt_nonneg _) s ∂μ:=by
 let emb:(I×Fin N) ↪ (Fin d->ℚ):=⟨y,inj⟩
 let U:=univ.map emb
 let W (u v:Fin d->ℚ):=Z (Function.invFun y u).1 (Function.invFun y v).1
 have inv (a:I×Fin N):Function.invFun y (y a)=a:=(Function.leftInverse_invFun inj) a
 have TA (g:(Fin d->ℚ)->ℝ) (hg:∀ u∈U,0≤g u):
   0≤∑ u∈U,∑ v∈U,W u v*g u*g v:=by
  let f (i:I):=∑ k:Fin N,g (y (i,k))
  have pos:=hZ f (fun i=>sum_nonneg (fun k _=>hg _ (mem_map.mpr ⟨(i,k),mem_univ _,rfl⟩)))
  simp only [U,sum_map,W,emb,Function.Embedding.coeFn_mk,inv,Fintype.sum_prod_type]
  convert pos using 1
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [f,sum_mul,mul_sum]
  exact sum_comm
 have sub (S:Finset (Fin d->ℚ)) (sU:S⊆U):0≤∑ u∈S,∑ v∈S,W u v:=by
  have h:=TA (fun u=>if u∈S then 1 else 0) (fun _ _=>by split<;>norm_num);simpa [mul_ite,Finset.sum_ite_irrel,Finset.inter_eq_right.mpr sU] using h
 have pos:=ht ⟨U,W,sub⟩
 let f (u v:Fin d->ℚ):=e8 Ω hc ho hf (nC u v) (Real.sqrt_nonneg _)
 have li (u v):Integrable (fun s=>W u v*f u v s) μ:=
  ((f u v).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _
 change 0≤∫ s,(∑ u∈U,∑ v∈U,W u v•f u v:C(eL,ℝ)) s ∂μ at pos
 simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul] at pos
 rw [integral_finsetSum _ (fun u _=>integrable_finsetSum _ (fun v _=>li u v))] at pos
 simp_rw [integral_finsetSum U (fun v _=>li _ v),integral_const_mul] at pos
 simpa only [U,sum_map,emb,Function.Embedding.coeFn_mk,W,inv,f] using pos
lemma gS {d:ℕ} (hd:0<d)
  (Ω:ℝ->ℝ) (hc:Continuous Ω) (ho:Ω 0=1) (hb:∀ t, |Ω t| ≤1)
  (hf:Tendsto Ω atTop (𝓝 0)) (μ:Measure eL) [IsFiniteMeasure μ]
  (ht:∀ T:Test d,0≤∫ s,fw Ω hc ho hf T s ∂μ)
  {I:Type*} [Fintype I] (x:I->EuclideanSpace ℝ (Fin d)) (Z:I->I->ℝ)
  (hZ:∀ f:I->ℝ,(∀ i,0≤f i)->0≤∑ i,∑ j,Z i j*f i*f j):
  0≤∑ i,∑ j,Z i j*∫ s,if s=(Sum.inl (∞:OnePoint ℝ≥0):eL) then 0
   else e8 Ω hc ho hf (dist (x i) (x j)) dist_nonneg s ∂μ:=by
 let e:eL:=Sum.inl (∞:OnePoint ℝ≥0)
 let K (u v:EuclideanSpace ℝ (Fin d)):=∫ s,if s=e then 0
  else e8 Ω hc ho hf (dist u v) dist_nonneg s ∂μ
 apply lH hd K (qE Ω hc ho hb hf μ) (μ.real {e}) x Z
 intro N y yi
 cases isEmpty_or_nonempty (I×Fin N) with
 | inl he=>simp
 | inr he=>
  have H:=zB Z hZ y yi Ω hc ho hf μ ht
  let g (v:Fin d->ℚ):EuclideanSpace ℝ (Fin d):=toLp 2 (fun j=>(v j:ℝ))
  have gd (u v:Fin d->ℚ):dist (g u) (g v)=nC u v:=by
   rw [dist_comm,dist_eq_norm,<-Real.sqrt_sq (norm_nonneg (g v-g u)),EuclideanSpace.real_norm_sq_eq];rfl
  have gi:Function.Injective g:=by
   intro u v h;funext i;apply Rat.cast_injective (α:=ℝ);exact congrArg (fun z:EuclideanSpace ℝ (Fin d)=>z i) h
  have term (a b:I×Fin N):
    (∫ s,e8 Ω hc ho hf (nC (y a) (y b)) (Real.sqrt_nonneg _) s ∂μ)=
    K (g (y a)) (g (y b))+(if a=b then μ.real {e} else 0):=by
   have h:=mP Ω hc ho hf μ (g (y a)) (g (y b))
   change _=K _ _+_ at h
   simpa only [gd,gi.eq_iff,yi.eq_iff] using h
  simp_rw [term,mul_add,Finset.sum_add_distrib] at H
  simpa [mul_ite,←Finset.sum_mul,mul_comm (μ.real {e})] using H
end ag
end
section
open MeasureTheory Finset
namespace ag
def jB (d:ℕ):Prop:=
 ∀ (b:ℝ),(∀ (L:ℝ),2<L->∀ K:Set (kE d),IsCompact K→
  (∀ k∈K,∀ l∈K,∀ x:Fin d->ℝ,(∑ i,(x i)^2)=1->k+kr L x≠l)→
  volume.real K≤b)->dU d b
lemma rK (compact:∀ d:ℕ,5≤d->jB d):
  OMA.av.H2:=by
 intro d hd
 let:Nonempty (Fin d):=⟨⟨0,by omega⟩⟩
 dsimp only
 intro P B hP hB TD ε he
 change lF d (eo d) (B/(1+B)+ε)
 have h3:3≤d:=by omega
 obtain ⟨hc,hb,hf⟩:=fP h3
 have ho:= omega_zero h3
 apply Df
 apply jV _ hc ho hf _ _ he
 intro μ vB hu hT
 let:IsFiniteMeasure μ:=vB
 have TE:dU d (B/(1+B)):=compact d hd _ (fun L _ K hK QG=>
  jU h3 L B P hB hP TD K hK QG)
 apply jW (d:=d) _ hc ho hf hb _ (by positivity) TE μ hu
 intro k x Z hZ
 simpa only [aO,abs_of_nonneg dist_nonneg] using
  gS (by omega:0<d) _ hc ho hb hf μ hT x Z hZ
end ag
end
end
section
open Function Set Finset
open scoped Topology
namespace oj
lemma yB {I:Type*} [Fintype I] (K:I->I->ℝ)
  (hK:∀ Z:I->I->ℝ,(∀ v:I->ℝ,(∀ i,0≤v i)→
    0≤∑ i,∑ j,Z i j*v i*v j)->0≤∑ i,∑ j,Z i j*K i j)
  (ε:ℝ) (he:0<ε):
  ∃ (n:ℕ) (c:Fin n->ℝ) (v:Fin n->I->ℝ),(∀ j,0≤c j)∧
   (∀ j i,0≤v j i)∧∀ i j, |K i j-∑ k,c k*v k i*v k j| <ε:=by
 classical
 let V:={v:I->ℝ//∀ i,0≤v i}
 let rank (v:V):I×I->ℝ:=fun z=>v.val z.1*v.val z.2
 let A:=Finsupp.linearCombination ℝ rank
 let C:Set (I×I->ℝ):={M | ∃ c:V→₀ ℝ,(∀ j,0≤c j)∧M=A c}
 have cz:0∈C:=⟨0,fun _=>le_rfl,by simp⟩
 have co:Convex ℝ C:=by
  rintro _ ⟨c,hc,rfl⟩ _ ⟨d,hd,rfl⟩ r t hr ht _;refine ⟨r•c+t•d,fun j=>add_nonneg (mul_nonneg hr (hc j)) (mul_nonneg ht (hd j)),?_⟩;simp
 have AL {M} (hM:M∈C) {a:ℝ} (ha:0≤a):a•M∈C:=by
  obtain ⟨c,hc,rfl⟩:=hM;exact ⟨a•c,fun j=>mul_nonneg ha (hc j),by simp⟩
 have hh:(fun z:I×I=>K z.1 z.2)∈closure C:=by
  by_contra hn;obtain ⟨Λ,z,hz,HW⟩:=geometric_hahn_banach_point_closed co.closure isClosed_closure hn;have h0:=hz;have Hu:=HW _ (subset_closure cz);rw [map_zero] at Hu;have pos (M) (hM:M∈C):0≤Λ M:=by
   by_contra! oz;have h:=HW _ (subset_closure (AL hM ((div_nonneg_iff.mpr (Or.inr ⟨Hu.le,oz.le⟩)))));rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ oz.ne] at h;exact (lt_irrefl _ h)
  let B (i j:I):=Λ (Pi.single (i,j) (1:ℝ));have repr (M:I×I->ℝ):Λ M=∑ i,∑ j,B i j*M (i,j):=by
   calc
    _=Λ (∑ z:I×I,M z•Pi.single z (1:ℝ)):=by
     congr 1;ext u;simp [Finset.sum_apply,Pi.single_apply]
    _=_:=by simp [map_sum,map_smul,Fintype.sum_prod_type,B,mul_comm]
  have cop (v:I->ℝ) (hv:∀ i,0≤v i):0≤∑ i,∑ j,B i j*v i*v j:=by
   let w:V:=⟨v,hv⟩;have m:rank w∈C:=⟨Finsupp.single w 1,by intro j;by_cases e:w=j<;>simp [e],by simp [A]⟩;simpa only [repr,rank,w,mul_assoc] using pos _ m
  have hn:=hK B cop;rw [repr] at hz;linarith
 obtain ⟨M,⟨c,hc,rfl⟩,hm⟩:=Metric.mem_closure_iff.mp hh ε he
 let E:=Fintype.equivFin ↥c.support
 let v (j:Fin (Fintype.card ↥c.support)):=(E.symm j).val
 refine ⟨_,fun j=>c (v j),fun j=>(v j).val,fun j=>hc _,fun j=>(v j).property,?_⟩
 intro i j
 have e:=(dist_le_pi_dist (fun z:I×I=>K z.1 z.2) (A c) (i,j)).trans_lt hm
 rw [Real.dist_eq] at e
 have value:(∑ j',c (v j')*(v j').val i*(v j').val j)=A c (i,j):=by
  rw [show A c (i,j)=∑ w∈c.support,c w*w.val i*w.val j by
   simp [A,rank,Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply,mul_assoc]]
  rw [← Finset.sum_attach c.support];exact E.symm.sum_comp (fun w:↥c.support=>c w.val*w.val.val i*w.val.val j)
 rw [value]
 exact e
end oj
open Finset Set
open scoped Topology
namespace oj
lemma zC {X:Type*} [MetricSpace X] [CompactSpace X] (δ:ℝ) (hd:0<δ):
  ∃ (n:ℕ) (p:Fin n->X) (w:Fin n->C(X,ℝ)),(∀ i x,0≤w i x)∧
   (∀ x,∑ i,w i x=1)∧∀ i x,w i x≠0->dist (p i) x<δ:=by
 classical
 obtain ⟨s,_,hs,cover⟩:=finite_cover_balls_of_compact (isCompact_univ (X:=X)) hd
 let:Fintype s:=hs.fintype
 let E:=Fintype.equivFin s
 let p (i:Fin (Fintype.card s)):=(E.symm i).val
 let a (i:Fin (Fintype.card s)) (x:X):=max 0 (δ-dist (p i) x)
 let t (x:X):=∑ i,a i x
 have ac i:Continuous (a i):=by unfold a;fun_prop
 have tc:Continuous t:=continuous_finsetSum _ (fun i _=>ac i)
 have pos x:0<t x:=by
  obtain ⟨y,hy,Eg⟩:∃ y∈s,x∈Metric.ball y δ:=by simpa using cover (mem_univ x)
  have h:0<a (E ⟨y,hy⟩) x:=by
   simpa [a,p,sub_pos,dist_comm] using Eg
  exact sum_pos' (fun i _=>le_max_left _ _) ⟨_,Finset.mem_univ _,h⟩
 let w (i:Fin (Fintype.card s)):C(X,ℝ):=⟨fun x=>a i x/t x,(ac i).div tc (fun x=>(pos x).ne')⟩
 refine ⟨_,p,w,fun i x=>div_nonneg (le_max_left _ _) (pos x).le,?_,?_⟩
 ·intro x
  change (∑ i,a i x/t x)=1;rw [← sum_div,show (∑ i,a i x)=t x from rfl,div_self (pos x).ne']
 ·intro i x h
  by_contra! hh;exact h (by change a i x/t x=0;simp [a,max_eq_left (sub_nonpos.mpr hh)])
lemma mQ {X:Type*} [MetricSpace X] [CompactSpace X] (K:C(X×X,ℝ))
  (cop:∀ n:ℕ,∀ p:Fin n->X,∀ Z:Fin n->Fin n->ℝ,
   (∀ w:Fin n->ℝ,(∀ i,0≤w i)->0≤∑ i,∑ j,Z i j*w i*w j)→
   0≤∑ i,∑ j,Z i j*K (p i,p j)) (ε:ℝ) (he:0<ε):
  ∃ (n:ℕ) (c:Fin n->ℝ) (f:Fin n->C(X,ℝ)),
   (∀ i,0≤c i)∧(∀ i x,0≤f i x)∧
   ∀ x y, |K (x,y)-∑ k,c k*f k x*f k y| ≤ε:=by
 classical
 obtain ⟨δ,hd,hu⟩:=Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous K.continuous) (ε/2) (by positivity)
 obtain ⟨m,p,w,wp,ws,near⟩:=zC (X:=X) δ hd
 obtain ⟨n,c,v,cp,vp,approx⟩:=yB (fun i j=>K (p i,p j)) (cop m p) (ε/2) (by positivity)
 let f (k:Fin n):C(X,ℝ):=∑ i,v k i•w i
 have fe (k:Fin n) (x:X):f k x=∑ i,v k i*w i x:=by simp [f,ContinuousMap.sum_apply]
 refine ⟨n,c,f,cp,fun k x=>by rw [fe];exact sum_nonneg (fun i _=>mul_nonneg (vp k i) (wp i x)),?_⟩
 intro x y
 let A (i j:Fin m):=∑ k,c k*v k i*v k j
 have W:(∑ s:Fin m×Fin m,w s.1 x*w s.2 y)=1:=by
  simp [Fintype.sum_prod_type,← mul_sum,ws]
 have err (s:Fin m×Fin m):w s.1 x*w s.2 y*|K (x,y)-A s.1 s.2| ≤w s.1 x*w s.2 y*ε:=by
  by_cases hx:w s.1 x=0
  ·simp [hx]
  by_cases hy:w s.2 y=0
  ·simp [hy]
  have h:dist (p s.1,p s.2) (x,y)<δ:=max_lt (near _ _ hx) (near _ _ hy);have QI:=hu h;rw [Real.dist_eq,abs_sub_comm] at QI;apply mul_le_mul_of_nonneg_left _ (mul_nonneg (wp _ _) (wp _ _));apply (abs_sub_le _ (K (p s.1,p s.2)) _).trans;have hh: |K (p s.1,p s.2)-A s.1 s.2| <ε/2:=approx s.1 s.2
  linarith
 have repr:(∑ k,c k*f k x*f k y)=∑ s:Fin m×Fin m,w s.1 x*w s.2 y*A s.1 s.2:=by
  calc
   _=∑ k,∑ s:Fin m×Fin m,w s.1 x*w s.2 y*(c k*v k s.1*v k s.2):=by
    simp only [Fintype.sum_prod_type,fe,Finset.mul_sum,Finset.sum_mul];apply sum_congr rfl;intro k _;rw [Finset.sum_comm];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
   _=_:=by rw [Finset.sum_comm];simp only [A,Finset.mul_sum]
 rw [repr]
 calc
  _= |∑ s:Fin m×Fin m,w s.1 x*w s.2 y*(K (x,y)-A s.1 s.2)| :=by
   simp only [mul_sub,sum_sub_distrib,← sum_mul,W,one_mul]
  _≤∑ s:Fin m×Fin m, |w s.1 x*w s.2 y*(K (x,y)-A s.1 s.2)| :=Finset.abs_sum_le_sum_abs _ _
  _≤∑ s:Fin m×Fin m,w s.1 x*w s.2 y*ε:=sum_le_sum fun s _=>by
   rw [abs_mul,abs_of_nonneg (mul_nonneg (wp _ _) (wp _ _))];exact err s
  _=ε:=by rw [← sum_mul,W,one_mul]
end oj
open Finset MeasureTheory
namespace oj
lemma yC {X:Type*} [MetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] (μ:Measure X) [IsProbabilityMeasure μ] (K:C(X×X,ℝ))
  (trace:(∫ x,K (x,x) ∂μ)=1)
  (cop:∀ n:ℕ,∀ p:Fin n->X,∀ Z:Fin n->Fin n->ℝ,
   (∀ w:Fin n->ℝ,(∀ i,0≤w i)->0≤∑ i,∑ j,Z i j*w i*w j)→
   0≤∑ i,∑ j,Z i j*K (p i,p j)) (ε:ℝ) (he:0<ε):
  ∃ (n:ℕ) (w:Fin n->ℝ) (f:Fin n->C(X,ℝ)),
   (∀ i,0≤w i)∧(∑ i,w i)=1∧(∀ i x,0≤f i x)∧
   (∀ i,(∫ x,(f i x)^2 ∂μ)≤1)∧
   ∀ x y, |K (x,y)-∑ i,w i*f i x*f i y| ≤ε:=by
 classical
 let η:=min (1/4:ℝ) (ε/(8*(‖K‖+1)))
 have hη:0<η:=lt_min (by norm_num) (by positivity)
 have WV:η≤1/4:=min_le_left _ _
 have WW:η*(8*(‖K‖+1))≤ε:=(le_div_iff₀ (by positivity)).mp (min_le_right _ _)
 obtain ⟨n,c,g,cp,gp,approx⟩:=mQ K cop η hη
 let S (x y:X):=∑ i,c i*g i x*g i y
 let q (i:Fin n):=∫ x,(g i x)^2 ∂μ
 have uW i:0≤q i:=integral_nonneg (fun x=>sq_nonneg _)
 have cc:0≤∑ i,c i:=sum_nonneg fun i _=>cp i
 let e:=η/(1+∑ i,c i)
 have ep:0<e:=div_pos hη (by linarith)
 have small:e*(∑ i,c i)≤η:=by
  have h:e*(1+∑ i,c i)=η:=div_mul_cancel₀ _ (by linarith);linarith
 let m:=∑ i,c i*(q i+e)
 have KX:(∫ x,S x x ∂μ)=∑ i,c i*q i:=by
  simp only [S,mul_assoc,← sq];rw [integral_finsetSum]
  ·simp only [q,integral_const_mul]
  ·intro i _
   apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _);fun_prop
 have tr: |1-∑ i,c i*q i| ≤η:=by
  rw [← trace,← KX,← integral_sub]
  ·apply abs_integral_le_integral_abs.trans
   simpa using integral_mono_of_nonneg (μ:=μ) (ae_of_all μ fun x=>abs_nonneg (K (x,x)-S x x)) (integrable_const η)
    (ae_of_all _ fun x=>approx x x)
  ·apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
   fun_prop
  ·apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
   unfold S;fun_prop
 have WX:m=(∑ i,c i*q i)+e*(∑ i,c i):=by simp [m,mul_add,sum_add_distrib,mul_comm e,sum_mul]
 have ml:1/2≤ m:=by
  have h:=le_of_abs_le tr;have h' :=mul_nonneg ep.le cc;linarith
 have mp:0< m:=by linarith
 have ma: |m-1| ≤2*η:=by
  rw [abs_le] at tr ⊢;constructor<;>nlinarith [mul_nonneg ep.le cc]
 let t (i:Fin n):=Real.sqrt (q i+e)
 have tp i:0<t i:=Real.sqrt_pos.mpr (by linarith [uW i])
 have ts i:t i^2=q i+e:=Real.sq_sqrt (by linarith [uW i])
 let f (i:Fin n):C(X,ℝ):=(t i)⁻¹•g i
 let w (i:Fin n):=c i*(q i+e)/m
 refine ⟨n,w,f,fun i=>div_nonneg (mul_nonneg (cp i) (by linarith [uW i])) mp.le,
  by change (∑ i,c i*(q i+e)/m)=1;rw [← sum_div,show (∑ i,c i*(q i+e))=m from rfl,div_self mp.ne'],
  fun i x=>mul_nonneg (inv_nonneg.mpr (tp i).le) (gp i x),?_,?_⟩
 ·intro i
  change (∫ x,((t i)⁻¹*g i x)^2 ∂μ)≤1;simp_rw [mul_pow];rw [integral_const_mul,inv_pow,ts,← div_eq_inv_mul];exact (div_le_one (by linarith [uW i])).mpr (by change q i≤q i+e;linarith)
 ·intro x y
  have ev:(∑ i,w i*f i x*f i y)=S x y/m:=by
   rw [show S x y/m=∑ i,(c i*g i x*g i y)/m from (sum_div univ (fun i=>c i*g i x*g i y) m)];apply sum_congr rfl;intro i _;change c i*(q i+e)/m*((t i)⁻¹*g i x)*((t i)⁻¹*g i y)=_;rw [← ts];field_simp [(tp i).ne',mp.ne']
  rw [ev,sub_div' mp.ne',abs_div,abs_of_pos mp];apply (div_le_iff₀ mp).mpr;have ident:K (x,y)*m-S x y=(m-1)*K (x,y)+(K (x,y)-S x y):=by ring
  rw [ident];apply (abs_add_le _ _).trans;rw [abs_mul];have hK: |K (x,y)| ≤‖K‖:=K.norm_coe_le_norm _
  have h:=mul_le_mul ma hK (abs_nonneg _) (by positivity);have ea:=approx x y;change |K (x,y)-S x y| ≤η at ea
  nlinarith [mul_nonneg he.le (sub_nonneg.mpr ml),mul_nonneg (norm_nonneg K) hη.le]
end oj
open MeasureTheory Finset
open scoped Topology
namespace oj
lemma jC {X:Type*} [MetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  (ν:Measure (X×X)) [IsProbabilityMeasure ν] (K:C(X×X,ℝ)) {n:ℕ}
  (c:Fin n->ℝ) (f:Fin n->C(X,ℝ)) (ε:ℝ)
  (h:∀ x y,|K (x,y)-∑ j,c j*f j x*f j y|≤ε):
  |(∫ z,K z ∂ν)-∑ j,c j*∫ z,f j z.1*f j z.2 ∂ν|≤ε:=by
 let G (j:Fin n) (z:X×X):=c j*(f j z.1*f j z.2)
 have gi j:Integrable (G j) ν:=
  (show Continuous (G j) by unfold G;fun_prop).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
 have gI:∀ j,(∫ z,G j z ∂ν)=c j*∫ z,f j z.1*f j z.2 ∂ν:=fun _=>integral_const_mul _ _
 simp_rw [← gI]
 rw [← integral_finsetSum _ (fun j _=>gi j),← integral_sub
  (K.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  (integrable_finsetSum _ (fun j _=>gi j))]
 apply abs_integral_le_integral_abs.trans
 simpa using integral_mono_of_nonneg (μ:=ν) (ae_of_all ν fun z=>abs_nonneg (K z-∑ j,G j z))
  (integrable_const ε) (ae_of_all ν (fun z=>by simpa [G,mul_assoc] using h z.1 z.2))
lemma gT {X:Type*} [MetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  (μ:Measure X) [IsProbabilityMeasure μ] (ν:Measure (X×X)) [IsProbabilityMeasure ν]
  (K:C(X×X,ℝ)) (trace:(∫ x,K (x,x) ∂μ)=1) (edge:∀ᵐ z ∂ν,K z=0)
  (cop:∀ n:ℕ,∀ p:Fin n->X,∀ Z:Fin n->Fin n->ℝ,
   (∀ w:Fin n->ℝ,(∀ i,0≤w i)->0≤∑ i,∑ j,Z i j*w i*w j)→
   0≤∑ i,∑ j,Z i j*K (p i,p j)) (ε:ℝ) (he:0<ε):
  ∃ (n:ℕ) (c:Fin n->ℝ) (f:Fin n->C(X,ℝ)),
   (∀ i,0≤c i)∧(∑ i,c i)=1∧(∀ i x,0≤f i x)∧(∀ i,(∫ x,(f i x)^2 ∂μ)≤1)∧
   (∫ z,K z ∂μ.prod μ)-ε≤∑ i,c i*(∫ x,f i x ∂μ)^2∧
   ∑ i,c i*(∫ z,f i z.1*f i z.2 ∂ν)≤ε:=by
 obtain ⟨n,c,f,cp,cs,fp,fq,uniform⟩:=yC μ K trace cop ε he
 have h0:=jC (μ.prod μ) K c f ε uniform
 have hE:=jC ν K c f ε uniform
 simp_rw [integral_prod_mul,← sq] at h0
 rw [integral_eq_zero_of_ae edge,zero_sub,abs_neg] at hE
 exact ⟨n,c,f,cp,cs,fp,fq,by linarith [le_of_abs_le h0],le_of_abs_le hE⟩
end oj
end
section
open MeasureTheory Set WithLp
namespace ag
lemma AT {d:ℕ} (L:ℝ) (μ:Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
  (hs:∀ᵐ x ∂μ,‖x‖=1) (K:C(kE d×kE d,ℝ))
  (edge:∀ z:kE d,∀ v:Fin d->ℝ,(∑ i,(v i)^2)=1->K (z,z+kr L v)=0):
  ∃ ν:Measure (kE d×kE d),IsProbabilityMeasure ν∧
   (∀ᵐ z ∂ν,K z=0)∧∀ f:C(kE d,ℝ),
   (∫ z,f z.1*f z.2 ∂ν)=∫ x,∫ z,f z*f (z+kr L x.ofLp) ∂volume ∂μ:=by
 let T:=kE d
 let E:=EuclideanSpace ℝ (Fin d)
 let shift (x:E):=kr L x.ofLp
 have sc:Continuous shift:=by
  apply continuous_pi;intro i;exact (AddCircle.continuous_mk' (1:ℝ)).comp (((continuous_apply i:Continuous (fun x:Fin d->ℝ=>x i)).comp
   (PiLp.continuous_ofLp 2 _)).div_const L)
 let D (p:E×T):=(p.2,p.2+shift p.1)
 have dc:Continuous D:=continuous_snd.prodMk (continuous_snd.add (sc.comp continuous_fst))
 let rL:Measure T:=volume
 have:IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  rw [AddCircle.volume_eq_smul_haarAddCircle];simpa using (inferInstance:IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle))
 let:IsProbabilityMeasure rL:=inferInstanceAs (IsProbabilityMeasure (volume:Measure (Fin d->UnitAddCircle)))
 let ν:=(μ.prod rL).map D
 refine ⟨ν,Measure.isProbabilityMeasure_map dc.aemeasurable,?_,?_⟩
 ·apply (ae_map_iff dc.aemeasurable (measurableSet_eq_fun K.continuous.measurable measurable_const)).mpr
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (K.continuous.comp dc).measurable measurable_const)).mpr;filter_upwards [hs] with x hx
  apply ae_of_all;intro z;apply edge z x.ofLp;rw [← EuclideanSpace.real_norm_sq_eq,hx];norm_num
 ·intro f
  have cf:Continuous (fun z:T×T=>f z.1*f z.2):=
   (f.continuous.comp continuous_fst).mul (f.continuous.comp continuous_snd)
  rw [integral_map dc.aemeasurable cf.aestronglyMeasurable];apply integral_prod;refine (integrable_const (‖f‖*‖f‖)).mono' ((cf.comp dc).aestronglyMeasurable) (ae_of_all _ fun x=> ?_);rw [Real.norm_eq_abs,abs_mul];exact mul_le_mul (f.norm_coe_le_norm _) (f.norm_coe_le_norm _) (abs_nonneg _) (norm_nonneg _)
end ag
end
section
section
open Set Metric MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace eK
abbrev uJ {X:Type*} [MeasurableSpace X] (μ:Measure X):=Lp ℝ 2 μ
def kv {X:Type*} [MeasurableSpace X] (μ:Measure X) [IsFiniteMeasure μ]:Set (WeakDual ℝ (uJ μ)):=
 (WeakDual.toStrongDual ⁻¹' closedBall (0:StrongDual ℝ (uJ μ)) 1)∩
  {u | ∀ (s:Set X) (hs:MeasurableSet s),0≤u (indicatorConstLp 2 hs (measure_ne_top μ s) (1:ℝ))}
lemma u4 {X:Type*} [MeasurableSpace X] (μ:Measure X) [IsFiniteMeasure μ]:
  IsCompact (kv μ):=by
 apply (WeakDual.isCompact_closedBall (0:StrongDual ℝ (uJ μ)) 1).inter_right
 simp only [ofPred_forall]
 exact isClosed_iInter fun s=>isClosed_iInter fun hs=>isClosed_le continuous_const (WeakDual.eval_continuous _)
def ko {X:Type*} [MeasurableSpace X] {μ:Measure X} [IsFiniteMeasure μ]
 (b:kv μ):uJ μ:=(InnerProductSpace.toDual ℝ (uJ μ)).symm b.val.toStrongDual
lemma nX {X:Type*} [MeasurableSpace X] {μ:Measure X} [IsFiniteMeasure μ]
  (b:kv μ):‖ko b‖≤1:=by
 rw [ko,LinearIsometryEquiv.norm_map]
 simpa only [mem_preimage,mem_closedBall,dist_zero_right] using b.property.1
lemma g6 {X:Type*} [MeasurableSpace X] {μ:Measure X} [IsFiniteMeasure μ]
  (b:kv μ) (g:uJ μ):inner ℝ (ko b) g=b.val g:=
 InnerProductSpace.toDual_symm_apply
lemma oc {X:Type*} [MeasurableSpace X] {μ:Measure X} [IsFiniteMeasure μ]
  (b:kv μ):∀ᵐ x ∂μ,0≤ko b x:=by
 apply ae_nonneg_of_forall_setIntegral_nonneg ((Lp.memLp (ko b)).integrable (by norm_num))
 intro s hs _
 rw [← L2.inner_indicatorConstLp_one hs (measure_ne_top μ s),real_inner_comm,g6]
 exact b.property.2 s hs
lemma cm {X:Type*} [MeasurableSpace X] (μ:Measure X) [IsFiniteMeasure μ]
  (g:uJ μ):Continuous (fun b:kv μ=>inner ℝ (ko b) g):=by
 simp_rw [g6]
 exact (WeakDual.eval_continuous g).comp (continuous_subtype_val:Continuous ((↑):kv μ->WeakDual ℝ (uJ μ)))
lemma o9 {X:Type*} [MeasurableSpace X] (μ:Measure X) [IsFiniteMeasure μ]:
  Continuous (fun b:kv μ=>∫ x,ko b x ∂μ):=by
 have h:=cm μ (indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ univ) (1:ℝ))
 apply h.congr
 intro b
 rw [real_inner_comm,L2.inner_indicatorConstLp_one,setIntegral_univ]
def qx {X:Type*} [MeasurableSpace X] {μ:Measure X} [IsFiniteMeasure μ]
  (f:uJ μ) (hn:‖f‖≤1) (hp:∀ᵐ x ∂μ,0≤f x):kv μ:=by
 refine ⟨StrongDual.toWeakDual (InnerProductSpace.toDual ℝ (uJ μ) f),?_,?_⟩
 ·change dist ((InnerProductSpace.toDual ℝ (uJ μ)) f) 0≤1
  simpa only [dist_zero_right,LinearIsometryEquiv.norm_map] using hn
 ·intro s hs
  change 0≤ inner ℝ f (indicatorConstLp 2 hs (measure_ne_top μ s) 1);rw [real_inner_comm,L2.inner_indicatorConstLp_one];exact integral_nonneg_of_ae (ae_restrict_of_ae hp)
lemma bR {X:Type*} [MeasurableSpace X] {μ:Measure X} [IsFiniteMeasure μ]
  (f:uJ μ) (hn:‖f‖≤1) (hp:∀ᵐ x ∂μ,0≤f x):ko (qx f hn hp)=f:=
 (InnerProductSpace.toDual ℝ (uJ μ)).symm_apply_apply f
end eK
end
section
open Set Finset
open scoped Topology
namespace eK
lemma yD {B:Type*} [TopologicalSpace B] [CompactSpace B]
  (h Q:B->ℝ) (hh:Continuous h) (hQ:Continuous Q) (kg:∀ x,0≤Q x) (m:ℝ)
  (approx:∀ η:ℝ,0<η->∃ (k:ℕ) (x:Fin k->B) (c:Fin k->ℝ),
   (∀ i,0≤c i)∧(∑ i,c i)=1∧m-η≤∑ i,c i*h (x i)∧∑ i,c i*Q (x i)≤η):
  ∃ x,Q x=0∧m≤h x:=by
 classical
 have hb:Nonempty B:=by
  obtain ⟨k,x,c,_,hs,_,_⟩:=approx 1 zero_lt_one;cases k with
  | zero=>simp at hs
  | succ k=>exact ⟨x 0⟩
 let N (n:ℕ):={x:B | m+(n:ℝ)*Q x≤h x}
 have Ck (n:ℕ):IsClosed (N n):=isClosed_le (continuous_const.add (continuous_const.mul hQ)) hh
 have h7 (n:ℕ):(N n).Nonempty:=by
  let g:=fun b=>h b-(n:ℝ)*Q b
  obtain ⟨b,_,Gz⟩:=isCompact_univ.exists_isMaxOn (s:=(@univ B)) univ_nonempty
   (f:=g) (hh.sub (continuous_const.mul hQ)).continuousOn
  refine ⟨b,?_⟩;change m+(n:ℝ)*Q b≤h b;by_contra! bw;have Ah:0< m-g b:=by dsimp [g];linarith
  let η:=(m-g b)/(2*((n:ℝ)+1));have he:0<η:=div_pos Ah (by positivity);obtain ⟨k,x,c,hc,hs,hm,hq⟩:=approx η he;have hsum:(∑ i,c i*h (x i))-(n:ℝ)*(∑ i,c i*Q (x i))≤g b:=by
   calc
    _=∑ i,c i*g (x i):=by simp [g,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum,mul_left_comm]
    _≤∑ i,c i*g b:=sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (Gz (mem_univ (x i))) (hc i)
    _=g b:=by rw [← Finset.sum_mul,hs,one_mul]
  have eq:η*(2*((n:ℝ)+1))=m-g b:=div_mul_cancel₀ _ (by positivity);nlinarith [mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg n)]
 obtain ⟨x,hx⟩:=IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed N
  (fun i x hx=>by
   change m+(i:ℝ)*Q x≤h x;change m+((i+1:ℕ):ℝ)*Q x≤h x at hx;push_cast at hx;nlinarith [kg x]) h7 (Ck 0).isCompact Ck
 have KY:∀ n:ℕ,m+(n:ℝ)*Q x≤h x:=fun n=>(show x∈N n from (mem_iInter.mp hx) n)
 refine ⟨x,le_antisymm ?_ (kg x),by simpa using KY 0⟩
 by_contra! hp
 obtain ⟨n,hn⟩:=exists_nat_gt ((h x-m)/Q x)
 have Av:=(div_lt_iff₀ hp).1 hn
 linarith [KY n]
end eK
end
section
open Filter Set Metric MeasureTheory
open scoped Topology ENNReal
namespace eK
def cV {d:ℕ} (S:Set (Fin d->UnitAddCircle)):=
 {x | Tendsto (fun r:ℝ=>volume.real (S∩closedBall x r)/volume.real (closedBall x r))
  (𝓝[>] 0) (𝓝 1)}
lemma yF {d:ℕ} (S:Set (Fin d->UnitAddCircle)):
  ∀ᵐ x ∂volume.restrict S,x∈cV S:=by
 filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div volume S 1] with x hx
 have h:=hx (fun _:ℝ=>x) id tendsto_id (by
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact mem_closedBall_self (by simpa using (show 0≤r from le_of_lt hr)))
 have hr:=(ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h
 simpa [cV,Measure.real,Function.comp_def,ENNReal.toReal_div] using hr
lemma tH {d:ℕ} (S:Set (Fin d->UnitAddCircle)) (hS:MeasurableSet S)
  (v:Fin d->UnitAddCircle) (Di:volume (S∩(fun z=>z+v) ⁻¹' S)=0)
  (x:Fin d->UnitAddCircle) (hx:x∈cV S):x+v∉cV S:=by
 intro hy
 let P:=(fun z=>z+v) ⁻¹' S
 have hP:MeasurableSet P:=hS.preimage (measurable_id.add_const _)
 have HX (r:ℝ):(fun z=>z+v) ⁻¹' closedBall (x+v) r=closedBall x r:=by
  ext z;simp only [mem_preimage,mem_closedBall,dist_add_right]
 have z8 (r:ℝ):volume.real (S∩closedBall (x+v) r)=volume.real (P∩closedBall x r):=by
  unfold Measure.real;rw [← measure_preimage_add_right volume v (S∩closedBall (x+v) r),preimage_inter,HX]
 have QK (r:ℝ):volume.real (closedBall (x+v) r)=volume.real (closedBall x r):=by
  unfold Measure.real;rw [← measure_preimage_add_right volume v (closedBall (x+v) r),HX]
 have Eg:Tendsto (fun r:ℝ=>volume.real (P∩closedBall x r)/volume.real (closedBall x r))
   (𝓝[>] 0) (𝓝 1):=by
  change Tendsto (fun r:ℝ=>volume.real (S∩closedBall (x+v) r)/volume.real (closedBall (x+v) r)) _ _ at hy
  simpa only [z8,QK] using hy
 change Tendsto (fun r:ℝ=>volume.real (S∩closedBall x r)/volume.real (closedBall x r)) _ _ at hx
 have hh:=hx.add Eg
 have hle:(1:ℝ)+1≤1:=by
  apply le_of_tendsto_of_tendsto' hh tendsto_const_nhds;intro r;change volume.real (S∩closedBall x r)/volume.real (closedBall x r)+
   volume.real (P∩closedBall x r)/volume.real (closedBall x r)≤1
  rw [← add_div];apply div_le_one_of_le₀ _ measureReal_nonneg;have hd:AEDisjoint volume (S∩closedBall x r) (P∩closedBall x r):=
   by
    change volume ((S∩closedBall x r)∩(P∩closedBall x r))=0;apply measure_mono_null (t:=S∩P) _ Di;exact fun z hz=>⟨hz.1.1,hz.2.1⟩
  rw [← measureReal_union₀ ((hP.inter isClosed_closedBall.measurableSet).nullMeasurableSet) hd];exact measureReal_mono (union_subset inter_subset_right inter_subset_right)
 linarith
lemma c5 {d:ℕ} (S:Set (Fin d->UnitAddCircle))
  (hS:MeasurableSet S) (V:Set (Fin d->UnitAddCircle))
  (Di:∀ v∈V,volume (S∩(fun z=>z+v) ⁻¹' S)=0)
  (r:ℝ≥0∞) (hr:r<volume S):
  ∃ K⊆S,IsCompact K∧r<volume K∧∀ x∈K,∀ v∈V,x+v∉K:=by
 have jL:volume (S \ cV S)=0:=by
  have h:=(ae_restrict_iff' hS).mp (yF S);rw [ae_iff] at h;convert h using 2;ext x;simp [Classical.not_imp]
 obtain ⟨B,hB,TG,TH⟩:=exists_measurable_superset_of_null jL
 obtain ⟨K,hK,TI,TJ⟩:=(hS.diff TG).exists_lt_isCompact_of_ne_top
  (measure_ne_top _ _) (by rwa [measure_sdiff_null TH]:r<volume (S\B))
 have z0 (x) (hx:x∈K):x∈cV S:=by
  by_contra h;exact (hK hx).2 (hB ⟨(hK hx).1,h⟩)
 refine ⟨K,fun x hx=>(hK hx).1,TI,TJ,?_⟩
 exact fun x hx v hv h=>tH S hS v (Di v hv) x (z0 x hx) (z0 _ h)
end eK
end
section
open Set Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace eK
lemma wE {X:Type*} [MeasurableSpace X] (μ:Measure X) [IsFiniteMeasure μ]
  (f:Lp ℝ 2 μ) (hf:‖f‖≤1):
  (∫ x,f x ∂μ)^2≤μ.real (Function.support f):=by
 let S:=Function.support f
 have hS:MeasurableSet S:=(Lp.stronglyMeasurable f).measurableSet_support
 let u:=indicatorConstLp 2 hS (measure_ne_top μ S) (1:ℝ)
 have h:=real_inner_mul_inner_self_le u f
 have hi:inner ℝ u f=∫ x,f x ∂μ:=by
  rw [L2.inner_indicatorConstLp_one hS (measure_ne_top μ S) f];exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx=>Function.notMem_support.mp hx)
 have hu:inner ℝ u u=μ.real S:=by
  unfold u;rw [L2.inner_indicatorConstLp_indicatorConstLp (𝕜:=ℝ)];simp
 rw [hi,hu,real_inner_self_eq_norm_sq] at h
 have h1:‖f‖^2≤1:=by nlinarith [sq_nonneg (1-‖f‖),mul_nonneg (by linarith:0≤1-‖f‖) (by positivity:0≤1+‖f‖)]
 simpa [pow_two] using h.trans (by simpa using mul_le_mul_of_nonneg_left h1 (measureReal_nonneg:0≤μ.real S))
lemma jX {d:ℕ} (f:Lp ℝ 2 (volume:Measure (Fin d->UnitAddCircle)))
  (hf:‖f‖≤1) (kg:∀ᵐ x,0≤f x) (V:Set (Fin d->UnitAddCircle))
  (hzero:∀ v∈V,(∫ x,f x*f (x+v))=0) (r:ℝ) (hr:0≤r)
  (Dj:r<(∫ x,f x)^2):
  ∃ K:Set (Fin d->UnitAddCircle),IsCompact K∧r<volume.real K∧
   ∀ x∈K,∀ v∈V,x+v∉K:=by
 let S:=Function.support f
 have hS:MeasurableSet S:=(Lp.stronglyMeasurable f).measurableSet_support
 have hn (v) (hv:v∈V):volume (S∩(fun z=>z+v) ⁻¹' S)=0:=by
  have hp:=measurePreserving_add_right (volume:Measure (Fin d->UnitAddCircle)) v;have D4:Integrable (fun x=>f x*f (x+v)):=(Lp.memLp f).integrable_mul ((Lp.memLp f).comp_measurePreserving hp);have qX:∀ᵐ x,0≤f x*f (x+v):=by
   filter_upwards [kg,hp.quasiMeasurePreserving.ae kg] with x h1 h2 using mul_nonneg h1 h2
  have hz:=(integral_eq_zero_iff_of_nonneg_ae qX D4).mp (hzero v hv);have AI:∀ᵐ x,x∉(S∩(fun z=>z+v) ⁻¹' S):=by
   filter_upwards [hz] with x hx
   rintro ⟨ha,hb⟩;exact (mul_ne_zero ha hb) hx
  simpa only [ae_iff,not_not,ofPred_mem_eq] using AI
 have cG:ENNReal.ofReal r<volume S:=(ENNReal.ofReal_lt_iff_lt_toReal hr (measure_ne_top _ _)).2
  (Dj.trans_le (wE volume f hf))
 obtain ⟨K,_,hc,hv,hi⟩:=c5 S hS V hn _ cG
 exact ⟨K,hc,(ENNReal.ofReal_lt_iff_lt_toReal hr (measure_ne_top _ _)).1 hv,hi⟩
end eK
end
section
open Set Finset MeasureTheory
open scoped ENNReal
namespace eK
lemma lI {d:ℕ} (V:Set (Fin d->UnitAddCircle))
  (Q:Lp ℝ 2 (volume:Measure (Fin d->UnitAddCircle))->ℝ)
  (hc:Continuous (fun b:kv (volume:Measure (Fin d->UnitAddCircle))=>Q (ko b)))
  (hp:∀ f,‖f‖≤1->(∀ᵐ x,0≤f x)->0≤Q f)
  (hz:∀ f,‖f‖≤1->(∀ᵐ x,0≤f x)->Q f=0->∀ v∈V,(∫ x,f x*f (x+v))=0)
  (m:ℝ) (approx:∀ η:ℝ,0<η->∃ (k:ℕ) (f:Fin k->Lp ℝ 2 (volume:Measure (Fin d->UnitAddCircle)))
   (c:Fin k->ℝ),(∀ i,‖f i‖≤1)∧(∀ i,∀ᵐ x,0≤f i x)∧(∀ i,0≤c i)∧
   (∑ i,c i)=1∧m-η≤∑ i,c i*(∫ x,f i x)^2∧∑ i,c i*Q (f i)≤η)
  (r:ℝ) (hr:0≤r) (hm:r< m):
  ∃ K:Set (Fin d->UnitAddCircle),IsCompact K∧r<volume.real K∧∀ x∈K,∀ v∈V,x+v∉K:=by
 let μ:=(volume:Measure (Fin d->UnitAddCircle))
 let:CompactSpace (kv μ):=isCompact_iff_compactSpace.mp (u4 μ)
 obtain ⟨b,hb,TK⟩:=yD (B:=kv μ) (fun b=>(∫ x,ko b x ∂μ)^2)
  (fun b=>Q (ko b)) ((o9 μ).pow 2) hc
  (fun b=>hp _ (nX b) (oc b)) m (fun η he=>by
   obtain ⟨k,f,c,hn,qX,hc',hs,h1,h2⟩:=approx η he;refine ⟨k,fun i=>qx (f i) (hn i) (qX i),c,hc',hs,?_,?_⟩
   ·simpa only [bR] using h1
   ·simpa only [bR] using h2)
 exact jX (ko b) (nX b) (oc b) V
  (hz _ (nX b) (oc b) hb) r hr (hm.trans_le TK)
end eK
end
section
open Set Finset MeasureTheory
open scoped InnerProductSpace
namespace eK
lemma dX {d:ℕ} (V:Set (Fin d->UnitAddCircle))
  (ν:Measure ((Fin d->UnitAddCircle)×(Fin d->UnitAddCircle)))
  (Q:Lp ℝ 2 (volume:Measure (Fin d->UnitAddCircle))->ℝ)
  (hc:Continuous (fun b:kv (volume:Measure (Fin d->UnitAddCircle))=>Q (ko b)))
  (hp:∀ f,‖f‖≤1->(∀ᵐ x,0≤f x)->0≤Q f)
  (hz:∀ f,‖f‖≤1->(∀ᵐ x,0≤f x)->Q f=0->∀ v∈V,(∫ x,f x*f (x+v))=0)
  (heval:∀ f:C((Fin d->UnitAddCircle),ℝ),Q (ContinuousMap.toLp 2 volume ℝ f)=∫ z,f z.1*f z.2 ∂ν)
  (m:ℝ) (mix:∀ η:ℝ,0<η->∃ (k:ℕ) (c:Fin k->ℝ) (f:Fin k->C((Fin d->UnitAddCircle),ℝ)),
   (∀ i,0≤c i)∧(∑ i,c i)=1∧(∀ i x,0≤f i x)∧(∀ i,(∫ x,(f i x)^2)≤1)∧
   m-η≤∑ i,c i*(∫ x,f i x)^2∧∑ i,c i*(∫ z,f i z.1*f i z.2 ∂ν)≤η)
  (r:ℝ) (hr:0≤r) (hm:r< m):
  ∃ K:Set (Fin d->UnitAddCircle),IsCompact K∧r<volume.real K∧∀ x∈K,∀ v∈V,x+v∉K:=by
 apply lI V Q hc hp hz m _ r hr hm
 intro η hη
 obtain ⟨k,c,f,hw,hs,QL,Nr,Jg,GA⟩:=mix η hη
 let g (i:Fin k):=ContinuousMap.toLp 2 volume ℝ (f i)
 have heq (i:Fin k):g i=ᵐ[volume] (f i:_->ℝ):=(f i).coeFn_toLp (p:=2) (𝕜:=ℝ) volume
 refine ⟨k,g,c,?_,?_,hw,hs,?_,?_⟩
 ·intro i
  have eq:‖g i‖^2=∫ x,(f i x)^2:=by
   rw [← real_inner_self_eq_norm_sq];change inner ℝ (ContinuousMap.toLp 2 volume ℝ (f i)) (ContinuousMap.toLp 2 volume ℝ (f i))=_;rw [ContinuousMap.inner_toLp];simp [sq]
  nlinarith [Nr i,norm_nonneg (g i)]
 ·intro i
  filter_upwards [heq i] with x hx
  rw [hx];exact QL i x
 ·simpa only [fun i=>integral_congr_ae (heq i)] using Jg
 ·simpa only [g,heval] using GA
end eK
end
end
section
section
open MeasureTheory Finset UnitAddTorus Complex
open scoped Topology Real ComplexConjugate
namespace eF
lemma qF {ι:Type*} [Fintype ι] (g:UnitAddTorus ι->ℂ)
  (hg:MemLp g 2 volume) (x:UnitAddTorus ι):
  HasSum (fun n=>((‖mFourierCoeff g n‖^2:ℝ):ℂ)*mFourier n x)
   (∫ t,conj (g t)*g (t+x)):=by
 rw [fu] at hg ⊢
 let μ:=Measure.pi (fun _:ι=>(AddCircle.haarAddCircle:Measure UnitAddCircle))
 let G (t:UnitAddTorus ι):=g (t+x)
 have hG:MemLp G 2 μ:=hg.comp_measurePreserving (measurePreserving_add_right μ x)
 have h:=hasSum_prod_mFourierCoeff (hg.toLp g) (hG.toLp G)
 have eq:(∫ t,conj ((hg.toLp g) t)*(hG.toLp G) t ∂μ)=∫ t,conj (g t)*g (t+x) ∂μ:=by
  apply integral_congr_ae;filter_upwards [hg.coeFn_toLp,hG.coeFn_toLp] with t he hf
  rw [he,hf]
 change HasSum _ (∫ t,conj (g t)*g (t+x) ∂μ)
 rw [← eq]
 apply h.congr_fun
 intro n
 have cf (v:UnitAddTorus ι->ℂ) (hv:MemLp v 2 μ):mFourierCoeff (hv.toLp v) n=mFourierCoeff v n:=by
  apply integral_congr_ae;filter_upwards [hv.coeFn_toLp] with t ht
  rw [ht]
 rw [cf,cf]
 symm
 change conj (mFourierCoeff g n)*mFourierCoeff (fun t=>g (t+x)) n=_
 rw [cq]
 rw [show conj (mFourierCoeff g n)*(mFourier n x*mFourierCoeff g n)=
  (conj (mFourierCoeff g n)*mFourierCoeff g n)*mFourier n x by ring]
 rw [Complex.conj_mul',Complex.ofReal_pow]
lemma bT {ι:Type*} [Fintype ι] (g:UnitAddTorus ι->ℝ) (hg:MemLp g 2 volume)
  (L:ℝ) (x:ι->ℝ):
  HasSum (fun n=>‖mFourierCoeff (fun t=>(g t:ℂ)) n‖^2*
   Real.cos (∑ i,(2*π*(n i:ℝ)/L)*x i))
   (∫ t,g t *g (t+fun i=>((x i/L:ℝ):UnitAddCircle))):=by
 let G (t:UnitAddTorus ι):ℂ:=(g t:ℂ)
 have gI:MemLp G 2 volume:=Complex.ofRealCLM.comp_memLp' hg
 let u:UnitAddTorus ι:=fun i=>((x i/L:ℝ):UnitAddCircle)
 have h:=RCLike.hasSum_re ℂ (qF G gI u)
 have hm:(∫ t,conj (G t)*G (t+u))=(↑(∫ t,g t*g (t+u)):ℂ):=by
  rw [← integral_complex_ofReal];apply integral_congr_ae;exact ae_of_all _ (fun t=>by simp [G])
 change HasSum (fun n=>((↑(‖mFourierCoeff G n‖^2:ℝ):ℂ)*mFourier n u).re)
   (∫ t,conj (G t)*G (t+u)).re at h
 rw [hm,Complex.ofReal_re] at h
 apply h.congr_fun
 intro n
 change ‖mFourierCoeff G n‖^2*_=_
 simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
 rw [show mFourier n u=_ from cI n (fun i=>x i/L),Complex.exp_ofReal_mul_I_re]
 congr 2
 apply Finset.sum_congr rfl
 intro i _
 ring
end eF
end
section
open Filter Finset Set Metric
open scoped Topology
namespace ke
lemma pQ {X J:Type*} [TopologicalSpace X] (a:J->X->ℝ)
  (ac:∀ j,Continuous (a j)) (ap:∀ j x,0≤a j x)
  (asum:∀ x,Summable (fun j=>a j x)) (unit:∀ x,(∑' j,a j x)≤1)
  (b:J->ℝ) (bb:∀ j, |b j|≤1)
  (decay:∀ ε:ℝ,0<ε->∃ s:Finset J,∀ j∉s, |b j| <ε):
  Continuous (fun x=>∑' j,a j x*b j):=by
 classical
 have AU (x:X):Summable (fun j=>‖a j x*b j‖):=by
  apply (asum x).of_nonneg_of_le (fun _=>norm_nonneg _);intro j;simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (ap j x)];exact mul_le_of_le_one_right (ap j x) (bb j)
 apply continuous_of_uniform_approx_of_continuous
 intro u hu
 obtain ⟨ε,hε,small⟩:=Metric.mem_uniformity_dist.mp hu
 obtain ⟨s,hs⟩:=decay (ε/2) (by positivity)
 refine ⟨fun x=>∑ j∈s,a j x*b j,continuous_finsetSum s (fun j _=>(ac j).mul_const _),fun x=>small ?_⟩
 change dist (∑' j,a j x*b j) (∑ j∈s,a j x*b j)<ε
 rw [dist_eq_norm,<-(AU x).of_norm.sum_add_tsum_subtype_compl s,add_sub_cancel_left]
 have h1:=norm_tsum_le_tsum_norm ((AU x).subtype (↑s:Set J)ᶜ)
 have h2:(∑' p:{j:J//j∉s},‖a p.val x*b p.val‖)≤
   ∑' p:{j:J//j∉s},a p.val x*(ε/2):=by
  apply ((AU x).subtype _).tsum_le_tsum _ (((asum x).subtype _).mul_right _)
  intro j
  simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (ap _ x)]
  exact mul_le_mul_of_nonneg_left (hs _ j.property).le (ap _ x)
 have h3:=(asum x).tsum_subtype_le (fun j=>a j x) (↑s:Set J)ᶜ (fun j=>ap j x)
 rw [tsum_mul_right] at h2
 have h4:=mul_le_mul_of_nonneg_right (h3.trans (unit x)) (show 0≤ε/2 by positivity)
 exact (h1.trans (h2.trans h4)).trans_lt (by linarith)
end ke
end
section
open Filter Set Finset WithLp
open scoped Topology
namespace ke
lemma jr {d:ℕ} (Ω:ℝ->ℝ) (lim:Tendsto Ω atTop (𝓝 0))
  (L:ℝ) (hL:0<L) (ε:ℝ) (hε:0<ε):
  ∃ s:Finset (Fin d->ℤ),∀ n∉s, |Ω (‖(toLp 2 (fun i=>(n i:ℝ)):EuclideanSpace ℝ (Fin d))‖/L)| <ε:=by
 classical
 obtain ⟨R,hR⟩:=eventually_atTop.mp ((Metric.tendsto_nhds.mp lim) ε hε)
 obtain ⟨D,hD⟩:=exists_nat_gt (L*R)
 refine ⟨Fintype.piFinset (fun _=>Finset.Icc (-(D:ℤ)) D),?_⟩
 intro n hn
 have hi:∃ i,n i< -(D:ℤ)∨(D:ℤ)<n i:=by
  by_contra! h;exact hn (Fintype.mem_piFinset.mpr (fun i=>Finset.mem_Icc.mpr (h i)))
 obtain ⟨i,hi⟩:=hi
 let v:EuclideanSpace ℝ (Fin d):=toLp 2 (fun i=>(n i:ℝ))
 have hl: |(n i:ℝ)| ≤‖v‖:=by simpa [v,Real.norm_eq_abs] using PiLp.norm_apply_le v i
 have hr:R≤‖v‖/L:=by
  apply (le_div_iff₀ hL).mpr;rcases hi with hi|hi
  ·have h:(n i:ℝ)< -(D:ℝ):=by exact_mod_cast hi
   linarith [neg_le_abs (n i:ℝ)]
  ·have h:(D:ℝ)<(n i:ℝ):=by exact_mod_cast hi
   linarith [le_abs_self (n i:ℝ)]
 simpa [Real.dist_eq] using hR _ hr
end ke
end
section
open MeasureTheory UnitAddTorus Finset
open scoped Topology Real InnerProductSpace
namespace ke
lemma oR {ι:Type*} [Fintype ι] (f:Lp ℝ 2 (volume:Measure (UnitAddTorus ι))):
  HasSum (fun n=>‖mFourierCoeff (fun t=>(f t:ℂ)) n‖^2) (‖f‖^2):=by
 have h:=eF.bT f (Lp.memLp f) 1 0
 rw [← real_inner_self_eq_norm_sq,L2.inner_def]
 simpa [show (fun _:ι=>(0:UnitAddCircle))=0 from rfl,Real.inner_apply,pow_two] using h
lemma iT {ι X:Type*} [Fintype ι] [TopologicalSpace X]
  (f:X->Lp ℝ 2 (volume:Measure (UnitAddTorus ι)))
  (weak:∀ h,Continuous (fun x=>inner ℝ (f x) h)) (n:ι->ℤ):
  Continuous (fun x=>‖mFourierCoeff (fun t=>(f x t:ℂ)) n‖^2):=by
 let c:=mFourier (-n)
 let R:C(UnitAddTorus ι,ℝ):=⟨fun t=>(c t).re,Complex.continuous_re.comp c.continuous⟩
 let I:C(UnitAddTorus ι,ℝ):=⟨fun t=>(c t).im,Complex.continuous_im.comp c.continuous⟩
 let h:=R.toLp 2 volume ℝ
 let k:=I.toLp 2 volume ℝ
 have eq (x:X):mFourierCoeff (fun t=>(f x t:ℂ)) n=
   ⟨inner ℝ (f x) h,inner ℝ (f x) k⟩:=by
  have gI:Integrable (fun t=>c t*(f x t:ℂ)):=by
   apply ((Complex.ofRealCLM.comp_memLp' (Lp.memLp (f x))).integrable (by norm_num)).bdd_mul
    c.continuous.aestronglyMeasurable (c:=1)
   exact ae_of_all _ (fun t=>by simp [c,mFourier,Circle.norm_coe])
  change (∫ t,c t*(f x t:ℂ) ∂Measure.pi (fun _:ι=>(AddCircle.haarAddCircle:Measure UnitAddCircle)))=_
  rw [← eF.fu]
  simp only [L2.inner_def,Real.inner_apply]
  apply Complex.ext
  ·change RCLike.re (∫ t,c t *(f x t:ℂ))=_
   rw [← integral_re gI];apply integral_congr_ae;filter_upwards [R.coeFn_toLp (p:=2) (𝕜:=ℝ) volume] with t ht
   change (c t *(f x t:ℂ)).re=f x t *h t;rw [show h t=(c t).re from ht];simp [mul_comm]
  ·change RCLike.im (∫ t,c t *(f x t:ℂ))=_
   rw [← integral_im gI];apply integral_congr_ae;filter_upwards [I.coeFn_toLp (p:=2) (𝕜:=ℝ) volume] with t ht
   change (c t *(f x t:ℂ)).im=f x t *k t;rw [show k t=(c t).im from ht];simp [mul_comm]
 simp_rw [eq]
 simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
 exact ((weak h).mul (weak h)).add ((weak k).mul (weak k))
end ke
end
section
open MeasureTheory Filter Set Submodule
open scoped Topology
namespace ke
lemma pT {d:ℕ} (μ:Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
  (hs:∀ᵐ x ∂μ,‖x‖=1)
  (uK:∀ e:EuclideanSpace ℝ (Fin d)≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),MeasurePreserving e μ μ)
  (f:EuclideanSpace ℝ (Fin d)->ℝ) (hc:Continuous f) (hi:Integrable f μ)
  (nn:∀ᵐ x ∂μ,0≤f x) (h0:(∫ x,f x ∂μ)=0) (y:EuclideanSpace ℝ (Fin d)) (hy:‖y‖=1):
  f y=0:=by
 obtain ⟨x,hx,hσ⟩:=(hs.and (show ∀ᵐ x ∂μ,x∈μ.support from Measure.support_mem_ae)).exists
 let e:=(ℝ ∙ (x-y))ᗮ.reflection
 have he:e x=y:=Submodule.reflection_sub (hx.trans hy.symm)
 have TL:∀ᵐ t ∂μ,f t=0:=(integral_eq_zero_iff_of_nonneg_ae nn hi).mp h0
 have TN:∀ᵐ t ∂μ,f (e t)=0:=(uK e).quasiMeasurePreserving.tendsto_ae TL
 have support:μ.support⊆{z | f (e z)=0}:=
  Measure.support_subset_of_isClosed (isClosed_eq (hc.comp e.continuous) continuous_const) TN
 exact he▸support hσ
end ke
end
section
open MeasureTheory Filter Finset UnitAddTorus WithLp
open scoped Topology Real InnerProductSpace
namespace ke
lemma jY {d:ℕ} (L:ℝ)
  (g:Lp ℝ 2 (volume:Measure (UnitAddTorus (Fin d)))):
  Continuous (fun x:EuclideanSpace ℝ (Fin d)=>∫ t,g t*g (t+fun i=>((x i/L:ℝ):UnitAddCircle))):=by
 let a (n:Fin d->ℤ):=‖mFourierCoeff (fun t=>(g t:ℂ)) n‖^2
 let f (n:Fin d->ℤ) (x:EuclideanSpace ℝ (Fin d)):=a n*Real.cos (∑ i,(2*π*(n i:ℝ)/L)*x i)
 have eq (x:EuclideanSpace ℝ (Fin d)):=(eF.bT g (Lp.memLp g) L x.ofLp).tsum_eq
 simp_rw [← eq]
 apply continuous_tsum (u:=a)
 ·intro n;fun_prop
 ·exact (oR g).summable
 ·intro n x
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _)];exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _)
lemma fZ {d:ℕ} (hd:3≤d) (L:ℝ)
  (μ:Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
  (hS:∀ᵐ x ∂μ,‖x‖=1) (uK:∀ e:EuclideanSpace ℝ (Fin d)≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),MeasurePreserving e μ μ)
  (g:Lp ℝ 2 (volume:Measure (UnitAddTorus (Fin d)))):
  (∫ x,∫ t,g t*g (t+fun i=>((x i/L:ℝ):UnitAddCircle)) ∂volume ∂μ)=
   ∑' n:Fin d->ℤ,‖mFourierCoeff (fun t=>(g t:ℂ)) n‖^2*
    ag.eo d (‖(toLp 2 (fun i=>(n i:ℝ)):EuclideanSpace ℝ (Fin d))‖/L):=by
 let j:Fin d:=⟨0,by omega⟩
 let a (n:Fin d->ℤ):=‖mFourierCoeff (fun t=>(g t:ℂ)) n‖^2
 let f (n:Fin d->ℤ) (x:EuclideanSpace ℝ (Fin d)):=a n*Real.cos (∑ i,(2*π*(n i:ℝ)/L)*x i)
 have pos (n):0≤a n:=sq_nonneg _
 have bound n x:‖f n x‖≤a n:=by
  simp only [f,Real.norm_eq_abs,abs_mul,abs_of_nonneg (pos n)];exact mul_le_of_le_one_right (pos n) (Real.abs_cos_le_one _)
 have AG (n):Integrable (f n) μ:=
  (integrable_const (a n)).mono' (by unfold f;fun_prop) (ae_of_all _ (bound n))
 have AH:Summable (fun n=>∫ x,‖f n x‖ ∂μ):=by
  apply (oR g).summable.of_nonneg_of_le (fun n=>integral_nonneg (fun _=>norm_nonneg _));intro n;simpa [a] using integral_mono (AG n).norm (integrable_const (a n)) (bound n)
 have eval (n):(∫ x,f n x ∂μ)=a n*ag.eo d
   (‖(toLp 2 (fun i=>(n i:ℝ)):EuclideanSpace ℝ (Fin d))‖/L):=by
  let v:EuclideanSpace ℝ (Fin d):=toLp 2 fun i=>(n i:ℝ)
  have e:=aY.a4 j hd μ hS uK (2*π/L) v
  have dot (x:EuclideanSpace ℝ (Fin d)):(2*π/L)*inner ℝ v x=∑ i,(2*π*(n i:ℝ)/L)*x i:=by
   simp only [PiLp.inner_apply,v,Real.inner_apply,Finset.mul_sum];apply sum_congr rfl;intro i _;ring
  simp_rw [dot] at e
  rw [show (∫ x,f n x ∂μ)=a n*∫ x,Real.cos (∑ i,(2*π*(n i:ℝ)/L)*x i) ∂μ from integral_const_mul _ _,e]
  unfold ag.eo
  rw [show 2*π/L*‖v‖=2*π*(‖v‖/L) by ring]
 have hh:=(hasSum_integral_of_summable_integral_norm AG AH).tsum_eq
 simp_rw [eval] at hh
 rw [hh]
 apply integral_congr_ae
 exact ae_of_all _ fun x=>(eF.bT g (Lp.memLp g) L x.ofLp).tsum_eq.symm
lemma dw {d:ℕ} (hd:3≤d) (L:ℝ) (hL:0<L)
  (μ:Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
  (hS:∀ᵐ x ∂μ,‖x‖=1) (uK:∀ e:EuclideanSpace ℝ (Fin d)≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),MeasurePreserving e μ μ)
  {X:Type*} [TopologicalSpace X] (g:X->Lp ℝ 2 (volume:Measure (UnitAddTorus (Fin d))))
  (weak:∀ h,Continuous (fun x=>inner ℝ (g x) h)) (un:∀ x,‖g x‖≤1):
  Continuous (fun z=>∫ x,∫ t,g z t*g z (t+fun i=>((x i/L:ℝ):UnitAddCircle)) ∂volume ∂μ):=by
 obtain ⟨_,hb,lim⟩:=ag.fP hd
 simp_rw [fZ hd L μ hS uK]
 apply pQ (ac:=iT g weak) (ap:=fun _ _=>sq_nonneg _)
  (asum:=fun z=>(oR (g z)).summable)
 ·intro z
  rw [(oR (g z)).tsum_eq];nlinarith only [sq_nonneg (1-‖g z‖),mul_nonneg (sub_nonneg.mpr (un z)) (by positivity:0≤1+‖g z‖)]
 ·exact fun n=>hb _
 ·exact jr _ lim L hL
end ke
end
section
open MeasureTheory UnitAddTorus WithLp
open scoped Topology
namespace ke
lemma cP {d:ℕ} (L:ℝ)
  (μ:Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
  (hS:∀ᵐ x ∂μ,‖x‖=1) (uK:∀ e:EuclideanSpace ℝ (Fin d)≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),MeasurePreserving e μ μ)
  (g:Lp ℝ 2 (volume:Measure (UnitAddTorus (Fin d)))) (nn:∀ᵐ t,0≤g t):
  let c:=fun x:EuclideanSpace ℝ (Fin d)=>∫ t,g t*g (t+fun i=>((x i/L:ℝ):UnitAddCircle))
  0≤(∫ x,c x ∂μ)∧((∫ x,c x ∂μ)=0->∀ x,‖x‖=1->c x=0):=by
 dsimp only
 let c (x:EuclideanSpace ℝ (Fin d)):=∫ t,g t*g (t+fun i=>((x i/L:ℝ):UnitAddCircle))
 have pos (x:EuclideanSpace ℝ (Fin d)):0≤c x:=by
  apply integral_nonneg_of_ae;let v:UnitAddTorus (Fin d):=fun i=>((x i/L:ℝ):UnitAddCircle)
  have trans:∀ᵐ t,0≤g (t+v):=(measurePreserving_add_right volume v).quasiMeasurePreserving.tendsto_ae nn;filter_upwards [nn,trans] with t ht hx
  exact mul_nonneg ht hx
 have cont:Continuous c:=jY L g
 have supp:∀ᵐ x ∂μ,x∈Metric.sphere (0:EuclideanSpace ℝ (Fin d)) 1:=by
  simpa only [Metric.mem_sphere,dist_zero_right] using hS
 have hi:IntegrableOn c (Metric.sphere 0 1) μ:=cont.continuousOn.integrableOn_compact (isCompact_sphere ..)
 rw [IntegrableOn,Measure.restrict_eq_self_of_ae_mem supp] at hi
 exact ⟨integral_nonneg pos,pT μ hS uK c cont hi (ae_of_all _ pos)⟩
end ke
end
end
section
open Set MeasureTheory Finset WithLp UnitAddTorus
namespace ag
lemma d7 {d:ℕ} (hd:3≤d) (L:ℝ) (hL:0<L)
  (μ:Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
  (hS:∀ᵐ x ∂μ,‖x‖=1) (uK:∀ e:EuclideanSpace ℝ (Fin d)≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),MeasurePreserving e μ μ)
  (ν:Measure (kE d×kE d))
  (heval:∀ f:C(kE d,ℝ),(∫ z,f z.1*f z.2 ∂ν)=∫ x,∫ z,f z*f (z+kr L x.ofLp) ∂volume ∂μ)
  (m:ℝ) (mix:∀ η:ℝ,0<η->∃ (n:ℕ) (c:Fin n->ℝ) (f:Fin n->C(kE d,ℝ)),
   (∀ i,0≤c i)∧(∑ i,c i)=1∧(∀ i x,0≤f i x)∧(∀ i,(∫ x,(f i x)^2)≤1)∧
   m-η≤∑ i,c i*(∫ x,f i x)^2∧∑ i,c i*(∫ z,f i z.1*f i z.2 ∂ν)≤η)
  (r:ℝ) (hr:0≤r) (hm:r< m):
  ∃ K:Set (kE d),IsCompact K∧r<volume.real K∧
   ∀ k∈K,∀ l∈K,∀ x:Fin d->ℝ,(∑ i,(x i)^2)=1->k+kr L x≠l:=by
 let V:Set (kE d):={v | ∃ x:EuclideanSpace ℝ (Fin d),‖x‖=1∧v=kr L x.ofLp}
 let Q (f:Lp ℝ 2 (volume:Measure (kE d))):=∫ x,∫ t,f t*f (t+kr L x.ofLp) ∂volume ∂μ
 have hq:=ke.dw hd L hL μ hS uK
  eK.ko (eK.cm volume) eK.nX
 have ev (f:C(kE d,ℝ)):Q (ContinuousMap.toLp 2 volume ℝ f)=∫ z,f z.1*f z.2 ∂ν:=by
  rw [heval];apply integral_congr_ae;apply ae_of_all;intro x;let u:=kr L x.ofLp;have h:=f.coeFn_toLp (p:=2) (𝕜:=ℝ) volume;apply integral_congr_ae;exact h.mul ((measurePreserving_add_right volume u).quasiMeasurePreserving.ae_eq_comp h)
 obtain ⟨K,hK,mK,avoid⟩:=eK.dX V ν Q hq
  (fun f _ nn=>(ke.cP L μ hS uK f nn).1)
  (fun f _ nn z v ⟨x,hx,he⟩=>he.symm▸(ke.cP L μ hS uK f nn).2 z x hx)
  ev m mix r hr hm
 refine ⟨K,hK,mK,?_⟩
 intro k hk l hl x hx e
 apply avoid k hk (kr L x) _ (e.symm▸hl)
 refine ⟨toLp 2 x,?_,rfl⟩
 have h:=EuclideanSpace.real_norm_sq_eq (toLp 2 x)
 nlinarith only [h,hx,norm_nonneg (toLp 2 x:EuclideanSpace ℝ (Fin d))]
end ag
end
section
open MeasureTheory Set
namespace ag
lemma vd (d:ℕ) (hd:5≤d):jB d:=by
 intro b ind L A hL _ cp edge tr;by_contra! pB;have yj:0≤b:=by
  simpa using ind L hL ∅ isCompact_empty (by simp)
 obtain ⟨μ,TO,hs,uK⟩:=ft (⟨0,by omega⟩:Fin d);let:IsProbabilityMeasure μ:=TO;obtain ⟨ν,TP,zero,eval⟩:=AT L μ hs A edge;let:IsProbabilityMeasure ν:=TP;have:IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  rw [AddCircle.volume_eq_smul_haarAddCircle];simpa using (inferInstance:IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle))
 obtain ⟨K,hK,hm,avoid⟩:=d7 (by omega:3≤d) L (by linarith)
  μ hs uK ν eval (∫ z,A z) (oj.gT (volume:Measure (kE d)) ν A tr zero cp) b yj pB
 exact (ind L hL K hK avoid).not_gt hm
end ag
end
lemma dn.M1:OMA.av.H2:=
 ag.rK ag.vd
end
section
open Finset Matrix
open scoped Classical
namespace dA
def eT {d:ℕ} (k:ℤ) (w:Fin d->ℤ):Prop:=
 ∀ i,k∣w i
def ak {d:ℕ} (L:ℕ) (A:Matrix (Fin d) (Fin d) ℤ):Prop:=
 Aᵀ *A=((L:ℤ)^2)•(1:Matrix (Fin d) (Fin d) ℤ)∧
 A*Aᵀ =((L:ℤ)^2)•(1:Matrix (Fin d) (Fin d) ℤ)
lemma lJ {d:ℕ}:ak 1 (1:Matrix (Fin d) (Fin d) ℤ):=by
 constructor<;>simp
lemma ak.mul {d L₁ L₂ :ℕ} {A B:Matrix (Fin d) (Fin d) ℤ}
  (hA:ak L₁ A) (hB:ak L₂ B):
  ak (L₁ *L₂) (A*B):=by
 constructor
 ·calc
   (A*B)ᵀ *(A*B)=Bᵀ *Aᵀ *(A*B):=by rw [Matrix.transpose_mul]
   _=Bᵀ *(Aᵀ *A)*B:=by simp only [Matrix.mul_assoc]
   _=Bᵀ *(((L₁ :ℤ)^2)•(1:Matrix (Fin d) (Fin d) ℤ))*B:=by rw [hA.1]
   _=((L₁ :ℤ)^2)•(Bᵀ *B):=by
    rw [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]
   _=((L₁ :ℤ)^2)•(((L₂ :ℤ)^2)•(1:Matrix (Fin d) (Fin d) ℤ)):=by rw [hB.1]
   _=(((L₁ *L₂ :ℕ):ℤ)^2)•(1:Matrix (Fin d) (Fin d) ℤ):=by
    rw [smul_smul];congr 1;push_cast;ring
 ·calc
   (A*B)*(A*B)ᵀ =A*B*(Bᵀ *Aᵀ):=by rw [Matrix.transpose_mul]
   _=A*(B*Bᵀ)*Aᵀ :=by simp only [Matrix.mul_assoc]
   _=A*(((L₂ :ℤ)^2)•(1:Matrix (Fin d) (Fin d) ℤ))*Aᵀ :=by rw [hB.2]
   _=((L₂ :ℤ)^2)•(A*Aᵀ):=by
    rw [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]
   _=((L₂ :ℤ)^2)•(((L₁ :ℤ)^2)•(1:Matrix (Fin d) (Fin d) ℤ)):=by rw [hA.2]
   _=(((L₁ *L₂ :ℕ):ℤ)^2)•(1:Matrix (Fin d) (Fin d) ℤ):=by
    rw [smul_smul];congr 1;push_cast;ring
lemma ak.smul {d L:ℕ} (c:ℕ) {A:Matrix (Fin d) (Fin d) ℤ}
  (hA:ak L A):ak (c*L) ((c:ℤ)•A):=by
 constructor
 ·rw [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,hA.1,smul_smul,smul_smul]
  congr 1;push_cast;ring
 ·rw [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,hA.2,smul_smul,smul_smul]
  congr 1;push_cast;ring
lemma ak.Dk {d L:ℕ} {A:Matrix (Fin d) (Fin d) ℤ}
  (hA:ak L A) (w:Fin d->ℤ):
  (A*ᵥ w) ⬝ᵥ (A*ᵥ w)=(L:ℤ)^2*(w ⬝ᵥ w):=by
 calc
  (A*ᵥ w) ⬝ᵥ (A*ᵥ w)=(A*ᵥ w) ᵥ*A ⬝ᵥ w:=by rw [Matrix.dotProduct_mulVec]
  _=(Aᵀ *ᵥ (A*ᵥ w)) ⬝ᵥ w:=by rw [← Matrix.mulVec_transpose]
  _=((Aᵀ *A)*ᵥ w) ⬝ᵥ w:=by rw [Matrix.mulVec_mulVec]
  _=(((L:ℤ)^2)•w) ⬝ᵥ w:=by rw [hA.1,Matrix.smul_mulVec,Matrix.one_mulVec]
  _=(L:ℤ)^2*(w ⬝ᵥ w):=by rw [smul_dotProduct,smul_eq_mul]
lemma ak.bZ {d L:ℕ} {A:Matrix (Fin d) (Fin d) ℤ}
  (hA:ak L A) (w:Fin d->ℤ):
  ∑ i,((A*ᵥ w) i:ℝ)^2=(L:ℝ)^2*∑ i,(w i:ℝ)^2:=by
 have h:=hA.Dk w
 simp only [dotProduct,<-pow_two] at h
 exact_mod_cast h
lemma ak.aA {d L:ℕ} {A:Matrix (Fin d) (Fin d) ℤ}
  (hL:0<L) (hA:ak L A) {w:Fin d->ℤ} (hw:w≠0):
  Aᵀ *ᵥ w≠0:=by
 intro hz
 have h1:A*ᵥ (Aᵀ *ᵥ w)=0:=by rw [hz,Matrix.mulVec_zero]
 rw [Matrix.mulVec_mulVec,hA.2,Matrix.smul_mulVec,Matrix.one_mulVec] at h1
 apply hw
 funext i
 have hi:=congrFun h1 i
 simp only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hi
 have AV:((L:ℤ)^2)≠0:=pow_ne_zero 2 (Int.natCast_ne_zero.mpr (by omega))
 exact (mul_eq_zero.mp hi).resolve_left AV
lemma ak.yG {d L:ℕ} {A:Matrix (Fin d) (Fin d) ℤ}
  (hL:0<L) (hA:ak L A) {w:Fin d->ℤ} (hw:w≠0):
  A*ᵥ w≠0:=by
 intro hz
 have h1:Aᵀ *ᵥ (A*ᵥ w)=0:=by rw [hz,Matrix.mulVec_zero]
 rw [Matrix.mulVec_mulVec,hA.1,Matrix.smul_mulVec,Matrix.one_mulVec] at h1
 apply hw
 funext i
 have hi:=congrFun h1 i
 simp only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hi
 have AV:((L:ℤ)^2)≠0:=pow_ne_zero 2 (Int.natCast_ne_zero.mpr (by omega))
 exact (mul_eq_zero.mp hi).resolve_left AV
lemma ak.AX {d L:ℕ} {A:Matrix (Fin d) (Fin d) ℤ}
  (hA:ak L A):
  let AR:Matrix (Fin d) (Fin d) ℝ:=A.map (Int.cast:ℤ->ℝ)
  ARᵀ *AR=((L:ℝ)^2)•(1:Matrix (Fin d) (Fin d) ℝ)∧
  AR*ARᵀ =((L:ℝ)^2)•(1:Matrix (Fin d) (Fin d) ℝ):=by
 intro AR
 constructor
 ·ext i j
  have hij:=congrFun (congrFun hA.1 i) j;simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.smul_apply,Matrix.one_apply,
   smul_eq_mul,AR,Matrix.map_apply] at hij ⊢
  exact_mod_cast hij
 ·ext i j
  have hij:=congrFun (congrFun hA.2 i) j;simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.smul_apply,Matrix.one_apply,
   smul_eq_mul,AR,Matrix.map_apply] at hij ⊢
  exact_mod_cast hij
lemma ak.yH {d L:ℕ} {A:Matrix (Fin d) (Fin d) ℤ}
  (hA:ak L A) (r:Fin d->ℝ):
  let AR:Matrix (Fin d) (Fin d) ℝ:=A.map (Int.cast:ℤ->ℝ)
  ∑ i,((AR*ᵥ r) i)^2=(L:ℝ)^2*∑ i,(r i)^2:=by
 intro AR
 have hR:=(hA.AX).1
 have QM:(AR*ᵥ r) ⬝ᵥ (AR*ᵥ r)=(L:ℝ)^2*(r ⬝ᵥ r):=by
  calc
   (AR*ᵥ r) ⬝ᵥ (AR*ᵥ r)=(AR*ᵥ r) ᵥ*AR ⬝ᵥ r:=by rw [Matrix.dotProduct_mulVec]
   _=(ARᵀ *ᵥ (AR*ᵥ r)) ⬝ᵥ r:=by rw [← Matrix.mulVec_transpose]
   _=((ARᵀ *AR)*ᵥ r) ⬝ᵥ r:=by rw [Matrix.mulVec_mulVec]
   _=(((L:ℝ)^2)•r) ⬝ᵥ r:=by rw [hR,Matrix.smul_mulVec,Matrix.one_mulVec]
   _=(L:ℝ)^2*(r ⬝ᵥ r):=by rw [smul_dotProduct,smul_eq_mul]
 simpa only [dotProduct,<-pow_two] using QM
def c6 {d:ℕ} (q L m:ℕ) (B:Fin m->Matrix (Fin d) (Fin d) ℤ) (δ:ℝ):Prop:=
 0<L∧0< m∧
 (∀ r:ℕ,r.Prime->r∣L->r∣q)∧
 (∀ i,ak L (B i))∧
 ∀ w:Fin d->ℤ,w≠0→
  ((univ.filter fun i:Fin m=>
   eT ((L:ℤ)^2) ((B i)ᵀ *ᵥ w)∧
   ¬ eT ((q:ℤ)*(L:ℤ)^2) ((B i)ᵀ *ᵥ w)).card:ℝ)≤δ*(m:ℝ)
lemma zD {d q L m:ℕ} {B:Fin m->Matrix (Fin d) (Fin d) ℤ} {δ:ℝ}
  (hq:0<q) (kQ:0<δ) (hF:c6 q L m B δ):
  ∃ γ:ℝ,0<γ∧∀ θ:Fin d->ℝ,∃ bad:Finset (Fin m),
   (bad.card:ℝ)≤δ*(m:ℝ)∧
   ∀ i∉bad,∀ v:Fin d->ℤ,(∃ k,¬ (q:ℤ)∣v k)→
    γ^2≤∑ k,((∑ j,(B i j k:ℝ)*θ j)-(v k:ℝ)/(q:ℝ))^2:=by
 obtain ⟨hL,hm,-,n3,QO⟩:=hF
 let γ:ℝ:=1/(3*(q:ℝ)*(L:ℝ))
 have sX:0<γ:=by dsimp [γ];positivity
 refine ⟨γ,sX,fun θ=> ?_⟩
 let pull (A:Matrix (Fin d) (Fin d) ℤ) (k:Fin d):ℝ:=∑ j,(A j k:ℝ)*θ j
 let Good (i:Fin m):Prop:=
  ∀ v:Fin d->ℤ,(∃ k,¬ (q:ℤ)∣v k)→
   γ^2≤∑ k,(pull (B i) k-(v k:ℝ)/(q:ℝ))^2
 let bad:Finset (Fin m):=univ.filter fun i=>¬ Good i
 refine ⟨bad, ?_,fun i hi=>by
  have:¬ ¬ Good i:=fun hc=>hi (mem_filter.mpr ⟨mem_univ i,hc⟩)
  exact not_not.mp this⟩
 by_cases bo:bad=∅
 ·rw [bo,card_empty,Nat.cast_zero]
  positivity
 ·obtain ⟨i₀,ig⟩:=Finset.nonempty_iff_ne_empty.mpr bo
  have extract:∀ i∈bad,∃ v:Fin d->ℤ,(∃ k,¬ (q:ℤ)∣v k)∧
    ∀ k, |(q:ℝ)*(L:ℝ)^2*θ k-((B i*ᵥ v) k:ℝ)| <1/3:=by
   intro i hi
   have KZ:¬ Good i:=(mem_filter.mp hi).2
   dsimp only [Good] at KZ
   push Not at KZ
   obtain ⟨v,M3,bw⟩:=KZ
   refine ⟨v,M3,fun k=> ?_⟩
   let r:Fin d->ℝ:=fun j=>(q:ℝ)*pull (B i) j-(v j:ℝ)
   have M4:∑ j,(r j)^2<((q:ℝ)*γ)^2:=by
    have HY:(0:ℝ)<(q:ℝ):=by exact_mod_cast hq
    have Cx:(q:ℝ)≠0:=HY.ne';have heq:∑ j,(r j)^2=(q:ℝ)^2*∑ j,(pull (B i) j-(v j:ℝ)/(q:ℝ))^2:=by
     rw [Finset.mul_sum];refine Finset.sum_congr rfl fun j _=> ?_
     dsimp only [r];field_simp
    rw [heq,mul_pow];exact mul_lt_mul_of_pos_left bw (by positivity)
   let AR:Matrix (Fin d) (Fin d) ℝ:=(B i).map (Int.cast:ℤ->ℝ)
   have M5:∀ j,(AR*ᵥ r) j=(q:ℝ)*(L:ℝ)^2*θ j-((B i*ᵥ v) j:ℝ):=by
    intro j;have EP:pull (B i)=ARᵀ *ᵥ θ:=by
     funext a;simp [pull,AR,Matrix.mulVec,dotProduct]
    have Ns:r=(q:ℝ)•(ARᵀ *ᵥ θ)-(fun a=>(v a:ℝ)):=by
     funext a;simp [r,EP]
    have hmul:AR*ᵥ r=(q:ℝ)•((AR*ARᵀ)*ᵥ θ)-AR*ᵥ (fun a=>(v a:ℝ)):=by
     rw [Ns,Matrix.mulVec_sub,Matrix.mulVec_smul,Matrix.mulVec_mulVec]
    rw [hmul,((n3 i).AX).2,Matrix.smul_mulVec,Matrix.one_mulVec];simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul];have K0:(AR*ᵥ fun a=>(v a:ℝ)) j=((B i*ᵥ v) j:ℝ):=by
     simp [AR,Matrix.mulVec,dotProduct]
    rw [K0];ring
   have bB:∑ j,((AR*ᵥ r) j)^2<(1/3:ℝ)^2:=by
    rw [(n3 i).yH r];have Mi:(0:ℝ)<(L:ℝ):=by exact_mod_cast hL
    have HY:(0:ℝ)<(q:ℝ):=by exact_mod_cast hq
    calc
     (L:ℝ)^2*∑ j,(r j)^2<(L:ℝ)^2*((q:ℝ)*γ)^2:=
      mul_lt_mul_of_pos_left M4 (by positivity)
     _=(1/3:ℝ)^2:=by
      dsimp only [γ];field_simp
   have mx:((AR*ᵥ r) k)^2≤∑ j,((AR*ᵥ r) j)^2:=
    Finset.single_le_sum (f:=fun j=>((AR*ᵥ r) j)^2) (fun j _=>sq_nonneg _) (mem_univ k)
   have nZ:((q:ℝ)*(L:ℝ)^2*θ k-((B i*ᵥ v) k:ℝ))^2<(1/3:ℝ)^2:=by
    rw [← M5 k];exact lt_of_le_of_lt mx bB
   rw [abs_lt]
   constructor<;>nlinarith
  obtain ⟨K1,Dl,BK⟩:=extract i₀ ig;let w:Fin d->ℤ:=B i₀ *ᵥ K1;have GB:K1≠0:=by
   intro hz;obtain ⟨k,hk⟩:=Dl;rw [hz] at hk;exact hk (dvd_zero _)
  have M6:w≠0:=(n3 i₀).yG hL GB;have eE:bad⊆univ.filter fun i:Fin m=>
    eT ((L:ℤ)^2) ((B i)ᵀ *ᵥ w)∧
    ¬ eT ((q:ℤ)*(L:ℤ)^2) ((B i)ᵀ *ᵥ w):=by
   intro i hi
   obtain ⟨v,Jh,GC⟩:=extract i hi
   have M7:B i*ᵥ v=w:=by
    funext k;have h1:=GC k;have h2:=BK k;have cY: |(((B i*ᵥ v) k-w k:ℤ):ℝ)| <1:=by
     push_cast;rw [abs_lt] at h1 h2 ⊢;constructor<;>linarith
    have QP: |(B i*ᵥ v) k-w k| <(1:ℤ):=by exact_mod_cast cY
    rw [abs_lt] at QP;omega
   have Cl:(B i)ᵀ *ᵥ w=((L:ℤ)^2)•v:=by
    rw [← M7,Matrix.mulVec_mulVec,(n3 i).1,Matrix.smul_mulVec,Matrix.one_mulVec]
   refine mem_filter.mpr ⟨mem_univ i, ?_, ?_⟩
   ·intro k
    rw [Cl];exact ⟨v k,rfl⟩
   ·intro dT
    obtain ⟨k,hk⟩:=Jh;have K2:=dT k;rw [Cl] at K2;simp only [Pi.smul_apply,smul_eq_mul] at K2;obtain ⟨c,hc⟩:=K2;apply hk;refine ⟨c, ?_⟩;have AV:((L:ℤ)^2)≠0:=pow_ne_zero 2 (Int.natCast_ne_zero.mpr (by omega));have hc' :(L:ℤ)^2*v k=(L:ℤ)^2*((q:ℤ)*c):=by linarith
    exact mul_left_cancel₀ AV hc'
  have n6:(bad.card:ℝ)≤((univ.filter fun i:Fin m=>
    eT ((L:ℤ)^2) ((B i)ᵀ *ᵥ w)∧
    ¬ eT ((q:ℤ)*(L:ℤ)^2) ((B i)ᵀ *ᵥ w)).card:ℝ):=by
   exact_mod_cast Finset.card_le_card eE
  exact n6.trans (QO w M6)
lemma d3 {ng nb a b:ℕ} (qc:Nat.Coprime ng nb)
  (ha:∀ r:ℕ,r.Prime->r∣a->r∣ng)
  (hb:∀ r:ℕ,r.Prime->r∣b->r∣nb):Nat.Coprime a b:=by
 by_contra TQ
 have pB:1<Nat.gcd a b:=by
  have h7:Nat.gcd a b≠1:=TQ;by_cases hz:Nat.gcd a b=0
  ·exfalso
   have EB:a=0:=(Nat.gcd_eq_zero_iff.mp hz).1;have Ar:b=0:=(Nat.gcd_eq_zero_iff.mp hz).2;have TR:2∣ng:=ha 2 Nat.prime_two (EB▸dvd_zero 2);have TS:2∣nb:=hb 2 Nat.prime_two (Ar▸dvd_zero 2);have TT:2∣Nat.gcd ng nb:=Nat.dvd_gcd TR TS;rw [qc.gcd_eq_one] at TT;omega
  ·omega
 let r:=(Nat.gcd a b).minFac
 have hr:r.Prime:=Nat.minFac_prime (by omega)
 have OZ:r∣Nat.gcd a b:=Nat.minFac_dvd _
 have O0:r∣ng:=ha r hr (OZ.trans (Nat.gcd_dvd_left a b))
 have O1:r∣nb:=hb r hr (OZ.trans (Nat.gcd_dvd_right a b))
 have O2:r∣Nat.gcd ng nb:=Nat.dvd_gcd O0 O1
 rw [qc.gcd_eq_one] at O2
 exact hr.not_dvd_one O2
lemma gU {d:ℕ} {k:ℤ} (M:Matrix (Fin d) (Fin d) ℤ)
  {w:Fin d->ℤ} (h:eT k w):eT k (M*ᵥ w):=by
 intro i
 simp only [Matrix.mulVec,dotProduct]
 exact Finset.dvd_sum fun j _=>dvd_mul_of_dvd_right (h j) (M i j)
lemma jZ {d:ℕ} {a b:ℕ} (qc:Nat.Coprime a b)
  {w:Fin d->ℤ} (h:eT (a:ℤ) ((b:ℤ)•w)):eT (a:ℤ) w:=by
 intro i
 have hi:=h i
 simp only [Pi.smul_apply,smul_eq_mul] at hi
 have Dm:IsCoprime (a:ℤ) (b:ℤ):=Nat.isCoprime_iff_coprime.mpr qc
 exact Dm.dvd_of_dvd_mul_left hi
lemma zE {d ng nb L₁ L₂ m₁ m₂ :ℕ}
  {u5:Fin m₁ ->Matrix (Fin d) (Fin d) ℤ}
  {od:Fin m₂ ->Matrix (Fin d) (Fin d) ℤ}
  {xE δ₂ :ℝ} (RS:0≤xE) (TU:0≤δ₂) (qc:Nat.Coprime ng nb)
  (Dn:c6 ng L₁ m₁ u5 xE) (Dp:c6 nb L₂ m₂ od δ₂):
  ∃ B:Fin (m₁ *m₂)->Matrix (Fin d) (Fin d) ℤ,
   c6 (ng*nb) (L₁ *L₂) (m₁ *m₂) B (xE+δ₂):=by
 obtain ⟨HZ,M8,xd,Cm,Ji⟩:=Dn
 obtain ⟨M9,Nt,xe,Cn,Jj⟩:=Dp
 let e:(Fin m₁ ×Fin m₂)≃Fin (m₁ *m₂):=
  (Fintype.equivFin (Fin m₁ ×Fin m₂)).trans
   (finCongr (by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]))
 let B:Fin (m₁ *m₂)->Matrix (Fin d) (Fin d) ℤ:=fun t=>
  u5 (e.symm t).1* od (e.symm t).2
 have K3:Nat.Coprime (L₁ ^2) (L₂ ^2):=
  d3 qc
   (fun r hr hd=>xd r hr (hr.dvd_of_dvd_pow hd))
   (fun r hr hd=>xe r hr (hr.dvd_of_dvd_pow hd))
 have Jk:Nat.Coprime (ng*L₁ ^2) (nb*L₂ ^2):=
  d3 qc
   (fun r hr hd=>by
    rcases hr.dvd_mul.mp hd with h1 | h2
    ·exact h1
    ·exact xd r hr (hr.dvd_of_dvd_pow h2))
   (fun r hr hd=>by
    rcases hr.dvd_mul.mp hd with h1 | h2
    ·exact h1
    ·exact xe r hr (hr.dvd_of_dvd_pow h2))
 refine ⟨B,Nat.mul_pos HZ M9,Nat.mul_pos M8 Nt, ?_, ?_, ?_⟩
 ·intro r hr hd
  rcases hr.dvd_mul.mp hd with h1 | h2
  ·exact dvd_mul_of_dvd_left (xd r hr h1) nb
  ·exact dvd_mul_of_dvd_right (xe r hr h2) ng
 ·intro t
  exact (Cm _).mul (Cn _)
 ·intro w hw
  let P (t:Fin (m₁ *m₂)):Prop:=
   eT (((L₁ *L₂ :ℕ):ℤ)^2) ((B t)ᵀ *ᵥ w)∧
   ¬ eT (((ng*nb:ℕ):ℤ)*((L₁ *L₂ :ℕ):ℤ)^2) ((B t)ᵀ *ᵥ w)
  let Q (pr:Fin m₁ ×Fin m₂):Prop:=
   eT (((L₁ *L₂ :ℕ):ℤ)^2) ((u5 pr.1* od pr.2)ᵀ *ᵥ w)∧
   ¬ eT (((ng*nb:ℕ):ℤ)*((L₁ *L₂ :ℕ):ℤ)^2) ((u5 pr.1* od pr.2)ᵀ *ᵥ w)
  have bz:((univ.filter P).card:ℝ)=
    ∑ i:Fin m₁,∑ j:Fin m₂,if Q (i,j) then (1:ℝ) else 0:=by
   have Nu:((univ.filter P).card:ℝ)=∑ t:Fin (m₁ *m₂),if P t then (1:ℝ) else 0:=by
    rw [Finset.sum_boole]
   have oG:=Fintype.sum_prod_type (f:=fun pr:Fin m₁ ×Fin m₂ =>if Q pr then (1:ℝ) else 0)
   rw [Nu,<-oG]
   symm
   refine Fintype.sum_equiv e (fun pr=>if Q pr then (1:ℝ) else 0)
    (fun t=>if P t then (1:ℝ) else 0) fun pr=> ?_
   simp only [P,Q,B,Equiv.symm_apply_apply]
  rw [bz];let vE (i:Fin m₁):Prop:=
   eT ((L₁ :ℤ)^2) ((u5 i)ᵀ *ᵥ w)∧
   ¬ eT ((ng:ℤ)*(L₁ :ℤ)^2) ((u5 i)ᵀ *ᵥ w)
  have mw:∀ i:Fin m₁,
    (∑ j:Fin m₂,if Q (i,j) then (1:ℝ) else 0)≤
     (if vE i then (m₂ :ℝ) else 0)+δ₂ *(m₂ :ℝ):=by
   intro i
   by_cases hi:vE i
   ·rw [if_pos hi]
    have hle:(∑ j:Fin m₂,if Q (i,j) then (1:ℝ) else 0)≤∑ _j:Fin m₂,(1:ℝ):=
     Finset.sum_le_sum fun j _=>by split_ifs<;>norm_num
    simp only [Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hle;have dq:0≤δ₂ *(m₂ :ℝ):=by positivity
    linarith
   ·rw [if_neg hi,zero_add]
    let u:Fin d->ℤ:=(u5 i)ᵀ *ᵥ w;have Nv:u≠0:=(Cm i).aA HZ hw;have K4:∀ j:Fin m₂,Q (i,j)→
      eT ((L₂ :ℤ)^2) ((od j)ᵀ *ᵥ u)∧
      ¬ eT ((nb:ℤ)*(L₂ :ℤ)^2) ((od j)ᵀ *ᵥ u):=by
     intro j ⟨uI,K5⟩
     have Nw:(u5 i* od j)ᵀ *ᵥ w=(od j)ᵀ *ᵥ u:=by
      rw [Matrix.transpose_mul,Matrix.mulVec_mulVec]
     rw [Nw] at uI K5
     have K6:eT ((L₁ :ℤ)^2) ((od j)ᵀ *ᵥ u):=fun k=>
      dvd_trans ⟨(L₂ :ℤ)^2,by push_cast;ring⟩ (uI k)
     have K7:eT ((L₂ :ℤ)^2) ((od j)ᵀ *ᵥ u):=fun k=>
      dvd_trans ⟨(L₁ :ℤ)^2,by push_cast;ring⟩ (uI k)
     have GD:eT ((L₁ :ℤ)^2) u:=by
      have hmul:=gU (od j) K6;rw [Matrix.mulVec_mulVec,(Cn j).2,Matrix.smul_mulVec,Matrix.one_mulVec] at hmul;exact_mod_cast jZ K3 (by exact_mod_cast hmul)
     have GF:eT ((ng:ℤ)*(L₁ :ℤ)^2) u:=by
      by_contra hc;exact hi ⟨GD,hc⟩
     have GG:eT ((ng:ℤ)*(L₁ :ℤ)^2) ((od j)ᵀ *ᵥ u):=
      gU (od j)ᵀ GF
     refine ⟨K7,fun GH=>K5 fun k=> ?_⟩
     have Dm:IsCoprime ((ng*L₁ ^2:ℕ):ℤ) ((nb*L₂ ^2:ℕ):ℤ):=
      Nat.isCoprime_iff_coprime.mpr Jk
     have TV:((ng*L₁ ^2:ℕ):ℤ)∣((od j)ᵀ *ᵥ u) k:=by exact_mod_cast GG k
     have TW:((nb*L₂ ^2:ℕ):ℤ)∣((od j)ᵀ *ᵥ u) k:=by exact_mod_cast GH k
     have oG:=Dm.mul_dvd TV TW
     have Jl:
       ((ng*L₁ ^2:ℕ):ℤ)*((nb*L₂ ^2:ℕ):ℤ)=
        ((ng*nb:ℕ):ℤ)*((L₁ *L₂ :ℕ):ℤ)^2:=by
      push_cast;ring
     rwa [Jl] at oG
    have Nx:(∑ j:Fin m₂,if Q (i,j) then (1:ℝ) else 0)≤
      ((univ.filter fun j:Fin m₂ =>
       eT ((L₂ :ℤ)^2) ((od j)ᵀ *ᵥ u)∧
       ¬ eT ((nb:ℤ)*(L₂ :ℤ)^2) ((od j)ᵀ *ᵥ u)).card:ℝ):=by
     rw [← Finset.sum_boole]
     refine Finset.sum_le_sum fun j _=> ?_
     by_cases GI:Q (i,j)
     ·rw [if_pos GI,if_pos (K4 j GI)]
     ·rw [if_neg GI];split_ifs<;>norm_num
    exact Nx.trans (Jj u Nv)
  calc
   (∑ i:Fin m₁,∑ j:Fin m₂,if Q (i,j) then (1:ℝ) else 0)
     ≤∑ i:Fin m₁,((if vE i then (m₂ :ℝ) else 0)+δ₂ *(m₂ :ℝ)):=
    Finset.sum_le_sum fun i _=>mw i
   _=((univ.filter vE).card:ℝ)*(m₂ :ℝ)+(m₁ :ℝ)*(δ₂ *(m₂ :ℝ)):=by
    rw [Finset.sum_add_distrib];congr 1
    ·rw [← Finset.sum_boole,Finset.sum_mul]
     refine Finset.sum_congr rfl fun i _=> ?_
     split_ifs<;>ring
    ·simp
   _≤(xE*(m₁ :ℝ))*(m₂ :ℝ)+(m₁ :ℝ)*(δ₂ *(m₂ :ℝ)):=by
    have h1:=Ji w hw;have QQ:(0:ℝ)≤(m₂ :ℝ):=Nat.cast_nonneg m₂;nlinarith
   _=(xE+δ₂)*((m₁ *m₂ :ℕ):ℝ):=by push_cast;ring
lemma jt {d:ℕ}
  (O3:∀ p a:ℕ,p.Prime->1≤a->∀ δ:ℝ,0<δ→
   ∃ (L m:ℕ) (B:Fin m->Matrix (Fin d) (Fin d) ℤ),c6 (p^a) L m B δ):
  ∀ q:ℕ,0<q->∀ δ:ℝ,0<δ→
   ∃ (L m:ℕ) (B:Fin m->Matrix (Fin d) (Fin d) ℤ),c6 q L m B δ:=by
 intro q
 induction q using Nat.strong_induction_on with
 | h q ih=>
  intro hq δ kQ
  by_cases Ht:q=1
  ·subst Ht
   refine ⟨1,1,fun _=>(1:Matrix (Fin d) (Fin d) ℤ),by omega,by omega,
    fun r hr hd=>by exact absurd hd hr.not_dvd_one,fun _=>lJ,fun w _=> ?_⟩
   dsimp only;have bo:(univ.filter fun _:Fin 1=>
     eT (((1:ℕ):ℤ)^2) ((1:Matrix (Fin d) (Fin d) ℤ)ᵀ *ᵥ w)∧
     ¬ eT (((1:ℕ):ℤ)*((1:ℕ):ℤ)^2) ((1:Matrix (Fin d) (Fin d) ℤ)ᵀ *ᵥ w))=∅:=by
    ext i
    simp [eT]
   rw [bo,card_empty,Nat.cast_zero];positivity
  ·let p:=q.minFac
   have hp:p.Prime:=Nat.minFac_prime Ht;have TX:p∣q:=Nat.minFac_dvd q;let a:=q.factorization p;have ha:1≤a:=by
    have kg:0<q.factorization p:=hp.factorization_pos_of_dvd (by omega) TX;omega
   let ng:=p^a;let nb:=q/ng;have ER:ng∣q:=Nat.ordProj_dvd q p;have Dq:ng*nb=q:=Nat.mul_div_cancel' ER;have QR:2≤ng:=by
    have h1:p≤p^a:=Nat.le_self_pow (by omega) p;have h2:2≤p:=hp.two_le;omega
   have ES:0<nb:=by
    rcases Nat.eq_zero_or_pos nb with h0 | kg
    ·rw [h0,mul_zero] at Dq;omega
    ·exact kg
   by_cases K8:nb=1
   ·have heq:q=p^a:=by rw [← Dq,K8,mul_one]
    rw [heq];exact O3 p a hp ha δ kQ
   ·have GJ:nb<q:=by nlinarith
    have qc:Nat.Coprime ng nb:=
     (Nat.coprime_ordCompl hp (show q≠0 by omega)).pow_left a
    obtain ⟨L₁,m₁,u5,Dn⟩:= O3 p a hp ha (δ/2) (by linarith);obtain ⟨L₂,m₂,od,Dp⟩:=ih nb GJ ES (δ/2) (by linarith);obtain ⟨B,hF⟩:=zE (by linarith) (by linarith) qc Dn Dp;rw [Dq,add_halves] at hF;exact ⟨L₁ *L₂,m₁ *m₂,B,hF⟩
def eb {d:ℕ} (p:ℕ) (w:Fin d->ℤ):ℕ:=
 if h:(univ.filter fun i:Fin d=>w i≠0).Nonempty then
  ((univ.filter fun i:Fin d=>w i≠0).image (fun i=>padicValNat p (w i).natAbs)).min'
   (Finset.Nonempty.image h _)
 else 0
lemma nT {p k:ℕ} (hp:p.Prime) {x:ℤ} (hx:x≠0):
  ((p:ℤ)^k∣x)↔k≤padicValNat p x.natAbs:=by
 have h1:((p:ℤ)^k∣x)↔(p^k∣x.natAbs):=by
  rw [← Int.natCast_pow,Int.natCast_dvd]
 rw [h1]
 exact padicValNat_dvd_iff_le_of_ne_one hp.ne_one (Int.natAbs_ne_zero.mpr hx)
lemma kc {d p k:ℕ} (hp:p.Prime) {w:Fin d->ℤ} (hw:w≠0):
  eT ((p:ℤ)^k) w↔k≤eb p w:=by
 have h7:(univ.filter fun i:Fin d=>w i≠0).Nonempty:=by
  by_contra h;rw [Finset.not_nonempty_iff_eq_empty] at h;apply hw;funext i;by_contra hi;have:i∈univ.filter fun j:Fin d=>w j≠0:=mem_filter.mpr ⟨mem_univ i,hi⟩
  rw [h] at this;exact notMem_empty i this
 unfold eb
 rw [dif_pos h7,Finset.le_min'_iff]
 constructor
 ·intro hd m hm
  obtain ⟨i,hi,rfl⟩:=mem_image.mp hm;have ET:w i≠0:=(mem_filter.mp hi).2;exact (nT hp ET).mp (hd i)
 ·intro hle i
  by_cases ET:w i=0
  ·rw [ET];exact dvd_zero _
  ·rw [nT hp ET]
   exact hle _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ i,ET⟩,rfl⟩)
lemma fy {d p c:ℕ} (hp:p.Prime) {w:Fin d->ℤ} (hw:w≠0):
  eb p (((p:ℤ)^c)•w)=c+eb p w:=by
 have yw:((p:ℤ)^c)≠0:=pow_ne_zero c (Int.natCast_ne_zero.mpr hp.ne_zero)
 have EU:((p:ℤ)^c)•w≠0:=by
  intro hz;apply hw;funext i;have hi:=congrFun hz i;simp only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hi;exact (mul_eq_zero.mp hi).resolve_left yw
 apply le_antisymm
 ·by_contra pB
  push Not at pB;have hd:eT ((p:ℤ)^(c+eb p w+1)) (((p:ℤ)^c)•w):=
   (kc hp EU).mpr (by omega)
  have vj:eT ((p:ℤ)^(eb p w+1)) w:=by
   intro i;obtain ⟨t,ht⟩:=hd i;simp only [Pi.smul_apply,smul_eq_mul] at ht;refine ⟨t, ?_⟩;have rJ:(p:ℤ)^c*w i=(p:ℤ)^c*((p:ℤ)^(eb p w+1)*t):=by
    rw [ht,<-mul_assoc,<-pow_add,add_assoc]
   exact mul_left_cancel₀ yw rJ
  have:=(kc hp hw).mp vj;omega
 ·rw [← kc hp EU]
  have hd:eT ((p:ℤ)^eb p w) w:=(kc hp hw).mpr le_rfl;intro i;obtain ⟨t,ht⟩:=hd i;refine ⟨t, ?_⟩;simp only [Pi.smul_apply,smul_eq_mul];rw [ht,pow_add,mul_assoc]
lemma iU {d p:ℕ} (hp:p.Prime) {w:Fin d->ℤ} (hw:w≠0):
  ∃ w₀ :Fin d->ℤ,w=((p:ℤ)^eb p w)•w₀ ∧¬ eT (p:ℤ) w₀ ∧w₀ ≠0:=by
 have hd:eT ((p:ℤ)^eb p w) w:=(kc hp hw).mpr le_rfl
 let w₀ :Fin d->ℤ:=fun i=>w i/(p:ℤ)^eb p w
 have heq:w=((p:ℤ)^eb p w)•w₀ :=by
  funext i;simp only [Pi.smul_apply,smul_eq_mul,w₀];exact (Int.mul_ediv_cancel' (hd i)).symm
 have zj:¬ eT (p:ℤ) w₀ :=by
  intro h;have uI:eT ((p:ℤ)^(eb p w+1)) w:=by
   intro i;have hi:w i=(p:ℤ)^eb p w*w₀ i:=by
    simpa [Pi.smul_apply,smul_eq_mul] using congrFun heq i
   rw [hi,pow_succ];obtain ⟨t,ht⟩:=h i;exact ⟨t,by rw [ht];ring⟩
  have:=(kc hp hw).mp uI;omega
 have h7:w₀ ≠0:=by
  intro hz;rw [hz,smul_zero] at heq;exact hw heq
 exact ⟨w₀,heq,zj,h7⟩
lemma jD {d p s:ℕ} (hp:p.Prime) {A:Matrix (Fin d) (Fin d) ℤ}
  (hA:ak (p^s) A) {w₀ :Fin d->ℤ} (zj:¬ eT (p:ℤ) w₀):
  eb p (Aᵀ *ᵥ w₀)≤2*s:=by
 have Ny:w₀ ≠0:=fun hz=>zj (hz▸fun _=>dvd_zero _)
 have h7:Aᵀ *ᵥ w₀ ≠0:=hA.aA (pow_pos hp.pos s) Ny
 by_contra pB
 push Not at pB
 have hd:eT ((p:ℤ)^(2*s+1)) (Aᵀ *ᵥ w₀):=(kc hp h7).mpr (by omega)
 have hmul:=gU A hd
 rw [Matrix.mulVec_mulVec,hA.2,Matrix.smul_mulVec,Matrix.one_mulVec] at hmul
 apply zj
 intro i
 obtain ⟨t,ht⟩:=hmul i
 simp only [Pi.smul_apply,smul_eq_mul] at ht
 refine ⟨t, ?_⟩
 have Nz:((p:ℤ)^(2*s))≠0:=pow_ne_zero (2*s) (Int.natCast_ne_zero.mpr hp.ne_zero)
 have rJ:(p:ℤ)^(2*s)*w₀ i=(p:ℤ)^(2*s)*((p:ℤ)*t):=by
  calc
   (p:ℤ)^(2*s)*w₀ i=((p^s:ℕ):ℤ)^2*w₀ i:=by
    push_cast;rw [← pow_mul,mul_comm s 2]
   _=(p:ℤ)^(2*s+1)*t:=ht
   _=(p:ℤ)^(2*s)*((p:ℤ)*t):=by rw [pow_succ];ring
 exact mul_left_cancel₀ Nz rJ
lemma pE {d:ℕ} (S:Finset (Fin d)) (i₀ :Fin d):
  ((univ:Finset (Equiv.Perm (Fin d))).filter fun σ=>σ i₀ ∈S).card*d=
   S.card*Fintype.card (Equiv.Perm (Fin d)):=by
 have vF:∀ gP gQ:Fin d,
   ((univ:Finset (Equiv.Perm (Fin d))).filter fun σ=>σ i₀ =gP).card=
   ((univ:Finset (Equiv.Perm (Fin d))).filter fun σ=>σ i₀ =gQ).card:=by
  intro gP gQ
  refine Finset.card_bij (fun σ _=>Equiv.swap gP gQ*σ) ?_ ?_ ?_
  ·intro σ hσ
   have h1:σ i₀ =gP:=(mem_filter.mp hσ).2;exact mem_filter.mpr ⟨mem_univ _,by simp [Equiv.Perm.mul_apply,h1]⟩
  ·intro NA _ σ₂ _ heq
   exact mul_left_cancel heq
  ·intro τ p8
   have h2:τ i₀ =gQ:=(mem_filter.mp p8).2;refine ⟨Equiv.swap gP gQ*τ,mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
   ·simp [Equiv.Perm.mul_apply,h2]
   ·rw [← mul_assoc,Equiv.swap_mul_self,one_mul]
 let c:=((univ:Finset (Equiv.Perm (Fin d))).filter fun σ=>σ i₀ =i₀).card
 have GK:Fintype.card (Equiv.Perm (Fin d))=d*c:=by
  have vG:(univ:Finset (Equiv.Perm (Fin d))).card=
    ∑ j:Fin d,((univ:Finset (Equiv.Perm (Fin d))).filter fun σ=>σ i₀ =j).card:=by
   rw [← Finset.card_biUnion]
   ·congr 1;ext σ;simp
   ·intro gP _ gQ _ h7
    change Disjoint _ _;rw [Finset.disjoint_left];intro σ h1 h2;exact h7 ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  rw [← Finset.card_univ,vG];have hconst:∀ j:Fin d,
    ((univ:Finset (Equiv.Perm (Fin d))).filter fun σ=>σ i₀ =j).card=c:=
   fun j=>vF j i₀
  simp [hconst]
 have K9:((univ:Finset (Equiv.Perm (Fin d))).filter fun σ=>σ i₀ ∈S).card=
   S.card*c:=by
  have vG:((univ:Finset (Equiv.Perm (Fin d))).filter fun σ=>σ i₀ ∈S)=
    S.biUnion (fun j=>(univ:Finset (Equiv.Perm (Fin d))).filter fun σ=>σ i₀ =j):=by
   ext σ;simp
  rw [vG,Finset.card_biUnion]
  ·have hconst:∀ j∈S,
     ((univ:Finset (Equiv.Perm (Fin d))).filter fun σ=>σ i₀ =j).card=c:=
    fun j _=>vF j i₀
   rw [Finset.sum_congr rfl hconst,Finset.sum_const,smul_eq_mul]
  ·intro gP _ gQ _ h7
   change Disjoint _ _;rw [Finset.disjoint_left];intro σ h1 h2;exact h7 ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
 rw [GK,K9]
 ring
lemma j0 {d:ℕ} {A B:Finset (Fin d)} (n6:A.card=B.card):
  ∃ τ:Equiv.Perm (Fin d),∀ i,τ i∈B↔i∈A:=by
 have GM:(Aᶜ :Finset (Fin d)).card=(Bᶜ :Finset (Fin d)).card:=by
  rw [Finset.card_compl,Finset.card_compl,n6]
 let e₁ :{x//x∈A}≃{y//y∈B}:=Finset.equivOfCardEq n6
 let e₂ :{x//x∈Aᶜ}≃{y//y∈Bᶜ}:=Finset.equivOfCardEq GM
 let f:Fin d->Fin d:=fun i=>
  if hi:i∈A then (e₁ ⟨i,hi⟩).1 else (e₂ ⟨i,mem_compl.mpr hi⟩).1
 let g:Fin d->Fin d:=fun j=>
  if hj:j∈B then (e₁.symm ⟨j,hj⟩).1 else (e₂.symm ⟨j,mem_compl.mpr hj⟩).1
 have TY:∀ i,g (f i)=i:=by
  intro i;by_cases hi:i∈A
  ·have EV:f i∈B:=by dsimp [f];rw [dif_pos hi];exact (e₁ ⟨i,hi⟩).2
   dsimp [g];rw [dif_pos EV];have:(⟨f i,EV⟩:{y//y∈B})=e₁ ⟨i,hi⟩:=by
    apply Subtype.ext;dsimp [f];rw [dif_pos hi]
   rw [this,Equiv.symm_apply_apply]
  ·have EV:f i∉B:=by
    dsimp [f];rw [dif_neg hi];exact mem_compl.mp (e₂ ⟨i,mem_compl.mpr hi⟩).2
   dsimp [g];rw [dif_neg EV];have:(⟨f i,mem_compl.mpr EV⟩:{y//y∈Bᶜ})=e₂ ⟨i,mem_compl.mpr hi⟩:=by
    apply Subtype.ext;dsimp [f];rw [dif_neg hi]
   rw [this,Equiv.symm_apply_apply]
 have T0:∀ j,f (g j)=j:=by
  intro j;by_cases hj:j∈B
  ·have EW:g j∈A:=by dsimp [g];rw [dif_pos hj];exact (e₁.symm ⟨j,hj⟩).2
   dsimp [f];rw [dif_pos EW];have:(⟨g j,EW⟩:{x//x∈A})=e₁.symm ⟨j,hj⟩:=by
    apply Subtype.ext;dsimp [g];rw [dif_pos hj]
   rw [this,Equiv.apply_symm_apply]
  ·have EW:g j∉A:=by
    dsimp [g];rw [dif_neg hj];exact mem_compl.mp (e₂.symm ⟨j,mem_compl.mpr hj⟩).2
   dsimp [f];rw [dif_neg EW];have:(⟨g j,mem_compl.mpr EW⟩:{x//x∈Aᶜ})=e₂.symm ⟨j,mem_compl.mpr hj⟩:=by
    apply Subtype.ext;dsimp [g];rw [dif_neg hj]
   rw [this,Equiv.apply_symm_apply]
 refine ⟨⟨f,g,TY,T0⟩,fun i=> ?_⟩
 change f i∈B↔i∈A
 by_cases hi:i∈A
 ·simp [f,hi,(e₁ ⟨i,hi⟩).2]
 ·have:(e₂ ⟨i,mem_compl.mpr hi⟩).1∉B:=mem_compl.mp (e₂ ⟨i,mem_compl.mpr hi⟩).2
  simp [f,hi,this]
lemma bV {d:ℕ} (ez S:Finset (Fin d))
  (n6:S.card=ez.card):
  ((univ:Finset (Equiv.Perm (Fin d))).filter fun σ=>∀ i,σ i∈ez↔i∈S).card*
   d.choose ez.card=Fintype.card (Equiv.Perm (Fin d)):=by
 let r:=ez.card
 let mR:Finset (Finset (Fin d)):=(univ:Finset (Fin d)).powersetCard r
 have BL:mR.card=d.choose r:=by
  simp [mR,Finset.card_powersetCard]
 have vF:∀ AY∈mR,∀ AZ∈mR,
   ((univ:Finset (Equiv.Perm (Fin d))).filter fun σ=>∀ i,σ i∈ez↔i∈AY).card=
   ((univ:Finset (Equiv.Perm (Fin d))).filter fun σ=>∀ i,σ i∈ez↔i∈AZ).card:=by
  intro AY NB AZ NC
  have OX:AY.card=r:=(mem_powersetCard.mp NB).2
  have OY:AZ.card=r:=(mem_powersetCard.mp NC).2
  obtain ⟨τ,p8⟩:=j0 (A:=AZ) (B:=AY) (by omega)
  refine Finset.card_bij (fun σ _=>σ*τ) ?_ ?_ ?_
  ·intro σ hσ
   have h1:=(mem_filter.mp hσ).2;refine mem_filter.mpr ⟨mem_univ _,fun i=> ?_⟩;simp only [Equiv.Perm.mul_apply];rw [h1 (τ i),p8 i]
  ·intro NA _ σ₂ _ heq
   exact mul_right_cancel heq
  ·intro ρ k1
   have h2:=(mem_filter.mp k1).2;refine ⟨ρ*τ⁻¹,mem_filter.mpr ⟨mem_univ _,fun i=> ?_⟩,by simp⟩;simp only [Equiv.Perm.mul_apply];rw [h2 (τ⁻¹ i),<-p8 (τ⁻¹ i)];simp
 have ND:S∈mR:=mem_powersetCard.mpr ⟨subset_univ S,n6⟩
 let c:=((univ:Finset (Equiv.Perm (Fin d))).filter fun σ=>∀ i,σ i∈ez↔i∈S).card
 have vG:(univ:Finset (Equiv.Perm (Fin d)))=
   mR.biUnion (fun T=>(univ:Finset (Equiv.Perm (Fin d))).filter fun σ=>∀ i,σ i∈ez↔i∈T):=by
  ext σ
  simp only [mem_univ,mem_biUnion,mem_filter,true_and,true_iff]
  let T:=univ.filter fun i=>σ i∈ez
  have yI:T.card=r:=by
   have:T=ez.map σ.symm.toEmbedding:=by
    ext i;simp [T]
   rw [this,Finset.card_map]
  exact ⟨T,mem_powersetCard.mpr ⟨subset_univ T,yI⟩,fun i=>by simp [T]⟩
 have QS:Fintype.card (Equiv.Perm (Fin d))=mR.card*c:=by
  rw [← Finset.card_univ,vG,Finset.card_biUnion]
  ·rw [Finset.sum_congr rfl (fun T hT=>vF T hT S ND),Finset.sum_const,smul_eq_mul]
  ·intro AY _ AZ _ h7
   change Disjoint _ _;rw [Finset.disjoint_left];intro σ h1 h2;apply h7;ext i;rw [← (mem_filter.mp h1).2 i,(mem_filter.mp h2).2 i]
 rw [QS,BL]
 ring
lemma jE {d:ℕ} (P:(Fin d->Bool)->Prop) [DecidablePred P] (i₀ :Fin d)
  (La:∀ ε:Fin d->Bool,P ε∨P (Function.update ε i₀ (!ε i₀))):
  Fintype.card (Fin d->Bool)≤2*((univ:Finset (Fin d->Bool)).filter P).card:=by
 let flip:(Fin d->Bool)->(Fin d->Bool):=fun ε=>Function.update ε i₀ (!ε i₀)
 have rM:Function.Involutive flip:=by
  intro ε;funext j;by_cases hj:j=i₀
  ·subst hj;simp [flip]
  ·simp [flip,hj]
 have Dr:
   ((univ:Finset (Fin d->Bool)).filter fun ε=>P (flip ε)).card=
   ((univ:Finset (Fin d->Bool)).filter P).card:=by
  refine Finset.card_bij (fun ε _=>flip ε) ?_ ?_ ?_
  ·intro ε hε;exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hε).2⟩
  ·intro ε₁ _ ε₂ _ heq;exact rM.injective heq
  ·intro ε hε
   exact ⟨flip ε,mem_filter.mpr ⟨mem_univ _,by rw [rM ε];exact (mem_filter.mp hε).2⟩,
    rM ε⟩
 have bO:(univ:Finset (Fin d->Bool))⊆
   ((univ:Finset (Fin d->Bool)).filter P)∪
   ((univ:Finset (Fin d->Bool)).filter fun ε=>P (flip ε)):=by
  intro ε _
  rcases La ε with h1 | h2
  ·exact mem_union_left _ (mem_filter.mpr ⟨mem_univ ε,h1⟩)
  ·exact mem_union_right _ (mem_filter.mpr ⟨mem_univ ε,h2⟩)
 have hle:=(Finset.card_le_card bO).trans (Finset.card_union_le _ _)
 rw [Finset.card_univ,Dr] at hle
 omega
lemma jF {d:ℕ} (S:Finset (Fin d)) (hS:S.Nonempty)
  (Q:(Fin d->Bool)->Prop) [DecidablePred Q]
  (NH:∀ k₀ ∈S,∀ ε₁ ε₂ :Fin d->Bool,
   Q ε₁ ->Q ε₂ ->ε₁ k₀ =ε₂ k₀ ->∀ k∈S,ε₁ k=ε₂ k):
  ((univ:Finset (Fin d->Bool)).filter Q).card*2^(S.card-1)≤
   Fintype.card (Fin d->Bool):=by
 obtain ⟨k₀,sE⟩:=hS
 let T:=S.erase k₀
 have yI:T.card=S.card-1:=Finset.card_erase_of_mem sE
 let Φ:{ε:Fin d->Bool//Q ε}×(T->Bool)->(Fin d->Bool):=
  fun ⟨⟨ε,_⟩,b⟩ i=>if hi:i∈T then xor (ε i) (b ⟨i,hi⟩) else ε i
 have Jm:Function.Injective Φ:=by
  rintro ⟨⟨ε₁,vH⟩,Lb⟩ ⟨⟨ε₂,vI⟩,b₂⟩ heq;have GN:k₀ ∉T:=notMem_erase k₀ S;have iV:ε₁ k₀ =ε₂ k₀ :=by
   have h:=congrFun heq k₀;simpa [Φ,GN] using h
  have NI:∀ k∈S,ε₁ k=ε₂ k:=NH k₀ sE ε₁ ε₂ vH vI iV;have hε:ε₁ =ε₂ :=by
   funext i;by_cases hi:i∈S
   ·exact NI i hi
   ·have NJ:i∉T:=fun hc=>hi (mem_of_mem_erase hc)
    have h:=congrFun heq i;simpa [Φ,NJ] using h
  have hb:Lb=b₂ :=by
   funext ⟨i,hi⟩;have h:=congrFun heq i;simp only [Φ,dif_pos hi,hε] at h;cases ε₂ i<;>cases h1:Lb ⟨i,hi⟩<;>cases h2:b₂ ⟨i,hi⟩<;>simp_all
  cases hε
  cases hb
  rfl
 have hle:=Fintype.card_le_of_injective Φ Jm
 rw [Fintype.card_prod,Fintype.card_pi] at hle
 simp only [Fintype.card_bool,Finset.prod_const,Finset.card_univ,Fintype.card_coe,yI] at hle
 have EX:Fintype.card {ε:Fin d->Bool//Q ε}=
   ((univ:Finset (Fin d->Bool)).filter Q).card:=by
  rw [Fintype.card_subtype]
 rw [EX] at hle
 exact hle
def ej {d:ℕ} (eh:Fin d->ℤ) (σ:Equiv.Perm (Fin d)) (ε:Fin d->Bool)
  (i:Fin d):ℤ:=
 (if ε i then (1:ℤ) else-1)*eh (σ i)
lemma bY {d:ℕ} (eh:Fin d->ℤ) (σ:Equiv.Perm (Fin d))
  (ε:Fin d->Bool):ej eh σ ε ⬝ᵥ ej eh σ ε=eh ⬝ᵥ eh:=by
 simp only [dotProduct,ej]
 have nZ:∀ i:Fin d,
   ((if ε i then (1:ℤ) else-1)*eh (σ i))*((if ε i then (1:ℤ) else-1)*eh (σ i))=
    eh (σ i)*eh (σ i):=by
  intro i;cases ε i<;>simp
 simp_rw [nZ]
 exact Equiv.sum_comp σ (fun j=>eh j*eh j)
def eY {d:ℕ} (N:ℤ) (u:Fin d->ℤ):Matrix (Fin d) (Fin d) ℤ:=
 N•(1:Matrix (Fin d) (Fin d) ℤ)-(2:ℤ)•Matrix.vecMulVec u u
lemma bD {d:ℕ} (u w:Fin d->ℤ) (k:Fin d):
  (Matrix.vecMulVec u u*ᵥ w) k=(u ⬝ᵥ w)*u k:=by
 simp only [Matrix.mulVec,Matrix.vecMulVec_apply,dotProduct,Finset.sum_mul]
 refine Finset.sum_congr rfl fun j _=> ?_
 ring
lemma b0 {d:ℕ} (N:ℤ) (u:Fin d->ℤ):
  (eY N u)ᵀ =eY N u:=by
 ext i j
 simp only [eY,Matrix.transpose_apply,Matrix.sub_apply,Matrix.smul_apply,
  Matrix.one_apply,Matrix.vecMulVec_apply,smul_eq_mul]
 by_cases h:i=j
 ·subst h;ring
 ·have h' :j≠i:=Ne.symm h
  simp [h,h'];ring
lemma f3 {d:ℕ} {L:ℕ} {u:Fin d->ℤ} (hu:u ⬝ᵥ u=(L:ℤ)):
  ak L (eY (L:ℤ) u):=by
 have nZ:eY (L:ℤ) u*eY (L:ℤ) u=
   ((L:ℤ)^2)•(1:Matrix (Fin d) (Fin d) ℤ):=by
  ext i j
  simp only [eY,Matrix.mul_apply,Matrix.sub_apply,Matrix.smul_apply,
   Matrix.one_apply,Matrix.vecMulVec_apply,smul_eq_mul]
  have qY:∀ k:Fin d,
    ((L:ℤ)*(if i=k then 1 else 0)-2*(u i*u k))*
    ((L:ℤ)*(if k=j then 1 else 0)-2*(u k*u j))=
    (L:ℤ)^2*(if i=k then 1 else 0)*(if k=j then 1 else 0)
    -2*(L:ℤ)*(if i=k then 1 else 0)*(u k*u j)
    -2*(L:ℤ)*(u i*u k)*(if k=j then 1 else 0)
    +4*(u i*u j)*(u k*u k):=fun k=>by ring
  simp_rw [qY,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  have h1:(∑ k:Fin d,(L:ℤ)^2*(if i=k then 1 else 0)*(if k=j then 1 else 0))=
    (L:ℤ)^2*(if i=j then 1 else 0):=by
   rw [Finset.sum_eq_single i]
   ·simp
   ·intro k _ A0;simp [A0.symm]
   ·intro hi;exact absurd (mem_univ i) hi
  have h2:(∑ k:Fin d,2*(L:ℤ)*(if i=k then 1 else 0)*(u k*u j))=
    2*(L:ℤ)*(u i*u j):=by
   rw [Finset.sum_eq_single i]
   ·simp
   ·intro k _ A0;simp [A0.symm]
   ·intro hi;exact absurd (mem_univ i) hi
  have h3:(∑ k:Fin d,2*(L:ℤ)*(u i*u k)*(if k=j then 1 else 0))=
    2*(L:ℤ)*(u i*u j):=by
   rw [Finset.sum_eq_single j]
   ·simp
   ·intro k _ Lc;simp [Lc]
   ·intro hj;exact absurd (mem_univ j) hj
  have h4:(∑ k:Fin d,4*(u i*u j)*(u k*u k))=4*(u i*u j)*(L:ℤ):=by
   rw [← Finset.mul_sum];simpa [dotProduct] using congrArg (fun t=>4*(u i*u j)*t) hu
  rw [h1,h2,h3,h4]
  ring
 exact ⟨by rw [b0];exact nZ,by rw [b0];exact nZ⟩
def eS {d:ℕ} (u:Fin d->ℤ):Matrix (Fin d) (Fin d) ℤ:=
 (16:ℤ)•(1:Matrix (Fin d) (Fin d) ℤ)-Matrix.vecMulVec u u
lemma b9 {d:ℕ} (u:Fin d->ℤ):(eS u)ᵀ =eS u:=by
 ext i j;simp only [eS,Matrix.transpose_apply,Matrix.sub_apply,Matrix.smul_apply,
  Matrix.one_apply,Matrix.vecMulVec_apply,smul_eq_mul]
 by_cases h:i=j
 ·subst h;ring
 ·have h' :j≠i:=Ne.symm h
  simp [h,h'];ring
lemma f4 {d:ℕ} {u:Fin d->ℤ} (hu:u ⬝ᵥ u=32):
  ak 16 (eS u):=by
 have nZ:eS u*eS u=((16:ℤ)^2)•(1:Matrix (Fin d) (Fin d) ℤ):=by
  ext i j;simp only [eS,Matrix.mul_apply,Matrix.sub_apply,Matrix.smul_apply,
   Matrix.one_apply,Matrix.vecMulVec_apply,smul_eq_mul]
  have qY:∀ k:Fin d,
    (16*(if i=k then 1 else 0)-u i*u k)*
    (16*(if k=j then 1 else 0)-u k*u j)=
    256*(if i=k then 1 else 0)*(if k=j then 1 else 0)
    -16*(if i=k then 1 else 0)*(u k*u j)
    -16*(u i*u k)*(if k=j then 1 else 0)
    +(u i*u j)*(u k*u k):=fun k=>by ring
  simp_rw [qY,Finset.sum_add_distrib,Finset.sum_sub_distrib];have h1:(∑ k:Fin d,(256:ℤ)*(if i=k then 1 else 0)*(if k=j then 1 else 0))=
    256*(if i=j then 1 else 0):=by
   rw [Finset.sum_eq_single i]
   ·simp
   ·intro k _ A0;simp [A0.symm]
   ·intro hi;exact absurd (mem_univ i) hi
  have h2:(∑ k:Fin d,(16:ℤ)*(if i=k then 1 else 0)*(u k*u j))=
    16*(u i*u j):=by
   rw [Finset.sum_eq_single i]
   ·simp
   ·intro k _ A0;simp [A0.symm]
   ·intro hi;exact absurd (mem_univ i) hi
  have h3:(∑ k:Fin d,(16:ℤ)*(u i*u k)*(if k=j then 1 else 0))=
    16*(u i*u j):=by
   rw [Finset.sum_eq_single j]
   ·simp
   ·intro k _ Lc;simp [Lc]
   ·intro hj;exact absurd (mem_univ j) hj
  have h4:(∑ k:Fin d,(u i*u j)*(u k*u k))=(u i*u j)*32:=by
   rw [← Finset.mul_sum];simpa [dotProduct] using congrArg (fun t=>(u i*u j)*t) hu
  rw [h1,h2,h3,h4];ring
 exact ⟨by rw [b9];exact nZ,by rw [b9];exact nZ⟩
lemma yJ {d r:ℕ} (hd:5≤d) (O0:2≤r) (O1:r≤5):
  d≤(r-1)*2^(r-2)*d.choose r:=by
 obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le' hd
 have h2:2*(k+5)≤(k+5).choose 2:=by
  rw [Nat.choose_two_right];have eE:(k+5)-1=k+4:=by omega
  rw [eE];have:4*(k+5)≤(k+5)*(k+4):=by nlinarith
  omega
 have h3:2*(k+5)≤(k+5).choose 3:=by
  have h:(k+5).choose 3*3=(k+5).choose 2*((k+5)-2):=
   Nat.choose_succ_right_eq (k+5) 2
  have eE:(k+5)-2=k+3:=by omega
  rw [eE] at h;have:6*(k+5)≤(k+5).choose 2*(k+3):=by nlinarith
  omega
 have h4:k+5≤(k+5).choose 4:=by
  have h:(k+5).choose 4*4=(k+5).choose 3*((k+5)-3):=
   Nat.choose_succ_right_eq (k+5) 3
  have eE:(k+5)-3=k+2:=by omega
  rw [eE] at h;have:4*(k+5)≤(k+5).choose 3*(k+2):=by nlinarith
  omega
 interval_cases r
 ·norm_num;omega
 ·norm_num;omega
 ·norm_num;omega
 ·norm_num
  match k with
  | 0=>decide
  | 1=>decide
  | k' +2=>
   have O5:2*(k' +2+5)≤(k' +2+5).choose 4:=by
    have h:(k' +2+5).choose 4*4=(k' +2+5).choose 3*((k' +2+5)-3):=
     Nat.choose_succ_right_eq (k' +2+5) 3
    have eE:(k' +2+5)-3=k' +4:=by omega
    rw [eE] at h;have:8*(k' +2+5)≤(k' +2+5).choose 3*(k' +4):=by nlinarith
    omega
   have h5:k' +2+5≤(k' +2+5).choose 5:=by
    have h:(k' +2+5).choose 5*5=(k' +2+5).choose 4*((k' +2+5)-4):=
     Nat.choose_succ_right_eq (k' +2+5) 4
    have eE:(k' +2+5)-4=k' +3:=by omega
    rw [eE] at h;have:5*(k' +2+5)≤(k' +2+5).choose 4*(k' +3):=by nlinarith
    omega
   omega
lemma yK {d:ℕ} (hd:5≤d):d≤d.choose 4:=by
 obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le' hd;have h2:2*(k+5)≤(k+5).choose 2:=by
  rw [Nat.choose_two_right];have eE:(k+5)-1=k+4:=by omega
  rw [eE];have:4*(k+5)≤(k+5)*(k+4):=by nlinarith
  omega
 have h3:2*(k+5)≤(k+5).choose 3:=by
  have h:(k+5).choose 3*3=(k+5).choose 2*((k+5)-2):=
   Nat.choose_succ_right_eq (k+5) 2
  have eE:(k+5)-2=k+3:=by omega
  rw [eE] at h;have:6*(k+5)≤(k+5).choose 2*(k+3):=by nlinarith
  omega
 have h:(k+5).choose 4*4=(k+5).choose 3*((k+5)-3):=
  Nat.choose_succ_right_eq (k+5) 3
 have eE:(k+5)-3=k+2:=by omega
 rw [eE] at h;have:4*(k+5)≤(k+5).choose 3*(k+2):=by nlinarith
 omega
lemma BM {d p:ℕ} (hp:p.Prime) (nW:¬ (p:ℤ)∣2)
  (eh w₀ :Fin d->ℤ) (n7:eh ⬝ᵥ eh=(p:ℤ)^2) (h9:w₀ ≠0)
  (i₀ :Fin d) (q5:¬ (p:ℤ)∣w₀ i₀)
  (σ:Equiv.Perm (Fin d)) (hσ:¬ (p:ℤ)∣eh (σ i₀)):
  Fintype.card (Fin d->Bool)≤
   2*((univ:Finset (Fin d->Bool)).filter fun ε=>
    eb p ((eY ((p:ℤ)^2) (ej eh σ ε))ᵀ *ᵥ w₀)=0).card:=by
 have bA:Prime (p:ℤ):=Nat.prime_iff_prime_int.mp hp
 apply jE _ i₀
 intro ε
 let ε' :=Function.update ε i₀ (!ε i₀)
 have rN:¬ (p:ℤ)∣(ej eh σ ε ⬝ᵥ w₀)∨¬ (p:ℤ)∣(ej eh σ ε' ⬝ᵥ w₀):=by
  by_contra mS;push Not at mS;have gE:(p:ℤ)∣(ej eh σ ε ⬝ᵥ w₀)-(ej eh σ ε' ⬝ᵥ w₀):=
   dvd_sub mS.1 mS.2
  have iG:(ej eh σ ε ⬝ᵥ w₀)-(ej eh σ ε' ⬝ᵥ w₀)=
    (if ε i₀ then (2:ℤ) else-2)*eh (σ i₀)*w₀ i₀ :=by
   simp only [dotProduct,<-Finset.sum_sub_distrib]
   rw [Finset.sum_eq_single i₀]
   ·simp only [ej,ε',Function.update_self]
    cases ε i₀ <;>simp<;>ring
   ·intro j _ Lf
    simp only [ej,ε',Function.update_of_ne Lf];ring
   ·intro hi;exact absurd (mem_univ i₀) hi
  rw [iG] at gE;have NK:¬ (p:ℤ)∣(if ε i₀ then (2:ℤ) else-2):=by
   cases ε i₀ <;>simpa using nW
  rcases bA.dvd_or_dvd gE with oM | h3
  ·rcases bA.dvd_or_dvd oM with h1 | h2
   ·exact NK h1
   ·exact hσ h2
  ·exact q5 h3
 have w5:∀ δ₀ :Fin d->Bool,¬ (p:ℤ)∣(ej eh σ δ₀ ⬝ᵥ w₀)→
   eb p ((eY ((p:ℤ)^2) (ej eh σ δ₀))ᵀ *ᵥ w₀)=0:=by
  intro δ₀ yL
  have n3:ak (p^2) (eY ((p:ℤ)^2) (ej eh σ δ₀)):=by
   have A1:ej eh σ δ₀ ⬝ᵥ ej eh σ δ₀ =((p^2:ℕ):ℤ):=by
    rw [bY,n7];push_cast;rfl
   exact_mod_cast f3 A1
  have h7:(eY ((p:ℤ)^2) (ej eh σ δ₀))ᵀ *ᵥ w₀ ≠0:=
   n3.aA (pow_pos hp.pos 2) h9
  by_contra kg
  have h1:1≤eb p ((eY ((p:ℤ)^2) (ej eh σ δ₀))ᵀ *ᵥ w₀):=by omega
  have uI:=(kc hp h7).mpr h1 i₀
  rw [pow_one] at uI
  have hval:((eY ((p:ℤ)^2) (ej eh σ δ₀))ᵀ *ᵥ w₀) i₀ =
    (p:ℤ)^2*w₀ i₀ -2*(ej eh σ δ₀ ⬝ᵥ w₀)*ej eh σ δ₀ i₀ :=by
   rw [b0]
   simp only [eY,Matrix.sub_mulVec,Matrix.smul_mulVec,
    Matrix.one_mulVec,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,bD]
   ring
  rw [hval] at uI
  have Jn:(p:ℤ)∣(p:ℤ)^2*w₀ i₀ :=
   dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
  have EY:(p:ℤ)∣2*(ej eh σ δ₀ ⬝ᵥ w₀)*ej eh σ δ₀ i₀ :=by
   have:=dvd_sub Jn uI;simpa using this
  have mT:¬ (p:ℤ)∣ej eh σ δ₀ i₀ :=by
   dsimp [ej];cases δ₀ i₀ <;>simpa using hσ
  rcases bA.dvd_or_dvd EY with oM | h3
  ·rcases bA.dvd_or_dvd oM with xq | wz
   ·exact nW xq
   ·exact yL wz
  ·exact mT h3
 rcases rN with h1 | h2
 ·exact Or.inl (w5 ε h1)
 ·exact Or.inr (w5 ε' h2)
lemma iW {d p:ℕ} (hd:5≤d) (hp:p.Prime) (q0:p≠2)
  (eh w₀ :Fin d->ℤ) (n7:eh ⬝ᵥ eh=(p:ℤ)^2) (qd:eh ⟨0,by omega⟩=1)
  (kx:¬ eT (p:ℤ) w₀) (h9:w₀ ≠0)
  (σ:Equiv.Perm (Fin d)) (ε:Fin d->Bool)
  (h3:3≤eb p ((eY ((p:ℤ)^2) (ej eh σ ε))ᵀ *ᵥ w₀)):
  ∃ lam:ℤ,¬ (p:ℤ)∣lam∧∀ k,(p:ℤ)∣w₀ k-2*lam*ej eh σ ε k:=by
 have n3:ak (p^2) (eY ((p:ℤ)^2) (ej eh σ ε)):=by
  have A1:ej eh σ ε ⬝ᵥ ej eh σ ε=((p^2:ℕ):ℤ):=by
   rw [bY,n7];push_cast;rfl
  exact_mod_cast f3 A1
 have h7:(eY ((p:ℤ)^2) (ej eh σ ε))ᵀ *ᵥ w₀ ≠0:=
  n3.aA (pow_pos hp.pos 2) h9
 have O6:=(kc hp h7).mpr h3
 have hval:∀ k,((eY ((p:ℤ)^2) (ej eh σ ε))ᵀ *ᵥ w₀) k=
   (p:ℤ)^2*w₀ k-2*(ej eh σ ε ⬝ᵥ w₀)*ej eh σ ε k:=fun k=>by
  rw [b0]
  simp only [eY,Matrix.sub_mulVec,Matrix.smul_mulVec,
   Matrix.one_mulVec,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,bD]
  ring
 let k0:Fin d:=σ.symm ⟨0,by omega⟩
 have QT:ej eh σ ε k0=1∨ej eh σ ε k0=-1:=by
  simp only [ej,k0,Equiv.apply_symm_apply,qd];cases ε k0<;>simp
 have Lg:(p:ℤ)^2∣2*(ej eh σ ε ⬝ᵥ w₀)*ej eh σ ε k0:=by
  have h1:(p:ℤ)^2∣((eY ((p:ℤ)^2) (ej eh σ ε))ᵀ *ᵥ w₀) k0:=
   dvd_trans ⟨(p:ℤ),by ring⟩ (O6 k0)
  rw [hval k0] at h1;have:=dvd_sub (dvd_mul_right ((p:ℤ)^2) (w₀ k0)) h1;simpa using this
 have GQ:(p:ℤ)^2∣2*(ej eh σ ε ⬝ᵥ w₀):=by
  rcases QT with h1 | h1<;>simpa [h1] using Lg
 have EZ:IsCoprime ((p:ℤ)^2) 2:=by
  have GR:Nat.Coprime (p^2) 2:=
   (hp.coprime_iff_not_dvd.mpr fun h=>by
    have:=Nat.le_of_dvd (by decide) h;have:=hp.two_le;omega).pow_left 2
  exact_mod_cast Nat.isCoprime_iff_coprime.mpr GR
 have Jo:(p:ℤ)^2∣(ej eh σ ε ⬝ᵥ w₀):=EZ.dvd_of_dvd_mul_left GQ
 obtain ⟨lam,yM⟩:=Jo
 have Lh:((p:ℤ)^2)≠0:=pow_ne_zero 2 (Int.natCast_ne_zero.mpr hp.ne_zero)
 have qk:∀ k,(p:ℤ)∣w₀ k-2*lam*ej eh σ ε k:=by
  intro k;obtain ⟨t,ht⟩:= O6 k;rw [hval k,yM] at ht;refine ⟨t, ?_⟩;have rJ:(p:ℤ)^2*(w₀ k-2*lam*ej eh σ ε k)=(p:ℤ)^2*((p:ℤ)*t):=by
   linarith [show (p:ℤ)^3=(p:ℤ)^2*(p:ℤ) by ring]
  exact mul_left_cancel₀ Lh rJ
 have f5:¬ (p:ℤ)∣lam:=by
  intro T2;apply kx;intro k;have h1:=qk k;have h2:(p:ℤ)∣2*lam*ej eh σ ε k:=
   dvd_mul_of_dvd_left (dvd_mul_of_dvd_right T2 2) _
  have:=dvd_add h1 h2;simpa using this
 exact ⟨lam,f5,qk⟩
lemma Dt {d p:ℕ} (hd:5≤d) (hp:p.Prime) (q0:p≠2)
  (nW:¬ (p:ℤ)∣2)
  (eh w₀ :Fin d->ℤ) (n7:eh ⬝ᵥ eh=(p:ℤ)^2) (qd:eh ⟨0,by omega⟩=1)
  (kx:¬ eT (p:ℤ) w₀) (h9:w₀ ≠0)
  (ez kN:Finset (Fin d))
  (om:∀ i,i∈ez↔¬ (p:ℤ)∣eh i)
  (yN:∀ i,i∈kN↔¬ (p:ℤ)∣w₀ i)
  (q6:kN.Nonempty):
  ((univ:Finset (Equiv.Perm (Fin d)×(Fin d->Bool))).filter fun q=>
   3≤eb p ((eY ((p:ℤ)^2) (ej eh q.1 q.2))ᵀ *ᵥ w₀)).card*
   (2^(ez.card-1)*d.choose ez.card)≤
   Fintype.card (Equiv.Perm (Fin d)×(Fin d->Bool)):=by
 have bA:Prime (p:ℤ):=Nat.prime_iff_prime_int.mp hp
 have w6:∀ σ ε,3≤eb p ((eY ((p:ℤ)^2) (ej eh σ ε))ᵀ *ᵥ w₀)→
   ∀ k,σ k∈ez↔k∈kN:=by
  intro σ ε h3 k
  obtain ⟨lam,f5,qk⟩:=iW hd hp q0 eh w₀ n7 qd kx h9 σ ε h3
  rw [om,yN]
  constructor
  ·intro mT GS
   have h1:=dvd_sub GS (qk k);have heq:w₀ k-(w₀ k-2*lam*ej eh σ ε k)=2*lam*ej eh σ ε k:=by ring
   have h2:(p:ℤ)∣2*lam*ej eh σ ε k:=heq▸h1;have A2:¬ (p:ℤ)∣ej eh σ ε k:=by
    dsimp [ej];cases ε k<;>simpa using mT
   rcases bA.dvd_or_dvd h2 with oM | T3
   ·rcases bA.dvd_or_dvd oM with xq | wz
    ·exact nW xq
    ·exact f5 wz
   ·exact A2 T3
  ·intro Du GU
   have Dv:(p:ℤ)∣ej eh σ ε k:=by dsimp [ej];exact dvd_mul_of_dvd_right GU _
   have h1:=dvd_add (qk k) (dvd_mul_of_dvd_right Dv (2*lam));have heq:(w₀ k-2*lam*ej eh σ ε k)+2*lam*ej eh σ ε k=w₀ k:=by ring
   exact Du (heq▸h1)
 by_cases bz:kN.card=ez.card
 ·have yO:∀ σ:Equiv.Perm (Fin d),
    ((univ:Finset (Fin d->Bool)).filter fun ε=>
     3≤eb p ((eY ((p:ℤ)^2) (ej eh σ ε))ᵀ *ᵥ w₀)).card*2^(ez.card-1)≤
     if (∀ k,σ k∈ez↔k∈kN) then Fintype.card (Fin d->Bool) else 0:=by
   intro σ
   by_cases ny:∀ k,σ k∈ez↔k∈kN
   ·rw [if_pos ny,<-bz]
    refine jF kN q6 _ fun k₀ sE ε₁ ε₂ vH vI iV k hk=> ?_
    obtain ⟨kF,mU,vJ⟩:=iW hd hp q0 eh w₀ n7 qd kx h9 σ ε₁ vH;obtain ⟨bG,-,vK⟩:=iW hd hp q0 eh w₀ n7 qd kx h9 σ ε₂ vI;have E0:(p:ℤ)∣2*(kF-bG)*ej eh σ ε₁ k₀ :=by
     have h1:=vJ k₀;have h2:=vK k₀;have Dw:ej eh σ ε₁ k₀ =ej eh σ ε₂ k₀ :=by simp [ej,iV]
     rw [← Dw] at h2;have eE:=dvd_sub h2 h1;have heq:(w₀ k₀ -2*bG*ej eh σ ε₁ k₀)-(w₀ k₀ -2*kF*ej eh σ ε₁ k₀)=
       2*(kF-bG)*ej eh σ ε₁ k₀ :=by ring
     exact heq▸eE
    have Dx:¬ (p:ℤ)∣ej eh σ ε₁ k₀ :=by
     have yP:¬ (p:ℤ)∣eh (σ k₀):=(om _).mp ((ny k₀).mpr sE);dsimp [ej];cases ε₁ k₀ <;>simpa using yP
    have yQ:(p:ℤ)∣kF-bG:=by
     rcases bA.dvd_or_dvd E0 with oM | h3
     ·rcases bA.dvd_or_dvd oM with h1 | h2
      ·exact absurd h1 nW
      ·exact h2
     ·exact absurd h3 Dx
    have Li:(p:ℤ)∣2*kF*(ej eh σ ε₁ k-ej eh σ ε₂ k):=by
     have h1:=vJ k;have h2:=vK k;have h3:(p:ℤ)∣2*(kF-bG)*ej eh σ ε₂ k:=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right yQ 2) _
     have h4:=dvd_sub (dvd_sub h2 h1) h3;have heq:((w₀ k-2*bG*ej eh σ ε₂ k)-(w₀ k-2*kF*ej eh σ ε₁ k))-
       2*(kF-bG)*ej eh σ ε₂ k=
       2*kF*(ej eh σ ε₁ k-ej eh σ ε₂ k):=by ring
     exact heq▸h4
    have f6:(p:ℤ)∣ej eh σ ε₁ k-ej eh σ ε₂ k:=by
     rcases bA.dvd_or_dvd Li with oM | h3
     ·rcases bA.dvd_or_dvd oM with h1 | h2
      ·exact absurd h1 nW
      ·exact absurd h2 mU
     ·exact h3
    by_contra rO;have A3:¬ (p:ℤ)∣eh (σ k):=(om _).mp ((ny k).mpr hk);have rQ:ej eh σ ε₁ k-ej eh σ ε₂ k=2*eh (σ k)∨
      ej eh σ ε₁ k-ej eh σ ε₂ k=-(2*eh (σ k)):=by
     dsimp [ej]
     cases h1:ε₁ k<;>cases h2:ε₂ k
     ·exact absurd (h1.trans h2.symm) rO
     ·right;simp;ring
     ·left;simp;ring
     ·exact absurd (h1.trans h2.symm) rO
    have T4:(p:ℤ)∣2*eh (σ k):=by
     rcases rQ with he | he
     ·rwa [he] at f6
     ·rw [he,dvd_neg] at f6;exact f6
    rcases bA.dvd_or_dvd T4 with h1 | h2
    ·exact nW h1
    ·exact A3 h2
   ·rw [if_neg ny]
    have bo:((univ:Finset (Fin d->Bool)).filter fun ε=>
      3≤eb p ((eY ((p:ℤ)^2) (ej eh σ ε))ᵀ *ᵥ w₀))=∅:=by
     ext ε
     simp only [mem_filter,mem_univ,true_and,notMem_empty,iff_false]
     intro h3
     exact ny (w6 σ ε h3)
    rw [bo,card_empty,zero_mul]
  have GV:
    ((univ:Finset (Equiv.Perm (Fin d)×(Fin d->Bool))).filter fun q=>
     3≤eb p ((eY ((p:ℤ)^2) (ej eh q.1 q.2))ᵀ *ᵥ w₀)).card=
    ∑ σ:Equiv.Perm (Fin d),
     ((univ:Finset (Fin d->Bool)).filter fun ε=>
      3≤eb p ((eY ((p:ℤ)^2) (ej eh σ ε))ᵀ *ᵥ w₀)).card:=by
   simp only [Finset.card_filter,Fintype.sum_prod_type]
  have yR:
    ((univ:Finset (Equiv.Perm (Fin d)×(Fin d->Bool))).filter fun q=>
     3≤eb p ((eY ((p:ℤ)^2) (ej eh q.1 q.2))ᵀ *ᵥ w₀)).card*2^(ez.card-1)≤
    ((univ:Finset (Equiv.Perm (Fin d))).filter fun σ=>∀ k,σ k∈ez↔k∈kN).card*
     Fintype.card (Fin d->Bool):=by
   rw [GV,Finset.sum_mul]
   calc
    (∑ σ:Equiv.Perm (Fin d),
      ((univ:Finset (Fin d->Bool)).filter fun ε=>
       3≤eb p ((eY ((p:ℤ)^2) (ej eh σ ε))ᵀ *ᵥ w₀)).card*2^(ez.card-1))
      ≤∑ σ:Equiv.Perm (Fin d),
        if (∀ k,σ k∈ez↔k∈kN) then Fintype.card (Fin d->Bool) else 0:=
     Finset.sum_le_sum fun σ _=>yO σ
    _=((univ:Finset (Equiv.Perm (Fin d))).filter fun σ=>∀ k,σ k∈ez↔k∈kN).card*
       Fintype.card (Fin d->Bool):=by
     rw [Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,smul_eq_mul]
  have gw:=bV ez kN bz;rw [Fintype.card_prod]
  calc
   ((univ:Finset (Equiv.Perm (Fin d)×(Fin d->Bool))).filter fun q=>
     3≤eb p ((eY ((p:ℤ)^2) (ej eh q.1 q.2))ᵀ *ᵥ w₀)).card*
     (2^(ez.card-1)*d.choose ez.card)
     =(((univ:Finset (Equiv.Perm (Fin d)×(Fin d->Bool))).filter fun q=>
       3≤eb p ((eY ((p:ℤ)^2) (ej eh q.1 q.2))ᵀ *ᵥ w₀)).card*
       2^(ez.card-1))*d.choose ez.card:=by ring
   _≤(((univ:Finset (Equiv.Perm (Fin d))).filter fun σ=>∀ k,σ k∈ez↔k∈kN).card*
      Fintype.card (Fin d->Bool))*d.choose ez.card:=Nat.mul_le_mul_right _ yR
   _=(((univ:Finset (Equiv.Perm (Fin d))).filter fun σ=>∀ k,σ k∈ez↔k∈kN).card*
      d.choose ez.card)*Fintype.card (Fin d->Bool):=by ring
   _=Fintype.card (Equiv.Perm (Fin d))*Fintype.card (Fin d->Bool):=by rw [gw]
 ·have bo:
    ((univ:Finset (Equiv.Perm (Fin d)×(Fin d->Bool))).filter fun q=>
     3≤eb p ((eY ((p:ℤ)^2) (ej eh q.1 q.2))ᵀ *ᵥ w₀))=∅:=by
   ext ⟨σ,ε⟩
   simp only [mem_filter,mem_univ,true_and,notMem_empty,iff_false]
   intro h3
   apply bz
   have ny:=w6 σ ε h3
   have vL:kN=ez.map σ.symm.toEmbedding:=by ext k;simp [← ny k]
   rw [vL,Finset.card_map]
  rw [bo,card_empty,zero_mul];exact Nat.zero_le _
lemma pU {d p:ℕ} (hd:5≤d) (hp:p.Prime) (q0:p≠2):
  ∃ (M:ℕ) (A:Fin M->Matrix (Fin d) (Fin d) ℤ),0<M∧
   (∀ i,ak (p^2) (A i))∧
   ∀ w:Fin d->ℤ,w≠0→
    (∀ i,(-2:ℤ)≤(eb p ((A i)ᵀ *ᵥ w):ℤ)-(eb p w:ℤ)-2∧
       (eb p ((A i)ᵀ *ᵥ w):ℤ)-(eb p w:ℤ)-2≤2)∧
    (∑ i:Fin M,(((eb p ((A i)ᵀ *ᵥ w):ℤ)-(eb p w:ℤ)-2:ℤ):ℝ))≤
     -(1/(d:ℝ))*(M:ℝ):=by
 obtain ⟨a,b,c,e,h4⟩:=Nat.sum_four_squares (p^2-1)
 let eh:Fin d->ℤ:=fun i=>
  if i.val=0 then 1
  else if i.val=1 then (a:ℤ)
  else if i.val=2 then (b:ℤ)
  else if i.val=3 then (c:ℤ)
  else if i.val=4 then (e:ℤ)
  else 0
 have qd:eh ⟨0,by omega⟩=1:=by simp [eh]
 have cD:eh ⬝ᵥ eh=(p:ℤ)^2:=by
  let F5:Finset (Fin d):=
   {⟨0,by omega⟩,⟨1,by omega⟩,⟨2,by omega⟩,⟨3,by omega⟩,⟨4,by omega⟩}
  have eE:∑ i:Fin d,eh i*eh i=∑ i∈F5,eh i*eh i:=by
   symm;refine Finset.sum_subset (subset_univ F5) fun i _ hi=> ?_
   have O7:5≤ i.val:=by
    by_contra bw;push Not at bw;apply hi;rcases i with ⟨v,hv⟩
    interval_cases v<;>simp [F5]
   have hz:eh i=0:=by dsimp [eh];split_ifs<;>omega
   simp [hz]
  change ∑ i:Fin d,eh i*eh i=(p:ℤ)^2;rw [eE];have NL:∑ i∈F5,eh i*eh i=1+(a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2+(e:ℤ)^2:=by
   simp only [F5,Finset.sum_insert,Finset.sum_singleton,Finset.mem_insert,
    Finset.mem_singleton,Fin.mk.injEq,Nat.reduceEqDiff,or_self,not_false_eq_true,eh]
   norm_num;ring
  rw [NL];have sY:1≤p^2:=by have:=hp.two_le;nlinarith
  have WY:(a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2+(e:ℤ)^2=(p:ℤ)^2-1:=by
   have O5:a^2+b^2+c^2+e^2+1=p^2:=by omega
   have QU:((a^2+b^2+c^2+e^2+1:ℕ):ℤ)=((p^2:ℕ):ℤ):=by
    exact_mod_cast O5
   push_cast at QU;linarith
  linarith
 let ez:Finset (Fin d):=univ.filter fun i:Fin d=>¬ (p:ℤ)∣eh i
 have GW:ez.card≤5:=by
  let F5:Finset (Fin d):=
   {⟨0,by omega⟩,⟨1,by omega⟩,⟨2,by omega⟩,⟨3,by omega⟩,⟨4,by omega⟩}
  have eE:ez⊆F5:=by
   intro i hi;have zj:=(mem_filter.mp hi).2;have O7:i.val<5:=by
    by_contra Ag;have hz:eh i=0:=by dsimp [eh];split_ifs<;>omega
    exact zj (hz▸dvd_zero _)
   rcases i with ⟨v,hv⟩
   interval_cases v<;>simp [F5]
  have T6:F5.card≤5:=by
   refine (Finset.card_insert_le _ _).trans ?_;have:=Finset.card_insert_le (⟨1,by omega⟩:Fin d) {⟨2,by omega⟩,⟨3,by omega⟩,⟨4,by omega⟩};have:=Finset.card_insert_le (⟨2,by omega⟩:Fin d) {⟨3,by omega⟩,⟨4,by omega⟩};have:=Finset.card_insert_le (⟨3,by omega⟩:Fin d) {⟨4,by omega⟩};simp only [card_singleton] at *;omega
  exact (Finset.card_le_card eE).trans T6
 have Lj:(⟨0,by omega⟩:Fin d)∈ez:=by
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩;simp only [eh,↓reduceIte];intro uI;exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp uI)
 have GX:2≤ez.card:=by
  by_contra bw;have ra:ez.card≤1:=by omega
  have tI:ez={⟨0,by omega⟩}:=by
   have eE:({⟨0,by omega⟩}:Finset (Fin d))⊆ez:=Finset.singleton_subset_iff.mpr Lj;exact (Finset.eq_of_subset_of_card_le eE (by simp;omega)).symm
  have Dy:∀ i:Fin d,i≠⟨0,by omega⟩->(p:ℤ)∣eh i:=by
   intro i hi;by_contra zj;have D4:i∈ez:=mem_filter.mpr ⟨mem_univ i,zj⟩;rw [tI,mem_singleton] at D4;exact hi D4
  have GY:(p:ℤ)∣∑ i∈univ.erase ⟨0,by omega⟩,eh i*eh i:=
   Finset.dvd_sum fun i hi=>dvd_mul_of_dvd_left (Dy i (mem_erase.mp hi).1) _
  have iD:(p:ℤ)^2=1+∑ i∈univ.erase ⟨0,by omega⟩,eh i*eh i:=by
   rw [← cD];change ∑ i:Fin d,eh i*eh i=_;rw [← Finset.add_sum_erase univ (fun i=>eh i*eh i) (mem_univ ⟨0,by omega⟩)];simp [eh]
  have E1:(p:ℤ)∣(p:ℤ)^2:=dvd_pow_self _ (by decide);have GZ:(p:ℤ)∣1:=by
   have:=dvd_sub E1 GY;rwa [iD,add_sub_cancel_right] at this
  exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp GZ)
 let ι:=Equiv.Perm (Fin d)×(Fin d->Bool)
 let M:=Fintype.card ι
 have hM:0<M:=Fintype.card_pos
 let eqv:ι≃Fin M:=Fintype.equivFin ι
 let eZ:ι->Matrix (Fin d) (Fin d) ℤ:=fun q=>eY ((p:ℤ)^2) (ej eh q.1 q.2)
 let A:Fin M->Matrix (Fin d) (Fin d) ℤ:=fun i=>eZ (eqv.symm i)
 have q7:∀ q:ι,ak (p^2) (eZ q):=fun q=>by
  have A1:ej eh q.1 q.2 ⬝ᵥ ej eh q.1 q.2=((p^2:ℕ):ℤ):=by
   rw [bY,cD];push_cast;rfl
  exact_mod_cast f3 A1
 refine ⟨M,A,hM,fun i=>q7 (eqv.symm i),fun w hw=> ?_⟩
 obtain ⟨w₀,Dz,kx,h9⟩:=iU hp hw
 have c4:∀ q:ι,
   (eb p ((eZ q)ᵀ *ᵥ w):ℤ)-(eb p w:ℤ)-2=
    (eb p ((eZ q)ᵀ *ᵥ w₀):ℤ)-2:=by
  intro q
  have hmul:(eZ q)ᵀ *ᵥ w=((p:ℤ)^eb p w)•((eZ q)ᵀ *ᵥ w₀):=by
   calc
    (eZ q)ᵀ *ᵥ w=(eZ q)ᵀ *ᵥ (((p:ℤ)^eb p w)•w₀):=congrArg ((eZ q)ᵀ *ᵥ ·) Dz
    _=((p:ℤ)^eb p w)•((eZ q)ᵀ *ᵥ w₀):=Matrix.mulVec_smul _ _ _
  have h7:(eZ q)ᵀ *ᵥ w₀ ≠0:=(q7 q).aA (pow_pos hp.pos 2) h9
  rw [hmul,fy hp h7]
  push_cast;ring
 have lK:∀ q:ι,
   (-2:ℤ)≤(eb p ((eZ q)ᵀ *ᵥ w₀):ℤ)-2∧
   (eb p ((eZ q)ᵀ *ᵥ w₀):ℤ)-2≤2:=by
  intro q
  have hle:=jD hp (q7 q) kx
  omega
 refine ⟨fun i=>by rw [c4 (eqv.symm i)];exact lK (eqv.symm i), ?_⟩
 have yS:
   (∑ i:Fin M,(((eb p ((A i)ᵀ *ᵥ w):ℤ)-(eb p w:ℤ)-2:ℤ):ℝ))=
   ∑ q:ι,(((eb p ((eZ q)ᵀ *ᵥ w₀):ℤ)-2:ℤ):ℝ):=by
  symm
  refine Fintype.sum_equiv eqv _ _ fun q=> ?_
  simp only [A,Equiv.symm_apply_apply]
  rw [c4 q]
 rw [yS]
 have nW:¬ (p:ℤ)∣2:=by
  intro h2;have:p∣2:=Int.natCast_dvd_natCast.mp h2;have hle:=Nat.le_of_dvd (by decide) this;have:=hp.two_le;omega
 let kN:Finset (Fin d):=univ.filter fun i:Fin d=>¬ (p:ℤ)∣w₀ i
 have q6:kN.Nonempty:=by
  by_contra h;rw [Finset.not_nonempty_iff_eq_empty] at h;apply kx;intro i;by_contra hi;have:i∈kN:=mem_filter.mpr ⟨mem_univ i,hi⟩;rw [h] at this;exact notMem_empty i this
 obtain ⟨i₀,ig⟩:=q6
 have q5:¬ (p:ℤ)∣w₀ i₀ :=(mem_filter.mp ig).2
 let ki:Finset ι:=univ.filter fun q:ι=>eb p ((eZ q)ᵀ *ᵥ w₀)=0
 have yT:ez.card*M≤2*d*ki.card:=by
  have tJ:ki.card=
    ∑ σ:Equiv.Perm (Fin d),
     ((univ:Finset (Fin d->Bool)).filter fun ε=>eb p ((eZ (σ,ε))ᵀ *ᵥ w₀)=0).card:=by
   simp only [ki,Finset.card_filter]
   exact Fintype.sum_prod_type _
  have DA:M=Fintype.card (Equiv.Perm (Fin d))*Fintype.card (Fin d->Bool):=
   Fintype.card_prod _ _
  have Jp:((univ:Finset (Equiv.Perm (Fin d))).filter fun σ=>σ i₀ ∈ez).card*
    Fintype.card (Fin d->Bool)≤2*ki.card:=by
   rw [tJ,Finset.mul_sum]
   calc
    ((univ:Finset (Equiv.Perm (Fin d))).filter fun σ=>σ i₀ ∈ez).card*
      Fintype.card (Fin d->Bool)
      =∑ T7∈(univ:Finset (Equiv.Perm (Fin d))).filter (fun σ=>σ i₀ ∈ez),
        Fintype.card (Fin d->Bool):=by rw [Finset.sum_const,smul_eq_mul]
    _≤∑ σ∈(univ:Finset (Equiv.Perm (Fin d))).filter (fun σ=>σ i₀ ∈ez),
       2*((univ:Finset (Fin d->Bool)).filter fun ε=>
        eb p ((eZ (σ,ε))ᵀ *ᵥ w₀)=0).card:=
     Finset.sum_le_sum fun σ hσ=>
      BM hp nW eh w₀ cD h9 i₀ q5 σ (mem_filter.mp (mem_filter.mp hσ).2).2
    _≤∑ σ:Equiv.Perm (Fin d),
       2*((univ:Finset (Fin d->Bool)).filter fun ε=>
        eb p ((eZ (σ,ε))ᵀ *ᵥ w₀)=0).card:=
     Finset.sum_le_univ_sum_of_nonneg fun _=>Nat.zero_le _
  have gw:=pE ez i₀;rw [DA];nlinarith
 let n4:Finset ι:=univ.filter fun q:ι=>3≤eb p ((eZ q)ᵀ *ᵥ w₀)
 have Jq:n4.card*(2^(ez.card-1)*d.choose ez.card)≤M:=
  Dt hd hp q0 nW eh w₀ cD qd kx h9 ez kN
   (fun i=>by simp [ez]) (fun i=>by simp [kN]) ⟨i₀,ig⟩
 have Ew:∀ q:ι,
   (((eb p ((eZ q)ᵀ *ᵥ w₀):ℤ)-2:ℤ):ℝ)≤
    (if q∈ki then (-2:ℝ) else 0)+(if q∈n4 then (2:ℝ) else 0):=by
  intro q
  have hb:=lK q
  by_cases h0:eb p ((eZ q)ᵀ *ᵥ w₀)=0
  ·have gx:q∈ki:=mem_filter.mpr ⟨mem_univ q,h0⟩
   have lL:q∉n4:=fun hc=>by have:=(mem_filter.mp hc).2;omega
   rw [if_pos gx,if_neg lL,h0];norm_num
  ·by_cases h3:3≤eb p ((eZ q)ᵀ *ᵥ w₀)
   ·have gx:q∉ki:=fun hc=>h0 (mem_filter.mp hc).2
    have lL:q∈n4:=mem_filter.mpr ⟨mem_univ q,h3⟩;rw [if_neg gx,if_pos lL];have:((eb p ((eZ q)ᵀ *ᵥ w₀):ℤ)-2:ℤ)≤2:=hb.2;have:(((eb p ((eZ q)ᵀ *ᵥ w₀):ℤ)-2:ℤ):ℝ)≤2:=by exact_mod_cast this
    linarith
   ·have gx:q∉ki:=fun hc=>h0 (mem_filter.mp hc).2
    have lL:q∉n4:=fun hc=>h3 (mem_filter.mp hc).2
    rw [if_neg gx,if_neg lL];have:((eb p ((eZ q)ᵀ *ᵥ w₀):ℤ)-2:ℤ)≤0:=by omega
    have:(((eb p ((eZ q)ᵀ *ᵥ w₀):ℤ)-2:ℤ):ℝ)≤0:=by exact_mod_cast this
    linarith
 have yU:
   (∑ q:ι,(((eb p ((eZ q)ᵀ *ᵥ w₀):ℤ)-2:ℤ):ℝ))≤
    -2*(ki.card:ℝ)+2*(n4.card:ℝ):=by
  calc
   (∑ q:ι,(((eb p ((eZ q)ᵀ *ᵥ w₀):ℤ)-2:ℤ):ℝ))
     ≤∑ q:ι,((if q∈ki then (-2:ℝ) else 0)+(if q∈n4 then (2:ℝ) else 0)):=
    Finset.sum_le_sum fun q _=>Ew q
   _=-2*(ki.card:ℝ)+2*(n4.card:ℝ):=by
    rw [Finset.sum_add_distrib];simp only [Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul];ring
 have fk:(0:ℝ)<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
 have Lk:(ez.card:ℝ)*(M:ℝ)/(d:ℝ)≤2*(ki.card:ℝ):=by
  rw [div_le_iff₀ fk];have h:((ez.card*M:ℕ):ℝ)≤((2*d*ki.card:ℕ):ℝ):=by exact_mod_cast yT
  push_cast at h;linarith
 have NM:d≤(ez.card-1)*2^(ez.card-2)*d.choose ez.card:=
  yJ hd GX GW
 have T8:2*(n4.card:ℝ)≤((ez.card:ℝ)-1)*(M:ℝ)/(d:ℝ):=by
  rw [le_div_iff₀ fk];have hpow:2^(ez.card-1)=2*2^(ez.card-2):=by
   rw [← pow_succ'];congr 1;omega
  have h1:(n4.card:ℝ)*(2*((2^(ez.card-2):ℕ):ℝ)*(d.choose ez.card:ℝ))≤(M:ℝ):=by
   have h:((n4.card*(2^(ez.card-1)*d.choose ez.card):ℕ):ℝ)≤(M:ℝ):=
    Nat.cast_le.mpr Jq
   rw [hpow] at h;push_cast at h ⊢;linarith
  have h2:(d:ℝ)≤((ez.card-1:ℕ):ℝ)*((2^(ez.card-2):ℕ):ℝ)*
    (d.choose ez.card:ℝ):=by exact_mod_cast NM
  have T9:((ez.card-1:ℕ):ℝ)=(ez.card:ℝ)-1:=by
   have:1≤ez.card:=by omega
   simpa using Nat.cast_sub (R:=ℝ) this
  rw [T9] at h2;have Jr:(0:ℝ)≤2*(n4.card:ℝ):=
   mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  have RT:(0:ℝ)<((2^(ez.card-2):ℕ):ℝ)*(d.choose ez.card:ℝ):=by
   have Vm:0<d.choose ez.card:=Nat.choose_pos (by omega);positivity
  nlinarith [mul_le_mul_of_nonneg_left h2 Jr]
 have A4:-2*(ki.card:ℝ)+2*(n4.card:ℝ)≤-(1/(d:ℝ))*(M:ℝ):=by
  have:-((ez.card:ℝ)*(M:ℝ)/(d:ℝ))+((ez.card:ℝ)-1)*(M:ℝ)/(d:ℝ)=
    -(1/(d:ℝ))*(M:ℝ):=by ring
  linarith
 exact yU.trans A4
lemma BN {d:ℕ} (eh w₀ :Fin d->ℤ) (n7:eh ⬝ᵥ eh=32) (h9:w₀ ≠0)
  (i₀ :Fin d) (q5:¬ (2:ℤ)∣w₀ i₀)
  (σ:Equiv.Perm (Fin d)) (hσ:¬ (2:ℤ)∣eh (σ i₀)):
  Fintype.card (Fin d->Bool)≤
   2*((univ:Finset (Fin d->Bool)).filter fun ε=>
    eb 2 ((eS (ej eh σ ε))ᵀ *ᵥ w₀)≤1).card:=by
 have hp:Nat.Prime 2:=Nat.prime_two
 apply jE _ i₀
 intro ε
 let ε' :=Function.update ε i₀ (!ε i₀)
 have rN:¬ (4:ℤ)∣(ej eh σ ε ⬝ᵥ w₀)∨¬ (4:ℤ)∣(ej eh σ ε' ⬝ᵥ w₀):=by
  by_contra mS;push Not at mS;have gE:(4:ℤ)∣(ej eh σ ε ⬝ᵥ w₀)-(ej eh σ ε' ⬝ᵥ w₀):=
   dvd_sub mS.1 mS.2
  have iG:(ej eh σ ε ⬝ᵥ w₀)-(ej eh σ ε' ⬝ᵥ w₀)=
    (if ε i₀ then (2:ℤ) else-2)*eh (σ i₀)*w₀ i₀ :=by
   simp only [dotProduct,<-Finset.sum_sub_distrib]
   rw [Finset.sum_eq_single i₀]
   ·simp only [ej,ε',Function.update_self]
    cases ε i₀ <;>simp<;>ring
   ·intro j _ Lf
    simp only [ej,ε',Function.update_of_ne Lf];ring
   ·intro hi;exact absurd (mem_univ i₀) hi
  rw [iG] at gE;have E3:¬ (2:ℤ)∣eh (σ i₀)*w₀ i₀ :=by
   intro h2;rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h2 with h1 | wz
   ·exact hσ h1
   ·exact q5 wz
  apply E3;obtain ⟨t,ht⟩:=gE;cases hε:ε i₀ <;>rw [hε] at ht
  ·simp only [Bool.false_eq_true,↓reduceIte] at ht
   exact ⟨-t,by linarith⟩
  ·simp only [↓reduceIte] at ht
   exact ⟨t,by linarith⟩
 have xF:∀ δ₀ :Fin d->Bool,¬ (4:ℤ)∣(ej eh σ δ₀ ⬝ᵥ w₀)→
   eb 2 ((eS (ej eh σ δ₀))ᵀ *ᵥ w₀)≤1:=by
  intro δ₀ yL
  have n3:ak 16 (eS (ej eh σ δ₀)):=
   f4 (by rw [bY,n7])
  have h7:(eS (ej eh σ δ₀))ᵀ *ᵥ w₀ ≠0:=
   n3.aA (by decide) h9
  by_contra pB
  have h2:2≤eb 2 ((eS (ej eh σ δ₀))ᵀ *ᵥ w₀):=by omega
  have Ll:=(kc hp h7).mpr h2 i₀
  have hval:((eS (ej eh σ δ₀))ᵀ *ᵥ w₀) i₀ =
    16*w₀ i₀ -(ej eh σ δ₀ ⬝ᵥ w₀)*ej eh σ δ₀ i₀ :=by
   rw [b9]
   simp only [eS,Matrix.sub_mulVec,Matrix.smul_mulVec,
    Matrix.one_mulVec,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,bD]
  rw [hval] at Ll
  have Js:(4:ℤ)∣16*w₀ i₀ :=⟨4*w₀ i₀,by ring⟩
  have E5:(4:ℤ)∣(ej eh σ δ₀ ⬝ᵥ w₀)*ej eh σ δ₀ i₀ :=by
   have:=dvd_sub Js (by norm_num at Ll;exact Ll);simpa using this
  have mT:¬ (2:ℤ)∣ej eh σ δ₀ i₀ :=by
   dsimp [ej];cases δ₀ i₀ <;>simpa using hσ
  have NN:IsCoprime (4:ℤ) (ej eh σ δ₀ i₀):=by
   have E9:IsCoprime (2:ℤ) (ej eh σ δ₀ i₀):=
    (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr mT
   have Fa:IsCoprime ((2:ℤ)^2) (ej eh σ δ₀ i₀):=E9.pow_left;simpa [show (2:ℤ)^2=4 by norm_num] using Fa
  exact yL (NN.dvd_of_dvd_mul_right E5)
 rcases rN with h1 | h2
 ·exact Or.inl (xF ε h1)
 ·exact Or.inr (xF ε' h2)
lemma iX {d:ℕ} (hd:5≤d)
  (eh w₀ :Fin d->ℤ) (n7:eh ⬝ᵥ eh=32) (qe:eh ⟨2,by omega⟩=1)
  (kx:¬ eT (2:ℤ) w₀) (h9:w₀ ≠0)
  (qN:ℕ) (Ua:1≤qN) (σ:Equiv.Perm (Fin d)) (ε:Fin d->Bool)
  (hv:4+qN≤eb 2 ((eS (ej eh σ ε))ᵀ *ᵥ w₀)):
  ∃ lam:ℤ,¬ (2:ℤ)∣lam∧∀ k,(2:ℤ)^qN∣w₀ k-lam*ej eh σ ε k:=by
 have hp:Nat.Prime 2:=Nat.prime_two
 have n3:ak 16 (eS (ej eh σ ε)):=
  f4 (by rw [bY,n7])
 have h7:(eS (ej eh σ ε))ᵀ *ᵥ w₀ ≠0:=
  n3.aA (by decide) h9
 have O8:=(kc hp h7).mpr hv
 have hval:∀ k,((eS (ej eh σ ε))ᵀ *ᵥ w₀) k=
   16*w₀ k-(ej eh σ ε ⬝ᵥ w₀)*ej eh σ ε k:=fun k=>by
  rw [b9]
  simp only [eS,Matrix.sub_mulVec,Matrix.smul_mulVec,
   Matrix.one_mulVec,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,bD]
 let k2:Fin d:=σ.symm ⟨2,by omega⟩
 have QV:ej eh σ ε k2=1∨ej eh σ ε k2=-1:=by
  simp only [ej,k2,Equiv.apply_symm_apply,qe];cases ε k2<;>simp
 have G0:(16:ℤ)∣(ej eh σ ε ⬝ᵥ w₀):=by
  have h1:(16:ℤ)∣((eS (ej eh σ ε))ᵀ *ᵥ w₀) k2:=
   dvd_trans (show (16:ℤ)∣(2:ℤ)^(4+qN) by
    rw [pow_add];exact ⟨(2:ℤ)^qN,by norm_num⟩) (O8 k2)
  rw [hval k2] at h1;have h2:=dvd_sub (dvd_mul_right (16:ℤ) (w₀ k2)) h1;have h3:(16:ℤ)∣(ej eh σ ε ⬝ᵥ w₀)*ej eh σ ε k2:=by simpa using h2
  rcases QV with hu | hu<;>simpa [hu] using h3
 obtain ⟨lam,yM⟩:=G0
 have qk:∀ k,(2:ℤ)^qN∣w₀ k-lam*ej eh σ ε k:=by
  intro k;obtain ⟨t,ht⟩:= O8 k;rw [hval k,yM] at ht;refine ⟨t, ?_⟩;have rJ:(16:ℤ)*(w₀ k-lam*ej eh σ ε k)=(16:ℤ)*((2:ℤ)^qN*t):=by
   have Ub:((2:ℕ):ℤ)^(4+qN)=16*(2:ℤ)^qN:=by
    push_cast;rw [pow_add];norm_num
   rw [Ub] at ht;linarith
  exact mul_left_cancel₀ (by norm_num:(16:ℤ)≠0) rJ
 have f5:¬ (2:ℤ)∣lam:=by
  intro Uc;apply kx;intro k;have h1:(2:ℤ)∣w₀ k-lam*ej eh σ ε k:=
   dvd_trans (dvd_pow_self _ (by omega)) (qk k)
  have h2:(2:ℤ)∣lam*ej eh σ ε k:=dvd_mul_of_dvd_left Uc _;have:=dvd_add h1 h2;simpa using this
 exact ⟨lam,f5,qk⟩
lemma BO {d:ℕ} (hd:5≤d)
  (eh w₀ :Fin d->ℤ) (n7:eh ⬝ᵥ eh=32) (qe:eh ⟨2,by omega⟩=1)
  (kx:¬ eT (2:ℤ) w₀) (h9:w₀ ≠0)
  (ez kN:Finset (Fin d)) (nG:ez.card=4)
  (om:∀ i,i∈ez↔¬ (2:ℤ)∣eh i)
  (yN:∀ i,i∈kN↔¬ (2:ℤ)∣w₀ i)
  (q6:kN.Nonempty):
  ((univ:Finset (Equiv.Perm (Fin d)×(Fin d->Bool))).filter fun q=>
   5≤eb 2 ((eS (ej eh q.1 q.2))ᵀ *ᵥ w₀)).card*d.choose 4≤
   Fintype.card (Equiv.Perm (Fin d)×(Fin d->Bool))∧
  ((univ:Finset (Equiv.Perm (Fin d)×(Fin d->Bool))).filter fun q=>
   6≤eb 2 ((eS (ej eh q.1 q.2))ᵀ *ᵥ w₀)).card*(8*d.choose 4)≤
   Fintype.card (Equiv.Perm (Fin d)×(Fin d->Bool)):=by
 have hp:Nat.Prime 2:=Nat.prime_two
 have qo:∀ σ ε,5≤eb 2 ((eS (ej eh σ ε))ᵀ *ᵥ w₀)→
   ∀ k,σ k∈ez↔k∈kN:=by
  intro σ ε h5 k
  obtain ⟨lam,f5,qk⟩:=iX hd eh w₀ n7 qe kx h9 1 le_rfl σ ε h5
  rw [om,yN]
  have O9:(2:ℤ)∣w₀ k-lam*ej eh σ ε k:=by simpa using qk k
  constructor
  ·intro mT GS
   have h1:(2:ℤ)∣lam*ej eh σ ε k:=by
    have eE:=dvd_sub GS O9;have heq:w₀ k-(w₀ k-lam*ej eh σ ε k)=lam*ej eh σ ε k:=by ring
    exact heq▸eE
   have A2:¬ (2:ℤ)∣ej eh σ ε k:=by
    dsimp [ej];cases ε k<;>simpa using mT
   rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h1 with xq | wz
   ·exact f5 xq
   ·exact A2 wz
  ·intro Du GU
   have Dv:(2:ℤ)∣ej eh σ ε k:=by dsimp [ej];exact dvd_mul_of_dvd_right GU _
   have h1:=dvd_add O9 (dvd_mul_of_dvd_right Dv lam);have heq:(w₀ k-lam*ej eh σ ε k)+lam*ej eh σ ε k=w₀ k:=by ring
   exact Du (heq▸h1)
 constructor
 ·by_cases bz:kN.card=4
  ·have Fb:
     ((univ:Finset (Equiv.Perm (Fin d)×(Fin d->Bool))).filter fun q=>
      5≤eb 2 ((eS (ej eh q.1 q.2))ᵀ *ᵥ w₀))⊆
     ((univ:Finset (Equiv.Perm (Fin d))).filter fun σ=>∀ k,σ k∈ez↔k∈kN)×ˢ
      (univ:Finset (Fin d->Bool)):=by
    intro ⟨σ,ε⟩ hq
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,qo σ ε (mem_filter.mp hq).2⟩,
     mem_univ _⟩
   have hle:=Finset.card_le_card Fb;rw [Finset.card_product,Finset.card_univ] at hle;have gw:=bV ez kN (by rw [nG,bz]);rw [nG] at gw;rw [Fintype.card_prod]
   calc
    ((univ:Finset (Equiv.Perm (Fin d)×(Fin d->Bool))).filter fun q=>
      5≤eb 2 ((eS (ej eh q.1 q.2))ᵀ *ᵥ w₀)).card*d.choose 4
      ≤(((univ:Finset (Equiv.Perm (Fin d))).filter fun σ=>∀ k,σ k∈ez↔k∈kN).card*
        Fintype.card (Fin d->Bool))*d.choose 4:=Nat.mul_le_mul_right _ hle
    _=(((univ:Finset (Equiv.Perm (Fin d))).filter fun σ=>∀ k,σ k∈ez↔k∈kN).card*
        d.choose 4)*Fintype.card (Fin d->Bool):=by ring
    _=Fintype.card (Equiv.Perm (Fin d))*Fintype.card (Fin d->Bool):=by rw [gw]
  ·have bo:
     ((univ:Finset (Equiv.Perm (Fin d)×(Fin d->Bool))).filter fun q=>
      5≤eb 2 ((eS (ej eh q.1 q.2))ᵀ *ᵥ w₀))=∅:=by
    ext ⟨σ,ε⟩
    simp only [mem_filter,mem_univ,true_and,notMem_empty,iff_false]
    intro h5
    apply bz
    have ny:=qo σ ε h5
    have vL:kN=ez.map σ.symm.toEmbedding:=by ext k;simp [← ny k]
    rw [vL,Finset.card_map,nG]
   rw [bo,card_empty,zero_mul];exact Nat.zero_le _
 ·by_cases bz:kN.card=4
  ·have yO:∀ σ:Equiv.Perm (Fin d),
     ((univ:Finset (Fin d->Bool)).filter fun ε=>
      6≤eb 2 ((eS (ej eh σ ε))ᵀ *ᵥ w₀)).card*8≤
      if (∀ k,σ k∈ez↔k∈kN) then Fintype.card (Fin d->Bool) else 0:=by
    intro σ
    by_cases ny:∀ k,σ k∈ez↔k∈kN
    ·rw [if_pos ny]
     have h8:8=2^(kN.card-1):=by rw [bz];norm_num
     rw [h8];refine jF kN q6 _ fun k₀ sE ε₁ ε₂ vH vI iV k hk=> ?_
     obtain ⟨kF,mU,vJ⟩:=
      iX hd eh w₀ n7 qe kx h9 2 (by decide) σ ε₁ vH
     obtain ⟨bG,-,vK⟩:=
      iX hd eh w₀ n7 qe kx h9 2 (by decide) σ ε₂ vI
     have Lm:(4:ℤ)∣(kF-bG)*ej eh σ ε₁ k₀ :=by
      have h1:(4:ℤ)∣w₀ k₀ -kF*ej eh σ ε₁ k₀ :=by
       simpa [show (2:ℤ)^2=4 by norm_num] using vJ k₀
      have h2:(4:ℤ)∣w₀ k₀ -bG*ej eh σ ε₂ k₀ :=by
       simpa [show (2:ℤ)^2=4 by norm_num] using vK k₀
      have Dw:ej eh σ ε₁ k₀ =ej eh σ ε₂ k₀ :=by simp [ej,iV]
      rw [← Dw] at h2;have eE:=dvd_sub h2 h1;have heq:(w₀ k₀ -bG*ej eh σ ε₁ k₀)-(w₀ k₀ -kF*ej eh σ ε₁ k₀)=
        (kF-bG)*ej eh σ ε₁ k₀ :=by ring
      exact heq▸eE
     have BP:¬ (2:ℤ)∣ej eh σ ε₁ k₀ :=by
      have yP:¬ (2:ℤ)∣eh (σ k₀):=(om _).mp ((ny k₀).mpr sE);dsimp [ej];cases ε₁ k₀ <;>simpa using yP
     have Jt:IsCoprime (4:ℤ) (ej eh σ ε₁ k₀):=by
      have E9:IsCoprime (2:ℤ) (ej eh σ ε₁ k₀):=
       (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr BP
      have Fa:IsCoprime ((2:ℤ)^2) (ej eh σ ε₁ k₀):=E9.pow_left;simpa [show (2:ℤ)^2=4 by norm_num] using Fa
     have yQ:(4:ℤ)∣kF-bG:=Jt.dvd_of_dvd_mul_right Lm;have Ud:(4:ℤ)∣kF*(ej eh σ ε₁ k-ej eh σ ε₂ k):=by
      have h1:(4:ℤ)∣w₀ k-kF*ej eh σ ε₁ k:=by
       simpa [show (2:ℤ)^2=4 by norm_num] using vJ k
      have h2:(4:ℤ)∣w₀ k-bG*ej eh σ ε₂ k:=by
       simpa [show (2:ℤ)^2=4 by norm_num] using vK k
      have h3:(4:ℤ)∣(kF-bG)*ej eh σ ε₂ k:=dvd_mul_of_dvd_left yQ _;have h4:=dvd_sub (dvd_sub h2 h1) h3;have heq:((w₀ k-bG*ej eh σ ε₂ k)-(w₀ k-kF*ej eh σ ε₁ k))-
        (kF-bG)*ej eh σ ε₂ k=
        kF*(ej eh σ ε₁ k-ej eh σ ε₂ k):=by ring
      exact heq▸h4
     have Ju:IsCoprime (4:ℤ) kF:=by
      have E9:IsCoprime (2:ℤ) kF:=
       (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr mU
      have Fa:IsCoprime ((2:ℤ)^2) kF:=E9.pow_left;simpa [show (2:ℤ)^2=4 by norm_num] using Fa
     have f6:(4:ℤ)∣ej eh σ ε₁ k-ej eh σ ε₂ k:=
      Ju.dvd_of_dvd_mul_left Ud
     by_contra rO;have A3:¬ (2:ℤ)∣eh (σ k):=(om _).mp ((ny k).mpr hk);have rQ:ej eh σ ε₁ k-ej eh σ ε₂ k=2*eh (σ k)∨
       ej eh σ ε₁ k-ej eh σ ε₂ k=-(2*eh (σ k)):=by
      dsimp [ej]
      cases h1:ε₁ k<;>cases h2:ε₂ k
      ·exact absurd (h1.trans h2.symm) rO
      ·right;simp;ring
      ·left;simp;ring
      ·exact absurd (h1.trans h2.symm) rO
     have Ue:(4:ℤ)∣2*eh (σ k):=by
      rcases rQ with he | he
      ·rwa [he] at f6
      ·rw [he,dvd_neg] at f6;exact f6
     obtain ⟨t,ht⟩:=Ue;exact A3 ⟨t,by linarith⟩
    ·rw [if_neg ny]
     have bo:((univ:Finset (Fin d->Bool)).filter fun ε=>
       6≤eb 2 ((eS (ej eh σ ε))ᵀ *ᵥ w₀))=∅:=by
      ext ε
      simp only [mem_filter,mem_univ,true_and,notMem_empty,iff_false]
      intro h6
      exact ny (qo σ ε (by omega))
     rw [bo,card_empty,zero_mul]
   have Fc:
     ((univ:Finset (Equiv.Perm (Fin d)×(Fin d->Bool))).filter fun q=>
      6≤eb 2 ((eS (ej eh q.1 q.2))ᵀ *ᵥ w₀)).card=
     ∑ σ:Equiv.Perm (Fin d),
      ((univ:Finset (Fin d->Bool)).filter fun ε=>
       6≤eb 2 ((eS (ej eh σ ε))ᵀ *ᵥ w₀)).card:=by
    simp only [Finset.card_filter,Fintype.sum_prod_type]
   have yR:
     ((univ:Finset (Equiv.Perm (Fin d)×(Fin d->Bool))).filter fun q=>
      6≤eb 2 ((eS (ej eh q.1 q.2))ᵀ *ᵥ w₀)).card*8≤
     ((univ:Finset (Equiv.Perm (Fin d))).filter fun σ=>∀ k,σ k∈ez↔k∈kN).card*
      Fintype.card (Fin d->Bool):=by
    rw [Fc,Finset.sum_mul]
    calc
     (∑ σ:Equiv.Perm (Fin d),
       ((univ:Finset (Fin d->Bool)).filter fun ε=>
        6≤eb 2 ((eS (ej eh σ ε))ᵀ *ᵥ w₀)).card*8)
       ≤∑ σ:Equiv.Perm (Fin d),
         if (∀ k,σ k∈ez↔k∈kN) then Fintype.card (Fin d->Bool) else 0:=
      Finset.sum_le_sum fun σ _=>yO σ
     _=((univ:Finset (Equiv.Perm (Fin d))).filter fun σ=>∀ k,σ k∈ez↔k∈kN).card*
        Fintype.card (Fin d->Bool):=by
      rw [Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,smul_eq_mul]
   have gw:=bV ez kN (by rw [nG,bz]);rw [nG] at gw;rw [Fintype.card_prod]
   calc
    ((univ:Finset (Equiv.Perm (Fin d)×(Fin d->Bool))).filter fun q=>
      6≤eb 2 ((eS (ej eh q.1 q.2))ᵀ *ᵥ w₀)).card*(8*d.choose 4)
      =(((univ:Finset (Equiv.Perm (Fin d)×(Fin d->Bool))).filter fun q=>
        6≤eb 2 ((eS (ej eh q.1 q.2))ᵀ *ᵥ w₀)).card*8)*d.choose 4:=by ring
    _≤(((univ:Finset (Equiv.Perm (Fin d))).filter fun σ=>∀ k,σ k∈ez↔k∈kN).card*
       Fintype.card (Fin d->Bool))*d.choose 4:=Nat.mul_le_mul_right _ yR
    _=(((univ:Finset (Equiv.Perm (Fin d))).filter fun σ=>∀ k,σ k∈ez↔k∈kN).card*
       d.choose 4)*Fintype.card (Fin d->Bool):=by ring
    _=Fintype.card (Equiv.Perm (Fin d))*Fintype.card (Fin d->Bool):=by rw [gw]
  ·have bo:
     ((univ:Finset (Equiv.Perm (Fin d)×(Fin d->Bool))).filter fun q=>
      6≤eb 2 ((eS (ej eh q.1 q.2))ᵀ *ᵥ w₀))=∅:=by
    ext ⟨σ,ε⟩
    simp only [mem_filter,mem_univ,true_and,notMem_empty,iff_false]
    intro h6
    apply bz
    have ny:=qo σ ε (by omega)
    have vL:kN=ez.map σ.symm.toEmbedding:=by ext k;simp [← ny k]
    rw [vL,Finset.card_map,nG]
   rw [bo,card_empty,zero_mul];exact Nat.zero_le _
lemma pV {d:ℕ} (hd:5≤d):
  ∃ (M:ℕ) (A:Fin M->Matrix (Fin d) (Fin d) ℤ),0<M∧
   (∀ i,ak (2^4) (A i))∧
   ∀ w:Fin d->ℤ,w≠0→
    (∀ i,(-4:ℤ)≤(eb 2 ((A i)ᵀ *ᵥ w):ℤ)-(eb 2 w:ℤ)-4∧
       (eb 2 ((A i)ᵀ *ᵥ w):ℤ)-(eb 2 w:ℤ)-4≤4)∧
    (∑ i:Fin M,(((eb 2 ((A i)ᵀ *ᵥ w):ℤ)-(eb 2 w:ℤ)-4:ℤ):ℝ))≤
     -(1/(d:ℝ))*(M:ℝ):=by
 have hp:Nat.Prime 2:=Nat.prime_two
 let eh:Fin d->ℤ:=fun i=>
  if i.val=0 then 5
  else if i.val=1 then 2
  else if i.val≤4 then 1
  else 0
 have qe:eh ⟨2,by omega⟩=1:=by simp [eh]
 have cD:eh ⬝ᵥ eh=32:=by
  let F5:Finset (Fin d):=
   {⟨0,by omega⟩,⟨1,by omega⟩,⟨2,by omega⟩,⟨3,by omega⟩,⟨4,by omega⟩}
  have eE:∑ i:Fin d,eh i*eh i=∑ i∈F5,eh i*eh i:=by
   symm;refine Finset.sum_subset (subset_univ F5) fun i _ hi=> ?_
   have O7:5≤ i.val:=by
    by_contra bw;push Not at bw;apply hi;rcases i with ⟨v,hv⟩
    interval_cases v<;>simp [F5]
   have hz:eh i=0:=by dsimp [eh];split_ifs<;>omega
   simp [hz]
  change ∑ i:Fin d,eh i*eh i=32;rw [eE];simp only [F5,Finset.sum_insert,Finset.sum_singleton,Finset.mem_insert,
   Finset.mem_singleton,Fin.mk.injEq,Nat.reduceEqDiff,or_self,not_false_eq_true,eh]
  norm_num
 let ez:Finset (Fin d):=univ.filter fun i:Fin d=>¬ (2:ℤ)∣eh i
 have tI:ez={⟨0,by omega⟩,⟨2,by omega⟩,⟨3,by omega⟩,⟨4,by omega⟩}:=by
  ext ⟨v,hv⟩;simp only [ez,mem_filter,mem_univ,true_and,mem_insert,mem_singleton,Fin.mk.injEq,eh];by_cases WZ:v<5
  ·interval_cases v<;>norm_num
  ·have h1:v≠0:=by omega
   have h2:v≠1:=by omega
   have h3:¬ v≤4:=by omega
   simp [h1,h2,h3];omega
 have nG:ez.card=4:=by
  rw [tI];simp [Finset.card_insert_of_notMem]
 let ι:=Equiv.Perm (Fin d)×(Fin d->Bool)
 let M:=Fintype.card ι
 have hM:0<M:=Fintype.card_pos
 let eqv:ι≃Fin M:=Fintype.equivFin ι
 let eZ:ι->Matrix (Fin d) (Fin d) ℤ:=fun q=>eS (ej eh q.1 q.2)
 let A:Fin M->Matrix (Fin d) (Fin d) ℤ:=fun i=>eZ (eqv.symm i)
 have q7:∀ q:ι,ak (2^4) (eZ q):=fun q=>
  f4 (by rw [bY,cD])
 refine ⟨M,A,hM,fun i=>q7 (eqv.symm i),fun w hw=> ?_⟩
 obtain ⟨w₀,Dz,kx,h9⟩:=iU hp hw
 have c4:∀ q:ι,
   (eb 2 ((eZ q)ᵀ *ᵥ w):ℤ)-(eb 2 w:ℤ)-4=
    (eb 2 ((eZ q)ᵀ *ᵥ w₀):ℤ)-4:=by
  intro q
  have hmul:(eZ q)ᵀ *ᵥ w=(((2:ℕ):ℤ)^eb 2 w)•((eZ q)ᵀ *ᵥ w₀):=by
   calc
    (eZ q)ᵀ *ᵥ w=(eZ q)ᵀ *ᵥ ((((2:ℕ):ℤ)^eb 2 w)•w₀):=
     congrArg ((eZ q)ᵀ *ᵥ ·) Dz
    _=(((2:ℕ):ℤ)^eb 2 w)•((eZ q)ᵀ *ᵥ w₀):=Matrix.mulVec_smul _ _ _
  have h7:(eZ q)ᵀ *ᵥ w₀ ≠0:=(q7 q).aA (by decide) h9
  have Uf:=fy (p:=2) (c:=eb 2 w) hp h7
  rw [hmul,Uf]
  push_cast;ring
 have lK:∀ q:ι,
   (-4:ℤ)≤(eb 2 ((eZ q)ᵀ *ᵥ w₀):ℤ)-4∧
   (eb 2 ((eZ q)ᵀ *ᵥ w₀):ℤ)-4≤4:=by
  intro q
  have hle:=jD hp (q7 q) kx
  omega
 refine ⟨fun i=>by rw [c4 (eqv.symm i)];exact lK (eqv.symm i), ?_⟩
 have yS:
   (∑ i:Fin M,(((eb 2 ((A i)ᵀ *ᵥ w):ℤ)-(eb 2 w:ℤ)-4:ℤ):ℝ))=
   ∑ q:ι,(((eb 2 ((eZ q)ᵀ *ᵥ w₀):ℤ)-4:ℤ):ℝ):=by
  symm
  refine Fintype.sum_equiv eqv _ _ fun q=> ?_
  simp only [A,Equiv.symm_apply_apply]
  rw [c4 q]
 rw [yS]
 let kN:Finset (Fin d):=univ.filter fun i:Fin d=>¬ (2:ℤ)∣w₀ i
 have q6:kN.Nonempty:=by
  by_contra h;rw [Finset.not_nonempty_iff_eq_empty] at h;apply kx;intro i;by_contra hi;have:i∈kN:=mem_filter.mpr ⟨mem_univ i,hi⟩;rw [h] at this;exact notMem_empty i this
 obtain ⟨i₀,ig⟩:=q6
 have q5:¬ (2:ℤ)∣w₀ i₀ :=(mem_filter.mp ig).2
 let ki:Finset ι:=univ.filter fun q:ι=>eb 2 ((eZ q)ᵀ *ᵥ w₀)≤1
 have yT:4*M≤2*d*ki.card:=by
  have tJ:ki.card=
    ∑ σ:Equiv.Perm (Fin d),
     ((univ:Finset (Fin d->Bool)).filter fun ε=>eb 2 ((eZ (σ,ε))ᵀ *ᵥ w₀)≤1).card:=by
   simp only [ki,Finset.card_filter]
   exact Fintype.sum_prod_type _
  have DA:M=Fintype.card (Equiv.Perm (Fin d))*Fintype.card (Fin d->Bool):=
   Fintype.card_prod _ _
  have Jp:((univ:Finset (Equiv.Perm (Fin d))).filter fun σ=>σ i₀ ∈ez).card*
    Fintype.card (Fin d->Bool)≤2*ki.card:=by
   rw [tJ,Finset.mul_sum]
   calc
    ((univ:Finset (Equiv.Perm (Fin d))).filter fun σ=>σ i₀ ∈ez).card*
      Fintype.card (Fin d->Bool)
      =∑ T7∈(univ:Finset (Equiv.Perm (Fin d))).filter (fun σ=>σ i₀ ∈ez),
        Fintype.card (Fin d->Bool):=by rw [Finset.sum_const,smul_eq_mul]
    _≤∑ σ∈(univ:Finset (Equiv.Perm (Fin d))).filter (fun σ=>σ i₀ ∈ez),
       2*((univ:Finset (Fin d->Bool)).filter fun ε=>
        eb 2 ((eZ (σ,ε))ᵀ *ᵥ w₀)≤1).card:=
     Finset.sum_le_sum fun σ hσ=>
      BN eh w₀ cD h9 i₀ q5 σ (mem_filter.mp (mem_filter.mp hσ).2).2
    _≤∑ σ:Equiv.Perm (Fin d),
       2*((univ:Finset (Fin d->Bool)).filter fun ε=>
        eb 2 ((eZ (σ,ε))ᵀ *ᵥ w₀)≤1).card:=
     Finset.sum_le_univ_sum_of_nonneg fun _=>Nat.zero_le _
  have gw:=pE ez i₀;rw [nG] at gw;rw [DA];nlinarith
 let qf:Finset ι:=univ.filter fun q:ι=>5≤eb 2 ((eZ q)ᵀ *ᵥ w₀)
 let qg:Finset ι:=univ.filter fun q:ι=>6≤eb 2 ((eZ q)ᵀ *ᵥ w₀)
 obtain ⟨G1,G3⟩:=BO hd eh w₀ cD qe kx h9 ez kN
  nG (fun i=>by simp [ez]) (fun i=>by simp [kN]) ⟨i₀,ig⟩
 have Ew:∀ q:ι,
   (((eb 2 ((eZ q)ᵀ *ᵥ w₀):ℤ)-4:ℤ):ℝ)≤
    (if q∈ki then (-3:ℝ) else 0)+
    (if q∈qf then (1:ℝ) else 0)+
    (if q∈qg then (3:ℝ) else 0):=by
  intro q
  have hb:=lK q
  by_cases h1:eb 2 ((eZ q)ᵀ *ᵥ w₀)≤1
  ·have gx:q∈ki:=mem_filter.mpr ⟨mem_univ q,h1⟩
   have lL:q∉qf:=fun hc=>by have:=(mem_filter.mp hc).2;omega
   have t9:q∉qg:=fun hc=>by have:=(mem_filter.mp hc).2;omega
   rw [if_pos gx,if_neg lL,if_neg t9];have:((eb 2 ((eZ q)ᵀ *ᵥ w₀):ℤ)-4:ℤ)≤-3:=by omega
   have:(((eb 2 ((eZ q)ᵀ *ᵥ w₀):ℤ)-4:ℤ):ℝ)≤-3:=by exact_mod_cast this
   linarith
  ·by_cases h6:6≤eb 2 ((eZ q)ᵀ *ᵥ w₀)
   ·have gx:q∉ki:=fun hc=>h1 (mem_filter.mp hc).2
    have lL:q∈qf:=mem_filter.mpr ⟨mem_univ q,by omega⟩;have t9:q∈qg:=mem_filter.mpr ⟨mem_univ q,h6⟩;rw [if_neg gx,if_pos lL,if_pos t9];have:((eb 2 ((eZ q)ᵀ *ᵥ w₀):ℤ)-4:ℤ)≤4:=hb.2;have:(((eb 2 ((eZ q)ᵀ *ᵥ w₀):ℤ)-4:ℤ):ℝ)≤4:=by exact_mod_cast this
    linarith
   ·by_cases h5:5≤eb 2 ((eZ q)ᵀ *ᵥ w₀)
    ·have gx:q∉ki:=fun hc=>h1 (mem_filter.mp hc).2
     have lL:q∈qf:=mem_filter.mpr ⟨mem_univ q,h5⟩;have t9:q∉qg:=fun hc=>h6 (mem_filter.mp hc).2
     rw [if_neg gx,if_pos lL,if_neg t9];have:((eb 2 ((eZ q)ᵀ *ᵥ w₀):ℤ)-4:ℤ)≤1:=by omega
     have:(((eb 2 ((eZ q)ᵀ *ᵥ w₀):ℤ)-4:ℤ):ℝ)≤1:=by exact_mod_cast this
     linarith
    ·have gx:q∉ki:=fun hc=>h1 (mem_filter.mp hc).2
     have lL:q∉qf:=fun hc=>h5 (mem_filter.mp hc).2
     have t9:q∉qg:=fun hc=>h6 (mem_filter.mp hc).2
     rw [if_neg gx,if_neg lL,if_neg t9];have:((eb 2 ((eZ q)ᵀ *ᵥ w₀):ℤ)-4:ℤ)≤0:=by omega
     have:(((eb 2 ((eZ q)ᵀ *ᵥ w₀):ℤ)-4:ℤ):ℝ)≤0:=by exact_mod_cast this
     linarith
 have yU:
   (∑ q:ι,(((eb 2 ((eZ q)ᵀ *ᵥ w₀):ℤ)-4:ℤ):ℝ))≤
    -3*(ki.card:ℝ)+(qf.card:ℝ)+3*(qg.card:ℝ):=by
  calc
   (∑ q:ι,(((eb 2 ((eZ q)ᵀ *ᵥ w₀):ℤ)-4:ℤ):ℝ))
     ≤∑ q:ι,((if q∈ki then (-3:ℝ) else 0)+
       (if q∈qf then (1:ℝ) else 0)+(if q∈qg then (3:ℝ) else 0)):=
    Finset.sum_le_sum fun q _=>Ew q
   _=-3*(ki.card:ℝ)+(qf.card:ℝ)+3*(qg.card:ℝ):=by
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib];simp only [Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul];ring
 have fk:(0:ℝ)<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
 have Wk:(d:ℝ)≤(d.choose 4:ℝ):=by exact_mod_cast yK hd
 have Lk:6*((M:ℝ)/(d:ℝ))≤3*(ki.card:ℝ):=by
  rw [← mul_div_assoc,div_le_iff₀ fk];have h:((4*M:ℕ):ℝ)≤((2*d*ki.card:ℕ):ℝ):=by exact_mod_cast yT
  push_cast at h;linarith
 have Fd:qf.card*d.choose 4≤M:=G1
 have Fe:qg.card*(8*d.choose 4)≤M:=G3
 have RU:(qf.card:ℝ)≤(M:ℝ)/(d:ℝ):=by
  rw [le_div_iff₀ fk];have h:((qf.card*d.choose 4:ℕ):ℝ)≤(M:ℝ):=Nat.cast_le.mpr Fd;push_cast at h;nlinarith [Nat.cast_nonneg (α:=ℝ) qf.card]
 have RV:3*(qg.card:ℝ)≤(M:ℝ)/(d:ℝ):=by
  rw [le_div_iff₀ fk];have h:((qg.card*(8*d.choose 4):ℕ):ℝ)≤(M:ℝ):=Nat.cast_le.mpr Fe;push_cast at h;nlinarith [Nat.cast_nonneg (α:=ℝ) qg.card]
 have A4:-3*(ki.card:ℝ)+(qf.card:ℝ)+3*(qg.card:ℝ)≤
   -(1/(d:ℝ))*(M:ℝ):=by
  have Wl:(0:ℝ)≤(M:ℝ)/(d:ℝ):=by positivity
  have tu:-(1/(d:ℝ))*(M:ℝ)=-((M:ℝ)/(d:ℝ)):=by ring
  rw [tu]
  linarith
 exact yU.trans A4
lemma BQ {x:ℝ} (hx: |x| ≤1):Real.exp x≤1+x+x^2:=by
 have hb:=Real.exp_bound hx (n:=2) (by decide);have hsum:(∑ m∈Finset.range 2,x^m/(m.factorial:ℝ))=1+x:=by
  simp [Finset.sum_range_succ]
 rw [hsum] at hb;have h1:=(abs_le.mp hb).2;have nZ: |x| ^2=x^2:=sq_abs x
 rw [nZ] at h1;norm_num [Nat.factorial] at h1;nlinarith [sq_nonneg x]
def wF (T M:ℕ):(Fin (T+1)->Fin M)≃Fin M×(Fin T->Fin M) where
 toFun f:=(f 0,fun j=>f j.succ)
 invFun pr:=Fin.cons pr.1 pr.2
 left_inv f:=by
  funext k;refine Fin.cases ?_ (fun j=> ?_) k
  ·simp
  ·simp
 right_inv pr:=by
  rcases pr with ⟨i,g⟩
  ext
  ·simp
  ·simp
def BR {T t:ℕ} (ht:t≤T) (M:ℕ):
  (Fin T->Fin M)≃(Fin t->Fin M)×(Fin (T-t)->Fin M) where
 toFun f:=(fun j=>f ⟨j.val,by omega⟩,fun j=>f ⟨t+j.val,by omega⟩)
 invFun pr k:=
  if hk:k.val<t then pr.1 ⟨k.val,hk⟩
  else pr.2 ⟨k.val-t,by omega⟩
 left_inv f:=by
  funext ⟨k,hk⟩;by_cases bw:k<t
  ·simp [bw]
  ·simp only [dif_neg bw]
   congr 1;apply Fin.ext;change t+(k-t)=k;omega
 right_inv pr:=by
  rcases pr with ⟨g,h⟩
  apply Prod.ext
  ·funext ⟨k,hk⟩
   simp [hk]
  ·funext ⟨k,hk⟩
   have hnot:¬ (t+k<t):=by omega
   simp only [dif_neg hnot];congr 1;apply Fin.ext;change t+k-t=k;omega
def oN {d M:ℕ} (A:Fin M->Matrix (Fin d) (Fin d) ℤ):
  ∀ T:ℕ,(Fin T->Fin M)->Matrix (Fin d) (Fin d) ℤ
 | 0,_=>1
 | T+1,f=>A (f 0)* oN A T (fun j=>f j.succ)
lemma qG {d p s M:ℕ} {A:Fin M->Matrix (Fin d) (Fin d) ℤ}
  (hA:∀ i,ak (p^s) (A i)):
  ∀ T:ℕ,∀ f:Fin T->Fin M,ak (p^(s*T)) (oN A T f)
 | 0,_=>by simpa [oN] using lJ
 | T+1,f=>by
  have h1:=hA (f 0);have h2:=qG hA T (fun j=>f j.succ);have hmul:=h1.mul h2;have qY:p^s*p^(s*T)=p^(s*(T+1)):=by
   rw [← pow_add];congr 1;ring
  rwa [qY] at hmul
def ey {d M:ℕ} (A:Fin M->Matrix (Fin d) (Fin d) ℤ)
  (w:Fin d->ℤ) (T:ℕ) (f:Fin T->Fin M):Fin d->ℤ:=
 (oN A T f)ᵀ *ᵥ w
lemma rR {d M:ℕ} (A:Fin M->Matrix (Fin d) (Fin d) ℤ)
  (w:Fin d->ℤ) (f:Fin 0->Fin M):ey A w 0 f=w:=by
 simp [ey,oN]
lemma rS {d M:ℕ} (A:Fin M->Matrix (Fin d) (Fin d) ℤ)
  (w:Fin d->ℤ) (T:ℕ) (f:Fin (T+1)->Fin M):
  ey A w (T+1) f=ey A ((A (f 0))ᵀ *ᵥ w) T (fun j=>f j.succ):=by
 simp only [ey,oN,Matrix.transpose_mul,Matrix.mulVec_mulVec]
lemma Ff {d p s M:ℕ} (hp:p.Prime)
  {A:Fin M->Matrix (Fin d) (Fin d) ℤ}
  (hA:∀ i,ak (p^s) (A i))
  {lam ρ:ℝ} (k1:0≤ρ)
  (nS:∀ w:Fin d->ℤ,w≠0→
   ∑ i:Fin M,Real.exp (lam*(((eb p ((A i)ᵀ *ᵥ w):ℤ)-(eb p w:ℤ)-(s:ℤ):ℤ):ℝ))≤
    ρ*(M:ℝ)):
  ∀ T:ℕ,∀ w:Fin d->ℤ,w≠0->∀ K:ℤ,
   ∑ f:Fin T->Fin M,
    Real.exp (lam*(((eb p (ey A w T f):ℤ)-(s:ℤ)*(T:ℤ)-K:ℤ):ℝ))≤
    (ρ*(M:ℝ))^T*Real.exp (lam*(((eb p w:ℤ)-K:ℤ):ℝ)):=by
 intro T
 induction T with
 | zero=>
  intro w _ K
  rw [Fintype.sum_unique]
  simp [rR]
 | succ T ih=>
  intro w hw K
  have iD:
    (∑ f:Fin (T+1)->Fin M,
     Real.exp (lam*(((eb p (ey A w (T+1) f):ℤ)-(s:ℤ)*((T+1:ℕ):ℤ)-K:ℤ):ℝ)))=
    ∑ i:Fin M,∑ g:Fin T->Fin M,
     Real.exp (lam*(((eb p (ey A ((A i)ᵀ *ᵥ w) T g):ℤ)-(s:ℤ)*(T:ℤ)-(K+(s:ℤ)):ℤ):ℝ)):=by
   have h1:=Fintype.sum_equiv (wF T M)
    (fun f:Fin (T+1)->Fin M=>
     Real.exp (lam*(((eb p (ey A w (T+1) f):ℤ)-(s:ℤ)*((T+1:ℕ):ℤ)-K:ℤ):ℝ)))
    (fun pr:Fin M×(Fin T->Fin M)=>
     Real.exp (lam*(((eb p (ey A ((A pr.1)ᵀ *ᵥ w) T pr.2):ℤ)-(s:ℤ)*(T:ℤ)-(K+(s:ℤ)):ℤ):ℝ)))
    (fun f=>by
     simp only [wF,Equiv.coe_fn_mk,rS];congr 2;push_cast;ring)
   rw [h1,Fintype.sum_prod_type]
  rw [iD]
  have h1:∀ i:Fin M,
    (∑ g:Fin T->Fin M,
     Real.exp (lam*(((eb p (ey A ((A i)ᵀ *ᵥ w) T g):ℤ)-(s:ℤ)*(T:ℤ)-(K+(s:ℤ)):ℤ):ℝ)))≤
    (ρ*(M:ℝ))^T*Real.exp (lam*(((eb p ((A i)ᵀ *ᵥ w):ℤ)-(K+(s:ℤ)):ℤ):ℝ)):=
   fun i=>ih ((A i)ᵀ *ᵥ w) ((hA i).aA (pow_pos hp.pos s) hw) (K+(s:ℤ))
  calc
   (∑ i:Fin M,∑ g:Fin T->Fin M,
     Real.exp (lam*(((eb p (ey A ((A i)ᵀ *ᵥ w) T g):ℤ)-(s:ℤ)*(T:ℤ)-(K+(s:ℤ)):ℤ):ℝ)))
     ≤∑ i:Fin M,(ρ*(M:ℝ))^T*
       Real.exp (lam*(((eb p ((A i)ᵀ *ᵥ w):ℤ)-(K+(s:ℤ)):ℤ):ℝ)):=
    Finset.sum_le_sum fun i _=>h1 i
   _=(ρ*(M:ℝ))^T*Real.exp (lam*(((eb p w:ℤ)-K:ℤ):ℝ))*
     ∑ i:Fin M,
      Real.exp (lam*(((eb p ((A i)ᵀ *ᵥ w):ℤ)-(eb p w:ℤ)-(s:ℤ):ℤ):ℝ)):=by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _=> ?_
    rw [mul_assoc,<-Real.exp_add]
    congr 2
    push_cast;ring
   _≤(ρ*(M:ℝ))^T*Real.exp (lam*(((eb p w:ℤ)-K:ℤ):ℝ))*(ρ*(M:ℝ)):=by
    have qX:0≤(ρ*(M:ℝ))^T*Real.exp (lam*(((eb p w:ℤ)-K:ℤ):ℝ)):=by
     positivity
    exact mul_le_mul_of_nonneg_left (nS w hw) qX
   _=(ρ*(M:ℝ))^(T+1)*Real.exp (lam*(((eb p w:ℤ)-K:ℤ):ℝ)):=by
    rw [pow_succ];ring
def dJ {d p s M a:ℕ} (A:Fin M->Matrix (Fin d) (Fin d) ℤ)
  (T:ℕ) (w:Fin d->ℤ) (K:ℤ):ℝ:=
 ∑ f:Fin T->Fin M,∑ t:Fin T,
  if K≤(eb p (ey A w t.val (fun j=>f ⟨j.val,by omega⟩)):ℤ)-(s:ℤ)*(t.val:ℤ)∧
   (eb p (ey A w t.val (fun j=>f ⟨j.val,by omega⟩)):ℤ)-(s:ℤ)*(t.val:ℤ)<K+(a:ℤ)
  then (1:ℝ) else 0
lemma A5 {d p s M a:ℕ} (hp:p.Prime)
  {A:Fin M->Matrix (Fin d) (Fin d) ℤ}
  (hA:∀ i,ak (p^s) (A i))
  {lam ρ:ℝ} (yM:0<lam) (DC:0≤ρ) (Ln:ρ<1)
  (nS:∀ w:Fin d->ℤ,w≠0→
   ∑ i:Fin M,Real.exp (lam*(((eb p ((A i)ᵀ *ᵥ w):ℤ)-(eb p w:ℤ)-(s:ℤ):ℤ):ℝ))≤
    ρ*(M:ℝ)):
  ∀ T:ℕ,∀ w:Fin d->ℤ,w≠0->∀ K:ℤ,
   dJ (p:=p) (s:=s) (a:=a) A T w K≤
    (Real.exp (lam*(a:ℝ))/(1-ρ))*(M:ℝ)^T:=by
 let C₀ :ℝ:=Real.exp (lam*(a:ℝ))/(1-ρ)
 have Lq:0<1-ρ:=by linarith
 have G4:0≤C₀ :=div_nonneg (Real.exp_pos _).le Lq.le
 intro T
 induction T with
 | zero=>
  intro w _ K
  simp only [dJ,Fin.sum_univ_zero,Finset.sum_const_zero,pow_zero,mul_one]
  exact G4
 | succ T ih=>
  intro w hw K
  by_cases H4:K+(a:ℤ)≤(eb p w:ℤ)
  ·have iD:dJ (p:=p) (s:=s) (a:=a) A (T+1) w K=
     ∑ i:Fin M,dJ (p:=p) (s:=s) (a:=a) A T ((A i)ᵀ *ᵥ w) (K+(s:ℤ)):=by
    unfold dJ
    have Lo:∀ f:Fin (T+1)->Fin M,
      (∑ t:Fin (T+1),
       if K≤(eb p (ey A w t.val (fun j=>f ⟨j.val,by omega⟩)):ℤ)-(s:ℤ)*(t.val:ℤ)∧
          (eb p (ey A w t.val (fun j=>f ⟨j.val,by omega⟩)):ℤ)-(s:ℤ)*(t.val:ℤ)<K+(a:ℤ)
       then (1:ℝ) else 0)=
      ∑ t:Fin T,
       if K+(s:ℤ)≤(eb p (ey A ((A (f 0))ᵀ *ᵥ w) t.val (fun j=>f ⟨j.val+1,by omega⟩)):ℤ)-(s:ℤ)*(t.val:ℤ)∧
          (eb p (ey A ((A (f 0))ᵀ *ᵥ w) t.val (fun j=>f ⟨j.val+1,by omega⟩)):ℤ)-(s:ℤ)*(t.val:ℤ)<K+(s:ℤ)+(a:ℤ)
       then (1:ℝ) else 0:=by
     intro f
     rw [Fin.sum_univ_succ]
     have NO:
       (if K≤(eb p (ey A w 0 (fun j=>f ⟨j.val,by omega⟩)):ℤ)-(s:ℤ)*((0:ℕ):ℤ)∧
           (eb p (ey A w 0 (fun j=>f ⟨j.val,by omega⟩)):ℤ)-(s:ℤ)*((0:ℕ):ℤ)<K+(a:ℤ)
        then (1:ℝ) else 0)=0:=by
      rw [rR]
      exact if_neg (fun hc=>by omega)
     change (if K≤(eb p (ey A w 0 (fun j=>f ⟨j.val,by omega⟩)):ℤ)-(s:ℤ)*((0:ℕ):ℤ)∧
              (eb p (ey A w 0 (fun j=>f ⟨j.val,by omega⟩)):ℤ)-(s:ℤ)*((0:ℕ):ℤ)<K+(a:ℤ)
           then (1:ℝ) else 0)+_=_
     rw [NO,zero_add]
     refine Finset.sum_congr rfl fun t _=> ?_
     have G5:
       ey A w t.succ.val (fun j=>f ⟨j.val,by omega⟩)=
       ey A ((A (f 0))ᵀ *ᵥ w) t.val (fun j=>f ⟨j.val+1,by omega⟩):=by
      change ey A w (t.val+1) (fun j=>f ⟨j.val,by omega⟩)=_
      rw [rS]
      rfl
     rw [G5]
     have QW:
       (K≤(eb p (ey A ((A (f 0))ᵀ *ᵥ w) t.val (fun j=>f ⟨j.val+1,by omega⟩)):ℤ)-(s:ℤ)*(t.succ.val:ℤ)∧
        (eb p (ey A ((A (f 0))ᵀ *ᵥ w) t.val (fun j=>f ⟨j.val+1,by omega⟩)):ℤ)-(s:ℤ)*(t.succ.val:ℤ)<K+(a:ℤ))↔
       (K+(s:ℤ)≤(eb p (ey A ((A (f 0))ᵀ *ᵥ w) t.val (fun j=>f ⟨j.val+1,by omega⟩)):ℤ)-(s:ℤ)*(t.val:ℤ)∧
        (eb p (ey A ((A (f 0))ᵀ *ᵥ w) t.val (fun j=>f ⟨j.val+1,by omega⟩)):ℤ)-(s:ℤ)*(t.val:ℤ)<K+(s:ℤ)+(a:ℤ)):=by
      have Ug:(t.succ.val:ℤ)=(t.val:ℤ)+1:=by simp
      rw [Ug];constructor<;>intro ⟨h1,h2⟩<;>constructor<;>linarith
     simp only [QW]
    simp_rw [Lo]
    have Gr:=Fintype.sum_equiv (wF T M)
     (fun f:Fin (T+1)->Fin M=>
      ∑ t:Fin T,
       if K+(s:ℤ)≤(eb p (ey A ((A (f 0))ᵀ *ᵥ w) t.val (fun j=>f ⟨j.val+1,by omega⟩)):ℤ)-(s:ℤ)*(t.val:ℤ)∧
          (eb p (ey A ((A (f 0))ᵀ *ᵥ w) t.val (fun j=>f ⟨j.val+1,by omega⟩)):ℤ)-(s:ℤ)*(t.val:ℤ)<K+(s:ℤ)+(a:ℤ)
       then (1:ℝ) else 0)
     (fun pr:Fin M×(Fin T->Fin M)=>
      ∑ t:Fin T,
       if K+(s:ℤ)≤(eb p (ey A ((A pr.1)ᵀ *ᵥ w) t.val (fun j=>pr.2 ⟨j.val,by omega⟩)):ℤ)-(s:ℤ)*(t.val:ℤ)∧
          (eb p (ey A ((A pr.1)ᵀ *ᵥ w) t.val (fun j=>pr.2 ⟨j.val,by omega⟩)):ℤ)-(s:ℤ)*(t.val:ℤ)<K+(s:ℤ)+(a:ℤ)
       then (1:ℝ) else 0)
     (fun _=>rfl)
    rw [Gr,Fintype.sum_prod_type]
   rw [iD]
   calc
    (∑ i:Fin M,dJ (p:=p) (s:=s) (a:=a) A T ((A i)ᵀ *ᵥ w) (K+(s:ℤ)))
      ≤∑ _i:Fin M,C₀ *(M:ℝ)^T:=
     Finset.sum_le_sum fun i _=>
      ih ((A i)ᵀ *ᵥ w) ((hA i).aA (pow_pos hp.pos s) hw) (K+(s:ℤ))
    _=C₀ *(M:ℝ)^(T+1):=by
     rw [Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,pow_succ];ring
  ·have HB:(eb p w:ℤ)-K≤(a:ℤ):=by omega
   unfold dJ;rw [Finset.sum_comm];have mx:∀ t:Fin (T+1),
     (∑ f:Fin (T+1)->Fin M,
      if K≤(eb p (ey A w t.val (fun j=>f ⟨j.val,by omega⟩)):ℤ)-(s:ℤ)*(t.val:ℤ)∧
        (eb p (ey A w t.val (fun j=>f ⟨j.val,by omega⟩)):ℤ)-(s:ℤ)*(t.val:ℤ)<K+(a:ℤ)
      then (1:ℝ) else 0)≤
     Real.exp (lam*(a:ℝ))*ρ^t.val*(M:ℝ)^(T+1):=by
    intro t
    have NQ:
      (∑ f:Fin (T+1)->Fin M,
       if K≤(eb p (ey A w t.val (fun j=>f ⟨j.val,by omega⟩)):ℤ)-(s:ℤ)*(t.val:ℤ)∧
          (eb p (ey A w t.val (fun j=>f ⟨j.val,by omega⟩)):ℤ)-(s:ℤ)*(t.val:ℤ)<K+(a:ℤ)
       then (1:ℝ) else 0)=
      (M:ℝ)^(T+1-t.val)*
       ∑ g:Fin t.val->Fin M,
         if K≤(eb p (ey A w t.val g):ℤ)-(s:ℤ)*(t.val:ℤ)∧
            (eb p (ey A w t.val g):ℤ)-(s:ℤ)*(t.val:ℤ)<K+(a:ℤ)
         then (1:ℝ) else 0:=by
     have h1:=Fintype.sum_equiv (BR (show t.val≤T+1 by omega) M)
      (fun f:Fin (T+1)->Fin M=>
       if K≤(eb p (ey A w t.val (fun j=>f ⟨j.val,by omega⟩)):ℤ)-(s:ℤ)*(t.val:ℤ)∧
          (eb p (ey A w t.val (fun j=>f ⟨j.val,by omega⟩)):ℤ)-(s:ℤ)*(t.val:ℤ)<K+(a:ℤ)
       then (1:ℝ) else 0)
      (fun pr:(Fin t.val->Fin M)×(Fin (T+1-t.val)->Fin M)=>
       if K≤(eb p (ey A w t.val pr.1):ℤ)-(s:ℤ)*(t.val:ℤ)∧
          (eb p (ey A w t.val pr.1):ℤ)-(s:ℤ)*(t.val:ℤ)<K+(a:ℤ)
       then (1:ℝ) else 0)
      (fun _=>rfl)
     rw [h1,Fintype.sum_prod_type]
     have hconst:∀ g:Fin t.val->Fin M,
       (∑ _h:Fin (T+1-t.val)->Fin M,
         if K≤(eb p (ey A w t.val g):ℤ)-(s:ℤ)*(t.val:ℤ)∧
            (eb p (ey A w t.val g):ℤ)-(s:ℤ)*(t.val:ℤ)<K+(a:ℤ)
         then (1:ℝ) else 0)=
       (M:ℝ)^(T+1-t.val)*
         (if K≤(eb p (ey A w t.val g):ℤ)-(s:ℤ)*(t.val:ℤ)∧
             (eb p (ey A w t.val g):ℤ)-(s:ℤ)*(t.val:ℤ)<K+(a:ℤ)
          then (1:ℝ) else 0):=fun g=>by
      rw [Finset.sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
       nsmul_eq_mul,Nat.cast_pow]
     simp_rw [hconst,<-Finset.mul_sum]
    rw [NQ]
    have Jv:
      (∑ g:Fin t.val->Fin M,
       if K≤(eb p (ey A w t.val g):ℤ)-(s:ℤ)*(t.val:ℤ)∧
          (eb p (ey A w t.val g):ℤ)-(s:ℤ)*(t.val:ℤ)<K+(a:ℤ)
       then (1:ℝ) else 0)≤
      ∑ g:Fin t.val->Fin M,
       Real.exp (lam*(((eb p (ey A w t.val g):ℤ)-(s:ℤ)*(t.val:ℤ)-K:ℤ):ℝ)):=by
     refine Finset.sum_le_sum fun g _=> ?_
     split_ifs with hc
     ·have qX:(0:ℝ)≤lam*(((eb p (ey A w t.val g):ℤ)-(s:ℤ)*(t.val:ℤ)-K:ℤ):ℝ):=by
       have Ag:(0:ℝ)≤(((eb p (ey A w t.val g):ℤ)-(s:ℤ)*(t.val:ℤ)-K:ℤ):ℝ):=by
         have:(0:ℤ)≤(eb p (ey A w t.val g):ℤ)-(s:ℤ)*(t.val:ℤ)-K:=by omega
         exact_mod_cast this
       exact mul_nonneg yM.le Ag
      exact Real.one_le_exp qX
     ·exact (Real.exp_pos _).le
    have QX:=Ff hp hA DC nS t.val w hw K
    have sx:Real.exp (lam*(((eb p w:ℤ)-K:ℤ):ℝ))≤
      Real.exp (lam*(a:ℝ)):=by
     apply Real.exp_le_exp.mpr
     have QY:(((eb p w:ℤ)-K:ℤ):ℝ)≤(a:ℝ):=by exact_mod_cast HB
     exact mul_le_mul_of_nonneg_left QY yM.le
    have NR:(M:ℝ)^(T+1-t.val)*(M:ℝ)^t.val=(M:ℝ)^(T+1):=by
     rw [← pow_add];congr 1;omega
    calc
     (M:ℝ)^(T+1-t.val)*
       (∑ g:Fin t.val->Fin M,
         if K≤(eb p (ey A w t.val g):ℤ)-(s:ℤ)*(t.val:ℤ)∧
            (eb p (ey A w t.val g):ℤ)-(s:ℤ)*(t.val:ℤ)<K+(a:ℤ)
         then (1:ℝ) else 0)
       ≤(M:ℝ)^(T+1-t.val)*
           ((ρ*(M:ℝ))^t.val*Real.exp (lam*(((eb p w:ℤ)-K:ℤ):ℝ))):=
      mul_le_mul_of_nonneg_left (Jv.trans QX) (by positivity)
     _≤(M:ℝ)^(T+1-t.val)*
           ((ρ*(M:ℝ))^t.val*Real.exp (lam*(a:ℝ))):=
      mul_le_mul_of_nonneg_left
       (mul_le_mul_of_nonneg_left sx (by positivity)) (by positivity)
     _=Real.exp (lam*(a:ℝ))*ρ^t.val*((M:ℝ)^(T+1-t.val)*(M:ℝ)^t.val):=by
      rw [mul_pow];ring
     _=Real.exp (lam*(a:ℝ))*ρ^t.val*(M:ℝ)^(T+1):=by rw [NR]
   have NS:(∑ t:Fin (T+1),ρ^t.val)≤1/(1-ρ):=by
    rw [le_div_iff₀ Lq];have QZ:(∑ t:Fin (T+1),ρ^t.val)=∑ k∈Finset.range (T+1),ρ^k:=
     Fin.sum_univ_eq_sum_range (fun k=>ρ^k) (T+1)
    rw [QZ,geom_sum_mul_neg];have qX:0≤ρ^(T+1):=pow_nonneg DC _;linarith
   calc
    (∑ t:Fin (T+1),∑ f:Fin (T+1)->Fin M,
      if K≤(eb p (ey A w t.val (fun j=>f ⟨j.val,by omega⟩)):ℤ)-(s:ℤ)*(t.val:ℤ)∧
        (eb p (ey A w t.val (fun j=>f ⟨j.val,by omega⟩)):ℤ)-(s:ℤ)*(t.val:ℤ)<K+(a:ℤ)
      then (1:ℝ) else 0)
      ≤∑ t:Fin (T+1),(Real.exp (lam*(a:ℝ))*ρ^t.val*(M:ℝ)^(T+1)):=
     Finset.sum_le_sum fun t _=>mx t
    _=Real.exp (lam*(a:ℝ))*(M:ℝ)^(T+1)*(∑ t:Fin (T+1),ρ^t.val):=by
     rw [Finset.mul_sum];refine Finset.sum_congr rfl fun t _=>by ring
    _≤Real.exp (lam*(a:ℝ))*(M:ℝ)^(T+1)*(1/(1-ρ)):=
     mul_le_mul_of_nonneg_left NS (by positivity)
    _=(Real.exp (lam*(a:ℝ))/(1-ρ))*(M:ℝ)^(T+1):=by ring
lemma mV {d p a:ℕ} (hd:5≤d) (hp:p.Prime) (ha:1≤a)
  {δ:ℝ} (kQ:0<δ):
  ∃ (L m:ℕ) (B:Fin m->Matrix (Fin d) (Fin d) ℤ),c6 (p^a) L m B δ:=by
 have Q0:∃ (s M:ℕ) (A:Fin M->Matrix (Fin d) (Fin d) ℤ),
   1≤ s∧0<M∧(∀ i,ak (p^s) (A i))∧
   ∀ w:Fin d->ℤ,w≠0→
    (∀ i,-(s:ℤ)≤(eb p ((A i)ᵀ *ᵥ w):ℤ)-(eb p w:ℤ)-(s:ℤ)∧
        (eb p ((A i)ᵀ *ᵥ w):ℤ)-(eb p w:ℤ)-(s:ℤ)≤(s:ℤ))∧
    (∑ i:Fin M,(((eb p ((A i)ᵀ *ᵥ w):ℤ)-(eb p w:ℤ)-(s:ℤ):ℤ):ℝ))≤
      -(1/(d:ℝ))*(M:ℝ):=by
  by_cases q0:p=2
  ·subst q0
   obtain ⟨M,A,hM,n3,rT⟩:=pV hd;exact ⟨4,M,A,by decide,hM,n3,rT⟩
  ·obtain ⟨M,A,hM,n3,rT⟩:=pU hd hp q0
   exact ⟨2,M,A,by decide,hM,n3,rT⟩
 obtain ⟨s,M,A,hs,hM,hA,rT⟩:=Q0
 let c:ℝ:=1/(d:ℝ)
 let lam:ℝ:=c/(2*(s:ℝ)^2)
 let ρ:ℝ:=1-c^2/(4*(s:ℝ)^2)
 have Uh:(5:ℝ)≤(d:ℝ):=by exact_mod_cast hd
 have Ui:(1:ℝ)≤(s:ℝ):=by exact_mod_cast hs
 have qu:0<c:=by dsimp [c];positivity
 have Uj:c≤1/5:=by
  dsimp [c];rw [div_le_div_iff₀ (by positivity) (by norm_num)];linarith
 have mW:0<lam:=by dsimp [lam];positivity
 have DC:0≤ρ:=by
  dsimp [ρ];have h1:c^2/(4*(s:ℝ)^2)≤1:=by
   rw [div_le_one (by positivity)];nlinarith
  linarith
 have Ln:ρ<1:=by
  dsimp [ρ];have:0<c^2/(4*(s:ℝ)^2):=by positivity
  linarith
 have nS:∀ w:Fin d->ℤ,w≠0→
   ∑ i:Fin M,Real.exp (lam*(((eb p ((A i)ᵀ *ᵥ w):ℤ)-(eb p w:ℤ)-(s:ℤ):ℤ):ℝ))≤
    ρ*(M:ℝ):=by
  intro w hw
  obtain ⟨hb,hsum⟩:=rT w hw
  have mx:∀ i:Fin M,
    Real.exp (lam*(((eb p ((A i)ᵀ *ᵥ w):ℤ)-(eb p w:ℤ)-(s:ℤ):ℤ):ℝ))≤
      1+lam*(((eb p ((A i)ᵀ *ᵥ w):ℤ)-(eb p w:ℤ)-(s:ℤ):ℤ):ℝ)+
      lam^2*(s:ℝ)^2:=by
   intro i
   let Δ:ℝ:=(((eb p ((A i)ᵀ *ᵥ w):ℤ)-(eb p w:ℤ)-(s:ℤ):ℤ):ℝ)
   have Pa: |Δ| ≤(s:ℝ):=by
    rw [abs_le];have h1:-(s:ℝ)≤Δ:=by dsimp only [Δ];exact_mod_cast (hb i).1
    have h2:Δ≤(s:ℝ):=by dsimp only [Δ];exact_mod_cast (hb i).2
    exact ⟨h1,h2⟩
   have Lr: |lam*Δ| ≤1:=by
    rw [abs_mul,abs_of_pos mW];have h1:lam* |Δ| ≤lam*(s:ℝ):=mul_le_mul_of_nonneg_left Pa mW.le
    have h2:lam*(s:ℝ)≤1:=by
      dsimp [lam];rw [div_mul_eq_mul_div,div_le_one (by positivity)];nlinarith
    exact h1.trans h2
   have hq:=BQ Lr
   have nZ:(lam*Δ)^2≤lam^2*(s:ℝ)^2:=by
    rw [mul_pow];have:Δ^2≤(s:ℝ)^2:=by nlinarith [abs_le.mp Pa]
    exact mul_le_mul_of_nonneg_left this (sq_nonneg lam)
   linarith
  calc
   (∑ i:Fin M,Real.exp (lam*(((eb p ((A i)ᵀ *ᵥ w):ℤ)-(eb p w:ℤ)-(s:ℤ):ℤ):ℝ)))
      ≤∑ i:Fin M,(1+lam*(((eb p ((A i)ᵀ *ᵥ w):ℤ)-(eb p w:ℤ)-(s:ℤ):ℤ):ℝ)+
        lam^2*(s:ℝ)^2):=Finset.sum_le_sum fun i _=>mx i
   _=(M:ℝ)+lam*(∑ i:Fin M,(((eb p ((A i)ᵀ *ᵥ w):ℤ)-(eb p w:ℤ)-(s:ℤ):ℤ):ℝ))+
      lam^2*(s:ℝ)^2*(M:ℝ):=by
    simp only [Finset.sum_add_distrib,Finset.sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,<-Finset.mul_sum]
    ring
   _≤(M:ℝ)+lam*(-c*(M:ℝ))+lam^2*(s:ℝ)^2*(M:ℝ):=by
    have h1:=mul_le_mul_of_nonneg_left hsum mW.le;have h2:-(1/(d:ℝ))*(M:ℝ)=-c*(M:ℝ):=rfl;linarith
   _=ρ*(M:ℝ):=by
    dsimp [ρ,lam];field_simp;ring
 let C₀ :ℝ:=Real.exp (lam*(a:ℝ))/(1-ρ)
 let T:ℕ:=Nat.ceil (C₀ /δ)+1
 have Lu:0<T:=Nat.succ_pos _
 have G6:C₀ ≤δ*(T:ℝ):=by
  have NU:C₀ /δ≤(Nat.ceil (C₀ /δ):ℝ):=Nat.le_ceil _;have NV:C₀ /δ≤(T:ℝ):=by
   have:(Nat.ceil (C₀ /δ):ℝ)≤(T:ℝ):=by exact_mod_cast Nat.le_succ _
   exact NU.trans this
  linarith [(div_le_iff₀ kQ).mp NV]
 let m:ℕ:=T*M^T
 have Lv:0< m:=Nat.mul_pos Lu (pow_pos hM T)
 let f7:=Fin T×(Fin T->Fin M)
 have Fh:Fintype.card f7=m:=by
  simp [f7,m,Fintype.card_prod,Fintype.card_fin]
 let DD:f7≃Fin m:=(Fintype.equivFin f7).trans (finCongr Fh)
 let wP:f7->Matrix (Fin d) (Fin d) ℤ:=fun ⟨t,f⟩=>
  ((p:ℤ)^(s*(T-t.val)))•oN A t.val (fun j=>f ⟨j.val,by omega⟩)
 let B:Fin m->Matrix (Fin d) (Fin d) ℤ:=fun i=>wP (DD.symm i)
 refine ⟨p^(s*T),m,B,pow_pos hp.pos _,Lv, ?_, ?_, ?_⟩
 ·intro r hr hd
  have Uk:r∣p:=hr.dvd_of_dvd_pow hd;have Q5:r=p:=(Nat.prime_dvd_prime_iff_eq hr hp).mp Uk;rw [Q5];exact dvd_pow_self p (by omega)
 ·intro i
  rcases Ul:DD.symm i with ⟨t,f⟩
  change ak (p^(s*T)) (wP (DD.symm i));rw [Ul];dsimp only [wP];have h1:=(qG hA t.val (fun j=>f ⟨j.val,by omega⟩)).smul (p^(s*(T-t.val)));have qY:p^(s*(T-t.val))*p^(s*t.val)=p^(s*T):=by
   rw [← pow_add,<-mul_add];congr 2;omega
  rw [qY] at h1;simpa only [Nat.cast_pow] using h1
 ·intro w hw
  have G7:∀ q:f7,
    (eT (((p^(s*T):ℕ):ℤ)^2) ((wP q)ᵀ *ᵥ w)∧
     ¬ eT (((p^a:ℕ):ℤ)*((p^(s*T):ℕ):ℤ)^2) ((wP q)ᵀ *ᵥ w))↔
    (((s*T:ℕ):ℤ)≤
      (eb p (ey A w q.1.val (fun j=>q.2 ⟨j.val,by omega⟩)):ℤ)-(s:ℤ)*(q.1.val:ℤ)∧
     (eb p (ey A w q.1.val (fun j=>q.2 ⟨j.val,by omega⟩)):ℤ)-(s:ℤ)*(q.1.val:ℤ)<
      ((s*T:ℕ):ℤ)+(a:ℤ)):=by
   rintro ⟨t,f⟩
   dsimp only [wP]
   have Q6:(((p:ℤ)^(s*(T-t.val)))•oN A t.val (fun j=>f ⟨j.val,by omega⟩))ᵀ *ᵥ w=
      ((p:ℤ)^(s*(T-t.val)))•ey A w t.val (fun j=>f ⟨j.val,by omega⟩):=by
    rw [Matrix.transpose_smul,Matrix.smul_mulVec];rfl
   rw [Q6]
   have A6:ey A w t.val (fun j=>f ⟨j.val,by omega⟩)≠0:=
    (qG hA t.val _).aA (pow_pos hp.pos _) hw
   have Fi:((p:ℤ)^(s*(T-t.val)))≠0:=
    pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.ne_zero)
   have A7:((p:ℤ)^(s*(T-t.val)))•ey A w t.val (fun j=>f ⟨j.val,by omega⟩)≠0:=by
    intro hz;apply A6;funext j;have hj:=congrFun hz j;simp only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hj;exact (mul_eq_zero.mp hj).resolve_left Fi
   have q0:(((p^a:ℕ):ℤ)*((p^(s*T):ℕ):ℤ)^2)=(p:ℤ)^(2*(s*T)+a):=by
    push_cast;rw [← pow_mul,<-pow_add];congr 1;ring
   have sY:(((p^(s*T):ℕ):ℤ)^2)=(p:ℤ)^(2*(s*T)):=by
    push_cast;rw [← pow_mul,mul_comm]
   rw [q0,sY,kc hp A7,kc hp A7,
    fy hp A6]
   have NW:t.val≤T:=t.isLt.le
   have Q7:s*(T-t.val)+s*t.val=s*T:=by
    rw [← mul_add,Nat.sub_add_cancel NW]
   push_cast
   omega
  have bz:((univ.filter fun i:Fin m=>
      eT (((p^(s*T):ℕ):ℤ)^2) ((B i)ᵀ *ᵥ w)∧
      ¬ eT (((p^a:ℕ):ℤ)*((p^(s*T):ℕ):ℤ)^2) ((B i)ᵀ *ᵥ w)).card:ℝ)=
    dJ (p:=p) (s:=s) (a:=a) A T w ((s*T:ℕ):ℤ):=by
   rw [← Finset.sum_boole]
   unfold dJ
   rw [Finset.sum_comm]
   have h1:=Fintype.sum_equiv DD
    (fun q:f7=>
      if ((s*T:ℕ):ℤ)≤
         (eb p (ey A w q.1.val (fun j=>q.2 ⟨j.val,by omega⟩)):ℤ)-(s:ℤ)*(q.1.val:ℤ)∧
       (eb p (ey A w q.1.val (fun j=>q.2 ⟨j.val,by omega⟩)):ℤ)-(s:ℤ)*(q.1.val:ℤ)<
         ((s*T:ℕ):ℤ)+(a:ℤ)
      then (1:ℝ) else 0)
    (fun i:Fin m=>
      if eT (((p^(s*T):ℕ):ℤ)^2) ((B i)ᵀ *ᵥ w)∧
       ¬ eT (((p^a:ℕ):ℤ)*((p^(s*T):ℕ):ℤ)^2) ((B i)ᵀ *ᵥ w)
      then (1:ℝ) else 0)
    (fun q=>by simp only [B,Equiv.symm_apply_apply,G7 q])
   rw [← h1,Fintype.sum_prod_type]
  rw [bz];have Q8:=A5 (p:=p) (s:=s) (a:=a) hp hA mW DC Ln nS T w hw ((s*T:ℕ):ℤ)
  calc
   dJ (p:=p) (s:=s) (a:=a) A T w ((s*T:ℕ):ℤ)
      ≤C₀ *(M:ℝ)^T:=Q8
   _≤(δ*(T:ℝ))*(M:ℝ)^T:=mul_le_mul_of_nonneg_right G6 (by positivity)
   _=δ*(m:ℝ):=by dsimp [m];push_cast;ring
end dA
lemma dn.Jw:OMA.ek.H1:=by
 intro d hd;dsimp only;intro q hq δ kQ;obtain ⟨L,m,B,hF⟩:=
  dA.jt
   (fun p a hp ha δ' Q9=>dA.mV hd hp ha Q9)
   q hq δ kQ
 obtain ⟨γ,sX,NX⟩:=dA.zD hq kQ hF;refine ⟨L,m,B,γ,hF.1,hF.2.1,sX,fun i=>(hF.2.2.2.1 i).bZ,NX⟩
end
section
section
section
open Matrix Set Filter Topology Submodule EuclideanSpace WithLp
open scoped InnerProductSpace
namespace aE.rU
lemma qO (d:ℕ):
  Dense {M:Matrix.unitaryGroup (Fin d) ℝ | ∀ i j,∃ q:ℚ,M.val i j=(q:ℝ)}:=by
 classical
 let eV (d:ℕ):((EuclideanSpace ℝ (Fin d))≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin d)))≃*(Matrix.unitaryGroup (Fin d) ℝ):=
  let h:=(Matrix.toEuclideanCLM (𝕜:=ℝ) (n:=Fin d)).symm
  let s:((EuclideanSpace ℝ (Fin d))→L[ℝ] (EuclideanSpace ℝ (Fin d)))≃⋆*Matrix (Fin d) (Fin d) ℝ:=
   {h.toAlgEquiv.toRingEquiv.toMulEquiv with map_star' :=fun x=>h.map_star' x}
  Unitary.linearIsometryEquiv.symm.trans (Unitary.mapEquiv s).toMulEquiv
 have kb (d:ℕ) (e:(EuclideanSpace ℝ (Fin d))≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin d))) (x:(EuclideanSpace ℝ (Fin d))):
   Matrix.toEuclideanCLM (𝕜:=ℝ) ((eV d e).val) x=e x:=by
  let h:=Matrix.toEuclideanCLM (𝕜:=ℝ) (n:=Fin d)
  change h (h.symm _) x=_
  rw [StarAlgEquiv.apply_symm_apply]
  rfl
 have iY (d:ℕ) (v:(EuclideanSpace ℝ (Fin d))) (i j:Fin d):
   ((eV d ((ℝ ∙ v)ᗮ.reflection)).val i j)=
    (if i=j then 1 else 0)-2*v i*v j/(∑ k,(v k)^2):=by
  let g:=(ℝ ∙ v)ᗮ.reflection
  have q:=congrArg (fun y:(EuclideanSpace ℝ (Fin d))=>y i) (kb d g (EuclideanSpace.single j 1))
  rw [Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply] at q
  simp only [Matrix.ofLp_toEuclideanCLM,EuclideanSpace.single,PiLp.ofLp_single,Matrix.mulVec_single,
   MulOpposite.op_one,one_smul,Matrix.col_apply,PiLp.neg_apply,PiLp.sub_apply,
   PiLp.single_apply,EuclideanSpace.inner_single_right,one_mul,
   RCLike.ofReal_real_eq_id,id_eq,starRingEnd_apply,star_trivial,EuclideanSpace.real_norm_sq_eq,
   two_nsmul,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] at q
  change _=_ at q
  rw [q]
  ring
 let vN (d:ℕ):Submonoid ((Matrix.unitaryGroup (Fin d) ℝ)):={
  carrier:={M | ∀ i j,∃ q:ℚ,M.val i j=(q:ℝ)}
  one_mem' :=by
   intro i j;use if i=j then 1 else 0
   by_cases h:i=j<;>simp [h]
  mul_mem' :=by
   intro a b ha hb i j;choose r hr using ha;choose s hs using hb;refine ⟨∑ k,r i k*s k j, ?_⟩;change (∑ k,a.val i k*b.val k j)=_;simp [hr,hs]
 }
 let R:=vN d
 let I:=eV d
 have refl (v:(EuclideanSpace ℝ (Fin d))):I ((ℝ ∙ v)ᗮ.reflection)∈R.topologicalClosure:=by
  by_cases hv:v=0
  ·subst v
   have he:((ℝ ∙ (0:(EuclideanSpace ℝ (Fin d))))ᗮ.reflection)=1:=by
    simp only [span_zero_singleton,bot_orthogonal_eq_top];exact LinearIsometryEquiv.ext fun y=>Submodule.reflection_mem_subspace_eq_self (by simp)
   rw [he,map_one];exact R.topologicalClosure.one_mem
  choose q hq using fun i:Fin d=>Real.exists_seq_rat_strictMono_tendsto (v i)
  let V (n:ℕ):(EuclideanSpace ℝ (Fin d)):=toLp 2 fun i=>(q i n:ℝ)
  let M (n:ℕ):=I ((ℝ ∙ V n)ᗮ.reflection);have oi (i:Fin d):Tendsto (fun n=>(q i n:ℝ)) atTop (𝓝 (v i)):=(hq i).2.2;have Ad:(∑ i,(v i)^2)≠0:=by
   rw [← EuclideanSpace.real_norm_sq_eq];exact pow_ne_zero _ (norm_ne_zero_iff.mpr hv)
  have qW:Tendsto M atTop (𝓝 (I ((ℝ ∙ v)ᗮ.reflection))):=by
   apply tendsto_subtype_rng.mpr;apply tendsto_pi_nhds.mpr;intro i;apply tendsto_pi_nhds.mpr;intro j;simp only [M,I,iY,V];exact tendsto_const_nhds.sub
    (((tendsto_const_nhds.mul (oi i)).mul (oi j)).div
     (tendsto_finsetSum _ fun k _=>(oi k).pow 2) Ad)
  apply mem_closure_of_tendsto qW (Eventually.of_forall ?_);intro n i j;refine ⟨(if i=j then 1 else 0)-2*q i n*q j n/(∑ k,(q k n)^2), ?_⟩;simp only [M,I,iY,V];push_cast;split_ifs<;>norm_num
 intro A
 obtain ⟨u,rfl⟩:=I.surjective A
 obtain ⟨L,_,rfl⟩:=u.reflections_generate_dim
 change I _∈R.topologicalClosure
 rw [map_list_prod]
 apply R.topologicalClosure.list_prod_mem
 intro x hx
 obtain ⟨_,hy,rfl⟩:=List.mem_map.mp hx
 obtain ⟨v,_,rfl⟩:=List.mem_map.mp hy
 exact refl v
lemma cb (d:ℕ):CompactSpace (Matrix.unitaryGroup (Fin d) ℝ):=by
 apply isCompact_iff_compactSpace.mp;apply (isCompact_Icc (a:=(-1:ℝ)) (b:=1)).matrix.of_isClosed_subset
 ·exact isClosed_unitary
 ·intro M hM i j
  exact abs_le.mp (by simpa [Real.norm_eq_abs] using entry_norm_bound_of_unitary hM i j)
end aE.rU
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace aE.A8
lemma mX {X E:Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] (μ:Measure X) [IsProbabilityMeasure μ]
  (D:Set X) (hD:Dense D) (f:C(X,E)) {ε:ℝ} (hε:0<ε):
  ∃ n:ℕ,0<n∧∃ u:Fin n->X,(∀ i,u i∈D)∧
   ‖(n:ℝ)⁻¹•(∑ i,f (u i))-∫ x,f x ∂μ‖<ε:=by
 classical
 let laws:=fun _:ℕ=>μ
 let P:=Measure.infinitePi laws
 let F (i:ℕ) (ω:ℕ->X):=f (ω i)
 have hf:Integrable f μ:=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
 have pre (i:ℕ):MeasurePreserving (Function.eval i) P μ:=
  measurePreserving_eval_infinitePi laws i
 have hi:iIndepFun F P:=
  iIndepFun_infinitePi (P:=laws) (X:=fun _=>(f:X->E)) (fun _=>f.continuous.measurable)
 have hL:=strong_law_ae F ((pre 0).integrable_comp hf.1 |>.2 hf)
  (fun _ _ hij=>hi.indepFun hij)
  (fun i=>((pre i).hasLaw.identDistrib (pre 0).hasLaw).comp f.continuous.measurable)
 have Dj:∫ w,F 0 w ∂P=∫ x,f x ∂μ:=by
  have q:=integral_map ((pre 0).measurable.aemeasurable)
   (f:=(f:X->E)) (by rw [(pre 0).map_eq];exact hf.1)
  simpa [(pre 0).map_eq,F,Function.eval] using q.symm
 rw [Dj] at hL
 obtain ⟨ω,Um⟩:=hL.exists
 obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp Um ε hε
 let n:=N+1
 let avg (v:Fin n->X):E:=(n:ℝ)⁻¹•∑ i,f (v i)
 have DE:Continuous avg:=by
  dsimp [avg];fun_prop
 let U:=avg ⁻¹' Metric.ball (∫ x,f x ∂μ) ε
 have NY:IsOpen U:=DE.isOpen_preimage _ Metric.isOpen_ball
 have h7:U.Nonempty:=by
  refine ⟨fun i=>ω i, ?_⟩;change dist ((n:ℝ)⁻¹•∑ i:Fin n,f (ω (i:ℕ))) (∫ x,f x ∂μ)<ε;rw [Fin.sum_univ_eq_sum_range (fun i=>f (ω i))];exact hN n (Nat.le_succ _)
 have hd:Dense ((Set.univ:Set (Fin n)).pi (fun _=>D)):=dense_pi _ fun _ _=>hD
 obtain ⟨v,hv,Un⟩:=hd.exists_mem_open NY h7
 exact ⟨n,Nat.succ_pos _,v,fun i=>hv i (Set.mem_univ _),
  by simpa [U,avg,Metric.mem_ball,dist_eq_norm] using Un⟩
lemma lM {X T:Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace T] [CompactSpace T]
  (μ:Measure X) [IsProbabilityMeasure μ] (D:Set X) (hD:Dense D)
  (K:C(X×T,ℝ)) {ε:ℝ} (hε:0<ε):
  ∃ n:ℕ,0<n∧∃ u:Fin n->X,(∀ i,u i∈D)∧
   ∀ t, |(n:ℝ)⁻¹*(∑ i,K (u i,t))-∫ x,K (x,t) ∂μ| <ε:=by
 let:MeasurableSpace C(T,ℝ):=borel _
 let:BorelSpace C(T,ℝ):=⟨rfl⟩
 have hf:Integrable K.curry μ:=
  K.curry.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
 obtain ⟨n,hn,u,hu,he⟩:=mX μ D hD K.curry hε
 refine ⟨n,hn,u,hu,fun t=> ?_⟩
 have ht:=(ContinuousMap.norm_coe_le_norm
  ((n:ℝ)⁻¹•(∑ i,K.curry (u i))-∫ x,K.curry x ∂μ) t).trans_lt he
 simpa only [ContinuousMap.sub_apply,ContinuousMap.smul_apply,ContinuousMap.sum_apply,
  ContinuousMap.integral_apply hf,ContinuousMap.curry_apply,smul_eq_mul,Real.norm_eq_abs] using ht
end aE.A8
open MeasureTheory TopologicalSpace
namespace aE.rU
lemma dK (d:ℕ) [MeasurableSpace (Matrix.unitaryGroup (Fin d) ℝ)]
  [BorelSpace (Matrix.unitaryGroup (Fin d) ℝ)] {T:Type*} [TopologicalSpace T] [CompactSpace T]:
  ∃ μ:Measure (Matrix.unitaryGroup (Fin d) ℝ),μ.IsHaarMeasure∧IsProbabilityMeasure μ∧
   ∀ K:C(Matrix.unitaryGroup (Fin d) ℝ×T,ℝ),∀ ε:ℝ,0<ε→
    ∃ n:ℕ,0<n∧∃ R:Fin n->Matrix.unitaryGroup (Fin d) ℝ,
     (∀ a i j,∃ q:ℚ,(R a).val i j=(q:ℝ))∧
     ∀ t, |(n:ℝ)⁻¹*(∑ a,K (R a,t))-∫ x,K (x,t) ∂μ| <ε:=by
 let:CompactSpace (Matrix.unitaryGroup (Fin d) ℝ):=cb d
 let μ:Measure (Matrix.unitaryGroup (Fin d) ℝ):=Measure.haarMeasure ⊤
 let:IsProbabilityMeasure μ:=⟨Measure.haarMeasure_self⟩
 exact ⟨μ,inferInstanceAs (Measure.haarMeasure _).IsHaarMeasure,inferInstance,
  fun K ε hε=>aE.A8.lM μ _ (qO d) K hε⟩
end aE.rU
end
namespace aE.gF
section
open Finset Matrix MeasureTheory Set Filter Topology Submodule EuclideanSpace WithLp
open scoped InnerProductSpace Topology Classical
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
lemma ct {n:ℕ}
  [MeasurableSpace (Matrix.unitaryGroup (Fin (4+n)) ℝ)]
  [BorelSpace (Matrix.unitaryGroup (Fin (4+n)) ℝ)]
  [MeasurableSpace (Matrix.unitaryGroup (Fin 4) ℝ)] [BorelSpace (Matrix.unitaryGroup (Fin 4) ℝ)]
  (μ:Measure (Matrix.unitaryGroup (Fin (4+n)) ℝ)) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
  (ν:Measure (Matrix.unitaryGroup (Fin 4) ℝ)) [ν.IsMulLeftInvariant] [IsProbabilityMeasure ν]
  (w:Fin (4+n)->ℤ) (u:Fin (4+n)->ℝ):
 let eC {R:Type} {n:ℕ} (v:Fin (4+n)->R) (i:Fin 4):R:=
  v (finSumFinEquiv (Sum.inl i))
 let eX {R:Type} {n:ℕ} (v:Fin (4+n)->R) (i:Fin n):R:=
  v (finSumFinEquiv (Sum.inr i))
 let pairing {I:Type} [Fintype I] (w:I->ℤ) (θ:I->ℝ):ℝ:=
  2*Real.pi*∑ i,(w i:ℝ)*θ i
 let eJ {I:Type} [Fintype I] (u:I->ℝ):ℝ:=∑ i,(u i)^2
 let eH {I:Type} [Fintype I] (w:I->ℤ):ℝ:=
  Real.sqrt (eJ (fun i=>(w i:ℝ)))
 let eo (d:ℕ) (t:ℝ):ℝ:=
  (∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*t*u)*(1-u^2)^(((d:ℝ)-3)/2))/
  (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))
 let comparison {n:ℕ} (w:Fin (4+n)->ℤ) (u:Fin (4+n)->ℝ):ℝ:=
  Real.cos (pairing (eX w) (eX u))*
   eo 4 (eH (eC w)*Real.sqrt (eJ (eC u)))
 (∫ A,comparison w (A.val.transpose *ᵥ u) ∂μ)=
     eo (4+n) (eH w*Real.sqrt (eJ u)):=by
 classical
 let eC {R:Type} {n:ℕ} (v:Fin (4+n)->R) (i:Fin 4):R:=
  v (finSumFinEquiv (Sum.inl i))
 let eX {R:Type} {n:ℕ} (v:Fin (4+n)->R) (i:Fin n):R:=
  v (finSumFinEquiv (Sum.inr i))
 let pairing {I:Type} [Fintype I] (w:I->ℤ) (θ:I->ℝ):ℝ:=
  2*Real.pi*∑ i,(w i:ℝ)*θ i
 let eJ {I:Type} [Fintype I] (u:I->ℝ):ℝ:=∑ i,(u i)^2
 let eH {I:Type} [Fintype I] (w:I->ℤ):ℝ:=
  Real.sqrt (eJ (fun i=>(w i:ℝ)))
 let eo (d:ℕ) (t:ℝ):ℝ:=
  (∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*t*u)*(1-u^2)^(((d:ℝ)-3)/2))/
  (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))
 let comparison {n:ℕ} (w:Fin (4+n)->ℤ) (u:Fin (4+n)->ℝ):ℝ:=
  Real.cos (pairing (eX w) (eX u))*
   eo 4 (eH (eC w)*Real.sqrt (eJ (eC u)))
 let eV (d:ℕ):((EuclideanSpace ℝ (Fin d))≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin d)))≃*(Matrix.unitaryGroup (Fin d) ℝ):=
  let h:=(Matrix.toEuclideanCLM (𝕜:=ℝ) (n:=Fin d)).symm
  let s:((EuclideanSpace ℝ (Fin d))→L[ℝ] (EuclideanSpace ℝ (Fin d)))≃⋆*Matrix (Fin d) (Fin d) ℝ:=
   {h.toAlgEquiv.toRingEquiv.toMulEquiv with map_star' :=fun x=>h.map_star' x}
  Unitary.linearIsometryEquiv.symm.trans (Unitary.mapEquiv s).toMulEquiv
 have kb (d:ℕ) (e:(EuclideanSpace ℝ (Fin d))≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin d))) (x:(EuclideanSpace ℝ (Fin d))):
   Matrix.toEuclideanCLM (𝕜:=ℝ) ((eV d e).val) x=e x:=by
  let h:=Matrix.toEuclideanCLM (𝕜:=ℝ) (n:=Fin d)
  change h (h.symm _) x=_
  rw [StarAlgEquiv.apply_symm_apply]
  rfl
 have fY (d:ℕ) [MeasurableSpace (Matrix.unitaryGroup (Fin d) ℝ)]
   [BorelSpace (Matrix.unitaryGroup (Fin d) ℝ)]
   (μ:Measure (Matrix.unitaryGroup (Fin d) ℝ)) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
   (u:EuclideanSpace ℝ (Fin d)) (hu:‖u‖=1):
   let orbit:=fun A:Matrix.unitaryGroup (Fin d) ℝ=>Matrix.toEuclideanCLM (𝕜:=ℝ) A.val u
   let ν:=μ.map orbit
   IsProbabilityMeasure ν∧(∀ᵐ x ∂ν,‖x‖=1)∧
     ∀ e:EuclideanSpace ℝ (Fin d)≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),MeasurePreserving e ν ν:=by
  let orbit (A:(Matrix.unitaryGroup (Fin d) ℝ)):=Matrix.toEuclideanCLM (𝕜:=ℝ) A.val u
  change IsProbabilityMeasure (μ.map orbit)∧_∧_
  have hc:Continuous orbit:=
   (PiLp.continuous_toLp 2 _).comp (continuous_subtype_val.matrix_mulVec continuous_const)
  have hm:=hc.measurable
  refine ⟨Measure.isProbabilityMeasure_map hm.aemeasurable, ?_, ?_⟩
  ·apply (ae_map_iff hm.aemeasurable (by exact measurableSet_eq_fun (by fun_prop) (by fun_prop))).mpr
   apply ae_of_all;intro A;obtain ⟨e,rfl⟩:=(eV d).surjective A;change ‖Matrix.toEuclideanCLM (𝕜:=ℝ) _ u‖=1;rw [kb,e.norm_map,hu]
  ·intro e
   let A:=eV d e;have jP (B:(Matrix.unitaryGroup (Fin d) ℝ)):e (orbit B)= orbit (A*B):=by
     change e _=Matrix.toEuclideanCLM (𝕜:=ℝ) (A.val*B.val) u;rw [map_mul];change e _=Matrix.toEuclideanCLM (𝕜:=ℝ) A.val (orbit B);exact (kb d e _).symm
   refine ⟨e.continuous.measurable, ?_⟩;change Measure.map e (Measure.map orbit μ)=Measure.map orbit μ;rw [Measure.map_map e.continuous.measurable hm];have tF:(e∘orbit)= orbit∘(fun B=>A*B):=funext jP;rw [tF,<-Measure.map_map hm (by fun_prop),map_mul_left_eq_self]
 have mY {d:ℕ} (j:Fin d)
   [MeasurableSpace (Matrix.unitaryGroup (Fin d) ℝ)] [BorelSpace (Matrix.unitaryGroup (Fin d) ℝ)]
   (μ:Measure (Matrix.unitaryGroup (Fin d) ℝ)) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
   (Φ:ℝ->ℝ)
   (Cf:∀ (ν:Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν],
     (∀ᵐ x ∂ν,‖x‖=1)→
     (∀ e:EuclideanSpace ℝ (Fin d)≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),MeasurePreserving e ν ν)→
     ∀ (t:ℝ) (v:EuclideanSpace ℝ (Fin d)),
       (∫ x,Real.cos (t *inner ℝ v x) ∂ν)=Φ (t *‖v‖)) (t:ℝ)
   (w v:EuclideanSpace ℝ (Fin d)):
   (∫ A,Real.cos (t *inner ℝ v (Matrix.toEuclideanCLM (𝕜:=ℝ) A.val w)) ∂μ)=
     Φ (t *‖w‖*‖v‖):=by
  obtain ⟨u,hu,Uo⟩:∃ u:EuclideanSpace ℝ (Fin d),‖u‖=1∧‖w‖•u=w:=by
   by_cases hw:w=0
   · refine ⟨EuclideanSpace.single j 1, ?_,by simp [hw]⟩
     simp [EuclideanSpace.single,PiLp.norm_single]
   · exact ⟨NormedSpace.normalize w,NormedSpace.norm_normalize hw,NormedSpace.norm_smul_normalize w⟩
  let orbit (A:Matrix.unitaryGroup (Fin d) ℝ):=Matrix.toEuclideanCLM (𝕜:=ℝ) A.val u
  have hc:Continuous orbit:=
   (PiLp.continuous_toLp 2 _).comp (continuous_subtype_val.matrix_mulVec continuous_const)
  obtain ⟨hn,hs,hi⟩:=fY d μ u hu
  let:IsProbabilityMeasure (μ.map orbit):=hn
  have h:=Cf (μ.map orbit) hs hi (t *‖w‖) v
  rw [integral_map hc.measurable.aemeasurable (by fun_prop)] at h
  convert h using 1
  apply integral_congr_ae
  filter_upwards with A
  congr 1
  calc
      _=t *inner ℝ v (Matrix.toEuclideanCLM (𝕜:=ℝ) A.val (‖w‖•u)):=by rw [Uo]
      _=_:=by rw [map_smul,real_inner_smul_right];dsimp [orbit];ring
 have mZ {d:ℕ}
   [MeasurableSpace (Matrix.unitaryGroup (Fin d) ℝ)] [BorelSpace (Matrix.unitaryGroup (Fin d) ℝ)]
   {S:Type} [MeasurableSpace S] [TopologicalSpace S] [BorelSpace S] [SecondCountableTopology S]
   (μ:Measure (Matrix.unitaryGroup (Fin d) ℝ)) [IsProbabilityMeasure μ]
   (ν:Measure S) [IsProbabilityMeasure ν] (f:C(S,EuclideanSpace ℝ (Fin d)))
   (r c:ℝ) (hr:∀ s,‖f s‖=r) (t:ℝ) (v:EuclideanSpace ℝ (Fin d))
   (h:∀ w:EuclideanSpace ℝ (Fin d),‖w‖=r→
     (∫ A,Real.cos (t *inner ℝ v (Matrix.toEuclideanCLM (𝕜:=ℝ) A.val w)) ∂μ)=c):
   (∫ A,(∫ s,Real.cos (t *inner ℝ v (Matrix.toEuclideanCLM (𝕜:=ℝ) A.val (f s))) ∂ν) ∂μ)=c:=by
  let K (A:Matrix.unitaryGroup (Fin d) ℝ) (s:S):=
   Real.cos (t *inner ℝ v (Matrix.toEuclideanCLM (𝕜:=ℝ) A.val (f s)))
  have hc:Continuous (Function.uncurry K):=by
   apply Real.continuous_cos.comp;apply continuous_const.mul;apply continuous_const.inner;apply (PiLp.continuous_toLp 2 _).comp;exact (continuous_subtype_val.comp continuous_fst).matrix_mulVec
     ((PiLp.continuous_ofLp 2 _).comp (f.continuous.comp continuous_snd))
  have Ra:Integrable (Function.uncurry K) (μ.prod ν):=by
   apply (integrable_const (1:ℝ)).mono' hc.aestronglyMeasurable;exact ae_of_all _ fun _=>by simp [K,Function.uncurry,Real.norm_eq_abs,abs_le,Real.neg_one_le_cos,Real.cos_le_one]
  change (∫ A,∫ s,K A s ∂ν ∂μ)=c
  rw [integral_integral_swap Ra]
  calc
      _=∫ _s,c ∂ν:=integral_congr_ae (ae_of_all _ fun s=>h _ (hr s))
      _=c:=by simp
 have d4 {d:ℕ} (hd:3≤d)
   [MeasurableSpace (Matrix.unitaryGroup (Fin d) ℝ)] [BorelSpace (Matrix.unitaryGroup (Fin d) ℝ)]
   (μ:Measure (Matrix.unitaryGroup (Fin d) ℝ)) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
   (t:ℝ) (w v:EuclideanSpace ℝ (Fin d)):
   (∫ A,Real.cos (t *inner ℝ v (Matrix.toEuclideanCLM (𝕜:=ℝ) A.val w)) ∂μ)=
     (∫ u in (-1:ℝ)..1,Real.cos ((t*‖w‖*‖v‖)*u)*(1-u^2)^(((d:ℝ)-3)/2))/
     (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2)):=by
  let j:Fin d:=⟨0,by omega⟩
  exact mY j μ (fun s=>
   (∫ u in (-1:ℝ)..1,Real.cos (s*u)*(1-u^2)^(((d:ℝ)-3)/2))/
   (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))) (fun ν _ hs hi a b=>
   aY.a4 j hd ν hs hi a b) t w v
 have yV {d:ℕ}
   [MeasurableSpace (Matrix.unitaryGroup (Fin d) ℝ)] [BorelSpace (Matrix.unitaryGroup (Fin d) ℝ)]
   (μ:Measure (Matrix.unitaryGroup (Fin d) ℝ)) [μ.IsMulLeftInvariant]
   (t:ℝ) (w v:EuclideanSpace ℝ (Fin d)):
   (∫ A,Real.sin (t *inner ℝ v (Matrix.toEuclideanCLM (𝕜:=ℝ) A.val w)) ∂μ)=0:=by
  let f (A:Matrix.unitaryGroup (Fin d) ℝ):=Real.sin (t *inner ℝ v (Matrix.toEuclideanCLM (𝕜:=ℝ) A.val w))
  let g:=LinearIsometryEquiv.neg ℝ (E:=EuclideanSpace ℝ (Fin d))
  let N:=eV d g
  have hN (A:Matrix.unitaryGroup (Fin d) ℝ):f (N*A)=-f A:=by
   have h:Matrix.toEuclideanCLM (𝕜:=ℝ) (N.val*A.val) w=-Matrix.toEuclideanCLM (𝕜:=ℝ) A.val w:=by
     rw [map_mul];exact kb d g _
   change Real.sin (t *inner ℝ v (Matrix.toEuclideanCLM (𝕜:=ℝ) (N.val*A.val) w))=_;rw [h];simp [f]
  have h:=integral_mul_left_eq_self (μ:=μ) f N
  simp_rw [hN] at h
  rw [integral_neg] at h
  change ∫ A,f A ∂μ=0
  linarith
 have pW {d:ℕ} (hd:3≤d)
   [MeasurableSpace (Matrix.unitaryGroup (Fin d) ℝ)] [BorelSpace (Matrix.unitaryGroup (Fin d) ℝ)]
   (μ:Measure (Matrix.unitaryGroup (Fin d) ℝ)) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
   (b t:ℝ) (w v:EuclideanSpace ℝ (Fin d)):
   (∫ A,Real.cos (b+t *inner ℝ v (Matrix.toEuclideanCLM (𝕜:=ℝ) A.val w)) ∂μ)=
     Real.cos b*((∫ u in (-1:ℝ)..1,Real.cos ((t*‖w‖*‖v‖)*u)*(1-u^2)^(((d:ℝ)-3)/2))/
     (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))):=by
  let p (A:Matrix.unitaryGroup (Fin d) ℝ):=t *inner ℝ v (Matrix.toEuclideanCLM (𝕜:=ℝ) A.val w)
  have nF:Continuous p:=continuous_const.mul (continuous_const.inner<|
   (PiLp.continuous_toLp 2 _).comp (continuous_subtype_val.matrix_mulVec continuous_const))
  have uX:Integrable (fun A=>Real.cos (p A)) μ:=
   (integrable_const (1:ℝ)).mono' (Real.continuous_cos.comp nF).aestronglyMeasurable<|
     ae_of_all _ fun A=>by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (p A)
  have Rb:Integrable (fun A=>Real.sin (p A)) μ:=
   (integrable_const (1:ℝ)).mono' (Real.continuous_sin.comp nF).aestronglyMeasurable<|
     ae_of_all _ fun A=>by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one (p A)
  change (∫ A,Real.cos (b+p A) ∂μ)=_
  simp_rw [Real.cos_add]
  rw [integral_sub (uX.const_mul _) (Rb.const_mul _),integral_const_mul,integral_const_mul]
  dsimp only [p]
  rw [d4 hd,yV,mul_zero,sub_zero]
 let joinBlocks {n:ℕ} (a:Fin 4->ℝ) (b:Fin n->ℝ) (i:Fin (4+n)):ℝ:=
  Sum.elim a b (finSumFinEquiv.symm i)
 have m1 {n:ℕ} (f:Fin (4+n)->ℝ):
   ∑ i,f i=∑ i,eC f i+∑ i,eX f i:=by
  rw [← finSumFinEquiv.sum_comp f]
  simp [Fintype.sum_sum_type,eC,eX]
 have G8 {n:ℕ} (h:Fin 4->ℝ) (b:Fin n->ℝ) (z:Fin (4+n)->ℝ):
   inner ℝ (toLp 2 z) (toLp 2 (joinBlocks h b))=
     (∑ i,eC z i*h i)+(∑ i,eX z i*b i):=by
  rw [PiLp.inner_apply,m1]
  simp [joinBlocks,eC,eX,mul_comm]
 have Fj {n:ℕ} (h:Fin 4->ℝ) (b:Fin n->ℝ):
   ‖(toLp 2 (joinBlocks h b):EuclideanSpace ℝ (Fin (4+n)))‖^2=
     (∑ i,(h i)^2)+∑ i,(b i)^2:=by
  rw [EuclideanSpace.real_norm_sq_eq,m1]
  simp [joinBlocks,eC,eX]
 have zF {d:ℕ} (w:Fin d->ℤ):
   ‖(toLp 2 (fun i=>(w i:ℝ)):EuclideanSpace ℝ (Fin d))‖=eH w:=by
  dsimp only [eH,eJ]
  rw [← EuclideanSpace.real_norm_sq_eq (toLp 2 (fun i=>(w i:ℝ))),Real.sqrt_sq (norm_nonneg _)]
 have pF {d:ℕ} (u:Fin d->ℝ):
   ‖(toLp 2 u:EuclideanSpace ℝ (Fin d))‖=Real.sqrt (eJ u):=by
  dsimp only [eJ]
  rw [← EuclideanSpace.real_norm_sq_eq (toLp 2 u),Real.sqrt_sq (norm_nonneg _)]
 have ct {n:ℕ}
   [MeasurableSpace (Matrix.unitaryGroup (Fin (4+n)) ℝ)]
   [BorelSpace (Matrix.unitaryGroup (Fin (4+n)) ℝ)]
   [MeasurableSpace (Matrix.unitaryGroup (Fin 4) ℝ)] [BorelSpace (Matrix.unitaryGroup (Fin 4) ℝ)]
   (μ:Measure (Matrix.unitaryGroup (Fin (4+n)) ℝ)) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
   (ν:Measure (Matrix.unitaryGroup (Fin 4) ℝ)) [ν.IsMulLeftInvariant] [IsProbabilityMeasure ν]
   (w:Fin (4+n)->ℤ) (u:Fin (4+n)->ℝ):
   (∫ A,comparison w (A.val.transpose *ᵥ u) ∂μ)=
     eo (4+n) (eH w*Real.sqrt (eJ u)):=by
  let yW:EuclideanSpace ℝ (Fin 4):=toLp 2 fun i=>((eC (R:=ℤ) w i:ℤ):ℝ)
  let V (R:Matrix.unitaryGroup (Fin 4) ℝ):=
   Matrix.toEuclideanCLM (𝕜:=ℝ) R.val yW
  let Y (R:Matrix.unitaryGroup (Fin 4) ℝ):EuclideanSpace ℝ (Fin (4+n)):=
   toLp 2<| joinBlocks (V R).ofLp (fun i=>((eX (R:=ℤ) w i:ℤ):ℝ))
  have hV:Continuous V:=
   (PiLp.continuous_toLp 2 _).comp (continuous_subtype_val.matrix_mulVec continuous_const)
  have hY:Continuous Y:=by
   apply (PiLp.continuous_toLp 2 _).comp;apply continuous_pi;intro i;change Continuous (fun R=>Sum.elim (V R).ofLp (fun k=>((eX (R:=ℤ) w k:ℤ):ℝ)) (finSumFinEquiv.symm i));cases finSumFinEquiv.symm i with
   | inl k=>exact (continuous_apply k).comp ((PiLp.continuous_ofLp 2 _).comp hV)
   | inr k=>exact continuous_const
  have bB (R:Matrix.unitaryGroup (Fin 4) ℝ):‖Y R‖=eH w:=by
   have hv:‖V R‖=‖yW‖:=by
     obtain ⟨e,rfl⟩:=(eV 4).surjective R;change ‖Matrix.toEuclideanCLM (𝕜:=ℝ) _ yW‖=_;rw [kb,e.norm_map]
   rw [← zF];apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp;rw [show ‖Y R‖^2=_ from Fj _ _,<-EuclideanSpace.real_norm_sq_eq,hv,
     EuclideanSpace.real_norm_sq_eq yW,EuclideanSpace.real_norm_sq_eq,m1]
  let c:=eo (4+n) (eH w*Real.sqrt (eJ u))
  let:SecondCountableTopology (Matrix (Fin 4) (Fin 4) ℝ):=
   inferInstanceAs (SecondCountableTopology (Fin 4->Fin 4->ℝ))
  let:SecondCountableTopology (Matrix.unitaryGroup (Fin 4) ℝ):=
   (show Topology.IsEmbedding (fun R:Matrix.unitaryGroup (Fin 4) ℝ=>(R.val:Matrix (Fin 4) (Fin 4) ℝ)) from ⟨⟨rfl⟩,Subtype.val_injective⟩).secondCountableTopology
  have Rc:=mZ μ ν (⟨Y,hY⟩:C(_,_)) (eH w) c bB
   (2*Real.pi) (toLp 2 u) (fun x hx=>by
     rw [d4 (by omega:3≤4+n),hx,pF];simp only [c,eo,mul_assoc])
  change (∫ A,comparison w (A.val.transpose *ᵥ u) ∂μ)=c
  rw [← Rc]
  apply integral_congr_ae
  filter_upwards with A
  let z:=A.val.transpose *ᵥ u
  let b:=pairing (eX w) (eX z)
  let A9:EuclideanSpace ℝ (Fin 4):=toLp 2 (eC z)
  have Lx (R:Matrix.unitaryGroup (Fin 4) ℝ):
     (2*Real.pi)*inner ℝ (toLp 2 u) (Matrix.toEuclideanCLM (𝕜:=ℝ) A.val (Y R))=
     b+(2*Real.pi)*inner ℝ A9 (V R):=by
   have DF:inner ℝ (toLp 2 u) (Matrix.toEuclideanCLM (𝕜:=ℝ) A.val (Y R))=
       inner ℝ (toLp 2 z) (Y R):=by
     rw [Matrix.inner_toEuclideanCLM,EuclideanSpace.inner_eq_star_dotProduct]
     simp only [star_trivial,z]
     exact (Matrix.dotProduct_transpose_mulVec A.val (Y R).ofLp u).symm
   rw [DF,show inner ℝ (toLp 2 z) (Y R)=_ from G8 _ _ _]
   dsimp [b,pairing,A9]
   rw [PiLp.inner_apply]
   simp only [Real.inner_apply]
   simp_rw [mul_comm (eX z _) ((eX (R:=ℤ) w _:ℤ):ℝ)]
   ring
  change comparison w z=∫ R,Real.cos ((2*Real.pi)*inner ℝ (toLp 2 u)
    (Matrix.toEuclideanCLM (𝕜:=ℝ) A.val (Y R))) ∂ν
  simp_rw [Lx]
  rw [show (∫ R,Real.cos (b+2*Real.pi*inner ℝ A9 (V R)) ∂ν)=_ from
   pW (by decide:3≤4) ν b (2*Real.pi) yW A9]
  simp only [comparison,b,eo,yW,A9,pF,eH,mul_assoc]
 exact ct μ ν w u
end
section
open Finset Matrix MeasureTheory Set Filter Topology TopologicalSpace aE.rU
open scoped Classical Topology
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
lemma fA:
 let eC {R:Type} {n:ℕ} (v:Fin (4+n)->R) (i:Fin 4):R:=
  v (finSumFinEquiv (Sum.inl i))
 let eX {R:Type} {n:ℕ} (v:Fin (4+n)->R) (i:Fin n):R:=
  v (finSumFinEquiv (Sum.inr i))
 let pairing {I:Type} [Fintype I] (w:I->ℤ) (θ:I->ℝ):ℝ:=
  2*Real.pi*∑ i,(w i:ℝ)*θ i
 let avg {I:Type} [Fintype I] (f:I->ℝ):ℝ:=
  (1/(Fintype.card I:ℝ))*∑ i,f i
 let pull {I:Type} [Fintype I] (A:Matrix I I ℤ) (θ:I->ℝ) (j:I):ℝ:=
  ∑ i,(A i j:ℝ)*θ i
 let bZ {I:Type} [Fintype I] (p:ℕ) (A:Matrix I I ℤ):Prop:=
  ∀ w:I->ℤ,(∑ i,((A*ᵥ w) i:ℝ)^2)=(p:ℝ)^2*(∑ i,(w i:ℝ)^2)
 let eJ {I:Type} [Fintype I] (u:I->ℝ):ℝ:=∑ i,(u i)^2
 let eH {I:Type} [Fintype I] (w:I->ℤ):ℝ:=
  Real.sqrt (eJ (fun i=>(w i:ℝ)))
 let eo (d:ℕ) (t:ℝ):ℝ:=
  (∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*t*u)*(1-u^2)^(((d:ℝ)-3)/2))/
  (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))
 let comparison {n:ℕ} (w:Fin (4+n)->ℤ) (u:Fin (4+n)->ℝ):ℝ:=
  Real.cos (pairing (eX w) (eX u))*
   eo 4 (eH (eC w)*Real.sqrt (eJ (eC u)))
 let cu:Prop:=∀ n:ℕ,0<n->∀ L J:ℕ,0<L->0<J→
   ∀ A:Fin J->Matrix (Fin (4+n)) (Fin (4+n)) ℤ,(∀ l,bZ L (A l))→
   ∀ W:Finset (Fin (4+n)->ℤ),∀ T e:ℝ,0<T->0<e→
   ∃ (k:ℕ) (H:Fin k->Matrix.unitaryGroup (Fin (4+n)) ℝ),0<k∧
    (∀ i s t,∃ q:ℚ,(H i).val s t=(q:ℝ))∧
    ∀ u:Fin (4+n)->ℝ,eJ u≤T->∀ w∈W,
     |avg (fun i=>avg (fun l=>comparison w (pull (A l) ((H i).val.transpose *ᵥ u))))-
      eo (4+n) (eH w*(L*Real.sqrt (eJ u)))| ≤e
 cu:=by
 classical
 let eC {R:Type} {n:ℕ} (v:Fin (4+n)->R) (i:Fin 4):R:=
  v (finSumFinEquiv (Sum.inl i))
 let eX {R:Type} {n:ℕ} (v:Fin (4+n)->R) (i:Fin n):R:=
  v (finSumFinEquiv (Sum.inr i))
 let pairing {I:Type} [Fintype I] (w:I->ℤ) (θ:I->ℝ):ℝ:=
  2*Real.pi*∑ i,(w i:ℝ)*θ i
 let avg {I:Type} [Fintype I] (f:I->ℝ):ℝ:=
  (1/(Fintype.card I:ℝ))*∑ i,f i
 let pull {I:Type} [Fintype I] (A:Matrix I I ℤ) (θ:I->ℝ) (j:I):ℝ:=
  ∑ i,(A i j:ℝ)*θ i
 let bZ {I:Type} [Fintype I] (p:ℕ) (A:Matrix I I ℤ):Prop:=
  ∀ w:I->ℤ,(∑ i,((A*ᵥ w) i:ℝ)^2)=(p:ℝ)^2*(∑ i,(w i:ℝ)^2)
 let eJ {I:Type} [Fintype I] (u:I->ℝ):ℝ:=∑ i,(u i)^2
 let eH {I:Type} [Fintype I] (w:I->ℤ):ℝ:=
  Real.sqrt (eJ (fun i=>(w i:ℝ)))
 let eo (d:ℕ) (t:ℝ):ℝ:=
  (∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*t*u)*(1-u^2)^(((d:ℝ)-3)/2))/
  (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))
 let comparison {n:ℕ} (w:Fin (4+n)->ℤ) (u:Fin (4+n)->ℝ):ℝ:=
  Real.cos (pairing (eX w) (eX u))*
   eo 4 (eH (eC w)*Real.sqrt (eJ (eC u)))
 have zG {I:Type} [Fintype I] [DecidableEq I] (A:Matrix I I ℤ) (L:ℕ)
   (h:∀ w:I->ℤ,(∑ t,((A*ᵥ w) t)^2)=(L:ℤ)^2*∑ t,(w t)^2):
   A.transpose *A=(L:ℤ)^2•(1:Matrix I I ℤ):=by
  classical
  have pair (x y:I->ℤ):
    (∑ t,(A*ᵥ x) t*(A*ᵥ y) t)=(L:ℤ)^2*∑ t,x t*y t:=by
   have e:=h (x+y)
   rw [Matrix.mulVec_add] at e
   simp only [Pi.add_apply,add_sq,Finset.sum_add_distrib] at e
   have hx:=h x
   have hy:=h y
   simp_rw [mul_assoc (2:ℤ),← Finset.mul_sum] at e
   nlinarith only [e,hx,hy]
  ext i j
  have e:=pair (Pi.single i 1) (Pi.single j 1)
  simp only [Matrix.mulVec_single_one,Matrix.mul_apply,Matrix.transpose_apply,Matrix.smul_apply,smul_eq_mul,
   Matrix.one_apply] at *
  have single:(∑ t,Pi.single i (1:ℤ) t *Pi.single j (1:ℤ) t)=
    (if i=j then (1:ℤ) else 0):=by
   rw [Finset.sum_eq_single i]
   ·by_cases h:i=j<;>simp [h]
   ·intro x _ hx
    simp [Pi.single_eq_of_ne hx]
   ·simp
  simpa only [single,Matrix.col_apply] using e
 have j1 {I:Type} [Fintype I] [DecidableEq I]
   (A:Matrix I I ℤ) (L:ℕ) (hL:0<L)
   (h:∀ w:I->ℤ,(∑ t,((A*ᵥ w) t)^2)=(L:ℤ)^2*∑ t,(w t)^2):
   ∃ O:Matrix.unitaryGroup I ℝ,∀ i j,(O.val i j)=(A i j:ℝ)/L:=by
  classical
  let O:=Matrix.of (fun i j=>(A i j:ℝ)/L)
  refine ⟨⟨O,Matrix.mem_unitaryGroup_iff'.mpr ?_⟩,fun _ _=>rfl⟩
  have g:=zG A L h
  ext i j
  have e:=congrArg (fun M:Matrix I I ℤ=>M i j) g
  change (∑ t,(A t i:ℤ)*(A t j:ℤ))=(L:ℤ)^2*(if i=j then 1 else 0) at e
  have er:(∑ t,(A t i:ℝ)*(A t j:ℝ))=(L:ℝ)^2*(if i=j then 1 else 0):=by exact_mod_cast e
  simp only [Matrix.mul_apply,Matrix.star_apply,star_trivial,Matrix.one_apply,O,Matrix.of_apply]
  simp_rw [div_mul_div_comm,← sum_div]
  rw [er]
  have hl:(L:ℝ)≠0:=by exact_mod_cast hL.ne'
  field_simp
 let cu:Prop:=∀ n:ℕ,0<n->∀ L J:ℕ,0<L->0<J→
   ∀ A:Fin J->Matrix (Fin (4+n)) (Fin (4+n)) ℤ,(∀ l,bZ L (A l))→
   ∀ W:Finset (Fin (4+n)->ℤ),∀ T e:ℝ,0<T->0<e→
   ∃ (k:ℕ) (H:Fin k->Matrix.unitaryGroup (Fin (4+n)) ℝ),0<k∧
    (∀ i s t,∃ q:ℚ,(H i).val s t=(q:ℝ))∧
    ∀ u:Fin (4+n)->ℝ,eJ u≤T->∀ w∈W,
     |avg (fun i=>avg (fun l=>comparison w (pull (A l) ((H i).val.transpose *ᵥ u))))-
      eo (4+n) (eH w*(L*Real.sqrt (eJ u)))| ≤e
 have lN {G:Type} [Group G] [TopologicalSpace G]
   [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G]
   [BorelSpace G] [SecondCountableTopology G] (μ:Measure G)
   [μ.IsHaarMeasure] [IsProbabilityMeasure μ]:μ.IsMulRightInvariant:=by
  constructor
  intro g
  let:IsProbabilityMeasure (μ.map (fun x=>x*g)):=
   Measure.isProbabilityMeasure_map (by fun_prop)
  calc
   μ.map (fun x=>x*g)=Measure.haarMeasure ⊤:=
    ((Measure.haarMeasure_eq_iff ⊤ _).mpr (by simp)).symm
   _=μ:=(Measure.haarMeasure_eq_iff ⊤ _).mpr (by simp)
 have vO {d:ℕ} (L:ℕ) (hL:0<L)
   (A:Matrix (Fin d) (Fin d) ℤ) (O H:Matrix.unitaryGroup (Fin d) ℝ)
   (hO:∀ i j,O.val i j=(A i j:ℝ)/L) (u:Fin d->ℝ):
   pull A (H.val.transpose *ᵥ u)=(H*O).val.transpose *ᵥ ((L:ℝ)•u):=by
  change _=(H.val*O.val).transpose *ᵥ ((L:ℝ)•u)
  rw [Matrix.transpose_mul,<-Matrix.mulVec_mulVec,Matrix.mulVec_smul,Matrix.mulVec_smul]
  funext j
  change (∑ i,(A i j:ℝ)*((H.val.transpose *ᵥ u) i))=
   (L:ℝ)*∑ i,O.val i j*((H.val.transpose *ᵥ u) i)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hO]
  field_simp [show (L:ℝ)≠0 by exact_mod_cast hL.ne']
 have DG {d:ℕ} (s:ℝ) (hs:0≤ s) (u:Fin d->ℝ):
   Real.sqrt (eJ (s•u))=s*Real.sqrt (eJ u):=by
  dsimp only [eJ]
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,←Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hs]
 have m3 {n:ℕ}
   [MeasurableSpace (Matrix.unitaryGroup (Fin (4+n)) ℝ)] [BorelSpace (Matrix.unitaryGroup (Fin (4+n)) ℝ)]
   [MeasurableSpace (Matrix.unitaryGroup (Fin 4) ℝ)] [BorelSpace (Matrix.unitaryGroup (Fin 4) ℝ)]
   (μ:Measure (Matrix.unitaryGroup (Fin (4+n)) ℝ))
   [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
   (ν:Measure (Matrix.unitaryGroup (Fin 4) ℝ)) [ν.IsMulLeftInvariant] [IsProbabilityMeasure ν]
   (L:ℕ) (hL:0<L) (A:Matrix (Fin (4+n)) (Fin (4+n)) ℤ)
   (hA:bZ L A) (w:Fin (4+n)->ℤ) (u:Fin (4+n)->ℝ):
   (∫ H,comparison w (pull A (H.val.transpose *ᵥ u)) ∂μ)=
    eo (4+n) (eH w*(L*Real.sqrt (eJ u))):=by
  let:CompactSpace (Matrix.unitaryGroup (Fin (4+n)) ℝ):=cb _
  let:SecondCountableTopology (Matrix (Fin (4+n)) (Fin (4+n)) ℝ):=
   inferInstanceAs (SecondCountableTopology (Fin (4+n)->Fin (4+n)->ℝ))
  let:SecondCountableTopology (Matrix.unitaryGroup (Fin (4+n)) ℝ):=
   (show Topology.IsEmbedding (fun R:Matrix.unitaryGroup (Fin (4+n)) ℝ=>(R.val:Matrix (Fin (4+n)) (Fin (4+n)) ℝ)) from ⟨⟨rfl⟩,Subtype.val_injective⟩).secondCountableTopology
  let:μ.IsMulRightInvariant:=lN μ
  obtain ⟨O,hO⟩:=j1 A L hL (fun z=>by exact_mod_cast hA z)
  simp_rw [vO L hL A O _ hO]
  rw [show (∫ H,comparison w ((H*O).val.transpose *ᵥ ((L:ℝ)•u)) ∂μ)=_ from
   integral_mul_right_eq_self (fun H:Matrix.unitaryGroup (Fin (4+n)) ℝ=>
    comparison w (H.val.transpose *ᵥ ((L:ℝ)•u))) O]
  rw [ct μ ν,DG _ (by positivity)]
 have lO:Continuous (eo 4):=by
  dsimp only [eo];apply Continuous.div_const;apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous';change Continuous (fun z:ℝ×ℝ=>Real.cos (2*Real.pi*z.1*z.2)*
   (1-z.2^2)^((((4:ℕ):ℝ)-3)/2))
  apply Continuous.mul
  ·fun_prop
  ·exact (Real.continuous_rpow_const (by norm_num:0≤(((4:ℕ):ℝ)-3)/2)).comp (by fun_prop)
 have f8 {n:ℕ} {P:Type} [TopologicalSpace P]
   (w:P->Fin (4+n)->ℤ) (v:P->Fin (4+n)->ℝ)
   (hw:Continuous w) (hv:Continuous v):Continuous (fun p=>comparison (w p) (v p)):=by
  dsimp only [comparison,pairing,eJ,eH,eC,eX]
  apply Continuous.mul
  ·fun_prop
  ·apply lO.comp
   fun_prop
 have fA:cu:=by
  classical
  intro n hn L J hL hJ A hA W T e hT he;let M:=Real.sqrt T;let P:=↥W×(Fin (4+n)->↥(Set.Icc (-M) M));let:CompactSpace ↥(Set.Icc (-M) M):=isCompact_iff_compactSpace.mp isCompact_Icc;let:CompactSpace P:=inferInstanceAs (CompactSpace (↥W×(Fin (4+n)->↥(Set.Icc (-M) M))));let G:=Matrix.unitaryGroup (Fin (4+n)) ℝ;let:MeasurableSpace G:=borel _;let:BorelSpace G:=⟨rfl⟩;let:CompactSpace G:=cb _;let:MeasurableSpace (Matrix.unitaryGroup (Fin 4) ℝ):=borel _;let:BorelSpace (Matrix.unitaryGroup (Fin 4) ℝ):=⟨rfl⟩;let:CompactSpace (Matrix.unitaryGroup (Fin 4) ℝ):=cb _;let ν:Measure (Matrix.unitaryGroup (Fin 4) ℝ):=Measure.haarMeasure ⊤;let:IsProbabilityMeasure ν:=⟨Measure.haarMeasure_self⟩;let U (p:P) (i:Fin (4+n)):ℝ:=(p.2 i).val;have hU:Continuous U:=continuous_pi fun i=>continuous_subtype_val.comp
   ((continuous_apply i).comp continuous_snd)
  let F (l:Fin J) (z:G×P):=comparison z.2.1.val (pull (A l) (z.1.val.transpose *ᵥ U z.2));have hF (l:Fin J):Continuous (F l):=by
   apply f8 (n:=n) (P:=G×P)
    (fun z:G×P=>z.2.1.val) (fun z:G×P=>pull (A l) (z.1.val.transpose *ᵥ U z.2))
   ·exact continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
   ·have hm:Continuous (fun z:G×P=>z.1.val.transpose *ᵥ U z.2):=
     (continuous_subtype_val.comp continuous_fst).matrix_transpose.matrix_mulVec (hU.comp continuous_snd)
    dsimp only [pull];fun_prop
  let K:C(G×P,ℝ):=⟨fun z=>avg (fun l=>F l z),by
   exact continuous_const.mul (continuous_finsetSum _ fun l _=>hF l)⟩
  obtain ⟨μ,vB,DH,yX⟩:=dK (T:=P) (4+n);let:μ.IsHaarMeasure:=vB;let:IsProbabilityMeasure μ:=DH;obtain ⟨k,hk,H,hH,ye⟩:=yX K e he;refine ⟨k,H,hk,hH,?_⟩;intro u hu w hw;have oi (i:Fin (4+n)):u i∈Set.Icc (-M) M:=by
   have hi:(u i)^2≤eJ u:=
    Finset.single_le_sum (s:=Finset.univ) (fun j _=>sq_nonneg (u j)) (Finset.mem_univ i)
   have ha: |u i| ≤M:=(Real.le_sqrt (abs_nonneg _) hT.le).mpr (by simpa using hi.trans hu)
   exact abs_le.mp ha
  let p:P:=(⟨w,hw⟩,fun i=>⟨u i,oi i⟩);have hm (l:Fin J):Integrable (fun R:G=>F l (R,p)) μ:=
   ((hF l).comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hc:(∫ R,K (R,p) ∂μ)=eo (4+n) (eH w*(L*Real.sqrt (eJ u))):=by
   change (∫ R,(1/(Fintype.card (Fin J):ℝ))*∑ l,F l (R,p) ∂μ)=_;rw [integral_const_mul,integral_finsetSum _ (fun l _=>hm l)];have hval (l:Fin J):(∫ R,F l (R,p) ∂μ)=_:=m3 μ ν L hL (A l) (hA l) w u
   calc
    _=1/(Fintype.card (Fin J):ℝ)*∑ _l:Fin J,eo (4+n) (eH w*(L*Real.sqrt (eJ u))):=by
     congr 1;exact Finset.sum_congr rfl fun l _=>hval l
    _=_:=by simp [Fintype.card_fin,hJ.ne']
  have ha:=(ye p).le;rw [hc] at ha;simpa [K,F,p,U,avg,one_div] using ha
 exact @fA
end
section
open Polynomial Finset Matrix MeasureTheory Set Filter
open scoped Classical Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
lemma iZ:
 (let eC {R:Type} {n:ℕ} (v:Fin (4+n)->R) (i:Fin 4):R:=
   v (finSumFinEquiv (Sum.inl i))
  let eX {R:Type} {n:ℕ} (v:Fin (4+n)->R) (i:Fin n):R:=
   v (finSumFinEquiv (Sum.inr i))
  let pairing {I:Type} [Fintype I] (w:I->ℤ) (θ:I->ℝ):ℝ:=
   2*Real.pi*∑ i,(w i:ℝ)*θ i
  let avg {I:Type} [Fintype I] (f:I->ℝ):ℝ:=
   (1/(Fintype.card I:ℝ))*∑ i,f i
  let pull {I:Type} [Fintype I] (A:Matrix I I ℤ) (θ:I->ℝ) (j:I):ℝ:=
   ∑ i,(A i j:ℝ)*θ i
  let bZ {I:Type} [Fintype I] (p:ℕ) (A:Matrix I I ℤ):Prop:=
   ∀ w:I->ℤ,(∑ i,((A*ᵥ w) i:ℝ)^2)=(p:ℝ)^2*(∑ i,(w i:ℝ)^2)
  let eJ {I:Type} [Fintype I] (u:I->ℝ):ℝ:=∑ i,(u i)^2
  let eH {I:Type} [Fintype I] (w:I->ℤ):ℝ:=
   Real.sqrt (eJ (fun i=>(w i:ℝ)))
  let eo (d:ℕ) (t:ℝ):ℝ:=
   (∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*t*u)*(1-u^2)^(((d:ℝ)-3)/2))/
   (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))
  let comparison {n:ℕ} (w:Fin (4+n)->ℤ) (u:Fin (4+n)->ℝ):ℝ:=
   Real.cos (pairing (eX w) (eX u))*
    eo 4 (eH (eC w)*Real.sqrt (eJ (eC u)))
  ∀ n:ℕ,0<n->∀ L J:ℕ,0<L->0<J→
    ∀ A:Fin J->Matrix (Fin (4+n)) (Fin (4+n)) ℤ,(∀ l,bZ L (A l))→
    ∀ W:Finset (Fin (4+n)->ℤ),∀ T e:ℝ,0<T->0<e→
    ∃ (k:ℕ) (H:Fin k->Matrix.unitaryGroup (Fin (4+n)) ℝ),0<k∧
     (∀ i s t,∃ q:ℚ,(H i).val s t=(q:ℝ))∧
     ∀ u:Fin (4+n)->ℝ,eJ u≤T->∀ w∈W,
       |avg (fun i=>avg (fun l=>comparison w (pull (A l) ((H i).val.transpose *ᵥ u))))-
        eo (4+n) (eH w*(L*Real.sqrt (eJ u)))| ≤e)→
 (let eC {R:Type} {n:ℕ} (v:Fin (4+n)->R) (i:Fin 4):R:=
   v (finSumFinEquiv (Sum.inl i))
  let eX {R:Type} {n:ℕ} (v:Fin (4+n)->R) (i:Fin n):R:=
   v (finSumFinEquiv (Sum.inr i))
  let pairing {I:Type} [Fintype I] (w:I->ℤ) (θ:I->ℝ):ℝ:=
   2*Real.pi*∑ i,(w i:ℝ)*θ i
  let avg {I:Type} [Fintype I] (f:I->ℝ):ℝ:=
   (1/(Fintype.card I:ℝ))*∑ i,f i
  let pull {I:Type} [Fintype I] (A:Matrix I I ℤ) (θ:I->ℝ) (j:I):ℝ:=
   ∑ i,(A i j:ℝ)*θ i
  let bZ {I:Type} [Fintype I] (p:ℕ) (A:Matrix I I ℤ):Prop:=
   ∀ w:I->ℤ,(∑ i,((A*ᵥ w) i:ℝ)^2)=(p:ℝ)^2*(∑ i,(w i:ℝ)^2)
  let eJ {I:Type} [Fintype I] (u:I->ℝ):ℝ:=∑ i,(u i)^2
  let eH {I:Type} [Fintype I] (w:I->ℤ):ℝ:=
   Real.sqrt (eJ (fun i=>(w i:ℝ)))
  let eo (d:ℕ) (t:ℝ):ℝ:=
   (∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*t*u)*(1-u^2)^(((d:ℝ)-3)/2))/
   (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))
  let comparison {n:ℕ} (w:Fin (4+n)->ℤ) (u:Fin (4+n)->ℝ):ℝ:=
   Real.cos (pairing (eX w) (eX u))*
    eo 4 (eH (eC w)*Real.sqrt (eJ (eC u)))
  ∀ n:ℕ,0<n->∀ W:Finset (Fin (4+n)->ℤ),
    (∀ w∈W,eC w≠0)->∀ e:ℝ,0<e→
    ∃ (h J:ℕ) (R:Fin J->Matrix (Fin (4+n)) (Fin (4+n)) ℤ),0<h∧0<J∧
    (∀ i,bZ h (R i))∧
    (∀ S:Finset (Fin J),e*J<S.card→
     Function.Injective (Matrix.of (fun (j:S) i=>
       ((R j.val i (finSumFinEquiv (Sum.inl (0:Fin 4)))):ℚ))).mulVec)∧
    ∀ u:Fin (4+n)->ℝ,∀ w∈W, |avg (fun i=>comparison w (pull (R i) u))-
     eo (4+n) (eH w*((h:ℝ)*Real.sqrt (eJ u)))| ≤e):=by
 classical
 intro tK
 let eC {R:Type} {n:ℕ} (v:Fin (4+n)->R) (i:Fin 4):R:=
  v (finSumFinEquiv (Sum.inl i))
 let eX {R:Type} {n:ℕ} (v:Fin (4+n)->R) (i:Fin n):R:=
  v (finSumFinEquiv (Sum.inr i))
 let pairing {I:Type} [Fintype I] (w:I->ℤ) (θ:I->ℝ):ℝ:=
  2*Real.pi*∑ i,(w i:ℝ)*θ i
 let avg {I:Type} [Fintype I] (f:I->ℝ):ℝ:=
  (1/(Fintype.card I:ℝ))*∑ i,f i
 let pull {I:Type} [Fintype I] (A:Matrix I I ℤ) (θ:I->ℝ) (j:I):ℝ:=
  ∑ i,(A i j:ℝ)*θ i
 let bZ {I:Type} [Fintype I] (p:ℕ) (A:Matrix I I ℤ):Prop:=
  ∀ w:I->ℤ,(∑ i,((A*ᵥ w) i:ℝ)^2)=(p:ℝ)^2*(∑ i,(w i:ℝ)^2)
 have tL {I:Type} [Fintype I] {p q:ℕ} {A B:Matrix I I ℤ}
   (hA:bZ p A) (hB:bZ q B):bZ (p*q) (A*B):=by
  intro w
  rw [← Matrix.mulVec_mulVec,hA,hB,Nat.cast_mul,mul_pow,mul_assoc]
 have m4 {I J:Type} [Fintype I] [Fintype J] (f:I×J->ℝ):
   avg f=avg (fun i=>avg (fun j=>f (i,j))):=by
  simp only [avg,Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type,← mul_sum]
  ring
 have qQ {I:Type} [Fintype I] [Nonempty I] (f:I->ℝ) (a:ℝ)
   (h:∀ i, |f i| ≤a): |avg f| ≤a:=by
  have hp:(0:ℝ)<Fintype.card I:=by positivity
  dsimp only [avg]
  rw [abs_mul,abs_of_pos (one_div_pos.mpr hp),one_div,← div_eq_inv_mul,div_le_iff₀ hp]
  calc
   _≤∑ i, |f i| :=Finset.abs_sum_le_sum_abs _ _
   _≤∑ _i:I,a:=sum_le_sum (fun i _=>h i)
   _=_:=by simp [mul_comm]
 let eJ {I:Type} [Fintype I] (u:I->ℝ):ℝ:=∑ i,(u i)^2
 let eH {I:Type} [Fintype I] (w:I->ℤ):ℝ:=
  Real.sqrt (eJ (fun i=>(w i:ℝ)))
 have m5 {I:Type} [Fintype I] [Nonempty I] (B:Finset I) (e:ℝ) (he:0≤e)
   (f:I->ℝ) (all:∀ i, |f i| ≤1) (outside:∀ i∉B, |f i| ≤e)
   (sparse:(B.card:ℝ)≤e*Fintype.card I): |avg f| ≤2*e:=by
  classical
  have hp:0<(Fintype.card I:ℝ):=by positivity
  have point (i:I): |f i| ≤e+(if i∈B then 1 else 0):=by
   by_cases h:i∈B
   ·rw [if_pos h];linarith [all i]
   ·simpa [h] using outside i h
  have sum:=Finset.sum_le_sum (s:=univ) (fun i _=>point i)
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_boole,
   filter_mem_eq_inter,Finset.univ_inter] at sum
  dsimp only [avg]
  rw [abs_mul,abs_of_pos (one_div_pos.mpr hp),one_div,← div_eq_inv_mul,div_le_iff₀ hp]
  have As:=abs_sum_le_sum_abs (s:=univ) (f:=f)
  nlinarith only [As,sum,sparse]
 have dr {ι:Type} [Fintype ι] (r:ι->ℚ):
   ∃ D:ℕ,0<D∧∃ v:ι->ℤ,∀ i,(v i:ℚ)=D*r i:=by
  classical
  let D:=∏ i,(r i).den
  have hp:0<D:=Finset.prod_pos (fun i _=>(r i).pos)
  refine ⟨D,hp,fun i=>(r i).num*(D/(r i).den:ℕ),?_⟩
  intro i
  have dT:(r i).den∣D:=Finset.dvd_prod_of_mem _ (mem_univ i)
  have he:(D/(r i).den:ℕ)*(r i).den=D:=Nat.div_mul_cancel dT
  have AJ:=Rat.num_div_den (r i)
  change (↑((r i).num*((D/(r i).den:ℕ):ℤ)):ℚ)=D*r i
  simp only [Int.cast_mul,Int.cast_natCast]
  have eQ:((D/(r i).den:ℕ):ℚ)*((r i).den:ℚ)=D:=by exact_mod_cast he
  have ne:((r i).den:ℚ)≠0:=by exact_mod_cast (r i).den_nz
  calc
   _=(D:ℚ)*(((r i).num:ℚ)/(r i).den):=by field_simp;linear_combination (r i).num*eQ
   _=_:=congrArg (fun x:ℚ=>D*x) AJ
 have cJ {I J:Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
   (A:Matrix J I ℤ) (hinj:Function.Injective (A.map (Int.castRingHom ℚ)).mulVec):
   ∃ D:ℕ,0<D∧∃ B:Matrix I J ℤ,
    ∀ θ:I->ℝ,∀ i,(∑ j,(B i j:ℝ)*∑ s,(A j s:ℝ)*θ s)=D*θ i:=by
  classical
  let A' :=A.map (Int.castRingHom ℚ)
  obtain ⟨g,hg⟩:=A'.toLin'.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  let L:=LinearMap.toMatrix' g
  have hL:L*A' =1:=by
   have h:=congrArg LinearMap.toMatrix' hg;simpa only [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_toLin',LinearMap.toMatrix'_id] using h
  obtain ⟨D,hD,v,hv⟩:=dr (fun p:I×J=>L p.1 p.2)
  let B:Matrix I J ℤ:=Matrix.of (fun i j=>v (i,j))
  have Ba (i:I) (j:J):(B i j:ℚ)=D*L i j:=hv (i,j)
  have ident (i s:I):(∑ j,(B i j:ℝ)*(A j s:ℝ))=if i=s then D else 0:=by
   have e:=congrArg (fun M:Matrix I I ℚ=>M i s) hL;change (∑ j,L i j*(A j s:ℚ))=(1:Matrix I I ℚ) i s at e;have z:(∑ j,(B i j:ℚ)*(A j s:ℚ))=(if i=s then (D:ℚ) else 0):=by
    simp_rw [Ba,mul_assoc];rw [← mul_sum,e,Matrix.one_apply];split_ifs<;>simp
   exact_mod_cast z
  refine ⟨D,hD,B,?_⟩
  intro θ i
  simp_rw [mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← sum_mul,ident]
  simp
 let eo (d:ℕ) (t:ℝ):ℝ:=
  (∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*t*u)*(1-u^2)^(((d:ℝ)-3)/2))/
  (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))
 let comparison {n:ℕ} (w:Fin (4+n)->ℤ) (u:Fin (4+n)->ℝ):ℝ:=
  Real.cos (pairing (eX w) (eX u))*
   eo 4 (eH (eC w)*Real.sqrt (eJ (eC u)))
 let gF:Prop:=∀ n:ℕ,0<n->∀ W:Finset (Fin (4+n)->ℤ),
   (∀ w∈W,eC w≠0)->∀ e:ℝ,0<e→
   ∃ (h J:ℕ) (R:Fin J->Matrix (Fin (4+n)) (Fin (4+n)) ℤ),0<h∧0<J∧
   (∀ i,bZ h (R i))∧
   (∀ S:Finset (Fin J),e*J<S.card→
    Function.Injective (Matrix.of (fun (j:S) i=>
     ((R j.val i (finSumFinEquiv (Sum.inl (0:Fin 4)))):ℚ))).mulVec)∧
   ∀ u:Fin (4+n)->ℝ,∀ w∈W, |avg (fun i=>comparison w (pull (R i) u))-
    eo (4+n) (eH w*((h:ℝ)*Real.sqrt (eJ u)))| ≤e
 have Bb {I:Type} [Fintype I] [DecidableEq I] (H:Matrix.unitaryGroup I ℝ) (u:I->ℝ):
   (∑ i,((H.val*ᵥ u) i)^2)=∑ i,(u i)^2:=by
  have h:=Matrix.mem_unitaryGroup_iff'.mp H.property
  have ht:H.val.transpose*H.val=1:=by simpa [Matrix.star_eq_conjTranspose] using h
  change (∑ i,((H.val*ᵥ u) i)^2)=_
  simp only [pow_two]
  change (H.val*ᵥ u) ⬝ᵥ (H.val*ᵥ u)=u ⬝ᵥ u
  rw [← Matrix.dotProduct_transpose_mulVec,Matrix.mulVec_mulVec,ht,Matrix.one_mulVec]
 have bW {I J:Type} [Fintype I] [Fintype J] [DecidableEq I]
   (H:J->Matrix.unitaryGroup I ℝ)
   (rat:∀ k i j,∃ q:ℚ,(H k).val i j=(q:ℝ)):
   ∃ D:ℕ,0<D∧∃ B:J->Matrix I I ℤ,
    (∀ k i j,(B k i j:ℝ)=D*(H k).val i j)∧
    (∀ k (w:I->ℤ),(∑ t,((B k*ᵥ w) t:ℝ)^2)=(D:ℝ)^2*∑ t,(w t:ℝ)^2)∧
    ∀ k,Function.Injective ((B k).map (Int.castRingHom ℚ)).transpose.mulVec:=by
  classical
  choose q hq using rat
  obtain ⟨D,hD,v,hv⟩:=dr (fun t:J×I×I=>q t.1 t.2.1 t.2.2)
  let B (k:J):Matrix I I ℤ:=Matrix.of (fun i j=>v (k,i,j))
  have Ba (k:J) (i j:I):(B k i j:ℝ)=D*(H k).val i j:=by
   rw [hq];exact_mod_cast hv (k,i,j)
  have Rd:(D:ℝ)≠0:=by exact_mod_cast hD.ne'
  refine ⟨D,hD,B,Ba,?_,?_⟩
  ·intro k w
   have e (t:I):((B k*ᵥ w) t:ℝ)=D*((H k).val*ᵥ (fun i=>(w i:ℝ))) t:=by
    simp only [Matrix.mulVec,dotProduct,Int.cast_sum,Int.cast_mul,Ba,mul_assoc,Finset.mul_sum]
   simp only [e,mul_pow,← Finset.mul_sum,Bb]
  ·intro k u u' hu
   have Lz (t:I):((H k).val.transpose *ᵥ (fun i=>(u i:ℝ))) t=
     ((H k).val.transpose *ᵥ (fun i=>(u' i:ℝ))) t:=by
    have eq:=congrFun hu t
    change ∑ j,(B k j t:ℚ)*u j=∑ j,(B k j t:ℚ)*u' j at eq
    have er:∑ j,(B k j t:ℝ)*(u j:ℝ)=∑ j,(B k j t:ℝ)*(u' j:ℝ):=by exact_mod_cast eq
    simp only [Ba,mul_assoc,← Finset.mul_sum] at er
    exact mul_left_cancel₀ Rd er
   have eq:=congrArg ((H k).val.mulVec) (funext Lz);have ht:(H k).val*(H k).val.transpose=1:=by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (H k).property
   simp only [Matrix.mulVec_mulVec,ht,Matrix.one_mulVec] at eq;funext j;exact_mod_cast congrFun eq j
 have BS {I J:Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
   (S:Finset (I×J)) (b:ℝ) (hb:(Fintype.card I:ℝ)*b<S.card):
   ∃ i:I,b<((Finset.univ.filter (fun j=>(i,j)∈S)).card:ℝ):=by
  classical
  by_contra! no
  have hsum:=Finset.sum_le_sum (s:=univ) (fun i _=>no i)
  have eq:(∑ i:I,((Finset.univ.filter (fun j:J=>(i,j)∈S)).card:ℝ))=S.card:=by
   calc
    _=∑ i:I,∑ j:J,if (i,j)∈S then (1:ℝ) else 0:=by simp
    _=∑ p:I×J,if p∈S then (1:ℝ) else 0:=(Fintype.sum_prod_type (fun p:I×J=>if p∈S then (1:ℝ) else 0)).symm
    _=_:=by simp
  rw [eq] at hsum
  have hh:(S.card:ℝ)≤(Fintype.card I:ℝ)*b:=by simpa using hsum
  exact hb.not_ge hh
 have Bc {D I J:Type} [Fintype D] [Fintype I] [Fintype J]
   [DecidableEq I] [DecidableEq J] (o7:D) (e:ℝ)
   (A:J->Matrix D D ℤ) (B:I->Matrix D D ℤ)
   (rank:∀ S:Finset J,e*Fintype.card J<S.card→
    Function.Injective (Matrix.of (fun (j:S) i=>(A j.val i o7:ℚ))).mulVec)
   (inv:∀ i,Function.Injective ((B i).map (Int.castRingHom ℚ)).transpose.mulVec):
   ∀ S:Finset (I×J),e*Fintype.card (I×J)<S.card→
    Function.Injective (Matrix.of (fun (j:S) i=>((B j.val.1*A j.val.2) i o7:ℚ))).mulVec:=by
  classical
  intro S hS
  have KV:(Fintype.card I:ℝ)*(e*Fintype.card J)<S.card:=by
   simpa only [Fintype.card_prod,Nat.cast_mul,mul_left_comm] using hS
  obtain ⟨i,hi⟩:=BS S _ KV
  let U:=Finset.univ.filter (fun j=>(i,j)∈S)
  intro x y uE
  apply inv i
  apply rank U hi
  funext j
  have k5:(i,j.val)∈S:=(Finset.mem_filter.mp j.property).2
  have val (w:D->ℚ):(∑ t,(A j.val t o7:ℚ)*((((B i).map (Int.castRingHom ℚ)).transpose *ᵥ w) t))=
    ∑ t,((B i*A j.val) t o7:ℚ)*w t:=by
   simp only [Matrix.mul_apply,Matrix.mulVec,dotProduct,Matrix.transpose_apply,Matrix.map_apply,
    Int.coe_castRingHom,Int.cast_sum,Int.cast_mul,mul_sum,sum_mul]
   rw [sum_comm]
   apply sum_congr rfl
   intro t _
   apply sum_congr rfl
   intro z _
   ring
  have h:=congrFun uE ⟨(i,j.val),k5⟩
  change (∑ t,(A j.val t o7:ℚ)*_)=(∑ t,(A j.val t o7:ℚ)*_)
  rw [val x,val y]
  exact h
 have Bd {I:Type} [Fintype I] (A B:Matrix I I ℤ) (θ:I->ℝ):
   pull (B*A) θ=pull A (pull B θ):=by
  funext j
  simp only [pull,Matrix.mul_apply,Int.cast_sum,Int.cast_mul,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro t _
  ring
 have j2 {I:Type} [Fintype I] [DecidableEq I] (D:ℕ)
   (B:Matrix I I ℤ) (H:Matrix.unitaryGroup I ℝ)
   (hB:∀ i j,(B i j:ℝ)=D*H.val i j) (u:I->ℝ):
   pull B u=H.val.transpose *ᵥ (fun i=>(D:ℝ)*u i):=by
  funext j
  simp only [pull,hB,Matrix.mulVec,dotProduct,Matrix.transpose_apply]
  apply sum_congr rfl
  intro i _
  ring
 have rV {I:Type} [Fintype I] [DecidableEq I]
   (H:Matrix.unitaryGroup I ℝ) (u:I->ℝ):
   eJ (H.val.transpose *ᵥ u)=eJ u:=by
  exact Bb (⟨_,Matrix.transpose_mem_unitaryGroup_iff.mpr H.property⟩:Matrix.unitaryGroup I ℝ) u
 have Fk {I:Type} [Fintype I] (r:ℝ) (u:I->ℝ):
   eJ (fun i=>r*u i)=r^2*eJ u:=by simp [eJ,mul_pow,Finset.mul_sum]
 have vP {d k J:ℕ} [NeZero d] (h k₀ :ℕ) (e:ℝ)
   (A:Fin J->Matrix (Fin d) (Fin d) ℤ) (B:Fin k->Matrix (Fin d) (Fin d) ℤ)
   (hA:∀ j,bZ h (A j)) (hB:∀ i,bZ k₀ (B i))
   (rank:∀ S:Finset (Fin J),e*J<S.card→
    Function.Injective (Matrix.of (fun (j:S) i=>(A j.val i 0:ℚ))).mulVec)
   (hinv:∀ i,Function.Injective ((B i).map (Int.castRingHom ℚ)).transpose.mulVec):
   ∃ R:Fin (k*J)->Matrix (Fin d) (Fin d) ℤ,(∀ t,bZ (k₀*h) (R t))∧
    (∀ S:Finset (Fin (k*J)),e*(k*J:ℕ)<S.card→
     Function.Injective (Matrix.of (fun (j:S) i=>(R j.val i 0:ℚ))).mulVec)∧
    ∀ f:Matrix (Fin d) (Fin d) ℤ->ℝ,avg (fun t=>f (R t))=
     avg (fun i=>avg (fun j=>f (B i*A j))):=by
  classical
  let E:Fin k×Fin J≃Fin (k*J):=finProdFinEquiv
  let R (t:Fin (k*J)):=B (E.symm t).1*A (E.symm t).2
  refine ⟨R,fun t=>tL (hB _) (hA _),?_,?_⟩
  ·intro S hS
   let U:=S.map E.symm.toEmbedding;have n6:U.card=S.card:=Finset.card_map _;have h:=Bc (0:Fin d) e A B (by simpa using rank) hinv U
    (by simpa only [Fintype.card_prod,Fintype.card_fin,n6] using hS)
   intro w w' Re;apply h;funext j;obtain ⟨t,ht,Pb⟩:=Finset.mem_map.mp j.property;have val:=congrFun Re ⟨t,ht⟩;change (∑ i,((B j.val.1*A j.val.2) i 0:ℚ)*w i)=
    ∑ i,((B j.val.1*A j.val.2) i 0:ℚ)*w' i
   change E.symm t=j.val at Pb;rw [← Pb];exact val
  ·intro f
   rw [← m4 (fun t:Fin k×Fin J=>f (B t.1*A t.2))];simp only [avg,Fintype.card_fin,Fintype.card_prod];rw [E.symm.sum_comp (fun t:Fin k×Fin J=>f (B t.1*A t.2))]
 have d8 {d:ℕ} [NeZero d] (hd:2≤d)
   {ι:Type} [Fintype ι] (t:ι->ℚ) (ht:Function.Injective t)
   (n6:2*(d-1)<Fintype.card ι) (w:Fin d->ℚ)
   (hz:∀ j,w 0*(∑ i:Fin d,(t j)^(2*i.val))-
    2*∑ i:Fin d,w i*(t j)^i.val=0):w=0:=by
  classical
  let A:ℚ[X]:=∑ i:Fin d,monomial (2*i.val) (w 0)
  let B:ℚ[X]:=∑ i:Fin d,monomial i.val (2*w i)
  have Rf:A.natDegree≤2*(d-1):=
   natDegree_sum_le_of_forall_le _ _ fun i _=>(natDegree_monomial_le _).trans (by have:=i.isLt;omega)
  have Rg:B.natDegree≤d-1:=
   natDegree_sum_le_of_forall_le _ _ fun i _=>(natDegree_monomial_le _).trans (by have:=i.isLt;omega)
  have Qa:A=B:=by
   apply sub_eq_zero.mp;refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ ht ?_ ?_
   ·intro j
    simp only [eval_sub,A,B,eval_finsetSum,eval_monomial,Finset.mul_sum,mul_assoc] at hz ⊢;simpa [Finset.mul_sum,mul_assoc] using hz j
   ·exact lt_of_le_of_lt ((natDegree_sub_le A B).trans (max_le Rf (by omega))) n6
  let last:Fin d:=⟨d-1,by omega⟩
  have Fl:A.coeff (2*(d-1))=w 0:=
         by
   rw [show A=_ from rfl,finsetSum_coeff]
   rw [Finset.sum_eq_single last]
   ·simp [last]
   ·intro i _ hi
    exact coeff_monomial_of_ne _ (by
         have:i.val≠last.val:=fun h=>hi (Fin.ext h)
         dsimp [last] at this;omega)
   ·simp
  have NZ:w 0=0:=by
   rw [Qa,coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt Rg (by omega))] at Fl;exact Fl.symm
  have hB:B=0:=by rw [← Qa];simp [A,NZ]
  funext j
  have cj:=congrArg (fun p:ℚ[X]=>p.coeff j.val) hB
  change B.coeff j.val=(0:ℚ[X]).coeff j.val at cj
  have cB:B.coeff j.val=2*w j:=by
   rw [show B=_ from rfl,finsetSum_coeff,Finset.sum_eq_single j]
   ·simp
   ·intro i _ h7
    exact coeff_monomial_of_ne _ (fun h=>h7 (Fin.ext h.symm))
   ·simp
  rw [cB,coeff_zero] at cj
  change w j=0
  linarith
 have tM {ι R:Type} [Fintype ι] [DecidableEq ι] [CommRing R]
   (u w:ι->R):
   let D:=∑ i,(u i)^2
   let A:Matrix ι ι R:=fun i j=>(if i=j then D else 0)-2*u i*u j
   ∑ i,((A*ᵥ w) i)^2=D^2*∑ i,(w i)^2:=by
  classical
  dsimp only
  let D:=∑ i,(u i)^2
  let S:=∑ i,u i*w i
  have mw (i:ι):
    (∑ j,((if i=j then D else 0)-2*u i*u j)*w j)=D*w i-(2*u i)*S:=by
   simp only [sub_mul,Finset.sum_sub_distrib]
   simp [S,Finset.mul_sum,ite_mul,mul_assoc]
  change ∑ i,(∑ j,((if i=j then D else 0)-2*u i*u j)*w j)^2=_
  simp_rw [mw]
  calc
   _=∑ i,(D^2*(w i)^2-(4*D*S)*(u i*w i)+(4*S^2)*(u i)^2):=by
    apply Finset.sum_congr rfl;intro i _;ring
   _=_:=by
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,<-Finset.mul_sum,
     <-Finset.mul_sum]
    change D^2*_-(4*D*S)*S+(4*S^2)*D=D^2*_;ring
 have i0 {d:ℕ} [NeZero d] (hd:2≤d)
   {ι:Type} [Fintype ι] (t:ι->ℤ) (ht:Function.Injective t):
   ∃ L:ℕ,0<L∧∃ A:ι->Matrix (Fin d) (Fin d) ℤ,
    (∀ s (w:Fin d->ℤ),∑ i,((A s*ᵥ w) i)^2=(L:ℤ)^2*∑ i,(w i)^2)∧
    ∀ S:Finset ι,2*(d-1)<S.card→
     Function.Injective ((Matrix.of fun (s:S) (i:Fin d)=>(A s.val i 0:ℚ)).mulVec):=by
  classical
  let u (s:ι) (i:Fin d):=(t s)^i.val
  let D (s:ι):=∑ i,(u s i)^2
  have hD (s:ι):0<D s:=by
   apply Finset.sum_pos' (fun i _=>sq_nonneg _);exact ⟨0,mem_univ _,by simp [u]⟩
  let c (s:ι):=∏ j∈Finset.univ.erase s,D j
  have hc (s:ι):0<c s:=Finset.prod_pos fun j _=>hD j
  let Z:=∏ s,D s
  have hZ:0<Z:=Finset.prod_pos fun s _=>hD s
  have Uq (s:ι):c s*D s=Z:=Finset.prod_erase_mul _ _ (mem_univ s)
  let A (s:ι):Matrix (Fin d) (Fin d) ℤ:=Matrix.of fun i j=>
   c s*((if i=j then D s else 0)-2*u s i*u s j)
  have rg:(Z.toNat:ℤ)=Z:=Int.toNat_of_nonneg hZ.le
  refine ⟨Z.toNat,by omega,A, ?_, ?_⟩
  ·intro s w
   have hh:=tM (u s) w;let A' :Matrix (Fin d) (Fin d) ℤ:=fun i j=>(if i=j then D s else 0)-2*u s i*u s j
   change ∑ i,((A' *ᵥ w) i)^2=(D s)^2*∑ i,(w i)^2 at hh;have mw (i:Fin d):(A s*ᵥ w) i=c s*((A' *ᵥ w) i):=by
    simp only [A,A',Matrix.mulVec,dotProduct,Matrix.of_apply,Finset.mul_sum,mul_assoc]
   simp only [mw,mul_pow];rw [← Finset.mul_sum,hh,rg,<-mul_assoc,<-mul_pow,Uq]
  ·intro S hS
   let M:Matrix S (Fin d) ℚ:=Matrix.of fun s i=>(A s.val i 0:ℚ)
   change Function.Injective M.mulVec;change Function.Injective M.toLin';apply LinearMap.ker_eq_bot.mp;rw [LinearMap.ker_eq_bot'];intro w hw;refine d8 hd (fun s:S=>(t s.val:ℚ)) ?_ (by simpa using hS) w ?_
   ·intro a b hab
    change (t a.val:ℚ)=t b.val at hab;exact Subtype.ext (ht (by exact_mod_cast hab))
   ·intro j
    have e:=congrFun hw j;change (∑ i,(A j.val i 0:ℚ)*w i)=0 at e;have Ur:(c j.val:ℚ)≠0:=by exact_mod_cast (hc j.val).ne'
    have hr (i:Fin d):(A j.val i 0:ℚ)=
       (c j.val:ℚ)*((if i=0 then (D j.val:ℚ) else 0)-2*(t j.val:ℚ)^i.val):=by
     by_cases he:i=0<;>simp [A,u,he]
    simp_rw [hr,mul_assoc] at e;rw [← Finset.mul_sum] at e;have e' :=(mul_eq_zero.mp e).resolve_left Ur;have Us:(D j.val:ℚ)=∑ i:Fin d,(t j.val:ℚ)^(2*i.val):=by
     simp only [D,u,Int.cast_sum,Int.cast_pow];apply Finset.sum_congr rfl;intro i _;rw [← pow_mul,Nat.mul_comm]
    simp only [sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul,Finset.sum_ite_eq',
     Finset.mem_univ,if_true] at e'
    rw [← Us,mul_comm (w 0)];convert e' using 2;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;ring
 have BT {I J:Type} [Fintype I] [Fintype J]
   [DecidableEq I] [DecidableEq J] (A:Matrix J I ℤ)
   (hinj:Function.Injective (A.map (Int.castRingHom ℚ)).mulVec):
   ∃ C:ℝ,0≤C∧∀ (u:I->ℝ) (δ:ℝ),0≤δ→
    (∀ j,(∑ i,(A j i:ℝ)*u i)^2≤δ)->eJ u≤C*δ:=by
  classical
  obtain ⟨D,hD,B,hB⟩:=cJ A hinj
  let N:=∑ i,∑ j,(B i j:ℝ)^2
  have hN:0≤N:=by dsimp [N];positivity
  refine ⟨N*(Fintype.card J:ℝ),by positivity, ?_⟩
  intro u δ _ kQ
  let y (j:J):=∑ i,(A j i:ℝ)*u i
  have hy:∑ j,y j^2≤(Fintype.card J:ℝ)*δ:=by
   simpa using Finset.sum_le_sum (s:=univ) (fun j _=>kQ j)
  have W0:(1:ℝ)≤D:=by exact_mod_cast hD
  have one (i:I):(u i)^2≤(∑ j,(B i j:ℝ)^2)*((Fintype.card J:ℝ)*δ):=by
   have cs:=sum_mul_sq_le_sq_mul_sq univ (fun j=>(B i j:ℝ)) y;change (∑ j,(B i j:ℝ)*∑ i,(A j i:ℝ)*u i)^2≤_ at cs;rw [hB,mul_pow] at cs
   calc
    (u i)^2≤(D:ℝ)^2*(u i)^2:=by
     exact le_mul_of_one_le_left (sq_nonneg _) (by nlinarith)
    _≤_:=cs
    _≤_:=mul_le_mul_of_nonneg_left hy (by positivity)
  simpa [eJ,N,← Finset.sum_mul,mul_assoc] using Finset.sum_le_sum (s:=univ) (fun i _=>one i)
 have j3 {I J:Type} [Fintype I] [Fintype J]
   [DecidableEq I] [DecidableEq J] (A:Matrix J I ℤ) (b:ℝ)
   (rank:∀ S:Finset J,b<S.card→
    Function.Injective (Matrix.of (fun (j:S) i=>(A j.val i:ℚ))).mulVec):
   ∃ κ:ℝ,0<κ∧∀ u:I->ℝ,0<eJ u→
    ((univ.filter (fun j=>(∑ i,(A j i:ℝ)*u i)^2≤κ*eJ u)).card:ℝ)≤b:=by
  classical
  let K:={S:Finset J//b<S.card}
  have get (k:K):=BT (Matrix.of (fun (j:k.val) i=>A j.val i))
   (rank k.val k.property)
  choose C hC hc using get
  let M:=1+∑ k,C k
  have hM:0<M:=by
   dsimp [M];linarith [sum_nonneg (s:=univ) (fun k _=>hC k)]
  refine ⟨M⁻¹,inv_pos.mpr hM,?_⟩
  intro u hu
  let S:=univ.filter (fun j=>(∑ i,(A j i:ℝ)*u i)^2≤M⁻¹*eJ u)
  change (S.card:ℝ)≤b
  by_contra! big
  let k:K:=⟨S,big⟩
  have small (j:k.val):(∑ i,(A j.val i:ℝ)*u i)^2≤M⁻¹*eJ u:=
   (mem_filter.mp j.property).2
  have lower:=hc k u (M⁻¹*eJ u) (by positivity) small
  have less:C k<M:=by
   have:=single_le_sum (s:=univ) (f:=C) (fun l _=>hC l) (mem_univ k);dsimp [M];linarith
  have coef:C k*M⁻¹<1:=by rwa [← div_eq_mul_inv,div_lt_one hM]
  linarith only [mul_lt_mul_of_pos_right coef hu,show eJ u≤(C k*M⁻¹)*eJ u by simpa [mul_assoc] using lower]
 have wW (d:ℕ) (hd:3≤d) (t:ℝ): |eo d t| ≤1:=by
  let a:=((d:ℝ)-3)/2;let w (u:ℝ):=(1-u^2)^a;have ha:0≤a:=by
   dsimp [a];have vj:(3:ℝ)≤d:=by exact_mod_cast hd
   linarith
  have wc:Continuous w:=(Real.continuous_rpow_const ha).comp (show Continuous (fun u:ℝ=>1-u^2) by fun_prop);have cc:Continuous (fun u=>Real.cos (2*Real.pi*t*u)*w u):=by fun_prop
  have cG:0<∫ u in (-1:ℝ)..1,w u:=by
   apply intervalIntegral.intervalIntegral_pos_of_pos_on (wc.intervalIntegrable _ _)
   ·intro u hu
    apply Real.rpow_pos_of_pos;nlinarith [mul_pos (sub_pos.mpr hu.2) (show 0<u+1 by linarith [hu.1])]
   ·norm_num
  have non (u:ℝ) (hu:u∈Set.Icc (-1:ℝ) 1):0≤w u:=by
   apply Real.rpow_nonneg;nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (show 0≤u+1 by linarith [hu.1])]
  change |(∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*t*u)*w u)/(∫ u in (-1:ℝ)..1,w u)| ≤1
  rw [abs_div,abs_of_pos cG,div_le_one cG,abs_le];constructor
  ·rw [← intervalIntegral.integral_neg]
   apply intervalIntegral.integral_mono_on (by norm_num) (wc.neg.intervalIntegrable _ _) (cc.intervalIntegrable _ _);intro u hu;change-w u≤_;nlinarith only [mul_le_mul_of_nonneg_right (Real.neg_one_le_cos (2*Real.pi*t*u)) (non u hu)]
  ·apply intervalIntegral.integral_mono_on (by norm_num) (cc.intervalIntegrable _ _) (wc.intervalIntegrable _ _)
   intro u hu;exact mul_le_of_le_one_left (non u hu) (Real.cos_le_one _)
 have fQ {ι:Type} (d:ℕ) (hd:3≤d) (W:Finset ι)
   (L:ι->ℝ) (hL:∀ w∈W,0<L w) (e:ℝ) (he:0<e):
   ∃ D:ℝ,0≤D∧∀ t,D≤t->∀ w∈W, |eo d (L w*t)| ≤e:=by
  have ha:0≤((d:ℝ)-3)/2:=by
   have vj:(3:ℝ)≤d:=by exact_mod_cast hd
   linarith
  have hc:=(Real.continuous_rpow_const ha).comp (show Continuous (fun u:ℝ=>1-u^2) by fun_prop)
  have ht:Tendsto (eo d) atTop (𝓝 0):=by
   dsimp only [eo];simpa using (OMA.ek.decay _ hc).div_const
    (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))
  have each (w:ι) (hw:w∈W):∀ᶠ t:ℝ in atTop, |eo d (L w*t)| ≤e:=by
   have h:=(ht.comp (tendsto_id.const_mul_atTop (hL w hw))).norm;simpa [Function.comp_def,Real.norm_eq_abs] using h.eventually_le_const (by simpa using he:‖(0:ℝ)‖<e)
  obtain ⟨D,hD⟩:=Filter.eventually_atTop.1 ((Finset.eventually_all W).mpr each)
  exact ⟨max 0 D,le_max_left _ _,fun t ht=>hD t ((le_max_right _ _).trans ht)⟩
 have j4 {n J:ℕ} (hJ:0<J)
   (R:Fin J->Matrix (Fin (4+n)) (Fin (4+n)) ℤ)
   (W:Finset (Fin (4+n)->ℤ)) (hW:∀ w∈W,eC w≠0)
   (e:ℝ) (he:0<e)
   (rank:∀ S:Finset (Fin J),e*J<S.card→
    Function.Injective (Matrix.of (fun (j:S) i=>
     ((R j.val i (finSumFinEquiv (Sum.inl (0:Fin 4)))):ℚ))).mulVec):
   ∃ T:ℝ,0<T∧∀ u:Fin (4+n)->ℝ,T≤eJ u->∀ w∈W,
    |avg (fun j=>comparison w (pull (R j) u))| ≤2*e:=by
  classical
  let A:=Matrix.of (fun (j:Fin J) i=>R j i (finSumFinEquiv (Sum.inl (0:Fin 4))))
  obtain ⟨κ,Ut,Jy⟩:=j3 A (e*J) rank
  have hL (w:Fin (4+n)->ℤ) (hw:w∈W):0<eH (eC w):=by
   apply Real.sqrt_pos.mpr;apply Finset.sum_pos'
   ·exact fun i _=>sq_nonneg _
   ·obtain ⟨i,hi⟩:=Function.ne_iff.mp (hW w hw)
    exact ⟨i,mem_univ _,sq_pos_of_ne_zero (by change ((eC w i:ℤ):ℝ)≠0;exact_mod_cast (show eC w i≠0 from hi))⟩
  obtain ⟨D,hD,far⟩:=fQ 4 (by decide) W (fun w=>eH (eC w)) hL e he
  refine ⟨D^2/κ+1,by positivity,?_⟩
  intro u hu w hw
  let B:=univ.filter (fun j=>(∑ i,(A j i:ℝ)*u i)^2≤κ*eJ u)
  have hq:0<eJ u:=lt_of_lt_of_le (by positivity) hu
  have hb:(B.card:ℝ)≤e*J:=Jy u hq
  have:Nonempty (Fin J):=⟨⟨0,hJ⟩⟩
  apply m5 B e he.le _ _ _ (by simpa using hb)
  ·intro j
   dsimp only [comparison];rw [abs_mul];exact mul_le_one₀ (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩) (abs_nonneg _)
    (wW 4 (by decide) _)
  ·intro j hj
   have hp:κ*eJ u<(∑ i,(A j i:ℝ)*u i)^2:=by
    simpa only [B,mem_filter,Finset.mem_univ,true_and,not_le] using hj
   have EI:(∑ i,(A j i:ℝ)*u i)^2≤eJ (eC (pull (R j) u)):=by
    exact single_le_sum (s:=univ) (f:=fun r:Fin 4=>(eC (pull (R j) u) r)^2)
     (fun r _=>sq_nonneg _) (mem_univ 0)
   have z7:D≤Real.sqrt (eJ (eC (pull (R j) u))):=by
    apply Real.le_sqrt_of_sq_le;have h1:D^2/κ≤eJ u:=by linarith
    have h2:=(div_le_iff₀ Ut).mp h1;linarith
   dsimp only [comparison];rw [abs_mul];exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)).trans
    (far _ z7 w hw)
 let cu:Prop:=∀ n:ℕ,0<n->∀ L J:ℕ,0<L->0<J→
   ∀ A:Fin J->Matrix (Fin (4+n)) (Fin (4+n)) ℤ,(∀ l,bZ L (A l))→
   ∀ W:Finset (Fin (4+n)->ℤ),∀ T e:ℝ,0<T->0<e→
   ∃ (k:ℕ) (H:Fin k->Matrix.unitaryGroup (Fin (4+n)) ℝ),0<k∧
    (∀ i s t,∃ q:ℚ,(H i).val s t=(q:ℝ))∧
    ∀ u:Fin (4+n)->ℝ,eJ u≤T->∀ w∈W,
     |avg (fun i=>avg (fun l=>comparison w (pull (A l) ((H i).val.transpose *ᵥ u))))-
      eo (4+n) (eH w*(L*Real.sqrt (eJ u)))| ≤e
 have sK (bounded:cu):gF:=by
  classical
  intro n hn W hw ε hε;let e:=ε/4;have he:0<e:=by dsimp [e];positivity
  obtain ⟨J,hJ⟩:=exists_nat_gt ((2*(4+n-1):ℕ)/e);have Rh:(0:ℝ)<((2*(4+n-1):ℕ):ℝ):=by exact_mod_cast (show 0<2*(4+n-1) by omega)
  have jR:0<(J:ℝ):=(div_pos Rh he).trans hJ;have DI:0<J:=by exact_mod_cast jR
  have:NeZero J:=⟨DI.ne'⟩;obtain ⟨L,hL,A,n3,DJ⟩:=i0 (d:=4+n) (by omega)
   (fun i:Fin J=>(i.val:ℤ)) (fun i j h=>Fin.ext (by change (i.val:ℤ)=(j.val:ℤ) at h;exact_mod_cast h))
  have H5 (l:Fin J):bZ L (A l):=fun w=>by exact_mod_cast n3 l w
  have rank (S:Finset (Fin J)) (hs:e*J<S.card):
    Function.Injective (Matrix.of (fun (j:S) i=>
     ((A j.val i (0:Fin (4+n))):ℚ))).mulVec:=by
   apply DJ
   have lo:=(div_lt_iff₀ he).mp hJ
   exact_mod_cast (show ((2*(4+n-1):ℕ):ℝ)<S.card by linarith)
  have f0:finSumFinEquiv (Sum.inl (0:Fin 4))=(0:Fin (4+n)):=Fin.ext rfl;obtain ⟨LA,N0,tail⟩:=j4 DI A W hw e he (by simpa only [f0] using rank);have Ri (w:Fin (4+n)->ℤ) (h:w∈W):0<eH w:=by
   obtain ⟨i,hi⟩:=Function.ne_iff.mp (hw w h);apply Real.sqrt_pos.mpr;apply Finset.sum_pos' (fun i _=>sq_nonneg _);refine ⟨finSumFinEquiv (Sum.inl i),mem_univ _,sq_pos_of_ne_zero ?_⟩;change (w (finSumFinEquiv (Sum.inl i)):ℝ)≠0;exact_mod_cast (show w (finSumFinEquiv (Sum.inl i))≠0 from hi)
  obtain ⟨D,hD,decay⟩:=fQ (4+n) (by omega) W eH Ri e he;let T:=max LA (D^2);have Uv:0<T:=N0.trans_le (le_max_left _ _);obtain ⟨k,H,hk,Rj,compact⟩:=bounded n hn L J hL DI A H5 W T e Uv he;have:NeZero k:=⟨hk.ne'⟩;obtain ⟨M,hM,B,Rk,hB,hinv⟩:=bW H Rj;obtain ⟨R,bB,LB,heq⟩:=vP L M e A B H5 hB rank hinv;refine ⟨M*L,k*J,R,Nat.mul_pos hM hL,Nat.mul_pos hk DI,bB,?_,?_⟩
  ·intro S hS
   rw [f0];apply LB;have hp:0≤((k*J:ℕ):ℝ):=by positivity
   have KC:e≤ε:=by dsimp [e];linarith
   exact (mul_le_mul_of_nonneg_right KC hp).trans_lt hS
  intro u w k5;let v (s:Fin (4+n)):=(M:ℝ)*u s;have N1 (i:Fin k):pull (B i) u=(H i).val.transpose *ᵥ v:=
   j2 M _ _ (Rk i) u
  have rad:(M*L:ℕ)*Real.sqrt (eJ u)=(L:ℝ)*Real.sqrt (eJ v):=by
   change ((M*L:ℕ):ℝ)*_=(L:ℝ)*Real.sqrt (eJ (fun s=>(M:ℝ)*u s));rw [Fk,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _)];push_cast;ring
  rw [heq (fun C=>comparison w (pull C u)),rad];simp only [Bd,N1];by_cases hbound:eJ v≤T
  ·have h:=compact v hbound w k5
   exact h.trans (by dsimp [e];linarith)
  ·have Fm:T≤eJ v:=le_of_not_ge hbound
   have hq:LA≤eJ v:=(le_max_left _ _).trans Fm;have Fn:=qQ (fun i:Fin k=>avg (fun l=>comparison w (pull (A l) ((H i).val.transpose *ᵥ v)))) (2*e)
    (fun i=>tail _ (by rwa [rV]) w k5)
   have Rl:D^2≤eJ v:=(le_max_right _ _).trans Fm;have CQ:D≤Real.sqrt (eJ v):=Real.le_sqrt_of_sq_le Rl;have Uw:(1:ℝ)≤L:=by exact_mod_cast hL
   have N2:=CQ.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) Uw);have Fo:=decay _ N2 w k5;refine (abs_sub _ _).trans ?_;dsimp only [e] at Fn Fo;linarith only [Fn,Fo,hε]
 exact sK tK
end
open Finset Matrix MeasureTheory Set Filter
open scoped Classical Topology
end aE.gF
open Finset Matrix
namespace OMA.aV
def H1:Prop:=
 let pairing {I:Type} [Fintype I] (w:I->ℤ) (θ:I->ℝ):ℝ:=
  2*Real.pi*∑ i,(w i:ℝ)*θ i
 let phase {I:Type} [Fintype I] (w:I->ℤ) (θ:I->ℝ):ℝ:=
  Real.cos (pairing w θ)
 let avg {I:Type} [Fintype I] (f:I->ℝ):ℝ:=
  (1/(Fintype.card I:ℝ))*∑ i,f i
 let eJ {I:Type} [Fintype I] (u:I->ℝ):ℝ:=∑ i,(u i)^2
 let c7:=Quaternion ℤ
 let j5:=Quaternion.equivProd ℤ
 let eP (N:ℕ):Finset c7:=
  let I:=Finset.Icc (-(N:ℤ)) (N:ℤ)
  ((I×ˢ (I×ˢ (I×ˢ I))).map j5.symm.toEmbedding).filter (fun q=>Quaternion.normSq q=N)
 let xG (q:Quaternion ℤ):Fin 4->ℤ:= ![q.re,q.imI,q.imJ,q.imK]
 let kG (p:ℕ):=↥(eP (p^2))
 let rW (p:ℕ) (θ:Fin 4->ℝ):ℝ:=
  avg (fun z:kG p=>phase (xG z.val) θ)
 ∀ (e:ℝ),0<e->∃ (q:ℕ) (C:ℝ),0<q∧0<C∧
   ∃ P:ℕ,∀ p:ℕ,P≤p->p.Prime->2<p->∀ θ:Fin 4->ℝ,
   (∀ z:Fin 4->ℤ,(C/p)^2≤eJ (fun i=>θ i-(z i:ℝ)/q))-> |rW p θ| ≤e
def H2:Prop:=
 let sq (u:Fin 4->ℝ):=∑ j,(u j)^2
 let ch (r:ℝ):=
  (∫ x in (-1:ℝ)..1,Real.cos (2*Real.pi*r*x)*(1-x^2)^(((4:ℝ)-3)/2))/
  (∫ x in (-1:ℝ)..1,(1-x^2)^(((4:ℝ)-3)/2))
 ∀ T e:ℝ,0<T->0<e->∃ n:ℕ,0<n∧
  ∃ O:Fin n->Matrix.unitaryGroup (Fin 4) ℝ,
   (∀ i k j,∃ q:ℚ,(O i).val k j=(q:ℝ))∧
   ∀ u v:Fin 4->ℝ,sq u≤T->sq v=1→
    |(n:ℝ)⁻¹*∑ i,Real.cos (2*Real.pi*(∑ k,u k*((O i).val*ᵥ v) k))-
     ch (Real.sqrt (sq u))| ≤e
end OMA.aV
namespace OMA.aV
open Finset Matrix MeasureTheory Set Filter
open scoped Classical Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 24000000 in
lemma main:H1->H2->OMA.ek.H2:=by
 classical
 intro minor xf;let c8:=Fin 4->ℝ;let bQ:=Fin 4->ℤ;let kJ (u:c8):ℝ:=∑ i,(u i)^2;let ch (r:ℝ):ℝ:=
  (∫ x in (-1:ℝ)..1,Real.cos (2*Real.pi*r*x)*(1-x^2)^(((4:ℝ)-3)/2))/
  (∫ x in (-1:ℝ)..1,(1-x^2)^(((4:ℝ)-3)/2))
 let dL (v:bQ) (θ:c8):ℝ:=
  Real.cos (2*Real.pi*∑ j,(v j:ℝ)*θ j)
 let a5 {I:Type} [Fintype I] (v:I->bQ) (θ:c8):ℝ:=
  (1/(Fintype.card I:ℝ))*∑ i,dL (v i) θ
 let cQ {I:Type} (r:ℕ) (v:I->bQ):Prop:=
  ∀ i,∑ j,(v i j)^2=(r:ℤ)^2
 let lP (q:ℕ) (C:ℝ) (r:ℕ) (θ:c8):Prop:=
  ∀ z:bQ,(C/(r:ℝ))^2≤kJ (fun i=>θ i-(z i:ℝ)/q)
 let vQ:Prop:=∀ e:ℝ,0<e→
  ∃ (q:ℕ) (C:ℝ),0<q∧0<C∧∀ M:ℝ,
   ∃ (r N:ℕ) (x:Fin N->bQ),
    M<r∧0<r∧0<N∧cQ r x∧
    ∀ θ,lP q C r θ-> |a5 x θ| ≤e
 let s6:Prop:=∀ e:ℝ,0<e→
  ∃ (q:ℕ) (C:ℝ),0<q∧0<C∧∀ T M:ℝ,
   ∃ (r N:ℕ) (x:Fin N->bQ),
    M<r∧0<r∧0<N∧cQ r x∧
    (∀ u:c8,kJ u≤T→
      |a5 x (fun k=>u k/(r:ℝ))-ch (Real.sqrt (kJ u))| ≤e)∧
    ∀ θ,lP q C r θ-> |a5 x θ| ≤e
 have rX (hs:s6):
   OMA.ek.H2:=by
  classical
  have Jz:=aE.gF.iZ aE.gF.fA
  let ky (x:Fin 4->ℤ):Matrix (Fin 4) (Fin 4) ℤ:=
   !![x 0,-x 1,-x 2,-x 3;
     x 1,x 0,-x 3,x 2;
     x 2,x 3,x 0,-x 1;
     x 3,-x 2,x 1,x 0]
  have G9 (x w:Fin 4->ℤ):
    (∑ i,((ky x*ᵥ w) i)^2)=(∑ i,(x i)^2)*(∑ i,(w i)^2):=by
   simp [ky,Matrix.mulVec,dotProduct,Fin.sum_univ_four]
   ring
  let oO (n p:ℕ) (x:Fin 4->ℤ):Matrix (Fin 4 ⊕ Fin n) (Fin 4 ⊕ Fin n) ℤ:=
   Matrix.fromBlocks (ky x) 0 0 (Matrix.diagonal (fun _=>(p:ℤ)))
  let np (n p:ℕ) (x:Fin 4->ℤ):Matrix (Fin (4+n)) (Fin (4+n)) ℤ:=
   (oO n p x).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  have Fp (n p:ℕ) (x:Fin 4->ℤ)
    (hn:(∑ i,(x i)^2)=(p:ℤ)^2) (w:Fin 4 ⊕ Fin n->ℤ):
    (∑ i,((oO n p x*ᵥ w) i)^2)=(p:ℤ)^2*(∑ i,(w i)^2):=by
   dsimp only [oO]
   rw [Matrix.fromBlocks_mulVec]
   simp only [zero_mulVec,add_zero,zero_add,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    Matrix.mulVec_diagonal,mul_pow,← Finset.mul_sum,G9,hn,mul_add]
   rfl
  have yY (n p:ℕ) (x:Fin 4->ℤ)
    (hn:(∑ i,(x i)^2)=(p:ℤ)^2) (w:Fin (4+n)->ℤ):
    (∑ i,(((np n p x*ᵥ w) i:ℤ):ℝ)^2)=
      (p:ℝ)^2*(∑ i,(w i:ℝ)^2):=by
   suffices h:(∑ i,((np n p x*ᵥ w) i)^2)=(p:ℤ)^2*(∑ i,(w i)^2) by
    exact_mod_cast h
   dsimp only [np]
   rw [Matrix.submatrix_mulVec_equiv]
   have a:=Fp n p x hn (w∘finSumFinEquiv)
   calc
    _=∑ i,((oO n p x*ᵥ (w∘finSumFinEquiv)) i)^2:=
      finSumFinEquiv.symm.sum_comp _
    _=_:=a.trans (congrArg (fun z:ℤ=>(p:ℤ)^2*z) (finSumFinEquiv.sum_comp (fun i=>(w i)^2)))
  have vR {ι:Type} [Fintype ι] (A:Matrix ι ι ℤ)
    (w:ι->ℤ) (θ:ι->ℝ):
    ∑ i,((A*ᵥ w) i:ℝ)*θ i=∑ j,(w j:ℝ)*(∑ i,(A i j:ℝ)*θ i):=by
   simp only [Matrix.mulVec,dotProduct,Int.cast_sum,Int.cast_mul,sum_mul,mul_sum]
   rw [sum_comm]
   apply sum_congr rfl
   intro j _
   apply sum_congr rfl
   intro i _
   ring
  let eC {R:Type} {n:ℕ} (v:Fin (4+n)->R) (i:Fin 4):R:=
   v (finSumFinEquiv (Sum.inl i))
  let eX {R:Type} {n:ℕ} (v:Fin (4+n)->R) (i:Fin n):R:=
   v (finSumFinEquiv (Sum.inr i))
  let pairing {I:Type} [Fintype I] (w:I->ℤ) (θ:I->ℝ):ℝ:=
   2*Real.pi*∑ i,(w i:ℝ)*θ i
  let phase {I:Type} [Fintype I] (w:I->ℤ) (θ:I->ℝ):ℝ:=
   Real.cos (pairing w θ)
  have Be (n p:ℕ) (x:Fin 4->ℤ) (w:Fin (4+n)->ℤ) (θ:Fin (4+n)->ℝ):
    pairing (np n p x*ᵥ w) θ=
      pairing (ky x*ᵥ eC w) (eC θ)+p*pairing (eX w) (eX θ):=by
   dsimp only [pairing]
   dsimp only [np]
   rw [Matrix.submatrix_mulVec_equiv]
   simp only [Equiv.symm_symm,Function.comp_apply]
   rw [← finSumFinEquiv.sum_comp (fun i:Fin (4+n)=>
    (((oO n p x*ᵥ (w∘finSumFinEquiv)) (finSumFinEquiv.symm i)):ℝ)*θ i)]
   simp only [Equiv.symm_apply_apply,Fintype.sum_sum_type,oO,Matrix.fromBlocks_mulVec,
    zero_mulVec,add_zero,zero_add,Sum.elim_inl,Sum.elim_inr,Matrix.mulVec_diagonal,
    Int.cast_mul,Int.cast_natCast,Function.comp_apply,eC,eX]
   change _=2*Real.pi*(∑ i,((ky x*ᵥ ((w∘finSumFinEquiv)∘ Sum.inl)) i:ℝ)*θ (finSumFinEquiv (Sum.inl i)))+_
   simp_rw [mul_assoc (p:ℝ),← mul_sum]
   ring
  have Bf (x:Fin 4->ℤ):ky (-x)=-ky x:=by
   ext i j;fin_cases i<;>fin_cases j<;>simp [ky]
  have s7 {I:Type} [Fintype I] (w:I->ℤ) (θ:I->ℝ):
    pairing (-w) θ=-pairing w θ:=by simp [pairing]
  have zH (n p:ℕ) (x:Fin 4->ℤ) (w:Fin (4+n)->ℤ) (θ:Fin (4+n)->ℝ):
    phase (np n p x*ᵥ w) θ+phase (np n p (-x)*ᵥ w) θ=
    2*phase (ky x*ᵥ eC w) (eC θ)*
      Real.cos (p*pairing (eX w) (eX θ)):=by
   simp only [phase,Be,Bf,Matrix.neg_mulVec,s7,Real.cos_add,
    Real.cos_neg,Real.sin_neg]
   ring
  have lQ {I α:Type} [Fintype I] [Fintype α] [Nonempty α]
    (p:ℕ) (A:α->Matrix I I ℤ)
    (norm:∀ a (w:I->ℤ),(∑ i,((A a*ᵥ w) i:ℝ)^2)=(p:ℝ)^2*(∑ i,(w i:ℝ)^2)):
    ∃ (j:ℕ) (G:Fin j->Matrix I I ℤ) (neg:Fin j->Fin j),0<j∧
      Function.Involutive neg∧(∀ i,G (neg i)=-(G i))∧
      (∀ i (w:I->ℤ),(∑ t,((G i*ᵥ w) t:ℝ)^2)=(p:ℝ)^2*(∑ t,(w t:ℝ)^2))∧
      ∀ (w:I->ℤ) (θ:I->ℝ),
       (1/(j:ℝ))*(∑ i,phase (G i*ᵥ w) θ)=
       (1/(Fintype.card α:ℝ))*(∑ a,phase (A a*ᵥ w) θ):=by
   classical
   let e:=(Fintype.equivFin (α ⊕ α)).symm
   let f:α ⊕ α->Matrix I I ℤ:=Sum.elim A (fun a=>-A a)
   let neg (i:Fin (Fintype.card (α ⊕ α))):=e.symm ((e i).swap)
   refine ⟨_,fun i=>f (e i),neg,Fintype.card_pos,?_,?_,?_,?_⟩
   ·intro i
    simp [neg]
   ·intro i
    dsimp [neg];rw [Equiv.apply_symm_apply];cases e i<;>simp [f]
   ·intro i w
    change (∑ t,((f (e i)*ᵥ w) t:ℝ)^2)=_;rcases h:e i with a|a
    · exact norm a w
    · simpa [f,Matrix.neg_mulVec] using norm a w
   ·intro w θ
    rw [e.sum_comp (fun v=>phase (f v*ᵥ w) θ)];simp only [Fintype.card_sum,Fintype.sum_sum_type,f,Sum.elim_inl,Sum.elim_inr,
      Matrix.neg_mulVec,phase,s7,Real.cos_neg,Nat.cast_add]
    have nz:(Fintype.card α:ℝ)≠0:=by positivity
    field_simp
  let avg {I:Type} [Fintype I] (f:I->ℝ):ℝ:=
   (1/(Fintype.card I:ℝ))*∑ i,f i
  let pull {I:Type} [Fintype I] (A:Matrix I I ℤ) (θ:I->ℝ) (j:I):ℝ:=
   ∑ i,(A i j:ℝ)*θ i
  let bZ {I:Type} [Fintype I] (p:ℕ) (A:Matrix I I ℤ):Prop:=
   ∀ w:I->ℤ,(∑ i,((A*ᵥ w) i:ℝ)^2)=(p:ℝ)^2*(∑ i,(w i:ℝ)^2)
  have tL {I:Type} [Fintype I] {p q:ℕ} {A B:Matrix I I ℤ}
    (hA:bZ p A) (hB:bZ q B):bZ (p*q) (A*B):=by
   intro w
   rw [← Matrix.mulVec_mulVec,hA,hB,Nat.cast_mul,mul_pow,mul_assoc]
  have fl {I:Type} [Fintype I] (A:Matrix I I ℤ) (w:I->ℤ) (θ:I->ℝ):
    phase (A*ᵥ w) θ=phase w (pull A θ):=by
   simp only [phase,pairing,pull,vR]
  have m4 {I J:Type} [Fintype I] [Fintype J] (f:I×J->ℝ):
    avg f=avg (fun i=>avg (fun j=>f (i,j))):=by
   simp only [avg,Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type,← mul_sum]
   ring
  have qQ {I:Type} [Fintype I] [Nonempty I] (f:I->ℝ) (a:ℝ)
    (h:∀ i, |f i| ≤a): |avg f| ≤a:=by
   have hp:(0:ℝ)<Fintype.card I:=by positivity
   dsimp only [avg]
   rw [abs_mul,abs_of_pos (one_div_pos.mpr hp),one_div,← div_eq_inv_mul,div_le_iff₀ hp]
   calc
    _≤∑ i, |f i| :=Finset.abs_sum_le_sum_abs _ _
    _≤∑ _i:I,a:=sum_le_sum (fun i _=>h i)
    _=_:=by simp [mul_comm]
  have yZ {ι κ:Type} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (n h p:ℕ) (R:ι->Matrix (Fin (4+n)) (Fin (4+n)) ℤ) (x:κ->Fin 4->ℤ)
    (hR:∀ i,bZ h (R i)) (hx:∀ j,(∑ s,(x j s)^2)=(p:ℤ)^2):
    ∃ (j:ℕ) (G:Fin j->Matrix (Fin (4+n)) (Fin (4+n)) ℤ) (neg:Fin j->Fin j),
      0<j∧Function.Involutive neg∧(∀ i,G (neg i)=-(G i))∧(∀ i,bZ (h*p) (G i))∧
      ∀ (w:Fin (4+n)->ℤ) (θ:Fin (4+n)->ℝ),
       avg (fun i=>phase (G i*ᵥ w) θ)=
        avg (fun i=>(Real.cos (p*pairing (eX w) (eX (pull (R i) θ))))*
         avg (fun j=>phase (ky (x j)*ᵥ eC w) (eC (pull (R i) θ)))):=by
   classical
   let M (a:ι×κ×Bool):=R a.1*np n p (if a.2.2 then-(x a.2.1) else x a.2.1)
   have hn (a:ι×κ×Bool):bZ (h*p) (M a):=by
    apply tL (hR a.1);apply yY;split<;>simpa using hx a.2.1
   obtain ⟨j,G,neg,hj,inv,hs,bB,he⟩:=lQ (h*p) M hn
   refine ⟨j,G,neg,hj,inv,hs,bB,?_⟩
   intro w θ
   change (1/(Fintype.card (Fin j):ℝ))*_=_
   rw [Fintype.card_fin,he]
   change avg (fun i=>phase (M i*ᵥ w) θ)=_
   rw [m4]
   congr 1
   funext i
   rw [m4]
   have N3 (k:κ):
      avg (fun z:Bool=>phase (M (i,k,z)*ᵥ w) θ)=
      Real.cos (p*pairing (eX w) (eX (pull (R i) θ)))*
       phase (ky (x k)*ᵥ eC w) (eC (pull (R i) θ)):=by
    dsimp only [avg]
    rw [Fintype.card_bool,Fintype.sum_bool]
    change (1/(2:ℝ))*(phase ((R i*np n p (-(x k)))*ᵥ w) θ+
      phase ((R i*np n p (x k))*ᵥ w) θ)=_
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,fl (R i),fl (R i)]
    have h:=zH n p (x k) w (pull (R i) θ)
    linarith only [h]
   simp_rw [N3]
   simp only [avg,← Finset.mul_sum]
   ring
  let eJ {I:Type} [Fintype I] (u:I->ℝ):ℝ:=∑ i,(u i)^2
  let eH {I:Type} [Fintype I] (w:I->ℤ):ℝ:=
   Real.sqrt (eJ (fun i=>(w i:ℝ)))
  have wv {I:Type} [Fintype I] (w z:I->ℤ) (θ:I->ℝ):
    phase w (fun i=>θ i-(z i:ℝ))=phase w θ:=by
   let k:ℤ:=∑ i,w i*z i
   have h:pairing w (fun i=>θ i-(z i:ℝ))=pairing w θ-(k:ℝ)*(2*Real.pi):=by
    simp only [k,pairing,mul_sub,sum_sub_distrib,Int.cast_sum,Int.cast_mul];ring
   dsimp only [phase]
   rw [h,Real.cos_sub_int_mul_two_pi]
  have JA {I:Type} [Fintype I] (f g:I->ℝ):
    avg f-avg g=avg (fun i=>f i-g i):=by simp [avg,sum_sub_distrib,mul_sub]
  have m5 {I:Type} [Fintype I] [Nonempty I] (B:Finset I) (e:ℝ) (he:0≤e)
    (f:I->ℝ) (all:∀ i, |f i| ≤1) (outside:∀ i∉B, |f i| ≤e)
    (sparse:(B.card:ℝ)≤e*Fintype.card I): |avg f| ≤2*e:=by
   classical
   have hp:0<(Fintype.card I:ℝ):=by positivity
   have point (i:I): |f i| ≤e+(if i∈B then 1 else 0):=by
    by_cases h:i∈B
    · rw [if_pos h];linarith [all i]
    · simpa [h] using outside i h
   have sum:=Finset.sum_le_sum (s:=univ) (fun i _=>point i)
   simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_boole,
    filter_mem_eq_inter,Finset.univ_inter] at sum
   dsimp only [avg]
   rw [abs_mul,abs_of_pos (one_div_pos.mpr hp),one_div,← div_eq_inv_mul,div_le_iff₀ hp]
   have As:=abs_sum_le_sum_abs (s:=univ) (f:=f)
   nlinarith only [As,sum,sparse]
  have vS {ι:Type} [Fintype ι] (n:ℕ)
    (R:ι->Matrix (Fin (4+n)) (Fin (4+n)) ℤ):
    ∃ K:ℝ,0<K∧∀ i (θ:Fin (4+n)->ℝ),
      eJ (eC (pull (R i) θ))≤K*eJ θ:=by
   let row (i:ι):=∑ a:Fin 4,∑ s,(R i s (finSumFinEquiv (Sum.inl a)):ℝ)^2
   have non (i:ι):0≤row i:=by dsimp [row];positivity
   refine ⟨1+∑ i,row i,by linarith [sum_nonneg (s:=univ) (fun i _=>non i)],?_⟩
   intro i θ
   have ei:=single_le_sum (s:=univ) (f:=row) (fun a _=>non a) (mem_univ i)
   calc
    _≤row i*eJ θ:=by
      dsimp [eJ,eC,pull,row];rw [sum_mul];exact sum_le_sum (fun a _=>sum_mul_sq_le_sq_mul_sq univ _ _)
    _≤_:=mul_le_mul_of_nonneg_right (by linarith) (by dsimp [eJ];positivity)
  have DK {I:Type} [Fintype I] (A:Matrix I I ℤ) (θ:I->ℝ) (p:ℝ):
    pull A (fun j=>p*θ j)=fun j=>p*pull A θ j:=by
   funext j
   simp only [pull,mul_sum]
   apply sum_congr rfl
   intro i _
   ring
  have zI {I:Type} [Fintype I] (w:I->ℤ) (θ:I->ℝ) (p:ℝ):
    pairing w (fun j=>p*θ j)=p*pairing w θ:=by
   dsimp only [pairing]
   simp_rw [mul_left_comm (w _:ℝ) p,← mul_sum]
   ring
  have zJ {I J:Type} [Fintype I] [Fintype J]
    (D q:ℕ) (hD:0<D) (hq:0<q)
    (T:I->J->ℤ) (θ:I->ℝ) (y:J->ℝ)
    (hinv:∀ i,∑ j,(T i j:ℝ)*y j=(D:ℝ)*θ i)
    (z:J->ℤ):
    ∃ v:I->ℤ,(∑ i,(θ i-(v i:ℝ)/(D*q:ℕ))^2)≤
      ((∑ i,∑ j,(T i j:ℝ)^2)/(D:ℝ)^2)*
       ∑ j,(y j-(z j:ℝ)/q)^2:=by
   classical
   let v (i:I):ℤ:=∑ j,T i j*z j
   let e (j:J):=y j-(z j:ℝ)/q
   have dR:(0:ℝ)<D:=by exact_mod_cast hD
   have qR:(0:ℝ)<q:=by exact_mod_cast hq
   have coord (i:I):
      θ i-(v i:ℝ)/(D*q:ℕ)=(∑ j,(T i j:ℝ)*e j)/D:=by
    simp only [e,mul_sub,← mul_div_assoc,sum_sub_distrib,← sum_div,hinv]
    dsimp [v]
    push_cast
    field_simp
   refine ⟨v,?_⟩
   simp_rw [coord,div_pow]
   rw [← sum_div,div_mul_eq_mul_div,sum_mul]
   apply div_le_div_of_nonneg_right _ (sq_nonneg _)
   apply Finset.sum_le_sum
   intro i _
   exact sum_mul_sq_le_sq_mul_sq univ (fun j=>(T i j:ℝ)) e
  have dr {ι:Type} [Fintype ι] (r:ι->ℚ):
    ∃ D:ℕ,0<D∧∃ v:ι->ℤ,∀ i,(v i:ℚ)=D*r i:=by
   classical
   let D:=∏ i,(r i).den
   have hp:0<D:=Finset.prod_pos (fun i _=>(r i).pos)
   refine ⟨D,hp,fun i=>(r i).num*(D/(r i).den:ℕ),?_⟩
   intro i
   have dT:(r i).den∣D:=Finset.dvd_prod_of_mem _ (mem_univ i)
   have he:(D/(r i).den:ℕ)*(r i).den=D:=Nat.div_mul_cancel dT
   have AJ:=Rat.num_div_den (r i)
   change (↑((r i).num*((D/(r i).den:ℕ):ℤ)):ℚ)=D*r i
   simp only [Int.cast_mul,Int.cast_natCast]
   have eQ:((D/(r i).den:ℕ):ℚ)*((r i).den:ℚ)=D:=by exact_mod_cast he
   have ne:((r i).den:ℚ)≠0:=by exact_mod_cast (r i).den_nz
   calc
    _=(D:ℚ)*(((r i).num:ℚ)/(r i).den):=by field_simp;linear_combination (r i).num*eQ
    _=_:=congrArg (fun x:ℚ=>D*x) AJ
  have cJ {I J:Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A:Matrix J I ℤ) (hinj:Function.Injective (A.map (Int.castRingHom ℚ)).mulVec):
    ∃ D:ℕ,0<D∧∃ B:Matrix I J ℤ,
      ∀ θ:I->ℝ,∀ i,(∑ j,(B i j:ℝ)*∑ s,(A j s:ℝ)*θ s)=D*θ i:=by
   classical
   let A' :=A.map (Int.castRingHom ℚ)
   obtain ⟨g,hg⟩:=A'.toLin'.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
   let L:=LinearMap.toMatrix' g
   have hL:L*A' =1:=by
    have h:=congrArg LinearMap.toMatrix' hg;simpa only [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_toLin',LinearMap.toMatrix'_id] using h
   obtain ⟨D,hD,v,hv⟩:=dr (fun p:I×J=>L p.1 p.2)
   let B:Matrix I J ℤ:=Matrix.of (fun i j=>v (i,j))
   have Ba (i:I) (j:J):(B i j:ℚ)=D*L i j:=hv (i,j)
   have ident (i s:I):(∑ j,(B i j:ℝ)*(A j s:ℝ))=if i=s then D else 0:=by
    have e:=congrArg (fun M:Matrix I I ℚ=>M i s) hL;change (∑ j,L i j*(A j s:ℚ))=(1:Matrix I I ℚ) i s at e;have z:(∑ j,(B i j:ℚ)*(A j s:ℚ))=(if i=s then (D:ℚ) else 0):=by
      simp_rw [Ba,mul_assoc];rw [← mul_sum,e,Matrix.one_apply];split_ifs<;>simp
    exact_mod_cast z
   refine ⟨D,hD,B,?_⟩
   intro θ i
   simp_rw [mul_sum,← mul_assoc]
   rw [Finset.sum_comm]
   simp_rw [← sum_mul,ident]
   simp
  have pX {I J:Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A:Matrix J I ℤ) (hinj:Function.Injective (A.map (Int.castRingHom ℚ)).mulVec):
    ∃ D:ℕ,0<D∧∃ C:ℝ,0<C∧∀ q:ℕ,0<q->∀ (θ:I->ℝ) (z:J->ℤ),
      ∃ v:I->ℤ,(∑ i,(θ i-(v i:ℝ)/(D*q:ℕ))^2)≤C*
       ∑ j,((∑ s,(A j s:ℝ)*θ s)-(z j:ℝ)/q)^2:=by
   obtain ⟨D,hD,B,hB⟩:=cJ A hinj
   let K:=(∑ i,∑ j,(B i j:ℝ)^2)/(D:ℝ)^2
   have hK:0≤K:=by dsimp [K];positivity
   refine ⟨D,hD,K+1,by positivity,?_⟩
   intro q hq θ z
   obtain ⟨v,hv⟩:=zJ D q hD hq B θ _ (hB θ) z
   refine ⟨v,hv.trans ?_⟩
   exact mul_le_mul_of_nonneg_right (show K≤K+1 by linarith) (by positivity)
  let away {I:Type} [Fintype I] (q:ℕ) (δ:ℝ) (θ:I->ℝ):Prop:=
   ∀ z:I->ℤ,(∃ i,¬ (q:ℤ)∣z i)->δ^2≤∑ i,(θ i-(z i:ℝ)/q)^2
  let s8 {I:Type} [Fintype I] (E:ℝ) (θ:I->ℝ):Prop:=
   ∃ z:I->ℤ,(∑ i,(θ i-(z i:ℝ))^2)≤E
  have m6 {I:Type} [Fintype I]
    (q:ℕ) (hq:0<q) (γ E:ℝ) (hE:E<γ^2) (θ:I->ℝ)
    (good:away q γ θ) (v:I->ℤ) (hv:(∑ i,(θ i-(v i:ℝ)/q)^2)≤E):
    s8 E θ:=by
   classical
   have Rm:∀ i,(q:ℤ)∣v i:=by
    intro i;by_contra h;exact (not_lt_of_ge (good v ⟨i,h⟩)) (hv.trans_lt hE)
   choose z hz using Rm
   refine ⟨z,?_⟩
   have he (i:I):(v i:ℝ)/q=z i:=by
    rw [hz];push_cast;field_simp
   simpa only [he] using hv
  have pG {I J K:Type} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] (A:K->Matrix J I ℤ)
    (hinj:∀ k,Function.Injective ((A k).map (Int.castRingHom ℚ)).mulVec):
    ∃ D:ℕ,0<D∧∃ C:ℝ,0<C∧
      ∀ q:ℕ,0<q->∀ (θ:I->ℝ) (k:K) (z:J->ℤ),
       ∃ v:I->ℤ,(∑ i,(θ i-(v i:ℝ)/(D*q:ℕ))^2)≤C*
        ∑ j,((∑ s,(A k j s:ℝ)*θ s)-(z j:ℝ)/q)^2:=by
   classical
   choose D hD C hC hf using (fun k=>pX (A k) (hinj k))
   let DL:=∏ k,D k
   let C₀ :=1+∑ k,C k
   have pos:0<DL:=prod_pos (fun i _=>hD i)
   have cp:0<C₀ :=by dsimp [C₀];linarith [Finset.sum_nonneg (s:=univ) (fun i _=>(hC i).le)]
   refine ⟨DL,pos,C₀,cp,?_⟩
   intro q hq θ k z
   obtain ⟨v,hv⟩:=hf k q hq θ z
   have div:D k∣DL:=Finset.dvd_prod_of_mem _ (mem_univ k)
   obtain ⟨l,hl⟩:=div
   have lp:l≠0:=by intro h;simp [hl,h] at pos
   refine ⟨fun i=>(l:ℤ)*v i,?_⟩
   have e (i:I):(((l:ℤ)*v i:ℤ):ℝ)/(DL*q:ℕ)=(v i:ℝ)/(D k*q:ℕ):=by
    rw [hl];push_cast;field_simp
   simp only [e]
   refine hv.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
   have z:=Finset.single_le_sum (s:=univ) (f:=C) (fun i _=>(hC i).le) (mem_univ k)
   dsimp [C₀];linarith
  let mask {I J:Type} [DecidableEq J] (A:Matrix J I ℤ) (S:Finset J):Matrix J I ℤ:=
   Matrix.of (fun j i=>if j∈S then A j i else 0)
  have fK {I J:Type} [Fintype I] [DecidableEq J]
    (A:Matrix J I ℤ) (S:Finset J)
    (h:Function.Injective (Matrix.of (fun (j:S) i=>(A j.val i:ℚ))).mulVec):
    Function.Injective ((mask A S).map (Int.castRingHom ℚ)).mulVec:=by
   intro x y uE
   apply h
   funext j
   have h' :=congrFun uE j.val
   simpa [Matrix.mulVec,dotProduct,mask,j.property] using h'
  have vT {I J:Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (A:Matrix J I ℤ) (b:ℝ)
    (rank:∀ S:Finset J,b<S.card→
      Function.Injective (Matrix.of (fun (j:S) i=>(A j.val i:ℚ))).mulVec):
    ∃ D:ℕ,0<D∧∃ C:ℝ,0<C∧
    ∀ q:ℕ,0<q->∀ (θ:I->ℝ) (γ η:ℝ),
      C*η^2<γ^2->away (D*q) γ θ→
      s8 (C*η^2) θ∨
      ((Finset.univ.filter (fun j=>∃ z:ℤ,((∑ i,(A j i:ℝ)*θ i)-(z:ℝ)/q)^2≤η^2)).card:ℝ)≤b:=by
   classical
   let K:={S:Finset J//b<S.card}
   obtain ⟨D,hD,C,hC,h⟩:=pG (fun k:K=>mask A k.val)
    (fun k=>fK A k.val (rank k.val k.property))
   let C₀ :=C*(Fintype.card J+1)
   have N4:0<C₀ :=by dsimp [C₀];positivity
   refine ⟨D,hD,C₀,N4,?_⟩
   intro q hq θ γ η small good
   let S:=Finset.univ.filter (fun j=>∃ z:ℤ,((∑ i,(A j i:ℝ)*θ i)-(z:ℝ)/q)^2≤η^2)
   change _∨(S.card:ℝ)≤b
   by_cases hS:(S.card:ℝ)≤b
   ·exact Or.inr hS
   left
   let k:K:=⟨S,lt_of_not_ge hS⟩
   have ex (j:J):∃ z:ℤ,((∑ i,(mask A S j i:ℝ)*θ i)-(z:ℝ)/q)^2≤η^2:=by
    by_cases LC:j∈S
    · have hz:=(Finset.mem_filter.mp LC).2
      simpa [mask,LC] using hz
    · refine ⟨0,?_⟩
      simpa [mask,LC] using sq_nonneg η
   choose z hz using ex
   have ee:=sum_le_sum (s:=univ) (fun j _=>hz j)
   have err:(∑ j,((∑ i,(mask A S j i:ℝ)*θ i)-(z j:ℝ)/q)^2)≤
      (Fintype.card J:ℝ)*η^2:=by simpa using ee
   obtain ⟨v,hh⟩:=h q hq θ k z
   apply m6 (D*q) (Nat.mul_pos hD hq) γ _ small θ good v
   refine hh.trans ?_
   have ee:=mul_le_mul_of_nonneg_left err hC.le
   dsimp only [k,C₀]
   nlinarith only [ee,mul_nonneg hC.le (sq_nonneg η)]
  let eo (d:ℕ) (t:ℝ):ℝ:=
   (∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*t*u)*(1-u^2)^(((d:ℝ)-3)/2))/
   (∫ u in (-1:ℝ)..1,(1-u^2)^(((d:ℝ)-3)/2))
  let comparison {n:ℕ} (w:Fin (4+n)->ℤ) (u:Fin (4+n)->ℝ):ℝ:=
   Real.cos (pairing (eX w) (eX u))*
    eo 4 (eH (eC w)*Real.sqrt (eJ (eC u)))
  let gF:Prop:=∀ n:ℕ,0<n->∀ W:Finset (Fin (4+n)->ℤ),
    (∀ w∈W,eC w≠0)->∀ e:ℝ,0<e→
    ∃ (h J:ℕ) (R:Fin J->Matrix (Fin (4+n)) (Fin (4+n)) ℤ),0<h∧0<J∧
    (∀ i,bZ h (R i))∧
    (∀ S:Finset (Fin J),e*J<S.card→
      Function.Injective (Matrix.of (fun (j:S) i=>
       ((R j.val i (finSumFinEquiv (Sum.inl (0:Fin 4)))):ℚ))).mulVec)∧
    ∀ u:Fin (4+n)->ℝ,∀ w∈W, |avg (fun i=>comparison w (pull (R i) u))-
      eo (4+n) (eH w*((h:ℝ)*Real.sqrt (eJ u)))| ≤e
  let Shell:Prop:=∀ W:Finset (Fin 4->ℤ),(∀ w∈W,w≠0)->∀ e:ℝ,0<e→
    ∃ (q:ℕ) (C:ℝ),0<q∧0<C∧∀ T M:ℝ,
    ∃ (p N:ℕ) (x:Fin N->Fin 4->ℤ),M<p∧0<p∧0<N∧
    (∀ j,(∑ s,(x j s)^2)=(p:ℤ)^2)∧
    (∀ w∈W,∀ u:Fin 4->ℝ,eJ u≤T→
      |avg (fun j=>phase (ky (x j)*ᵥ w) (fun i=>u i/p))-
       eo 4 (eH w*Real.sqrt (eJ u))| ≤e)∧
    ∀ w∈W,∀ θ:Fin 4->ℝ,(∀ z:Fin 4->ℤ,(C/p)^2≤eJ (fun i=>θ i-(z i:ℝ)/q))→
      |avg (fun j=>phase (ky (x j)*ᵥ w) θ)| ≤e
  have Fq (n:ℕ) (hn:0<n) (W:Finset (Fin (4+n)->ℤ))
    (hW:∀ w∈W,eC w≠0) (e:ℝ) (he:0<e):
    ∃ t:ℝ,0≤t∧∀ w∈W, |eo (4+n) (eH w*t)| ≤e:=by
   have hr (w:Fin (4+n)->ℤ) (hw:w∈W):0<eH w:=by
    apply Real.sqrt_pos.mpr;apply Finset.sum_pos'
    · exact fun i _=>sq_nonneg _
    · have h:=hW w hw
      obtain ⟨i,hi⟩:=Function.ne_iff.mp h;exact ⟨finSumFinEquiv (Sum.inl i),mem_univ _,sq_pos_of_ne_zero
       (by change (w (finSumFinEquiv (Sum.inl i)):ℝ)≠0;exact_mod_cast (show w (finSumFinEquiv (Sum.inl i))≠0 from hi))⟩
   have hd:5≤((4+n:ℕ):ℝ):=by exact_mod_cast (show 5≤4+n by omega)
   have hc:=(Real.continuous_rpow_const (by linarith:0≤(((4+n:ℕ):ℝ)-3)/2)).comp
    (show Continuous (fun u:ℝ=>1-u^2) by fun_prop)
   have ht:Tendsto (eo (4+n)) atTop (𝓝 0):=by
    dsimp only [eo];simpa using (OMA.ek.decay _ hc).div_const
      (∫ u in (-1:ℝ)..1,(1-u^2)^((((4+n:ℕ):ℝ)-3)/2))
   have each (w:Fin (4+n)->ℤ) (hw:w∈W):
      ∀ᶠ t:ℝ in atTop, |eo (4+n) (eH w*t)| ≤e:=by
    have h:=(ht.comp (tendsto_id.const_mul_atTop (hr w hw))).norm
    simpa [Function.comp_def,Real.norm_eq_abs] using h.eventually_le_const (by simpa using he:‖(0:ℝ)‖<e)
   exact ((eventually_ge_atTop (0:ℝ)).and ((Finset.eventually_all W).mpr each)).exists
  have zK (LD:gF) (shell:Shell)
    (n:ℕ) (hn:0<n) (W:Finset (Fin (4+n)->ℤ)) (hw:∀ w∈W,eC w≠0)
    (δ:ℝ) (kQ:0<δ):
    ∃ q:ℕ,0<q∧∀ γ:ℝ,0<γ→
    ∃ (L j:ℕ) (G:Fin j->Matrix (Fin (4+n)) (Fin (4+n)) ℤ) (neg:Fin j->Fin j),
      0<L∧0<j∧Function.Involutive neg∧(∀ i,G (neg i)=-(G i))∧(∀ i,bZ L (G i))∧
      ∀ θ,away q γ θ->∃ τ:ℝ,0≤τ∧∀ w∈W,
       |avg (fun i=>phase (G i*ᵥ w) θ)-eo (4+n) (eH w*τ)| ≤δ:=by
   classical
   let e:=δ/4
   have he:0<e:=by dsimp [e];positivity
   obtain ⟨h,J,R,hh,hJ,n3,DJ,hr⟩:=LD n hn W hw e he
   have:NeZero J:=⟨hJ.ne'⟩
   let W4:=W.image eC
   have w4 (w:Fin 4->ℤ) (h:w∈W4):w≠0:=by
    obtain ⟨v,hv,rfl⟩:=mem_image.mp h;exact hw v hv
   obtain ⟨q,C,hq,hC,ar⟩:=shell W4 w4 e he
   let A:Matrix (Fin J) (Fin (4+n)) ℤ:=
    Matrix.of (fun i s=>R i s (finSumFinEquiv (Sum.inl (0:Fin 4))))
   obtain ⟨D,hD,V,hV,split⟩:=vT A (e*J) DJ
   obtain ⟨K,hK,HW⟩:=vS n R
   obtain ⟨H6,N6,Ha⟩:=Fq n hn W hw e he
   refine ⟨D*q,Nat.mul_pos hD hq,?_⟩
   intro γ sX
   obtain ⟨p,N,x,big,hp,hN,hx,Hb,LG⟩:=ar (K*V*C^2) (Real.sqrt V*C/γ)
   have:NeZero N:=⟨hN.ne'⟩
   have pR:0<(p:ℝ):=by exact_mod_cast hp
   have err:V*(C/(p:ℝ))^2<γ^2:=by
    have h:=(div_lt_iff₀ sX).mp big;have hi:Real.sqrt V*(C/(p:ℝ))<γ:=by
      rw [← mul_div_assoc,div_lt_iff₀ pR];linarith
    have H4:=sq_lt_sq' (by nlinarith only [sX,show 0≤Real.sqrt V*(C/(p:ℝ)) by positivity]) hi;rwa [mul_pow,Real.sq_sqrt hV.le] at H4
   obtain ⟨j,G,neg,hj,inv,LH,norm,repr⟩:=yZ n h p R x n3 hx
   refine ⟨h*p,j,G,neg,Nat.mul_pos hh hp,hj,inv,LH,norm,?_⟩
   intro θ good
   rcases split q hq θ γ (C/p) err good with near|few
   ·obtain ⟨z,hz⟩:=near
    let fB (s:Fin (4+n)):=θ s-(z s:ℝ);let u (s:Fin (4+n)):=(p:ℝ)*fB s;refine ⟨(h:ℝ)*Real.sqrt (eJ u),by positivity,?_⟩;intro w k5;have h4:eC w∈W4:=mem_image_of_mem _ k5;have shifted:avg (fun i=>phase (G i*ᵥ w) θ)=avg (fun i=>phase (G i*ᵥ w) fB):=by
      congr 1;funext i;exact (wv _ z θ).symm
    rw [shifted,repr];have Ux (i:Fin J):
       |Real.cos (p*pairing (eX w) (eX (pull (R i) fB)))*
        avg (fun j=>phase (ky (x j)*ᵥ eC w) (eC (pull (R i) fB)))-
        comparison w (pull (R i) u)| ≤e:=by
      let b:=eC (pull (R i) fB)
      let s:Fin 4->ℝ:=fun l=>(p:ℝ)*b l
      have hs:eJ s=(p:ℝ)^2*eJ b:=by simp [s,eJ,mul_pow,Finset.mul_sum]
      have AI:eJ fB≤V*(C/p)^2:=hz
      have bound:=(HW i fB).trans (mul_le_mul_of_nonneg_left AI hK.le)
      have hT:eJ s≤K*V*C^2:=by
       rw [hs]
       calc
        _≤(p:ℝ)^2*(K*(V*(C/p)^2)):=mul_le_mul_of_nonneg_left bound (sq_nonneg _)
        _=_:=by field_simp
      have Fs:=Hb (eC w) h4 s hT
      have bs:(fun l=>s l/(p:ℝ))=b:=by funext l;dsimp [s];field_simp
      rw [bs] at Fs
      have ru:pull (R i) u=fun j=>(p:ℝ)*pull (R i) fB j:=DK _ _ _
      have tail:eX (pull (R i) u)=fun j=>(p:ℝ)*eX (pull (R i) fB) j:=by rw [ru]
      have head:eC (pull (R i) u)=s:=by rw [ru]
      dsimp only [comparison]
      rw [tail,head,zI,← mul_sub,abs_mul]
      exact (mul_le_mul (Real.abs_cos_le_one _) Fs (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have m:=qQ _ e Ux;rw [← JA] at m;have LI:=abs_sub_le
      (avg (fun i=>Real.cos (p*pairing (eX w) (eX (pull (R i) fB)))*
       avg (fun j=>phase (ky (x j)*ᵥ eC w) (eC (pull (R i) fB)))))
      (avg (fun i=>comparison w (pull (R i) u)))
      (eo (4+n) (eH w*((h:ℝ)*Real.sqrt (eJ u))))
    have H7:=hr u w k5;dsimp only [e] at m H7;linarith only [LI,m,H7,kQ]
   ·refine ⟨H6,N6,?_⟩
    intro w k5;have h4:eC w∈W4:=mem_image_of_mem _ k5;let B:=Finset.univ.filter (fun j=>∃ z:ℤ,
      ((∑ i,(A j i:ℝ)*θ i)-(z:ℝ)/q)^2≤(C/p)^2)
    let val (i:Fin J):=Real.cos (p*pairing (eX w) (eX (pull (R i) θ)))*
      avg (fun j=>phase (ky (x j)*ᵥ eC w) (eC (pull (R i) θ)))
    have upper (i:Fin J): |val i| ≤1:=by
      dsimp only [val];rw [abs_mul];exact (mul_le_mul (Real.abs_cos_le_one _) (qQ _ 1 (fun _=>Real.abs_cos_le_one _))
       (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have sm (i:Fin J) (hi:i∉B): |val i| ≤e:=by
      have far (z:Fin 4->ℤ):(C/(p:ℝ))^2≤eJ (fun s=>eC (pull (R i) θ) s-(z s:ℝ)/q):=by
       have h0:(C/(p:ℝ))^2≤((∑ l,(A i l:ℝ)*θ l)-(z 0:ℝ)/q)^2:=by
        by_contra! hh;exact hi (Finset.mem_filter.mpr ⟨mem_univ _,z 0,hh.le⟩)
       exact h0.trans (Finset.single_le_sum (s:=univ)
        (f:=fun s=>(eC (pull (R i) θ) s-(z s:ℝ)/q)^2) (fun _ _=>sq_nonneg _) (mem_univ 0))
      have h:=LG _ h4 _ far;dsimp only [val];rw [abs_mul];exact (mul_le_mul (Real.abs_cos_le_one _) h (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h:=m5 B e he.le val upper sm (by simpa using few);rw [repr];change |avg val-_| ≤δ
    have h1:=Ha w k5;have As:=abs_sub (avg val) (eo (4+n) (eH w*H6));dsimp only [e] at h h1;linarith only [As,h,h1,kQ]
  have tN:gF->Shell→
    OMA.ek.H2:=by
   intro hD hS
   dsimp only [OMA.ek.H2]
   intro d hd
   obtain ⟨n,rfl⟩:∃ n:ℕ,d=4+n:=⟨d-4,by omega⟩
   intro W δ kQ first
   have hw (w:Fin (4+n)->ℤ) (h:w∈W):eC w≠0:=by
    obtain ⟨i,hi,hn⟩:=first w h
    let k:Fin 4:=⟨i.val,hi⟩;have eq:finSumFinEquiv (Sum.inl k)=i:=Fin.ext rfl;intro z;have he:=congrFun z k;exact hn (by simpa only [eC,eq,Pi.zero_apply] using he)
   obtain ⟨q,hq,h⟩:=zK hD hS n (by omega) W hw δ kQ
   refine ⟨q,hq,?_⟩
   intro γ sX
   obtain ⟨L,j,G,neg,hL,hj,inv,LH,hn,hw⟩:=h γ sX
   refine ⟨L,j,G,neg,hL,hj,inv,LH,hn,?_⟩
   intro θ good
   obtain ⟨τ,ht,hw⟩:=hw θ good
   refine ⟨τ,ht,?_⟩
   intro w k5
   simpa only [avg,Fintype.card_fin,phase,pairing,eo,eH,eJ] using hw w k5
  let kB (w:Fin 4->ℤ):Matrix (Fin 4) (Fin 4) ℤ:=
   !![w 0,-w 1,-w 2,-w 3;
     w 1,w 0,w 3,-w 2;
     w 2,-w 3,w 0,w 1;
     w 3,w 2,-w 1,w 0]
  have tO (w x:Fin 4->ℤ):
    ky x*ᵥ w=kB w*ᵥ x:=by
   funext i
   fin_cases i<;>simp [ky,kB,Matrix.mulVec,dotProduct,Fin.sum_univ_four]<;>ring
  have fR {K:Type} [CommRing K] (w:Fin 4->ℤ) (u:Fin 4->K):
    (∑ i,((((kB w)ᵀ.map (Int.castRingHom K))*ᵥ u) i)^2)=
      (∑ i,(w i:K)^2)*(∑ i,(u i)^2):=by
   simp [kB,Matrix.mulVec,dotProduct,Fin.sum_univ_four,Matrix.transpose_apply]
   ring
  have fS (w:Fin 4->ℤ) (u:Fin 4->ℝ):
    eJ (pull (kB w) u)=eJ (fun i=>(w i:ℝ))*eJ u:=by
   exact fR w u
  have fM (w:Fin 4->ℤ) (hw:w≠0):
    Function.Injective (((kB w)ᵀ.map (Int.castRingHom ℚ)).mulVec):=by
   intro x y h
   have hzero:(((kB w)ᵀ.map (Int.castRingHom ℚ))*ᵥ (x-y))=0:=by
    rw [Matrix.mulVec_sub,h,sub_self]
   have hn:=fR w (x-y)
   rw [hzero] at hn
   simp only [Pi.zero_apply,zero_pow (by decide:2≠0),sum_const_zero] at hn
   have N7:0<∑ i,(w i:ℚ)^2:=by
    obtain ⟨i,hi⟩:=Function.ne_iff.mp hw;have hz:(w i:ℚ)≠0:=by exact_mod_cast (show w i≠0 from hi)
    exact Finset.sum_pos' (fun _ _=>sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero hz⟩
   have uE:=(mul_eq_zero.mp hn.symm).resolve_left N7.ne'
   funext i
   have hi:=Finset.single_le_sum (s:=univ) (f:=fun j=>((x-y) j)^2)
    (fun _ _=>sq_nonneg _) (mem_univ i)
   rw [uE] at hi
   change (x i-y i)^2≤0 at hi
   nlinarith [sq_nonneg (x i-y i)]
  have vU:Shell:=by
   classical
   intro W hW e he;obtain ⟨q,C,hq,hC,estimates⟩:=hs e he;obtain ⟨D,hD,K,hK,N8⟩:=pG (fun w:W=>(kB w.val)ᵀ)
    (fun w=>fM w.val (hW w.val w.property))
   refine ⟨D*q,Real.sqrt K*C,Nat.mul_pos hD hq,mul_pos (Real.sqrt_pos.mpr hK) hC, ?_⟩;intro T M;let L:ℝ:=∑ w∈W,eJ (fun i=>(w i:ℝ));obtain ⟨p,N,x,hM,hp,hN,bB,LJ,LK⟩:=estimates (L*max T 0) M;have DE (w:Fin 4->ℤ) (θ:Fin 4->ℝ):
      avg (fun j=>phase (ky (x j)*ᵥ w) θ)=a5 x (pull (kB w) θ):=by
    simp_rw [tO,fl]
    rfl
   refine ⟨p,N,x,hM,hp,hN,bB,?_,?_⟩
   ·intro w hw u hu
    have heval:pull (kB w) (fun i=>u i/(p:ℝ))=
       fun i=>pull (kB w) u i/(p:ℝ):=by
      funext i
      simp only [pull,<-mul_div_assoc,Finset.sum_div]
    have hlen:eJ (fun i=>(w i:ℝ))≤L:=
      Finset.single_le_sum (s:=W) (f:=fun w=>eJ (fun i=>(w i:ℝ)))
       (fun i _=>Finset.sum_nonneg (fun _ _=>sq_nonneg _)) hw
    have hbound:eJ (pull (kB w) u)≤L*max T 0:=by
      rw [fS];exact mul_le_mul hlen (hu.trans (le_max_left _ _))
       (Finset.sum_nonneg (fun _ _=>sq_nonneg _))
       ((Finset.sum_nonneg (fun _ _=>sq_nonneg _)).trans hlen)
    have hr:=LJ (pull (kB w) u) hbound;change |a5 x (fun j=>pull (kB w) u j/(p:ℝ))-
      eo 4 (Real.sqrt (eJ (pull (kB w) u)))| ≤e at hr
    rw [DE,heval];have LL:0≤eJ (fun i=>(w i:ℝ)):=Finset.sum_nonneg (fun _ _=>sq_nonneg _);rw [fS,Real.sqrt_mul LL] at hr;exact hr
   ·intro w hw θ kH
    rw [DE];apply LK;intro z;obtain ⟨v,hv⟩:=N8 q hq θ ⟨w,hw⟩ z;have Hc:=kH v;change eJ _≤K*eJ (fun i=>pull (kB w) θ i-(z i:ℝ)/q) at hv;have rg:(Real.sqrt K*C/(p:ℝ))^2=K*(C/p)^2:=by
      rw [mul_div_assoc,mul_pow,Real.sq_sqrt hK.le]
    rw [rg] at Hc;exact (mul_le_mul_iff_right₀ hK).mp (Hc.trans hv)
  exact tN Jz vU
 let uj (p:ℕ):Finset (Quaternion ℤ):=
  let N:=p^2
  let I:=Finset.Icc (-(N:ℤ)) (N:ℤ)
  ((I×ˢ (I×ˢ (I×ˢ I))).map (Quaternion.equivProd ℤ).symm.toEmbedding).filter
   (fun q=>Quaternion.normSq q=N)
 let n9 (q:Quaternion ℤ):bQ:= ![q.re,q.imI,q.imJ,q.imK];have i1 (p:ℕ) (hp:0<p):(uj p).Nonempty:=by
  let z:Quaternion ℤ:=⟨p,0,0,0⟩;refine ⟨z,Finset.mem_filter.mpr ⟨?_,?_⟩⟩
  ·rw [Finset.mem_map_equiv]
   simp only [Finset.mem_product,Finset.mem_Icc];change (-((p^2:ℕ):ℤ)≤p∧(p:ℤ)≤(p^2:ℕ))∧
    (-((p^2:ℕ):ℤ)≤0∧(0:ℤ)≤(p^2:ℕ))∧
    (-((p^2:ℕ):ℤ)≤0∧(0:ℤ)≤(p^2:ℕ))∧
    -((p^2:ℕ):ℤ)≤0∧(0:ℤ)≤(p^2:ℕ)
   push_cast;have h:(1:ℤ)≤p:=by exact_mod_cast hp
   have pp:(p:ℤ)≤(p:ℤ)^2:=by nlinarith [mul_nonneg (by omega:0≤(p:ℤ)) (by omega:0≤(p:ℤ)-1)]
   have m7:-(p:ℤ)^2≤0∧0≤(p:ℤ)^2:=⟨neg_nonpos.mpr (sq_nonneg _),sq_nonneg _⟩;exact ⟨⟨by linarith [m7.1],pp⟩,m7,m7,m7⟩
  ·calc
    Quaternion.normSq z=(p:ℤ)^2+0^2+0^2+0^2:=Quaternion.normSq_def' z
    _=_:=by simp
 have wX (raw:H1):
   vQ:=by
  classical
  intro e he
  obtain ⟨q,C,hq,hC,P,hP⟩:=raw e he
  refine ⟨q,C,hq,hC,?_⟩
  intro M
  obtain ⟨m,hm⟩:=exists_nat_gt M
  obtain ⟨p,hp,prime⟩:=Nat.exists_infinite_primes (max P (max m 3))
  have Uz:P≤p:=(le_max_left _ _).trans hp
  have LM:m≤p:=((le_max_left _ _).trans (le_max_right _ _)).trans hp
  have W1:3≤p:=((le_max_right _ _).trans (le_max_right _ _)).trans hp
  let S:=↥(uj p)
  let x (i:Fin (Fintype.card S)):=n9 ((Fintype.equivFin S).symm i).val
  have Rn:0<Fintype.card S:=Fintype.card_pos_iff.mpr
   (by obtain ⟨z,hz⟩:=i1 p prime.pos;exact ⟨⟨z,hz⟩⟩)
  refine ⟨p,Fintype.card S,x,hm.trans_le (by exact_mod_cast LM),prime.pos,Rn,?_,?_⟩
  ·intro i
   let z:=(Fintype.equivFin S).symm i;have norm:Quaternion.normSq z.val=(p^2:ℕ):=(Finset.mem_filter.mp z.property).2;simpa [x,z,n9,Fin.sum_univ_four,Quaternion.normSq_def'] using norm
  ·intro θ far
   have estimate:=hP p Uz prime (by omega) θ far;change |(1/(Fintype.card S:ℝ))*∑ z:S,dL (n9 z.val) θ| ≤e at estimate
   unfold a5;simp only [Fintype.card_fin];rw [(Fintype.equivFin S).symm.sum_comp (fun z=>dL (n9 z.val) θ)];exact estimate
 have Bg (e:ℝ) (he:0<e):
   ∃ D:ℝ,∀ t:ℝ,D≤t-> |ch t| ≤e:=by
  let g (u:ℝ):=(1-u^2)^(((4:ℝ)-3)/2)
  have cg:Continuous g:=(Real.continuous_rpow_const (by norm_num:(0:ℝ)≤(4-3)/2)).comp
   (show Continuous (fun u:ℝ=>1-u^2) by fun_prop)
  have limit:Tendsto ch atTop (𝓝 0):=by
   change Tendsto (fun t=>(∫ u in (-1:ℝ)..1,Real.cos (2*Real.pi*t*u)*g u)/
    (∫ u in (-1:ℝ)..1,g u)) atTop (𝓝 0)
   simpa only [ch,g,zero_div] using
    (OMA.ek.decay g cg).div_const
      (∫ u in (-1:ℝ)..1,g u)
  exact eventually_atTop.mp (by simpa only [Real.norm_eq_abs,norm_zero] using
   limit.norm.eventually_le_const (by simpa using he:‖(0:ℝ)‖<e))
 let dB:=Matrix (Fin 4) (Fin 4) ℤ;let wQ (B:dB) (u:c8):c8:=fun i=>∑ j,(B j i:ℝ)*u j
 let aQ {I:Type} [Fintype I] (f:I->ℝ):ℝ:=
  (1/(Fintype.card I:ℝ))*∑ i,f i
 let cR (B:dB) (m:ℕ) (u v:c8):ℝ:=
  Real.cos (2*Real.pi*∑ j,u j*((∑ k,(B j k:ℝ)*v k)/(m:ℝ)))
 let z2 (B:dB) (m:ℕ):Prop:=
  B.transpose *B=(m:ℤ)^2•1∧B*B.transpose=(m:ℤ)^2•1
 let jG:Prop:=∀ T:ℝ,0<T->∀ e:ℝ,0<e→
  ∃ (m J:ℕ) (B:Fin J->dB),0< m∧0<J∧(∀ i,z2 (B i) m)∧
   ∀ (u v:c8),kJ u≤T->kJ v=1→
    |aQ (fun i=>cR (B i) m u v)-ch (Real.sqrt (kJ u))| ≤e
 have rY {ι:Type} [Fintype ι] (r:ι->ℚ):
   ∃ m:ℕ,0< m∧∃ b:ι->ℤ,∀ j,(b j:ℝ)=(m:ℝ)*(r j:ℝ):=by
  classical
  let m:=∏ j,(r j).den
  have hm:0< m:=Finset.prod_pos (fun j _=>(r j).den_pos)
  have dvd (j:ι):(r j).den∣m:=Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  choose k hk using dvd
  refine ⟨m,hm,fun j=>(r j).num*(k j:ℤ), ?_⟩
  intro j
  rw [hk j,Rat.cast_def]
  push_cast
  have hn:((r j).den:ℝ)≠0:=by exact_mod_cast (r j).den_ne_zero
  field_simp
 have rZ {ι:Type} [Fintype ι] [DecidableEq ι] (m:ℕ)
   {X Y:Matrix ι ι ℤ} {A C:Matrix ι ι ℝ}
   (hx:∀ i j,(X i j:ℝ)=(m:ℝ)*A i j)
   (hy:∀ i j,(Y i j:ℝ)=(m:ℝ)*C i j) (hac:A*C=1):
   X*Y=(m:ℤ)^2•(1:Matrix ι ι ℤ):=by
  ext i j
  have h:=congrArg (fun M:Matrix ι ι ℝ=>M i j) hac
  change (∑ k,A i k*C k j)=(1:Matrix ι ι ℝ) i j at h
  apply Int.cast_injective (α:=ℝ)
  change ((∑ k,X i k*Y k j:ℤ):ℝ)=(((m:ℤ)^2*((1:Matrix ι ι ℤ) i j):ℤ):ℝ)
  push_cast
  simp_rw [hx,hy]
  calc
   _=(m:ℝ)^2*∑ k,A i k*C k j:=by
    rw [Finset.mul_sum];exact Finset.sum_congr rfl (fun k _=>by ring)
   _=_:=by rw [h];by_cases eq:i=j<;>simp [Matrix.one_apply,eq]
 have bW {κ ι:Type} [Fintype κ] [Fintype ι] [DecidableEq ι]
   (O:κ->Matrix.unitaryGroup ι ℝ)
   (rational:∀ k i j,∃ r:ℚ,(O k).val i j=(r:ℝ)):
   ∃ m:ℕ,0< m∧∃ B:κ->Matrix ι ι ℤ,
    (∀ k i j,(B k i j:ℝ)=(m:ℝ)*(O k).val i j)∧
    (∀ k,(B k)ᵀ *B k=(m:ℤ)^2•(1:Matrix ι ι ℤ))∧
    (∀ k,B k*(B k)ᵀ =(m:ℤ)^2•(1:Matrix ι ι ℤ)):=by
  classical
  choose r hr using rational
  obtain ⟨m,hm,b,hb⟩:=rY (fun a:κ×ι×ι=>r a.1 a.2.1 a.2.2)
  let B (k:κ):Matrix ι ι ℤ:=Matrix.of (fun i j=>b (k,i,j))
  have scale (k:κ) (i j:ι):(B k i j:ℝ)=(m:ℝ)*(O k).val i j:=by
   rw [hr k i j];exact hb (k,i,j)
  refine ⟨m,hm,B,scale,?_,?_⟩
  ·intro k
   exact rZ m (A:=(O k).valᵀ) (C:=(O k).val)
    (fun i j=>scale k j i) (scale k) (by
      simpa only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using (O k).property.1)
  ·intro k
   exact rZ m (A:=(O k).val) (C:=(O k).valᵀ)
    (scale k) (fun i j=>scale k j i) (by
      simpa only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using (O k).property.2)
 have qy (shell:∀ (T e:ℝ),0<T->0<e→
   ∃ n:ℕ,0<n∧∃ O:Fin n->Matrix.unitaryGroup (Fin 4) ℝ,
    (∀ i k j,∃ q:ℚ,(O i).val k j=(q:ℝ))∧
    ∀ u v:Fin 4->ℝ,kJ u≤T->kJ v=1→
      |(n:ℝ)⁻¹*∑ i,Real.cos (2*Real.pi*(∑ k,u k*((O i).val*ᵥ v) k))-
       ch (Real.sqrt (kJ u))| ≤e):jG:=by
  intro T hT e he
  obtain ⟨N,hN,O,rational,bound⟩:=shell T e hT he
  obtain ⟨m,hm,B,entries,Hd,Ft⟩:=
   bW O rational
  refine ⟨m,N,B,hm,hN,fun i=>⟨Hd i,Ft i⟩, ?_⟩
  intro u v hu hv
  have Rp:(0:ℝ)< m:=by exact_mod_cast hm
  have component (i:Fin N) (j:Fin 4):
    (∑ k,(B i j k:ℝ)*v k)/(m:ℝ)=((O i).val*ᵥ v) j:=by
   apply (div_eq_iff Rp.ne').mpr
   change (∑ k,(B i j k:ℝ)*v k)=(∑ k,(O i).val j k*v k)*(m:ℝ)
   rw [Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro k _
   rw [entries];ring
  simpa only [aQ,Fintype.card_fin,one_div,cR,component] using bound u v hu hv
 let oE (u:Fin 4->ℝ):ℝ:=∑ i,(u i)^2;let qS (B:Matrix (Fin 4) (Fin 4) ℤ) (u:Fin 4->ℝ) (i:Fin 4):ℝ:=
  ∑ j,(B j i:ℝ)*u j
 let m8 (B:Matrix (Fin 4) (Fin 4) ℤ):Matrix (Fin 4) (Fin 4) ℝ:=
  fun i j=>(B i j:ℝ)
 have vV {B D:Matrix (Fin 4) (Fin 4) ℤ} {m:ℕ}
   (h:B*D=(m:ℤ)^2•(1:Matrix (Fin 4) (Fin 4) ℤ)):
   m8 B*m8 D=(m:ℝ)^2•(1:Matrix (Fin 4) (Fin 4) ℝ):=by
  ext i j
  change (∑ k,(B i k:ℝ)*(D k j:ℝ))=_
  have hh:=congrArg (fun A:Matrix (Fin 4) (Fin 4) ℤ=>A i j) h
  change (B*D) i j=_ at hh
  by_cases e:i=j
  ·subst j
   simp [Matrix.mul_apply,m8,smul_eq_mul] at hh ⊢;exact_mod_cast hh
  ·simp [Matrix.mul_apply,m8,smul_eq_mul,e] at hh ⊢
   exact_mod_cast hh
 have Bh {B:Matrix (Fin 4) (Fin 4) ℤ} {m:ℕ}
   (h:B*B.transpose=(m:ℤ)^2•(1:Matrix (Fin 4) (Fin 4) ℤ))
   (u:Fin 4->ℝ):oE (qS B u)=(m:ℝ)^2* oE u:=by
  let R:=m8 B
  have hr:R*R.transpose=(m:ℝ)^2•1:=vV h
  have H8 (v:Fin 4->ℝ):oE v=dotProduct v v:=by simp [oE,dotProduct,pow_two]
  rw [H8,H8]
  change (R.transpose *ᵥ u) ⬝ᵥ (R.transpose *ᵥ u)=_
  rw [Matrix.dotProduct_mulVec,Matrix.vecMul_transpose,Matrix.mulVec_mulVec,hr,
   Matrix.smul_mulVec,Matrix.one_mulVec,smul_dotProduct,smul_eq_mul]
 have tP {B:Matrix (Fin 4) (Fin 4) ℤ} {m:ℕ}
   (left:B.transpose*B=(m:ℤ)^2•(1:Matrix (Fin 4) (Fin 4) ℤ))
   (z:Fin 4->ℤ):(∑ j,((B*ᵥ z) j)^2)=(m:ℤ)^2*(∑ j,(z j)^2):=by
  have trans:(B*ᵥ z) ᵥ*B=B.transpose *ᵥ (B*ᵥ z):=by
   simpa only [Matrix.transpose_transpose] using Matrix.vecMul_transpose B.transpose (B*ᵥ z)
  calc
   _=(B*ᵥ z) ⬝ᵥ (B*ᵥ z):=by simp [dotProduct,pow_two]
   _=_:=by
    rw [Matrix.dotProduct_mulVec,trans,Matrix.mulVec_mulVec,left,
      Matrix.smul_mulVec,Matrix.one_mulVec,smul_dotProduct,smul_eq_mul]
    simp [dotProduct,pow_two]
 have r0 {B:Matrix (Fin 4) (Fin 4) ℤ} {m:ℕ} (hm:0< m)
   (left:B.transpose*B=(m:ℤ)^2•(1:Matrix (Fin 4) (Fin 4) ℤ))
   (right:B*B.transpose=(m:ℤ)^2•(1:Matrix (Fin 4) (Fin 4) ℤ))
   {C q p:ℝ} (hq:0<q) (hp:0<p) (θ:Fin 4->ℝ)
   (far:∀ z:Fin 4->ℤ,(C/((m:ℝ)*p))^2≤oE (fun i=>θ i-(z i:ℝ)/((m:ℝ)^2*q))):
   ∀ v:Fin 4->ℤ,(C/p)^2≤oE (fun i=>qS B θ i-(v i:ℝ)/q):=by
  intro v
  let R:=m8 B
  let w (i:Fin 4):ℝ:=v i
  let z:=B*ᵥ v
  have mr:0<(m:ℝ):=by exact_mod_cast hm
  have hl:R.transpose *R=(m:ℝ)^2•1:=vV left
  have Oa (i:Fin 4):(z i:ℝ)=(R*ᵥ w) i:=by
   simp [z,R,w,Matrix.mulVec,dotProduct,m8]
  let x:=θ-(((m:ℝ)^2*q)⁻¹•(R*ᵥ w))
  have hx:(fun i=>θ i-(z i:ℝ)/((m:ℝ)^2*q))=x:=by
   funext i;simp only [x,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Oa,div_eq_mul_inv];ring
  have mapped:qS B x=fun i=>qS B θ i-(v i:ℝ)/q:=by
   change R.transpose *ᵥ (θ-(((m:ℝ)^2*q)⁻¹•(R*ᵥ w)))=_;rw [Matrix.mulVec_sub,Matrix.mulVec_smul,Matrix.mulVec_mulVec,hl,Matrix.smul_mulVec,
    Matrix.one_mulVec]
   funext i;change qS B θ i-((m:ℝ)^2*q)⁻¹*((m:ℝ)^2*(v i:ℝ))=_;field_simp [mr.ne',hq.ne']
  have h:=far z
  rw [hx] at h
  rw [← mapped,Bh right]
  calc
   (C/p)^2=(m:ℝ)^2*(C/((m:ℝ)*p))^2:=by field_simp [hp.ne',mr.ne']
   _≤_:=mul_le_mul_of_nonneg_left h (sq_nonneg _)
 have uo (u:Fin 4->ℝ) (i:Fin 4):(u i)^2≤oE u:=
  Finset.single_le_sum (fun j _=>sq_nonneg (u j)) (Finset.mem_univ i)
 have lR {C T p q:ℝ} (hC:0≤C) (hp:0<p) (hq:0<q)
   (u:Fin 4->ℝ) (lo:C≤Real.sqrt (oE u)) (hi:Real.sqrt (oE u)≤Real.sqrt T)
   (Hf:2*q*max (Real.sqrt T) C≤p) (z:Fin 4->ℤ):
   (C/p)^2≤oE (fun i=>u i/p-(z i:ℝ)/q):=by
  have Ob:0≤oE u:=Finset.sum_nonneg (fun i _=>sq_nonneg (u i))
  by_cases hz:z=0
  ·subst z
   have he:oE (fun i=>u i/p-((0:Fin 4->ℤ) i:ℝ)/q)= oE u/p^2:=by
    simp [oE,div_pow,Finset.sum_div]
   rw [he,div_pow];apply div_le_div_of_nonneg_right _ (sq_nonneg _);exact (pow_le_pow_left₀ hC lo 2).trans_eq (Real.sq_sqrt Ob)
  ·obtain ⟨i,UA⟩:∃ i,z i≠0:=by
    by_contra! h;exact hz (funext h)
   have Ro:1≤ |(z i:ℝ)| :=by
    rcases lt_or_gt_of_ne UA with hn | hn
    · rw [abs_of_neg (by exact_mod_cast hn)]
      exact_mod_cast (show (1:ℤ)≤-(z i) by omega)
    · rw [abs_of_pos (by exact_mod_cast hn)]
      exact_mod_cast (show (1:ℤ)≤z i by omega)
   have comp: |u i| ≤Real.sqrt T:=
    (by simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt (uo u i):
      |u i| ≤Real.sqrt (oE u)) |>.trans hi
   have Gz:q*(Real.sqrt T+C)≤p:=by
    nlinarith only [Hf,mul_le_mul_of_nonneg_left (le_max_left (Real.sqrt T) C) hq.le,
      mul_le_mul_of_nonneg_left (le_max_right (Real.sqrt T) C) hq.le]
   have LN:C/p+Real.sqrt T/p≤1/q:=by
    rw [← add_div,div_le_div_iff₀ hp hq];linarith only [Gz]
   have close: |(z i:ℝ)/q| ≤ |u i/p| + |u i/p-(z i:ℝ)/q| :=by
    calc
      _= |u i/p-(u i/p-(z i:ℝ)/q)| :=by congr 1;ring
      _≤_:=abs_sub _ _
   have Rq:C/p≤ |u i/p-(z i:ℝ)/q| :=by
    rw [abs_div,abs_of_pos hq,abs_div,abs_of_pos hp] at close;linarith only [close,LN,div_le_div_of_nonneg_right comp hp.le,
      div_le_div_of_nonneg_right Ro hq.le]
   have Cp:=pow_le_pow_left₀ (div_nonneg hC hp.le) Rq 2;rw [sq_abs] at Cp;exact Cp.trans (uo (fun j=>u j/p-(z j:ℝ)/q) i)
 have dG {I:Type} [Fintype I] [Nonempty I] {f:I->ℝ} {e:ℝ}
   (h:∀ i, |f i| ≤e): |aQ f| ≤e:=by
  have pos:0<(Fintype.card I:ℝ):=by exact_mod_cast Fintype.card_pos
  change |(1/(Fintype.card I:ℝ))*∑ i,f i| ≤e
  rw [one_div,<-div_eq_inv_mul,abs_div,abs_of_pos pos,div_le_iff₀ pos]
  calc
   _≤∑ i, |f i| :=Finset.abs_sum_le_sum_abs _ _
   _≤∑ _i:I,e:=Finset.sum_le_sum (fun i _=>h i)
   _=_:=by simp [mul_comm]
 have tQ {I:Type} [Fintype I] [Nonempty I] {f:I->ℝ} {a e:ℝ}
   (h:∀ i, |f i-a| ≤e): |aQ f-a| ≤e:=by
  have pos:0<(Fintype.card I:ℝ):=by exact_mod_cast Fintype.card_pos
  have eq:aQ (fun i=>f i-a)=aQ f-a:=by
   simp [aQ,Finset.sum_sub_distrib,mul_sub,pos.ne']
  rw [←eq]
  exact dG h
 have vW {I J:Type} [Fintype I] [Fintype J] (f:I->J->ℝ):
   aQ (fun i=>aQ (f i))=aQ (fun j=>aQ (fun i=>f i j)):=by
  simp only [aQ,<-Finset.mul_sum]
  rw [Finset.sum_comm]
  ring
 let qh {J N:ℕ} (B:Fin J->dB) (x:Fin N->bQ) (k:Fin (J*N)):bQ:=
  let ij:=finProdFinEquiv.symm k
  B ij.1*ᵥ x ij.2
 have lS {J N:ℕ} (B:Fin J->dB) (x:Fin N->bQ) (θ:c8):
   a5 (qh B x) θ=
   aQ (fun i=>aQ (fun j=>dL (B i*ᵥ x j) θ)):=by
  let f (ij:Fin J×Fin N):=dL (B ij.1*ᵥ x ij.2) θ
  have eq:=finProdFinEquiv.symm.sum_comp f
  change (1/(Fintype.card (Fin (J*N)):ℝ))*(∑ k,f (finProdFinEquiv.symm k))=_
  rw [eq,Fintype.sum_prod_type]
  simp only [aQ,Fintype.card_fin,Nat.cast_mul,← Finset.mul_sum]
  dsimp [f]
  ring
 have BU (B:dB) (z:bQ) (θ:c8):
   dL (B*ᵥ z) θ=dL z (wQ B θ):=by
  unfold dL
  congr 2
  change (∑ j,((B*ᵥ z) j:ℝ)*θ j)=∑ k,(z k:ℝ)*∑ j,(B j k:ℝ)*θ j
  simp only [Matrix.mulVec,dotProduct,Int.cast_sum,Int.cast_mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring
 have pH {J N:ℕ} (B:Fin J->dB) (x:Fin N->bQ) (θ:c8):
   a5 (qh B x) θ=aQ (fun i=>a5 x (wQ (B i) θ)):=by
  rw [lS]
  simp only [a5,aQ,BU]
 have vX (B:dB) (z:bQ) (u:c8) (m p:ℕ):
   dL (B*ᵥ z) (fun k=>u k/((m:ℝ)*p))=
    cR B m u (fun k=>(z k:ℝ)/p):=by
  unfold dL cR
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.mulVec,dotProduct,Int.cast_sum,Int.cast_mul]
  have factor:(∑ k,(B j k:ℝ)*((z k:ℝ)/p))=(∑ k,(B j k:ℝ)*(z k:ℝ))/(p:ℝ):=by
   rw [Finset.sum_div];apply Finset.sum_congr rfl;intro k _;ring
  rw [factor]
  ring
 have wY {p:ℕ} (hp:0<p) (z:bQ)
   (hn:∑ j,(z j)^2=(p:ℤ)^2):kJ (fun j=>(z j:ℝ)/(p:ℝ))=1:=by
  have hR:(∑ j,(z j:ℝ)^2)=(p:ℝ)^2:=by exact_mod_cast hn
  simp only [kJ,div_pow,← Finset.sum_div,hR]
  exact div_self (by positivity)
 have uL {m p J N:ℕ} (B:Fin J->dB) (x:Fin N->bQ)
   (hp:0<p) (hN:0<N) (sphere:cQ p x) (u:c8) {e:ℝ}
   (LP:∀ v:c8,kJ v=1→
    |aQ (fun i=>cR (B i) m u v)-ch (Real.sqrt (kJ u))| ≤e):
   |a5 (qh B x) (fun j=>u j/((m*p:ℕ):ℝ))-ch (Real.sqrt (kJ u))| ≤e:=by
  let:NeZero N:=⟨hN.ne'⟩
  rw [lS]
  simp only [Nat.cast_mul,vX]
  rw [vW]
  exact tQ (fun j=>LP _ (wY hp (x j) (sphere j)))
 have pY {J N m p:ℕ} (B:Fin J->dB) (x:Fin N->bQ)
   (gram:∀ i,z2 (B i) m) (sphere:cQ p x):
   cQ (m*p) (qh B x):=by
  intro k
  let ij:=finProdFinEquiv.symm k
  change (∑ j,(((B ij.1)*ᵥ (x ij.2)) j)^2)=_
  rw [tP (gram ij.1).1,sphere ij.2,Nat.cast_mul,mul_pow]
 have uM {J N m p q:ℕ} {C e:ℝ} (B:Fin J->dB) (x:Fin N->bQ)
   (hm:0< m) (hp:0<p) (hJ:0<J) (hq:0<q)
   (gram:∀ i,z2 (B i) m) (raw:∀ θ,lP q C p θ-> |a5 x θ| ≤e)
   (θ:c8) (far:lP (m^2*q) C (m*p) θ): |a5 (qh B x) θ| ≤e:=by
  let _:NeZero J:=⟨Nat.ne_of_gt hJ⟩
  rw [pH]
  apply dG
  intro i
  apply raw
  apply r0 hm (gram i).1 (gram i).2 (by exact_mod_cast hq) (by exact_mod_cast hp)
  intro z
  simpa only [Nat.cast_mul,Nat.cast_pow,kJ,oE] using far z
 have i2 {J N m p q:ℕ} {C T e:ℝ} (B:Fin J->dB) (x:Fin N->bQ)
   (hm:0< m) (hp:0<p) (hJ:0<J) (hq:0<q) (hC:0≤C)
   (gram:∀ i,z2 (B i) m) (raw:∀ θ,lP q C p θ-> |a5 x θ| ≤e)
   (u:c8) (lo:C≤Real.sqrt (kJ u)) (hi:kJ u≤T)
   (sep:2*(q:ℝ)*max (Real.sqrt T) C≤p):
   |a5 (qh B x) (fun k=>u k/((m*p:ℕ):ℝ))| ≤e:=by
  let _:NeZero J:=⟨Nat.ne_of_gt hJ⟩
  have mr:(m:ℝ)≠0:=by exact_mod_cast hm.ne'
  rw [pH]
  apply dG
  intro i
  let v (k:Fin 4):=qS (B i) u k/(m:ℝ)
  have norm:oE v=kJ u:=calc
   _= oE (qS (B i) u)/(m:ℝ)^2:=by simp [oE,v,div_pow,Finset.sum_div]
   _=_:=by
    change oE (qS (B i) u)/(m:ℝ)^2= oE u;rw [Bh (gram i).2];field_simp [mr]
  have Hg:wQ (B i) (fun k=>u k/((m*p:ℕ):ℝ))=fun k=>v k/(p:ℝ):=by
   funext k;simp only [wQ,v,qS,Nat.cast_mul,<-mul_div_assoc,<-Finset.sum_div,div_div]
  rw [Hg]
  apply raw
  apply lR (T:=T) hC (by exact_mod_cast hp) (by exact_mod_cast hq) v
  ·rwa [norm]
  ·rw [norm]
   exact Real.sqrt_le_sqrt hi
  ·exact sep
 have xH (raw:vQ) (xf:jG)
   (decay:∀ e:ℝ,0<e->∃ D:ℝ,∀ t:ℝ,D≤t-> |ch t| ≤e):
   s6:=by
  intro e he
  let a:=e/2
  have ha:0<a:=half_pos he
  obtain ⟨q,C,hq,hC,JC⟩:=raw a ha
  obtain ⟨D,hD⟩:=decay a ha
  let K:=max (max 1 C) D
  have Pc:C≤K:=(le_max_right _ _).trans (le_max_left _ _)
  have UB:D≤K:=le_max_right _ _
  have hK:0<K:=hC.trans_le Pc
  obtain ⟨m,J,B,hm,hJ,gram,LP⟩:=xf (K^2) (sq_pos_of_pos hK) a ha
  refine ⟨m^2*q,C,Nat.mul_pos (pow_pos hm 2) hq,hC,?_⟩
  intro T M
  let threshold:=2*(q:ℝ)*max (Real.sqrt T) C
  obtain ⟨p,N,x,large,hp,hN,sphere,minor⟩:=JC (max M threshold)
  have hM:M<(m*p:ℕ):=by
   have Rr:(p:ℝ)≤(m:ℝ)*p:=le_mul_of_one_le_left (Nat.cast_nonneg _)
    (by exact_mod_cast (show 1≤ m by omega))
   simpa only [Nat.cast_mul] using ((le_max_left M threshold).trans_lt large).trans_le Rr
  have Hf:threshold≤p:=((le_max_right M threshold).trans_lt large).le
  refine ⟨m*p,J*N,qh B x,hM,Nat.mul_pos hm hp,Nat.mul_pos hJ hN,
   pY B x gram sphere,?_,?_⟩
  ·intro u hu
   by_cases small:kJ u≤K^2
   ·exact (uL B x hp hN sphere u (LP u · small ·)).trans (by dsimp [a];linarith)
   ·have W2:0≤kJ u:=Finset.sum_nonneg (fun i _=>sq_nonneg _)
    have uk:K≤Real.sqrt (kJ u):=by
      have hl:K^2≤kJ u:=(lt_of_not_ge small).le;exact Real.le_sqrt_of_sq_le hl
    have hs:=i2 B x hm hp hJ hq hC.le gram minor u
      (Pc.trans uk) hu Hf
    have hk:=hD _ (UB.trans uk);exact (abs_sub _ _).trans (by dsimp [a] at hs hk;linarith only [hs,hk])
  ·intro θ far
   exact (uM B x hm hp hJ hq gram minor θ far).trans (by dsimp [a];linarith)
 exact rX (xH (wX minor)
  (qy xf) Bg)
end OMA.aV
end
section
open MeasureTheory Matrix Set Filter TopologicalSpace WithLp
open scoped InnerProductSpace
namespace aE.Child
def kJ (u:(Fin 4->ℝ)):ℝ:=∑ i,(u i)^2
def ch (r:ℝ):ℝ:=
 (∫ x in (-1:ℝ)..1,Real.cos (2*Real.pi*r*x)*(1-x^2)^(((4:ℝ)-3)/2))/
 (∫ x in (-1:ℝ)..1,(1-x^2)^(((4:ℝ)-3)/2))
abbrev E4:=EuclideanSpace ℝ (Fin 4)
abbrev O4:=Matrix.unitaryGroup (Fin 4) ℝ
def oJ:(E4≃ₗᵢ[ℝ] E4)≃*O4:=
 let h:=(Matrix.toEuclideanCLM (𝕜:=ℝ) (n:=Fin 4)).symm
 let e:(E4→L[ℝ] E4)≃⋆*Matrix (Fin 4) (Fin 4) ℝ:=
  {h.toAlgEquiv.toRingEquiv.toMulEquiv with map_star' :=h.map_star' }
 Unitary.linearIsometryEquiv.symm.trans (Unitary.mapEquiv e).toMulEquiv
lemma oF (e:E4≃ₗᵢ[ℝ] E4) (x:E4):
  Matrix.toEuclideanCLM (𝕜:=ℝ) (oJ e).val x=e x:=by
 let h:=Matrix.toEuclideanCLM (𝕜:=ℝ) (n:=Fin 4)
 change h (h.symm _) x=_
 rw [StarAlgEquiv.apply_symm_apply]
 rfl
lemma sM [MeasurableSpace O4] [BorelSpace O4]
  (μ:Measure O4) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
  (u v:E4) (hv:‖v‖=1):
  (∫ A,Real.cos (2*Real.pi*inner ℝ u (Matrix.toEuclideanCLM (𝕜:=ℝ) A.val v)) ∂μ)=
   ch ‖u‖:=by
 let orbit (A:O4):=Matrix.toEuclideanCLM (𝕜:=ℝ) A.val v
 have hc:Continuous orbit:=
  (PiLp.continuous_toLp 2 _).comp (continuous_subtype_val.matrix_mulVec continuous_const)
 let ν:=μ.map orbit
 let:IsProbabilityMeasure ν:=Measure.isProbabilityMeasure_map hc.measurable.aemeasurable
 have hs:∀ᵐ x ∂ν,‖x‖=1:=by
  apply (ae_map_iff hc.measurable.aemeasurable (measurableSet_eq_fun (by fun_prop) (by fun_prop))).mpr;apply ae_of_all;intro A;obtain ⟨e,rfl⟩:= oJ.surjective A;change ‖Matrix.toEuclideanCLM (𝕜:=ℝ) _ v‖=1;rw [oF,e.norm_map,hv]
 have hi (e:E4≃ₗᵢ[ℝ] E4):MeasurePreserving e ν ν:=by
  let H:= oJ e;have eq (A:O4):e (orbit A)= orbit (H*A):=by
   change e _=Matrix.toEuclideanCLM (𝕜:=ℝ) (H.val*A.val) v;rw [map_mul];exact (oF e (orbit A)).symm
  refine ⟨e.continuous.measurable, ?_⟩;change Measure.map e (Measure.map orbit μ)=Measure.map orbit μ;rw [Measure.map_map e.continuous.measurable hc.measurable,show e∘orbit=
    orbit∘(fun A=>H*A) from funext eq,
   <-Measure.map_map hc.measurable (by fun_prop),map_mul_left_eq_self]
 have h:=aY.a4 (0:Fin 4) (by decide) ν hs hi
  (2*Real.pi) u
 change (∫ x,Real.cos (2*Real.pi*inner ℝ u x) ∂μ.map orbit)=_ at h
 rw [integral_map hc.measurable.aemeasurable (by fun_prop)] at h
 exact h
lemma j6 (T e:ℝ) (W3:0<T) (he:0<e):
  ∃ n:ℕ,0<n∧∃ O:Fin n->Matrix.unitaryGroup (Fin 4) ℝ,
   (∀ i k j,∃ q:ℚ,(O i).val k j=(q:ℝ))∧
   ∀ u v:Fin 4->ℝ,kJ u≤T->kJ v=1→
    |(n:ℝ)⁻¹*∑ i,Real.cos (2*Real.pi*(∑ k,u k*((O i).val*ᵥ v) k))-
     ch (Real.sqrt (kJ u))| ≤e:=by
 classical
 let ball:=Metric.closedBall (0:E4) (Real.sqrt T)
 let sphere:=Metric.sphere (0:E4) 1
 let:CompactSpace ball:=isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
 let:CompactSpace sphere:=isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
 let P:=ball×sphere
 let:CompactSpace P:=inferInstanceAs (CompactSpace (ball×sphere))
 letI:MeasurableSpace O4:=borel _
 let:BorelSpace O4:=⟨rfl⟩
 let K:C(O4×P,ℝ):=⟨fun z=>
  Real.cos (2*Real.pi*inner ℝ (z.2.1:E4) (Matrix.toEuclideanCLM (𝕜:=ℝ) z.1.val (z.2.2:E4))),by
   apply Real.continuous_cos.comp
   apply continuous_const.mul
   apply (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).inner
   apply (PiLp.continuous_toLp 2 _).comp
   exact (continuous_subtype_val.comp continuous_fst).matrix_mulVec
    ((PiLp.continuous_ofLp 2 _).comp (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))⟩
 obtain ⟨μ,vB,DH,yX⟩:=aE.rU.dK (T:=P) 4
 let:μ.IsHaarMeasure:=vB
 let:IsProbabilityMeasure μ:=DH
 obtain ⟨n,hn,O,hO,iH⟩:=yX K e he
 refine ⟨n,hn,O,hO,?_⟩
 intro u v hu hv
 let U:E4:=toLp 2 u
 let V:E4:=toLp 2 v
 have normSq (w:Fin 4->ℝ):‖(toLp 2 w:E4)‖=Real.sqrt (kJ w):=by
  dsimp only [kJ];rw [← EuclideanSpace.real_norm_sq_eq (toLp 2 w),Real.sqrt_sq (norm_nonneg _)]
 have hU:U∈ball:=by
  change dist (toLp 2 u) (0:E4)≤Real.sqrt T;rw [dist_zero_right,normSq];exact Real.sqrt_le_sqrt hu
 have hV:‖V‖=1:=by simpa [V,normSq,hv]
 have UD:V∈sphere:=by
  change dist V (0:E4)=1;simpa only [dist_zero_right] using hV
 let p:P:=(⟨U,hU⟩,⟨V,UD⟩)
 have hi:=sM μ U V hV
 have approx:=iH p
 change |(n:ℝ)⁻¹*(∑ i,Real.cos (2*Real.pi*inner ℝ U (Matrix.toEuclideanCLM (𝕜:=ℝ) (O i).val V)))-
  (∫ A,Real.cos (2*Real.pi*inner ℝ U (Matrix.toEuclideanCLM (𝕜:=ℝ) A.val V)) ∂μ)| <e at approx
 rw [hi] at approx
 have CW (A:O4):inner ℝ U (Matrix.toEuclideanCLM (𝕜:=ℝ) A.val V)=
   ∑ k,u k*(A.val*ᵥ v) k:=by
  rw [EuclideanSpace.inner_eq_star_dotProduct,Matrix.ofLp_toEuclideanCLM]
  change (A.val*ᵥ v) ⬝ᵥ star u=_
  simp [dotProduct,mul_comm]
 simpa only [CW,U,normSq] using approx.le
end aE.Child
end
section
section
namespace OMA.af
def kY (q:ℕ) [NeZero q] (s:ZMod q):ℂ:=
 ∑ x:ZMod q,ZMod.stdAddChar (s*x^2)
end OMA.af
end
section
open Finset
namespace OMA.au
def cW (q:ℕ) [NeZero q] (a b:ZMod q):ℂ:=
 ∑ u:(ZMod q)ˣ,ZMod.stdAddChar (a*(u:ZMod q)+b*((u⁻¹:(ZMod q)ˣ):ZMod q))
variable {m n:ℕ} [NeZero m] [NeZero n]
lemma ck (h:m.Coprime n) (r s:ℤ) (oo:(m:ℤ)*r+(n:ℤ)*s=1)
  (x:ZMod (m*n)):
  ZMod.stdAddChar x=ZMod.stdAddChar ((s:ZMod m)*((ZMod.chineseRemainder h) x).1)*
   ZMod.stdAddChar ((r:ZMod n)*((ZMod.chineseRemainder h) x).2):=by
 obtain ⟨z,rfl⟩:=ZMod.intCast_surjective x
 simp only [map_intCast]
 change ZMod.stdAddChar (z:ZMod (m*n))=ZMod.stdAddChar ((s:ZMod m)*(z:ZMod m))*
  ZMod.stdAddChar ((r:ZMod n)*(z:ZMod n))
 rw [← Int.cast_mul,<-Int.cast_mul]
 rw [ZMod.stdAddChar_coe z,ZMod.stdAddChar_coe (s*z),ZMod.stdAddChar_coe (r*z),
  <-Complex.exp_add]
 congr 1
 push_cast
 have hb:(m:ℂ)*(r:ℂ)+(n:ℂ)*(s:ℂ)=1:=by exact_mod_cast oo
 have hm:(m:ℂ)≠0:=by exact_mod_cast NeZero.ne m
 have hn:(n:ℂ)≠0:=by exact_mod_cast NeZero.ne n
 field_simp
 linear_combination-(z:ℂ)*hb
lemma BW (h:m.Coprime n) (r s:ℤ) (oo:(m:ℤ)*r+(n:ℤ)*s=1)
  (a b:ZMod (m*n)):
  let e:=ZMod.chineseRemainder h
  cW (m*n) a b=cW m ((s:ZMod m)*(e a).1) ((s:ZMod m)*(e b).1)*
   cW n ((r:ZMod n)*(e a).2) ((r:ZMod n)*(e b).2):=by
 classical
 let e:=ZMod.chineseRemainder h
 let φ:(ZMod (m*n))ˣ ≃*((ZMod m)ˣ ×(ZMod n)ˣ):=
  (Units.mapEquiv e.toMulEquiv).trans MulEquiv.prodUnits
 let f (u:(ZMod m)ˣ):=ZMod.stdAddChar ((s:ZMod m)*(e a).1*(u:ZMod m)+
  (s:ZMod m)*(e b).1*((u⁻¹:(ZMod m)ˣ):ZMod m))
 let g (u:(ZMod n)ˣ):=ZMod.stdAddChar ((r:ZMod n)*(e a).2*(u:ZMod n)+
  (r:ZMod n)*(e b).2*((u⁻¹:(ZMod n)ˣ):ZMod n))
 change _=(∑ u,f u)*(∑ u,g u)
 rw [Fintype.sum_mul_sum,<-Fintype.sum_prod_type (fun v:(ZMod m)ˣ ×(ZMod n)ˣ =>f v.1*g v.2)]
 apply Fintype.sum_equiv φ.toEquiv
 intro u
 rw [ck h r s oo]
 change _=f ((φ u).1)*g ((φ u).2)
 have f1:(((φ u).1:(ZMod m)ˣ):ZMod m)=(e (u:ZMod (m*n))).1:=rfl
 have f2:(((φ u).2:(ZMod n)ˣ):ZMod n)=(e (u:ZMod (m*n))).2:=rfl
 have g1:((((φ u).1)⁻¹:(ZMod m)ˣ):ZMod m)=(e ((u⁻¹:(ZMod (m*n))ˣ):ZMod (m*n))).1:=rfl
 have g2:((((φ u).2)⁻¹:(ZMod n)ˣ):ZMod n)=(e ((u⁻¹:(ZMod (m*n))ˣ):ZMod (m*n))).2:=rfl
 simp only [f,g,f1,f2,g1,g2,e,map_add,map_mul,Prod.fst_add,Prod.snd_add,Prod.fst_mul,
  Prod.snd_mul,mul_add,mul_assoc]
end OMA.au
end
section
namespace au
open Finset
variable {K:Type*} [Field K]
lemma f9 {a b c d:K}
  (ha:a≠0) (hb:b≠0) (hc:c≠0) (hd:d≠0)
  (hs:a+b=c+d) (hrec:a⁻¹+b⁻¹=c⁻¹+d⁻¹) (hn:a+b≠0):
  (a=c∧b=d)∨(a=d∧b=c):=by
 have cross:(a+b)*(c*d)=(c+d)*(a*b):=by
  field_simp [ha,hb,hc,hd] at hrec;linear_combination hrec
 rw [← hs] at cross
 have prod:c*d=a*b:=mul_left_cancel₀ hn cross
 have roots:(a-c)*(a-d)=0:=by linear_combination a*hs+prod
 rcases mul_eq_zero.mp roots with hit | hit
 ·left
  exact ⟨sub_eq_zero.mp hit,by linear_combination hs-hit⟩
 ·right
  exact ⟨sub_eq_zero.mp hit,by linear_combination hs-hit⟩
lemma r2 {G:Type*} [AddGroup G] [DecidableEq G] (S:Finset G)
  (h:∀ a∈S,∀ b∈S,∀ c∈S,∀ d∈S,a+b=c+d→
   (b=-a∧d=-c)∨(a=c∧b=d)∨(a=d∧b=c)):
  S.addEnergy S≤3*S.card^2:=by
 let P:=S×ˢ S
 let D:=P.image (fun ab=>((ab.1,ab.1),(ab.2,ab.2)))
 let T:=P.image (fun ab=>((ab.1,ab.2),(ab.2,ab.1)))
 let Z:=P.image (fun ac=>(ac,(-ac.1,-ac.2)))
 have incl:((P×ˢ P).filter fun x=>x.1.1+x.2.1=x.1.2+x.2.2)⊆(D∪T)∪Z:=by
  rintro ⟨⟨a,c⟩,b,d⟩ hx;simp only [P,mem_filter,mem_product] at hx;rcases hx with ⟨⟨⟨ha,hc⟩,hb,hd⟩,heq⟩
  simp only [mem_union];rcases h a ha b hb c hc d hd heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·exact Or.inr (mem_image.mpr ⟨(a,c),mem_product.mpr ⟨ha,hc⟩,rfl⟩)
  ·exact Or.inl (Or.inl (mem_image.mpr ⟨(_,_),mem_product.mpr ⟨ha,hb⟩,rfl⟩))
  ·exact Or.inl (Or.inr (mem_image.mpr ⟨(_,_),mem_product.mpr ⟨ha,hb⟩,rfl⟩))
 have hd:D.card≤P.card:=card_image_le
 have ht:T.card≤P.card:=card_image_le
 have hz:Z.card≤P.card:=card_image_le
 have hP:P.card=S.card^2:=by simp [P,pow_two]
 have h1:=card_union_le D T
 have h2:=card_union_le (D∪T) Z
 change ((P×ˢ P).filter fun x=>x.1.1+x.2.1=x.1.2+x.2.2).card≤_
 exact (card_le_card incl).trans (by omega)
def point (x:K):K×K:=(x,x⁻¹)
lemma zk (x:K):point (-x)=-point x:=by simp [point]
def k3 (K:Type*) [Field K] [Fintype K] [DecidableEq K]:Finset (K×K):=
 univ.image (fun x:Kˣ =>point (x:K))
lemma y0 [Fintype K] [DecidableEq K]:(k3 K).card=Fintype.card Kˣ :=by
 classical
 change (univ.image (fun x:Kˣ =>point (x:K))).card=_;rw [card_image_of_injective]
 ·simp
 ·intro x y uE
  exact Units.ext (congrArg Prod.fst uE)
lemma j7 [Fintype K] [DecidableEq K]:
  (k3 K).addEnergy (k3 K)≤3*(Fintype.card Kˣ)^2:=by
 classical
 rw [← y0]
 apply r2
 rintro _ ha _ hb _ hc _ hd eq
 obtain ⟨a,_,rfl⟩:=mem_image.mp ha
 obtain ⟨b,_,rfl⟩:=mem_image.mp hb
 obtain ⟨c,_,rfl⟩:=mem_image.mp hc
 obtain ⟨d,_,rfl⟩:=mem_image.mp hd
 have hs:(a:K)+b=c+d:=congrArg Prod.fst eq
 have hr:(a:K)⁻¹+(b:K)⁻¹=(c:K)⁻¹+(d:K)⁻¹:=congrArg Prod.snd eq
 by_cases zero:(a:K)+b=0
 ·have zero' :=hs.symm.trans zero
  obtain h₁ :(b:K)=-(a:K):=by linear_combination zero
  obtain h₂ :(d:K)=-(c:K):=by linear_combination zero'
  exact Or.inl ⟨(congrArg point h₁).trans (zk _),(congrArg point h₂).trans (zk _)⟩
 ·rcases f9 a.ne_zero b.ne_zero c.ne_zero d.ne_zero hs hr zero with
   ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  ·exact Or.inr (Or.inl ⟨congrArg point h₁,congrArg point h₂⟩)
  ·exact Or.inr (Or.inr ⟨congrArg point h₁,congrArg point h₂⟩)
end au
end
section
open Finset ComplexConjugate
namespace OMA.au
variable {p:ℕ} [NeZero p]
def char (a x:ZMod p×ZMod p):ℂ:=
 ZMod.stdAddChar (x.1*a.1+x.2*a.2)
def kt (s:Finset (ZMod p×ZMod p)) (a:ZMod p×ZMod p):ℂ:=
 ∑ x∈s,char a x
lemma Hh (a x y:ZMod p×ZMod p):
  char a (x+y)=char a x*char a y:=by
 unfold char
 rw [← AddChar.map_add_eq_mul]
 congr 1
 simp [add_mul]
 ring
lemma char_neg (a x:ZMod p×ZMod p):char a (-x)=conj (char a x):=by
 unfold char;simp only [Prod.fst_neg,Prod.snd_neg,neg_mul,<-neg_add,ZMod.stdAddChar_apply,
  AddChar.map_neg_eq_inv]
 exact Circle.coe_inv_eq_conj _
lemma zL (x:ZMod p×ZMod p):
  ∑ a:ZMod p×ZMod p,char a x=if x=0 then (p:ℂ)^2 else 0:=by
 have single (t:ZMod p):∑ a:ZMod p,ZMod.stdAddChar (t*a)=
   if t=0 then (p:ℂ) else 0:=by
  split_ifs with h
  ·simp [h]
  ·exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p h)
 rw [Fintype.sum_prod_type]
 simp only [char,AddChar.map_add_eq_mul,<-Finset.mul_sum,<-Finset.sum_mul,single]
 rcases x with ⟨x,y⟩
 by_cases hx:x=0<;>by_cases hy:y=0<;>simp [hx,hy,Prod.ext_iff,pow_two]
lemma r3 {I J:Type*} (s:Finset I) (t:Finset J)
  (f:I->ℂ) (g:J->ℂ):
  ∑ z∈s×ˢ t,f z.1*g z.2=(∑ i∈s,f i)*(∑ j∈t,g j):=by
 rw [Finset.sum_product,Finset.sum_mul_sum]
lemma m9 (s:Finset (ZMod p×ZMod p)):
  ∑ a:ZMod p×ZMod p,‖kt s a‖^4=(p:ℝ)^2*s.addEnergy s:=by
 classical
 let pairs:=s×ˢ s
 let DM:=pairs×ˢ pairs
 let diff (z:((ZMod p×ZMod p)×(ZMod p×ZMod p))×
   ((ZMod p×ZMod p)×(ZMod p×ZMod p))):=z.1.1+z.2.1-(z.1.2+z.2.2)
 have BX (a:ZMod p×ZMod p):(‖kt s a‖:ℂ)^4=
   ∑ z∈DM,char a (diff z):=by
  have pc:=r3 s s (char a) (fun x=>conj (char a x))
  change ∑ z∈pairs,char a z.1*conj (char a z.2)=_ at pc
  have dc:=r3 pairs pairs (fun z=>char a z.1*conj (char a z.2))
    (fun z=>char a z.1*conj (char a z.2))
  rw [pc,<-map_sum] at dc
  change ∑ z∈DM,_=(kt s a*conj (kt s a))*
   (kt s a*conj (kt s a)) at dc
  simp only [Complex.mul_conj'] at dc
  calc
   _=(‖kt s a‖:ℂ)^2*(‖kt s a‖:ℂ)^2:=by ring
   _=_:=dc.symm.trans<| Finset.sum_congr rfl (fun z _=>by
     simp only [diff,sub_eq_add_neg,Hh,char_neg,map_mul];ring)
 apply Complex.ofReal_injective
 push_cast
 simp_rw [BX]
 rw [Finset.sum_comm]
 simp only [zL]
 have LQ:s.addEnergy s=(DM.filter fun z=>diff z=0).card:=by
  unfold Finset.addEnergy;simp only [diff,sub_eq_zero,DM,pairs]
 rw [LQ,<-Finset.sum_filter]
 simp [mul_comm]
end OMA.au
end
section
namespace OMA.au
open Finset
open _root_.au
variable {p:ℕ} [Fact p.Prime]
def ox (a:ZMod p×ZMod p) (t:(ZMod p)ˣ):ZMod p×ZMod p:=
 (a.1*(t:ZMod p),a.2*((t⁻¹:(ZMod p)ˣ):ZMod p))
lemma i3 {a:ZMod p×ZMod p} (ha:a≠0):
  Function.Injective (ox a):=by
 intro u v s4
 by_cases h:a.1=0
 ·have hn:a.2≠0:=fun hz=>ha (Prod.ext h hz)
  have e:((u⁻¹:(ZMod p)ˣ):ZMod p)=((v⁻¹:(ZMod p)ˣ):ZMod p):=
   mul_left_cancel₀ hn (congrArg Prod.snd s4)
  exact inv_injective (Units.ext e)
 ·exact Units.ext (mul_left_cancel₀ h (congrArg Prod.fst s4))
lemma cX (a:ZMod p×ZMod p):
  kt (k3 (ZMod p)) a=
   ∑ u:(ZMod p)ˣ,char a (point (u:ZMod p)):=by
 unfold kt k3
 apply Finset.sum_image
 intro u _ v _ eq
 exact Units.ext (congrArg Prod.fst eq)
lemma iw (a:ZMod p×ZMod p) (t:(ZMod p)ˣ):
  kt (k3 (ZMod p)) (ox a t)=
   kt (k3 (ZMod p)) a:=by
 rw [cX,cX]
 calc
  _=∑ u:(ZMod p)ˣ,char a (point (((t *u:(ZMod p)ˣ)):ZMod p)):=by
   apply sum_congr rfl;intro u _;unfold char point ox;congr 1;simp only [Units.val_mul,Units.val_inv_eq_inv_val,mul_inv_rev];ring
  _=_:=Equiv.sum_comp (Equiv.mulLeft t) (fun u:(ZMod p)ˣ =>char a (point (u:ZMod p)))
lemma j8 {a:ZMod p×ZMod p} (ha:a≠0):
  (Fintype.card (ZMod p)ˣ :ℝ)*‖kt (k3 (ZMod p)) a‖^4≤
   ∑ b:ZMod p×ZMod p,‖kt (k3 (ZMod p)) b‖^4:=by
 let O:=Finset.univ.image (ox a)
 let F:=fun b:ZMod p×ZMod p=>‖kt (k3 (ZMod p)) b‖^4
 calc
  _=∑ b∈O,F b:=by
   rw [Finset.sum_image (fun u _ v _ s4=>i3 ha s4)];simp [F,iw]
  _≤_:=Finset.sum_le_univ_sum_of_nonneg (fun b=>by dsimp [F];positivity)
lemma fC {a:ZMod p×ZMod p} (ha:a≠0):
  ‖kt (k3 (ZMod p)) a‖^4≤3*(p:ℝ)^3:=by
 have bound:=j8 ha
 rw [m9] at bound
 have energy:((k3 (ZMod p)).addEnergy (k3 (ZMod p)):ℝ)≤
   3*(Fintype.card (ZMod p)ˣ :ℝ)^2:=by exact_mod_cast j7 (K:=ZMod p)
 have strong:=bound.trans (mul_le_mul_of_nonneg_left energy (sq_nonneg _))
 have kg:(0:ℝ)<Fintype.card (ZMod p)ˣ :=by exact_mod_cast Fintype.card_pos
 have hp:(Fintype.card (ZMod p)ˣ :ℝ)≤p:=by
  exact_mod_cast (ZMod.card_units p▸Nat.sub_le p 1)
 apply (mul_le_mul_iff_right₀ kg).mp
 calc
  _≤_:=strong
  _=(Fintype.card (ZMod p)ˣ :ℝ)*(3*(p:ℝ)^2*Fintype.card (ZMod p)ˣ):=by ring
  _≤(Fintype.card (ZMod p)ˣ :ℝ)*(3*(p:ℝ)^2*p):=by gcongr
  _=_:=by ring
lemma gW {a b:ZMod p} (hab:(a,b)≠(0,0)):
  ‖∑ u:(ZMod p)ˣ,ZMod.stdAddChar ((u:ZMod p)*a+(u:ZMod p)⁻¹*b)‖≤
   (3:ℝ)^(1/4:ℝ)*(p:ℝ)^(3/4:ℝ):=by
 have h:=fC hab
 rw [cX] at h
 let X:ℝ:=‖∑ u:(ZMod p)ˣ,ZMod.stdAddChar ((u:ZMod p)*a+(u:ZMod p)⁻¹*b)‖
 change X^4≤3*(p:ℝ)^3 at h
 have hX:0≤X:=norm_nonneg _
 change X≤_
 calc
  X=(X^4)^(1/4:ℝ):=by
   rw [← Real.rpow_natCast X 4,<-Real.rpow_mul hX];norm_num
  _≤(3*(p:ℝ)^3)^(1/4:ℝ):=Real.rpow_le_rpow (by positivity) h (by norm_num)
  _=_:=by
   rw [Real.mul_rpow (by norm_num) (by positivity),<-Real.rpow_natCast (p:ℝ) 3,
    <-Real.rpow_mul (by positivity:(0:ℝ)≤p)]
   norm_num
end OMA.au
end
section
namespace OMA.au
def aN (q:ℕ) (T:ℝ):Prop:=∀ [NeZero q],∀ a b:ZMod q,
 IsUnit a->‖cW q a b‖≤T
lemma BY {p:ℕ} (hp:p.Prime):
  aN p ((3:ℝ)^(1/4:ℝ)*(p:ℝ)^(3/4:ℝ)):=by
 let:Fact p.Prime:=⟨hp⟩
 intro _ a b ha
 have hab:(a,b)≠(0,0):=fun h=>ha.ne_zero (congrArg Prod.fst h)
 simpa only [cW,Units.val_inv_eq_inv_val,mul_comm a,mul_comm b] using
  gW hab
lemma Fu:aN 1 1:=by
 intro _ a b _;simp [cW,Subsingleton.elim a 0,Subsingleton.elim b 0]
lemma zN {m n:ℕ} (hm:0< m) (hn:0<n) (cop:m.Coprime n)
  {A B:ℝ} (hA:aN m A) (hB:aN n B):aN (m*n) (A*B):=by
 let:NeZero m:=⟨hm.ne'⟩
 let:NeZero n:=⟨hn.ne'⟩
 intro _ a b ha
 let r:=m.gcdA n
 let s:=m.gcdB n
 have oo:(m:ℤ)*r+(n:ℤ)*s=1:=by
  rw [← Nat.gcd_eq_gcd_ab,cop.gcd_eq_one];rfl
 have sm:IsUnit (s:ZMod m):=by
  have eq:=congrArg (Int.castRingHom (ZMod m)) oo;have inv:(n:ZMod m)*(s:ZMod m)=1:=by simpa using eq
  exact (IsUnit.mul_iff.mp (inv▸isUnit_one)).2
 have rn:IsUnit (r:ZMod n):=by
  have eq:=congrArg (Int.castRingHom (ZMod n)) oo;have inv:(m:ZMod n)*(r:ZMod n)=1:=by simpa using eq
  exact (IsUnit.mul_iff.mp (inv▸isUnit_one)).2
 let e:=ZMod.chineseRemainder cop
 have im:IsUnit (e a):=ha.map e.toMonoidHom
 have left:IsUnit (e a).1:=im.map (MonoidHom.fst _ _)
 have right:IsUnit (e a).2:=im.map (MonoidHom.snd _ _)
 rw [BW cop r s oo,norm_mul]
 exact mul_le_mul (hA _ _ (sm.mul left)) (hB _ _ (rn.mul right)) (norm_nonneg _)
  ((norm_nonneg _).trans (hA _ 0 (sm.mul left)))
lemma ju (F:ℕ->ℝ) (h1:1≤F 1)
  (qc:∀ a b:ℕ,1<a->1<b->a.Coprime b->F a*F b≤F (a*b))
  (DN:∀ p k:ℕ,p.Prime->0<k->aN (p^k) (F (p^k))):
  ∀ q:ℕ,aN q (F q):=by
 refine Nat.recOnPosPrimePosCoprime (motive:=fun q=>aN q (F q)) DN ?_ ?_ ?_
 ·intro inst
  exact (inst.out rfl).elim
 ·intro _ a b ha
  exact (Fu a b ha).trans h1
 ·intro a b ha hb h ia ib inst x y hx
  have m:=zN (by omega:0<a) (by omega:0<b) h ia ib;exact (m x y hx).trans (qc a b ha hb h)
end OMA.au
end
section
namespace OMA.af
open Finset
open OMA.au
variable {q:ℕ} [NeZero q]
def qb (h:Odd q):ZMod q:=↑((ZMod.unitOfCoprime 2 h.coprime_two_left)⁻¹)
omit [NeZero q] in
lemma vY (h:Odd q):2*qb h=1:=by
 exact (ZMod.unitOfCoprime 2 h.coprime_two_left).val_inv
def aH (q:ℕ) [NeZero q] (s b:ZMod q):ℂ:=
 ∑ x:ZMod q,ZMod.stdAddChar (s*x^2+b*x)
lemma lT (h:Odd q) (s:(ZMod q)ˣ) (b:ZMod q):
  aH q s b=
   ZMod.stdAddChar (-(b^2*(qb h)^2*(↑(s⁻¹):ZMod q)))*kY q s:=by
 let t:=b*qb h*(↑(s⁻¹):ZMod q)
 have inverse:(s:ZMod q)*(↑(s⁻¹):ZMod q)=1:=s.val_inv
 have linear:2*(s:ZMod q)*t=b:=by
  calc
   _=b*(2*qb h)*((s:ZMod q)*↑(s⁻¹)):=by dsimp [t];ring
   _=_:=by rw [vY h,inverse,mul_one,mul_one]
 have constant:(s:ZMod q)*t^2=b^2*(qb h)^2*↑(s⁻¹):=by
  calc
   _=(b^2*(qb h)^2*↑(s⁻¹))*((s:ZMod q)*↑(s⁻¹)):=by dsimp [t];ring
   _=_:=by rw [inverse,mul_one]
 have phase (x:ZMod q):(s:ZMod q)*x^2+b*x=
   -(b^2*(qb h)^2*↑(s⁻¹))+(s:ZMod q)*(x+t)^2:=by
  calc
   _=(s:ZMod q)*x^2+(2*(s:ZMod q)*t)*x:=by rw [linear]
   _=-((s:ZMod q)*t^2)+(s:ZMod q)*(x+t)^2:=by ring
   _=_:=by rw [constant]
 simp only [aH,kY,phase,AddChar.map_add_eq_mul,<-mul_sum]
 congr 1
 exact Equiv.sum_comp (Equiv.addRight t) (fun x:ZMod q=>ZMod.stdAddChar ((s:ZMod q)*x^2))
def wR (h:Odd q) (b:Fin 4->ZMod q):ZMod q:=
 -(∑ i,b i^2)*(qb h)^2
lemma pZ (h:Odd q)
  (fourth:∀ s:(ZMod q)ˣ,(kY q s)^4=(q:ℂ)^2)
  (s:(ZMod q)ˣ) (b:Fin 4->ZMod q):
  ∏ i:Fin 4,aH q s (b i)=
   (q:ℂ)^2*ZMod.stdAddChar (wR h b*(↑(s⁻¹):ZMod q)):=by
 simp_rw [lT h s]
 rw [Finset.prod_mul_distrib]
 simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,fourth s]
 rw [mul_comm]
 congr 1
 rw [Fin.prod_univ_four,wR,Fin.sum_univ_four]
 simp only [← AddChar.map_add_eq_mul]
 congr 1
 ring
end OMA.af
end
section
namespace OMA.aP
open Finset
variable {R:Type*} [CommRing R]
def phase (a b:R) (u:Rˣ):R:=a*(u:R)+b*((u⁻¹:Rˣ):R)
def bj [Fintype Rˣ] (ψ:AddChar R ℂ) (a b:R):ℂ:=
 ∑ u:Rˣ,ψ (phase a b u)
def qH (t:R) (ht:t^2=0) (y:R):Rˣ where
 val:=1+t*y
 inv:=1-t*y
 val_inv:=by linear_combination-y^2*ht
 inv_val:=by linear_combination-y^2*ht
lemma BZ (a b t y:R) (ht:t^2=0) (u:Rˣ):
  phase a b (u*qH t ht y)=
   phase a b u+y*(t*(a*(u:R)-b*((u⁻¹:Rˣ):R))):=by
 change a*((u:R)*(1+t*y))+b*((1-t*y)*((u⁻¹:Rˣ):R))=_
 unfold phase
 ring
lemma q8 (t a b:R) (u:Rˣ):
  t*(a*(u:R)-b*((u⁻¹:Rˣ):R))=0↔t*(a*(u:R)^2-b)=0:=by
 have same:t*(a*(u:R)-b*((u⁻¹:Rˣ):R))*(u:R)=t*(a*(u:R)^2-b):=by
  calc
   _=t*(a*(u:R)^2-b*(((u⁻¹:Rˣ):R)*(u:R))):=by ring
   _=_:=by simp
 rw [← same,u.mul_left_eq_zero]
lemma tR [Fintype R] [Fintype Rˣ] [DecidableEq R] (ψ:AddChar R ℂ)
  (LS:ψ.IsPrimitive) (a b t:R) (ht:t^2=0):
  bj ψ a b=
   ∑ u∈univ.filter (fun u:Rˣ =>t*(a*(u:R)^2-b)=0),ψ (phase a b u):=by
 classical
 let f (u:Rˣ):=ψ (phase a b u)
 let D (u:Rˣ):=t*(a*(u:R)-b*((u⁻¹:Rˣ):R))
 let N:ℂ:=Fintype.card R
 have hN:N≠0:=by dsimp [N];exact_mod_cast (Fintype.card_ne_zero:Fintype.card R≠0)
 have each (y:R):(∑ u:Rˣ,f u*ψ (y*D u))=bj ψ a b:=by
  calc
   _=∑ u:Rˣ,f (u*qH t ht y):=by
    apply sum_congr rfl;intro u _;simp [f,D,BZ,AddChar.map_add_eq_mul]
   _=_:=Equiv.sum_comp (Equiv.mulRight (qH t ht y)) f
 have Ru (u:Rˣ):∑ y:R,ψ (y*D u)=if D u=0 then N else 0:=by
  rw [AddChar.sum_mulShift _ LS];split_ifs<;>simp [N]
 apply mul_left_cancel₀ hN
 calc
  N*bj ψ a b=∑ y:R,∑ u:Rˣ,f u*ψ (y*D u):=by simp [each,N,nsmul_eq_mul]
  _=∑ u:Rˣ,f u*(∑ y:R,ψ (y*D u)):=by rw [sum_comm];simp_rw [mul_sum]
  _=N*(∑ u∈univ.filter (fun u:Rˣ =>t*(a*(u:R)^2-b)=0),ψ (phase a b u)):=by
   rw [sum_filter,mul_sum];apply sum_congr rfl;intro u _;rw [Ru u];by_cases h:D u=0
   ·simp [h,(q8 t a b u).mp h,f,mul_comm]
   ·have hn:t*(a*(u:R)^2-b)≠0:=fun hz=>h ((q8 t a b u).mpr hz)
    simp [h,hn]
end OMA.aP
end
section
namespace OMA.aP
open Finset
def reduce (H L:ℕ):ZMod (H*L)→+*ZMod L:=ZMod.castHom (dvd_mul_left L H) _
lemma xI (H L:ℕ) [NeZero H] [NeZero L] (x:ZMod (H*L)):
  (H:ZMod (H*L))*x=0↔reduce H L x=0:=by
 obtain ⟨k,rfl⟩:=ZMod.natCast_zmod_surjective x
 rw [← Nat.cast_mul,ZMod.natCast_eq_zero_iff,map_natCast,ZMod.natCast_eq_zero_iff]
 exact Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero (NeZero.ne H))
def oP (L:ℕ) [NeZero L] (a b:ZMod L):Finset (ZMod L):=
 by classical exact univ.filter (fun x=>IsUnit x∧a*x^2=b)
def oS (H L:ℕ) [NeZero H] [NeZero L] (a b:ZMod (H*L)):
  Finset (ZMod (H*L))ˣ :=
 by classical exact univ.filter (fun u:(ZMod (H*L))ˣ =>(H:ZMod (H*L))*(a*(u:ZMod (H*L))^2-b)=0)
lemma lU (H L:ℕ) [NeZero H] [NeZero L] (a b:ZMod (H*L)):
  (oS H L a b).card≤(oP L (reduce H L a) (reduce H L b)).card*H:=by
 classical
 let D:=reduce H L
 let T:= oP L (D a) (D b)
 let S:= oS H L a b
 have hL:=Nat.pos_of_ne_zero (NeZero.ne L)
 have UE (u:S):D (u.val:ZMod (H*L))∈T:=by
  obtain h:=(mem_filter.mp u.property).2;have red:=(xI H L _).mp h;simp only [map_sub,map_mul,map_pow,sub_eq_zero] at red;exact mem_filter.mpr ⟨mem_univ _,u.val.isUnit.map D,red⟩
 let f (u:S):T×Fin H:=
  (⟨D (u.val:ZMod (H*L)),UE u⟩,
   ⟨(u.val:ZMod (H*L)).val/L,(Nat.div_lt_iff_lt_mul hL).mpr (ZMod.val_lt _)⟩)
 have f_inj:Function.Injective f:=by
  intro u v h;have hc:D (u.val:ZMod (H*L))=D (v.val:ZMod (H*L)):=congrArg (fun z:T×Fin H=>z.1.val) h;have hd:(u.val:ZMod (H*L)).val/L=(v.val:ZMod (H*L)).val/L:=
   congrArg (fun z:T×Fin H=>z.2.val) h
  have comp (x:ZMod (H*L)):(D x).val=x.val % L:=by
   calc
    _=(D (x.val:ZMod (H*L))).val:=by rw [ZMod.natCast_zmod_val]
    _=_:=by rw [map_natCast,ZMod.val_natCast]
  have hr:=congrArg ZMod.val hc;rw [comp,comp] at hr;apply Subtype.ext;apply Units.ext;apply ZMod.val_injective
  calc
   _=(u.val:ZMod (H*L)).val%L+L*((u.val:ZMod (H*L)).val/L):=(Nat.mod_add_div _ _).symm
   _=(v.val:ZMod (H*L)).val%L+L*((v.val:ZMod (H*L)).val/L):=by rw [hr,hd]
   _=_:=Nat.mod_add_div _ _
 simpa [S,T,D] using Fintype.card_le_of_injective f f_inj
lemma ix (H L:ℕ) [NeZero H] [NeZero L] (div:L∣H)
  (a b:ZMod (H*L)):
  ‖bj ZMod.stdAddChar a b‖≤(oP L (reduce H L a) (reduce H L b)).card*(H:ℝ):=by
 classical
 have nil:(H:ZMod (H*L))^2=0:=by
  rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff,pow_two];exact Nat.mul_dvd_mul_left _ div
 rw [tR _ (ZMod.isPrimitive_stdAddChar _) a b (H:ZMod (H*L)) nil]
 let S:= oS H L a b
 change ‖∑ u∈S,ZMod.stdAddChar (phase a b u)‖≤_
 calc
  _≤∑ u∈S,‖ZMod.stdAddChar (phase a b u)‖:=norm_sum_le _ _
  _=(S.card:ℝ):=by simp [ZMod.stdAddChar_apply,Circle.norm_coe]
  _≤_:=by exact_mod_cast lU H L a b
end OMA.aP
end
section
namespace OMA.aP
open Finset
lemma oT {p l:ℕ} [Fact p.Prime] (hl:0<l) (x:ZMod (p^l)):
  IsUnit x↔ZMod.castHom (dvd_pow_self p hl.ne') (ZMod p) x≠0:=by
 obtain ⟨n,rfl⟩:=ZMod.natCast_zmod_surjective x
 rw [ZMod.isUnit_iff_coprime,Nat.coprime_pow_right_iff hl,Nat.coprime_comm,
  (Fact.out:p.Prime).coprime_iff_not_dvd,map_natCast,ne_eq,ZMod.natCast_eq_zero_iff]
lemma DP {p l:ℕ} [Fact p.Prime] (kj:2<p) (hl:0<l)
  {x y:ZMod (p^l)} (hx:IsUnit x) (uE:x^2=y^2):x=y∨x=-y:=by
 let D:=ZMod.castHom (dvd_pow_self p hl.ne') (ZMod p)
 have h2:(2:ZMod p)≠0:=by
  change ((2:ℕ):ZMod p)≠0;rw [ne_eq,ZMod.natCast_eq_zero_iff];exact fun h=>kj.not_ge (Nat.le_of_dvd (by decide) h)
 have units:IsUnit (x-y)∨IsUnit (x+y):=by
  by_contra! hn;have hm:D (x-y)=0:=by by_contra hz;exact hn.1 ((oT hl _).mpr hz)
  have hp:D (x+y)=0:=by by_contra hz;exact hn.2 ((oT hl _).mpr hz)
  have dx:D x≠0:=(oT hl _).mp hx;apply mul_ne_zero h2 dx
  calc
   2*D x=D (x-y)+D (x+y):=by rw [map_sub,map_add];ring
   _=0:=by rw [hm,hp,add_zero]
 have prod:(x-y)*(x+y)=0:=by linear_combination uE
 rcases units with hm|hp
 ·exact Or.inr (eq_neg_of_add_eq_zero_left (hm.mul_right_eq_zero.mp prod))
 ·exact Or.inl (sub_eq_zero.mp (hp.mul_left_eq_zero.mp prod))
lemma lV {p l:ℕ} [Fact p.Prime] (kj:2<p) (hl:0<l)
  {a b:ZMod (p^l)} (ha:IsUnit a):(oP (p^l) a b).card≤2:=by
 classical
 let S:= oP (p^l) a b
 by_cases h:S.Nonempty
 ·obtain ⟨y,hy⟩:=h
  have sub:S⊆{y,-y}:=by
   intro x hx;obtain ⟨UF,hex⟩:=(mem_filter.mp hx).2;have UG:=(mem_filter.mp hy).2.2;have sq:x^2=y^2:=ha.mul_right_inj.mp (hex.trans UG.symm);simpa using DP kj hl UF sq
  exact (card_le_card sub).trans (by simpa using (card_insert_le y ({-y}:Finset (ZMod (p^l)))))
 ·change S.card≤2
  simp [not_nonempty_iff_eq_empty.mp h]
lemma jH (p h l:ℕ) [Fact p.Prime] (kj:2<p) (hl:0<l) (hle:l≤h)
  (a b:ZMod (p^h*p^l)) (ha:IsUnit a):
  ‖bj ZMod.stdAddChar a b‖≤2*(p:ℝ)^h:=by
 have bound:=ix (p^h) (p^l) (pow_dvd_pow p hle) a b
 have n:=lV (b:=reduce (p^h) (p^l) b) kj hl (ha.map (reduce (p^h) (p^l)))
 have nr:((oP (p^l) (reduce (p^h) (p^l) a) (reduce (p^h) (p^l) b)).card:ℝ)≤2:=
  by exact_mod_cast n
 push_cast at bound
 exact bound.trans (mul_le_mul_of_nonneg_right nr (by positivity))
end OMA.aP
end
section
namespace OMA.aP
open Finset
lemma tS {R:Type*} [CommRing R] [Fintype Rˣ] (ψ:AddChar R ℂ) (a b:R):
  bj ψ a b=bj ψ b a:=by
 calc
  _=∑ u:Rˣ,ψ (phase b a u⁻¹):=by
   unfold bj;apply sum_congr rfl;intro u _;simp [phase,add_comm]
  _=_:=Equiv.sum_comp (Equiv.inv Rˣ) (fun u=>ψ (phase b a u))
lemma oK (p r:ℕ) [Fact p.Prime] (kj:2<p) (hr:2≤r)
  (a b:ZMod (p^r)) (hu:IsUnit a∨IsUnit b):
  ‖bj ZMod.stdAddChar a b‖≤2*(p:ℝ)^(r-r/2):=by
 let h:=r-r/2
 let l:=r/2
 have hl:0<l:=by dsimp [l];omega
 have hle:l≤h:=by dsimp [h,l];omega
 have general (N:ℕ) [NeZero N] (hm:N=p^h*p^l) (x y:ZMod N) (hu:IsUnit x∨IsUnit y):
   ‖bj ZMod.stdAddChar x y‖≤2*(p:ℝ)^h:=by
  subst N
  rcases hu with hx | hy
  ·exact jH p h l kj hl hle x y hx
  ·rw [tS]
   exact jH p h l kj hl hle y x hy
 apply general (p^r) _ a b hu
 rw [← pow_add]
 congr 1
 dsimp [h,l]
 omega
lemma fD (p r:ℕ) [Fact p.Prime] (kj:2<p) (hr:2≤r)
  (a b:ZMod (p^r)) (hu:IsUnit a∨IsUnit b):
  ‖bj ZMod.stdAddChar a b‖≤2*(((p^r:ℕ):ℝ)^(3/4:ℝ)):=by
 have ex:4*(r-r/2)≤3*r:=by omega
 have eR:(4:ℝ)*((r-r/2:ℕ):ℝ)≤3*(r:ℝ):=by exact_mod_cast ex
 have po:(1:ℝ)≤p:=by exact_mod_cast (le_trans (by decide:1≤2) kj.le)
 apply (oK p r kj hr a b hu).trans
 apply mul_le_mul_of_nonneg_left _ (by norm_num)
 rw [Nat.cast_pow,<-Real.rpow_natCast (p:ℝ) r,<-Real.rpow_mul (Nat.cast_nonneg _),
  <-Real.rpow_natCast (p:ℝ) (r-r/2)]
 exact Real.rpow_le_rpow_of_exponent_le po (by linarith)
end OMA.aP
end
section
namespace OMA.aP
open Finset Filter
lemma sN (A ε:ℝ) (hA:1≤A) (hε:0<ε):
  ∃ C>(0:ℝ),∀ q:ℕ,0<q->A^q.primeFactors.card≤C*(q:ℝ)^ε:=by
 have growth:Tendsto (fun n:ℕ=>(n:ℝ)^ε) atTop atTop:=
  (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
 obtain ⟨T,hT⟩:=eventually_atTop.mp (growth.eventually_ge_atTop A)
 have H9:0<A:=lt_of_lt_of_le zero_lt_one hA
 refine ⟨A^T,pow_pos H9 _,fun q hq=> ?_⟩
 let S:=q.primeFactors
 have small:S.filter (fun p=>p<T)⊆range T:=
  fun p hp=>mem_range.mpr (mem_filter.mp hp).2
 have sc:(S.filter (fun p=>p<T)).card≤T:=by simpa using card_le_card small
 have rad:(∏ p∈S,(p:ℝ))≤(q:ℝ):=by
  rw [← Nat.cast_prod];exact_mod_cast Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
 have B0 (p:ℕ) (hp:p∈S):
   A≤(if p<T then A else 1)*(p:ℝ)^ε:=by
  by_cases h:p<T
  ·have sY:(1:ℝ)≤p:=by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
   simpa [h] using (le_mul_of_one_le_right H9.le (Real.one_le_rpow sY hε.le))
  ·simpa [h] using hT p (by omega)
 calc
  _=∏ _p∈S,A:=by simp [S]
  _≤∏ p∈S,(if p<T then A else 1)*(p:ℝ)^ε:=
   prod_le_prod (fun _ _=>H9.le) B0
  _=A^(S.filter (fun p=>p<T)).card*(∏ p∈S,(p:ℝ))^ε:=by
   rw [prod_mul_distrib,←prod_filter,prod_const,Real.finsetProd_rpow S _ (fun _ _=>Nat.cast_nonneg _) ε]
  _≤_:=mul_le_mul (pow_le_pow_right₀ hA sc) (Real.rpow_le_rpow (by positivity) rad hε.le)
   (by positivity) (pow_nonneg H9.le _)
lemma dM (ε:ℝ) (hε:0<ε):
  ∃ C>(0:ℝ),∀ q:ℕ,0<q->(2:ℝ)^q.primeFactors.card≤C*(q:ℝ)^ε:=
 sN 2 ε (by norm_num) hε
end OMA.aP
end
section
open Finset
namespace OMA.au
def ka (q:ℕ):ℝ:=
 (2:ℝ)^q.primeFactors.card*((ordProj[2] q:ℕ):ℝ)^(1/4:ℝ)*(q:ℝ)^(3/4:ℝ)
lemma xJ {a b:ℕ} (ha:a≠0) (hb:b≠0) (h:a.Coprime b):
  ka (a*b)=ka a*ka b:=by
 unfold ka
 rw [Nat.primeFactors_mul ha hb,Finset.card_union_of_disjoint h.disjoint_primeFactors,
  Nat.ordProj_mul 2 ha hb,pow_add]
 push_cast
 rw [Real.mul_rpow (by positivity:(0:ℝ)≤ordProj[2] a) (by positivity),
  Real.mul_rpow (by positivity:(0:ℝ)≤a) (by positivity)]
 ring
lemma zO (q:ℕ):aN q q:=by
 intro _ a b _
 calc
  _≤∑ u:(ZMod q)ˣ,‖ZMod.stdAddChar (a*(u:ZMod q)+b*((u⁻¹:(ZMod q)ˣ):ZMod q))‖:=
   norm_sum_le _ _
  _=Fintype.card (ZMod q)ˣ :=by simp [ZMod.stdAddChar_apply,Circle.norm_coe]
  _≤_:=by
   have h:=Fintype.card_le_of_injective _ (Units.val_injective (α:=ZMod q));rw [ZMod.card] at h;exact_mod_cast h
lemma r4 {p:ℕ} (hp:p.Prime):
  aN p (2*(p:ℝ)^(3/4:ℝ)):=by
 intro _ a b ha
 apply (BY hp a b ha).trans
 gcongr
 calc
  (3:ℝ)^(1/4:ℝ)≤(16:ℝ)^(1/4:ℝ):=by gcongr;norm_num
  _=2:=by
   rw [show (16:ℝ)=2^(4:ℝ) by norm_num,<-Real.rpow_mul (by norm_num:(0:ℝ)≤2)];norm_num
lemma p0 {p k:ℕ} (hp:p.Prime) (hk:0<k):
  aN (p^k) (ka (p^k)):=by
 by_cases DQ:p=2
 ·subst p
  have eq:ka (2^k)=2*(((2^k:ℕ):ℝ)):=by
   unfold ka;rw [Nat.primeFactors_prime_pow hk.ne' Nat.prime_two,Finset.card_singleton,pow_one,
    Nat.ordProj_self_pow Nat.prime_two,mul_assoc,<-Real.rpow_add (by positivity)]
   norm_num
  rw [eq];intro a b ha;exact (zO _ _ _ ha).trans (by linarith [Nat.cast_nonneg (2^k) (α:=ℝ)])
 ·have kj:2<p:=by have hh:=hp.two_le;omega
  have two_le:2*((p^k:ℕ):ℝ)^(3/4:ℝ)≤ka (p^k):=by
   unfold ka;rw [Nat.primeFactors_prime_pow hk.ne' hp,Finset.card_singleton,pow_one];have kg:1≤((ordProj[2] (p^k):ℕ):ℝ):=by exact_mod_cast Nat.ordProj_pos (p^k) 2
   have hh:=Real.one_le_rpow kg (by norm_num:(0:ℝ)≤1/4);gcongr;linarith
  by_cases one:k=1
  ·have UH:aN (p^k) (2*((p^k:ℕ):ℝ)^(3/4:ℝ)):=by
    rw [one,pow_one];intro _ x y hy;exact r4 hp x y hy
   intro a b ha;exact (UH a b ha).trans two_le
  ·let:Fact p.Prime:=⟨hp⟩
   intro a b ha;exact (OMA.aP.fD p k kj (by omega) a b (Or.inl ha)).trans two_le
lemma xg (q:ℕ):aN q (ka q):=by
 have qc (a b:ℕ) (ha:1<a) (hb:1<b) (h:a.Coprime b):
   ka a*ka b≤ka (a*b):=
  (xJ (by omega) (by omega) h).ge
 intro inst a b ha;exact ju ka (by simp [ka]) qc
  (fun _ _ hp hk=>p0 hp hk) q a b ha
lemma j9 (ε:ℝ) (hε:0<ε):
  ∃ C>(0:ℝ),∀ q:ℕ,0<q->aN q
   (C*((ordProj[2] q:ℕ):ℝ)^(1/4:ℝ)*(q:ℝ)^(3/4+ε:ℝ)):=by
 obtain ⟨C,hC,Rv⟩:= OMA.aP.dM ε hε
 refine ⟨C,hC,?_⟩
 intro q hq inst a b ha
 apply (xg q a b ha).trans
 unfold ka
 have pos:(0:ℝ)<q:=by exact_mod_cast hq
 rw [Real.rpow_add pos]
 calc
  _≤(C*(q:ℝ)^ε)*((ordProj[2] q:ℕ):ℝ)^(1/4:ℝ)*(q:ℝ)^(3/4:ℝ):=by
   gcongr;exact Rv q hq
  _=_:=by ring
end OMA.au
end
section
namespace OMA.af
open OMA.au
variable {q:ℕ} [NeZero q]
end OMA.af
end
section
namespace OMA.af
open Finset
variable {m n:ℕ} [NeZero m] [NeZero n]
lemma vZ (h:m.Coprime n) (r t:ℤ)
  (oo:(m:ℤ)*r+(n:ℤ)*t=1) (s b:ZMod (m*n)):
  let e:=ZMod.chineseRemainder h
  aH (m*n) s b=
   aH m ((t:ZMod m)*(e s).1) ((t:ZMod m)*(e b).1)*
   aH n ((r:ZMod n)*(e s).2) ((r:ZMod n)*(e b).2):=by
 classical
 let e:=ZMod.chineseRemainder h
 let f (x:ZMod m):=ZMod.stdAddChar ((t:ZMod m)*(e s).1*x^2+(t:ZMod m)*(e b).1*x)
 let g (y:ZMod n):=ZMod.stdAddChar ((r:ZMod n)*(e s).2*y^2+(r:ZMod n)*(e b).2*y)
 change _=(∑ x,f x)*(∑ y,g y)
 rw [Fintype.sum_mul_sum,<-Fintype.sum_prod_type (fun z:ZMod m×ZMod n=>f z.1*g z.2)]
 apply Fintype.sum_equiv e.toEquiv
 intro x
 rw [OMA.au.ck h r t oo]
 change _=f (e x).1*g (e x).2
 simp only [f,g,e,pow_two,map_add,map_mul,Prod.fst_add,Prod.snd_add,Prod.fst_mul,
  Prod.snd_mul,mul_add,mul_assoc]
end OMA.af
end
section
namespace OMA.af
open Finset
lemma Bi {m n:ℕ} [NeZero m] [NeZero n] (h:m.Coprime n)
  (r t:ℤ) (oo:(m:ℤ)*r+(n:ℤ)*t=1) (s:ZMod (m*n)):
  let e:=ZMod.chineseRemainder h
  kY (m*n) s=kY m ((t:ZMod m)*(e s).1)*kY n ((r:ZMod n)*(e s).2):=by
 classical
 let e:=ZMod.chineseRemainder h
 let f (x:ZMod m):=ZMod.stdAddChar ((t:ZMod m)*(e s).1*x^2)
 let g (y:ZMod n):=ZMod.stdAddChar ((r:ZMod n)*(e s).2*y^2)
 change _=(∑ x,f x)*(∑ y,g y)
 rw [Fintype.sum_mul_sum,<-Fintype.sum_prod_type (fun z:ZMod m×ZMod n=>f z.1*g z.2)]
 apply Fintype.sum_equiv e.toEquiv
 intro x
 rw [OMA.au.ck h r t oo]
 change _=f (e x).1*g (e x).2
 simp only [f,g,e,pow_two,map_mul,Prod.fst_mul,Prod.snd_mul,mul_assoc]
def a8 (q:ℕ):Prop:=∀ [NeZero q],∀ s:ZMod q,IsUnit s→
 kY q s^4=(q:ℂ)^2
lemma g7:a8 1:=by
 intro _ s _;simp [kY,Subsingleton.elim s 0]
lemma lW {m n:ℕ} (hm:0< m) (hn:0<n)
  (cop:m.Coprime n) (gm:a8 m) (gn:a8 n):
  a8 (m*n):=by
 let:NeZero m:=⟨hm.ne'⟩
 let:NeZero n:=⟨hn.ne'⟩
 intro _ s hs
 let r:=m.gcdA n
 let t:=m.gcdB n
 have oo:(m:ℤ)*r+(n:ℤ)*t=1:=by
  rw [← Nat.gcd_eq_gcd_ab,cop.gcd_eq_one];rfl
 have ht:IsUnit (t:ZMod m):=by
  have eq:=congrArg (Int.castRingHom (ZMod m)) oo;have inv:(n:ZMod m)*(t:ZMod m)=1:=by simpa using eq
  exact (IsUnit.mul_iff.mp (inv▸isUnit_one)).2
 have hr:IsUnit (r:ZMod n):=by
  have eq:=congrArg (Int.castRingHom (ZMod n)) oo;have inv:(m:ZMod n)*(r:ZMod n)=1:=by simpa using eq
  exact (IsUnit.mul_iff.mp (inv▸isUnit_one)).2
 let e:=ZMod.chineseRemainder cop
 have im:IsUnit (e s):=hs.map e.toMonoidHom
 have left:IsUnit (e s).1:=im.map (MonoidHom.fst _ _)
 have right:IsUnit (e s).2:=im.map (MonoidHom.snd _ _)
 rw [Bi cop r t oo,mul_pow,gm _ (ht.mul left),gn _ (hr.mul right)]
 simp [mul_pow]
lemma dN
  (B1:∀ p k:ℕ,p.Prime->p≠2->0<k->a8 (p^k)):
  ∀ q:ℕ,Odd q->a8 q:=by
 apply Nat.recOnPosPrimePosCoprime (motive:=fun q=>Odd q->a8 q)
 ·intro p k hp hk ho
  have hn:p≠2:=by
   intro heq;subst p;exact ho.not_two_dvd_nat (dvd_pow_self 2 hk.ne')
  intro inst s hs;exact B1 p k hp hn hk s hs
 ·intro h
  simp at h
 ·intro _
  exact g7
 ·intro a b ha hb cop ia ib kj
  obtain ⟨UI,UJ⟩:=Nat.odd_mul.mp kj;exact lW (by omega) (by omega) cop (ia UI) (ib UJ)
end OMA.af
end
section
namespace OMA.af
open Finset
def bq (q:ℕ) [NeZero q] (n:ℕ):ℂ:=
 ZMod.stdAddChar (n:ZMod q)
def oU (n:ℕ) [NeZero n]:Fin n≃ZMod n where
 toFun i:=(i.val:ZMod n)
 invFun x:=⟨x.val,ZMod.val_lt x⟩
 left_inv i:=Fin.ext (by simp [ZMod.val_natCast,Nat.mod_eq_of_lt i.isLt])
 right_inv:=ZMod.natCast_zmod_val
lemma pI (q c:ℕ) [NeZero q]:
  kY q (c:ZMod q)=∑ i:Fin q,bq q (c*i.val^2):=by
 unfold kY
 rw [← Equiv.sum_comp (oU q)]
 apply sum_congr rfl
 intro i _
 simp [bq,oU]
lemma lX (m n:ℕ) (f:ℕ->ℂ):
  ∑ x:Fin (m*n),f x.val=∑ i:Fin m,∑ j:Fin n,f (j.val+n*i.val):=by
 rw [← Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type]
 rfl
lemma lY {q n:ℕ} [NeZero q] [NeZero n] (m x:ℕ) (hn:n=q*m):
  bq n (m*x)=bq q x:=by
 have Av:(n:ℂ)=(q:ℂ)*(m:ℂ):=by exact_mod_cast hn
 have hm:(m:ℂ)≠0:=by
  have hh:m≠0:=by rintro rfl;simp [NeZero.ne n] at hn
  exact_mod_cast hh
 unfold bq
 rw [← Int.cast_natCast (R:=ZMod n) (m*x),<-Int.cast_natCast (R:=ZMod q) x]
 rw [ZMod.stdAddChar_coe,ZMod.stdAddChar_coe]
 congr 1
 push_cast
 rw [Av]
 field_simp
lemma y3 (q d:ℕ) [NeZero q]:∑ i:Fin q,bq q (d*i.val)=
  if (d:ZMod q)=0 then (q:ℂ) else 0:=by
 have eq:∑ i:Fin q,bq q (d*i.val)=
   ∑ x:ZMod q,ZMod.stdAddChar ((d:ZMod q)*x):=by
  rw [← Equiv.sum_comp (oU q)]
  apply sum_congr rfl
  intro i _
  simp [bq,oU]
 rw [eq]
 split_ifs with h
 ·simp [h]
 ·exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q h)
lemma DR (p r:ℕ) [NeZero p] [NeZero r] (c a b t:ℕ):
  bq (p*(r*p)) (c*(a+p*b+(r*p)*t)^2)=
   bq (p*(r*p)) (c*(a+p*b)^2)*bq p (2*c*a*t):=by
 rw [← lY (n:=p*(r*p)) (r*p) (2*c*a*t) rfl]
 unfold bq
 rw [← AddChar.map_add_eq_mul]
 congr 1
 push_cast
 have hz:(p:ZMod (p*(r*p)))*((r:ZMod (p*(r*p)))*p)=0:=by
  simpa only [Nat.cast_mul] using ZMod.natCast_self (p*(r*p))
 linear_combination (2*c*b*t+c*r*t^2)*hz
end OMA.af
end
section
namespace OMA.af
open Finset
lemma tT (p r c:ℕ) [Fact p.Prime] [NeZero r] (ho:2<p)
  (hc:(c:ZMod p)≠0):kY (p*(r*p)) (c:ZMod (p*(r*p)))=
   (p:ℂ)*kY r (c:ZMod r):=by
 have h2:(2:ZMod p)≠0:=by
  exact_mod_cast (ZMod.natCast_eq_zero_iff 2 p).not.mpr
   (Nat.not_dvd_of_pos_of_lt (by decide) ho)
 have Hg (a:Fin p):(↑(2*c*a.val):ZMod p)=0↔a=0:=by
  simp only [Nat.cast_mul,Nat.cast_ofNat,mul_eq_zero,hc,h2,false_or];rw [ZMod.natCast_eq_zero_iff];constructor
  ·intro hd
   apply Fin.ext;exact Nat.eq_zero_of_dvd_of_lt hd a.isLt
  ·rintro rfl
   simp
 have UK (b:Fin r):bq (p*(r*p)) (c*(p*b.val)^2)=bq r (c*b.val^2):=by
  rw [show c*(p*b.val)^2=(p*p)*(c*b.val^2) by ring];exact lY (p*p) _ (by ring)
 rw [pI,pI,lX p (r*p) (fun x=>bq (p*(r*p)) (c*x^2))]
 have split (t:Fin p):=lX r p
  (fun x=>bq (p*(r*p)) (c*(x+(r*p)*t.val)^2))
 simp_rw [split]
 change (∑ t:Fin p,∑ b:Fin r,∑ a:Fin p,
  bq (p*(r*p)) (c*(a.val+p*b.val+(r*p)*t.val)^2))=_
 rw [Finset.sum_comm,Finset.mul_sum]
 apply sum_congr rfl
 intro b _
 rw [Finset.sum_comm]
 simp_rw [DR,<-mul_sum,y3]
 simp only [Hg]
 simp [UK]
 ring
end OMA.af
end
section
namespace OMA.af
open Finset
variable {F:Type*} [Field F] [Fintype F] [DecidableEq F]
def qr (ψ:AddChar F ℂ) (s b:F):ℂ:=
 ∑ x:F,ψ (s*x^2+b*x)
def nj (F:Type*) [Field F] [Fintype F] [DecidableEq F]:MulChar F ℂ:=
 (quadraticChar F).ringHomComp (Int.castRingHom ℂ)
lemma p3 (hF:ringChar F≠2) (ψ:AddChar F ℂ) (LS:ψ≠1):
  ∑ x:F,ψ (x^2)=gaussSum (nj F) ψ:=by
 have count (a:F):((univ.filter (fun x:F=>x^2=a)).card:ℂ)=
   (quadraticChar F a:ℂ)+1:=by
  have hz:=quadraticChar_card_sqrts hF a
  have sets:({x:F | x^2=a}:Set F).toFinset=univ.filter (fun x:F=>x^2=a):=by
   ext x;simp
  rw [sets] at hz
  exact_mod_cast hz
 calc
  _=∑ a:F,∑ _x∈univ.filter (fun x:F=>x^2=a),ψ a:=
   (Finset.sum_fiberwise' univ (fun x:F=>x^2) ψ).symm
  _=∑ a:F,((quadraticChar F a:ℂ)+1)*ψ a:=by
   simp only [sum_const,nsmul_eq_mul,count]
  _=_:=by simp [add_mul,sum_add_distrib,AddChar.sum_eq_zero_of_ne_one LS,
   gaussSum,nj]
lemma jv (hF:ringChar F≠2) (ψ:AddChar F ℂ)
  (hp:ψ.IsPrimitive) (s:F) (hs:s≠0):
  (qr ψ s 0)^4=(Fintype.card F:ℂ)^2:=by
 have he:ψ.mulShift s≠1:=hp hs
 have hq:=gaussSum_sq
  ((MulChar.ringHomComp_ne_one_iff (show Function.Injective (Int.castRingHom ℂ) from
   Int.cast_injective)).mpr (quadraticChar_ne_one hF))
  ((quadraticChar_isQuadratic F).comp (Int.castRingHom ℂ)) (AddChar.IsPrimitive.of_ne_one he)
 have UL:qr ψ s 0=gaussSum (nj F) (ψ.mulShift s):=by
  simpa [qr,AddChar.mulShift_apply] using p3 hF (ψ.mulShift s) he
 change gaussSum (nj F) (ψ.mulShift s)^2=
  nj F (-1)*Fintype.card F at hq
 have mC:(nj F (-1))^2=1:=by
  change ((quadraticChar F (-1):ℤ):ℂ)^2=1;exact_mod_cast quadraticChar_sq_one (F:=F) (neg_ne_zero.mpr one_ne_zero)
 rw [UL,show 4=2*2 by rfl,pow_mul,hq,mul_pow,mC,one_mul]
end OMA.af
end
section
namespace OMA.af
lemma p4 (p:ℕ) [Fact p.Prime] (ho:2<p):a8 p:=by
 intro _ s hs;have h:=jv ((ZMod.ringChar_zmod_n p).trans_ne (by omega)) _
  (ZMod.isPrimitive_stdAddChar p) s hs.ne_zero
 simpa only [qr,kY,zero_mul,add_zero,ZMod.card] using h
lemma i4 (p k:ℕ) [Fact p.Prime] (ho:2<p):a8 (p^k):=by
 induction k using Nat.twoStepInduction with
 | zero=>
  rw [pow_zero]
  intro _ s hs
  exact g7 s hs
 | one=>
  rw [pow_one]
  intro _ s hs
  exact p4 p ho s hs
 | more k ih _=>
  rw [show p^(k+2)=p*(p^k*p) by ring]
  intro _ s hs
  obtain ⟨c,rfl⟩:=ZMod.natCast_zmod_surjective s
  have hp:p∣p*(p^k*p):=dvd_mul_right p _
  have hk:p^k∣p*(p^k*p):=dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have Fv:=hs.map (ZMod.castHom hp (ZMod p))
  have Fw:=hs.map (ZMod.castHom hk (ZMod (p^k)))
  rw [map_natCast] at Fv Fw
  rw [tT p (p^k) c ho Fv.ne_zero,mul_pow,ih _ Fw]
  push_cast
  ring
lemma g8 {q:ℕ} (h:Odd q):a8 q:=
 dN (fun p k hp q0 _=>by
  let:Fact p.Prime:=⟨hp⟩;intro _ s hs;exact i4 p k (by have:=hp.two_le;omega) s hs) q h
end OMA.af
end
section
open Finset ComplexConjugate
namespace OMA.af
variable {q:ℕ} [NeZero q]
lemma Bj (k:ZMod q):∑ y:ZMod q,ZMod.stdAddChar (k*y)=
  if k=0 then (q:ℂ) else 0:=by
 split_ifs with h
 ·simp [h]
 ·exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q h)
lemma Fx (t:ZMod q):conj (ZMod.stdAddChar t)=ZMod.stdAddChar (-t):=by
 change conj (ZMod.toCircle t:ℂ)=((ZMod.toCircle (-t):Circle):ℂ);rw [AddChar.map_neg_eq_inv,Circle.coe_inv_eq_conj]
lemma u7:(#(univ.filter fun x:ZMod q=>2*x=0))≤2:=by
 classical
 have subset:(univ.filter fun x:ZMod q=>2*x=0)⊆{0,((q/2:ℕ):ZMod q)}:=by
  intro x hx;have eq:-x=x:=neg_eq_iff_add_eq_zero.mpr (by simpa [two_mul] using (mem_filter.mp hx).2);rcases (ZMod.neg_eq_self_iff x).mp eq with hz | hh
  ·simp [hz]
  ·have val:q/2=x.val:=by omega
   simp [val]
 exact (card_le_card subset).trans (by simpa using card_insert_le (0:ZMod q) {((q/2:ℕ):ZMod q)})
lemma wZ (s:(ZMod q)ˣ) (b:ZMod q):‖aH q s b‖^2≤2*q:=by
 classical
 let ψ:=(ZMod.stdAddChar (N:=q));let g (x:ZMod q):=ψ ((s:ZMod q)*x^2+b*x);have pair (y h:ZMod q):g (h+y)*conj (g y)=g h*ψ ((2*(s:ZMod q)*h)*y):=by
  unfold g ψ;rw [Fx,<-AddChar.map_add_eq_mul,<-AddChar.map_add_eq_mul];congr 1;ring
 have eq:(‖aH q s b‖:ℂ)^2=∑ h:ZMod q,
   if 2*h=0 then g h*(q:ℂ) else 0:=by
  rw [← Complex.mul_conj']
  change (∑ x,g x)*conj (∑ y,g y)=_
  rw [map_sum,Finset.mul_sum]
  simp only [Finset.sum_mul]
  calc
   _=∑ y:ZMod q,∑ h:ZMod q,g (h+y)*conj (g y):=by
    apply Finset.sum_congr rfl;intro y _;exact (Equiv.sum_comp (Equiv.addRight y) (fun h=>g h*conj (g y))).symm
   _=_:=by
    rw [Finset.sum_comm];simp only [pair,<-Finset.mul_sum,ψ,Bj];apply Finset.sum_congr rfl;intro h _;have hk:2*(s:ZMod q)*h=0↔2*h=0:=by
     rw [show 2*(s:ZMod q)*h=(s:ZMod q)*(2*h) by ring];exact s.isUnit.mul_right_eq_zero
    simp [hk]
 have hn:=congrArg norm eq;simp only [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_norm] at hn;rw [hn,<-Finset.sum_filter]
 calc
  _≤∑ h∈univ.filter (fun x:ZMod q=>2*x=0),‖g h*(q:ℂ)‖:=norm_sum_le _ _
  _=((univ.filter fun x:ZMod q=>2*x=0).card:ℝ)*q:=by
   simp [g,ψ,ZMod.stdAddChar_apply,Circle.norm_coe]
  _≤_:=by gcongr;exact_mod_cast (u7 (q:=q))
end OMA.af
end
section
namespace OMA.aB
open Filter
open scoped Topology
def q9 (s b:ℝ) (q:ℕ):ℝ:=
 (q:ℝ)^(-s)*(2:ℝ)^((q.factorization 2:ℝ)*b)
def nH (q:ℕ):ℕ×ℕ:=(q.factorization 2,ordCompl[2] q)
lemma wb (q:ℕ):2^(nH q).1*(nH q).2=q:=
 Nat.ordProj_mul_ordCompl_eq_self q 2
lemma v3:Function.Injective nH:=
 (show Function.LeftInverse (fun p:ℕ×ℕ=>2^p.1*p.2) nH from wb).injective
lemma zP (s b:ℝ) (q:ℕ):
  q9 s b q=((2:ℝ)^(b-s))^(nH q).1*((nH q).2:ℝ)^(-s):=by
 let j:=(nH q).1
 let m:=(nH q).2
 have factor:(q:ℝ)=(2:ℝ)^j*(m:ℝ):=by exact_mod_cast (wb q).symm
 change (q:ℝ)^(-s)*(2:ℝ)^((j:ℝ)*b)=((2:ℝ)^(b-s))^j*(m:ℝ)^(-s)
 rw [factor,Real.mul_rpow (by positivity) (by positivity),<-Real.rpow_natCast 2 j,
  <-Real.rpow_mul (by norm_num),<-Real.rpow_mul_natCast (by norm_num)]
 calc
  _=((2:ℝ)^((j:ℝ)*(-s))*(2:ℝ)^((j:ℝ)*b))*(m:ℝ)^(-s):=by ring
  _=_:=by rw [← Real.rpow_add (by norm_num)];ring_nf
lemma uO (s b:ℝ) (hs:1<s) (hb:b<s):
  Summable (q9 s b):=by
 have UM:Summable (fun j:ℕ=>((2:ℝ)^(b-s))^j):=
  summable_geometric_of_lt_one (by positivity)
   (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
 have JE:Summable (fun m:ℕ=>(m:ℝ)^(-s)):=Real.summable_nat_rpow.mpr (by linarith)
 have prod:=UM.mul_of_nonneg JE (fun j=>by positivity) (fun m=>by positivity)
 exact (prod.comp_injective v3).congr (fun q=>(zP s b q).symm)
end OMA.aB
end
section
namespace OMA.af
open OMA.aB
lemma gg (ε:ℝ) (hε:ε<1/4):
  Summable (fun q:ℕ=>((ordProj[2] q:ℕ):ℝ)^(1/4:ℝ)*(q:ℝ)^(-5/4+ε)):=by
 apply (uO (5/4-ε) (1/4) (by linarith) (by linarith)).congr
 intro q
 unfold q9
 rw [Nat.cast_pow,Nat.cast_ofNat,<-Real.rpow_natCast (2:ℝ) (q.factorization 2),
  <-Real.rpow_mul (by norm_num:(0:ℝ)≤2)]
 rw [show-(5/4-ε)=(-5/4+ε:ℝ) by ring,mul_comm]
end OMA.af
end
section
namespace OMA.af
def bg (q:ℕ):ℝ:=
 (1+Real.log q)*(((ordProj[2] q:ℕ):ℝ)^(1/4:ℝ)*(q:ℝ)^(-5/4+1/16:ℝ))
lemma wd {q:ℕ} (hq:0<q):
  1+Real.log q≤17*(q:ℝ)^(1/16:ℝ):=by
 have h1:1≤(q:ℝ):=by exact_mod_cast hq
 have hpow:=Real.one_le_rpow h1 (by norm_num:(0:ℝ)≤1/16)
 have iF:=Real.log_natCast_le_rpow_div q (by norm_num:(0:ℝ)<1/16)
 linarith
lemma qz:Summable bg:=by
 have base:=gg (1/8:ℝ) (by norm_num);apply Summable.of_nonneg_of_le (fun q=>by unfold bg;positivity) _ (base.mul_left 17);intro q;rcases q.eq_zero_or_pos with rfl | hq
 ·norm_num [bg,Real.zero_rpow]
 ·have iI:(0:ℝ)<q:=by exact_mod_cast hq
  calc
   bg q≤(17*(q:ℝ)^(1/16:ℝ))*
    (((ordProj[2] q:ℕ):ℝ)^(1/4:ℝ)*(q:ℝ)^(-5/4+1/16:ℝ)):=
    mul_le_mul_of_nonneg_right (wd hq) (by positivity)
   _=17*(((ordProj[2] q:ℕ):ℝ)^(1/4:ℝ)*
    ((q:ℝ)^(1/16:ℝ)*(q:ℝ)^(-5/4+1/16:ℝ))):=by ring
   _=_:=by rw [← Real.rpow_add iI];norm_num
lemma lZ (C δ:ℝ) (kQ:0<δ):∃ Q:ℕ,0<Q∧
  ∀ S:Finset ℕ,(∀ q∈S,Q≤q)->(∑ q∈S,C*bg q)<δ:=by
 obtain ⟨T,hT⟩:=summable_iff_vanishing_norm.mp (qz.mul_left C) δ kQ
 refine ⟨T.sup id+1,Nat.succ_pos _, ?_⟩
 intro S hS
 have KA:Disjoint S T:=Finset.disjoint_left.mpr fun {q} hq ht=>
  (Nat.not_succ_le_self (T.sup id)) ((hS q hq).trans (Finset.le_sup (f:=id) ht))
 exact (le_abs_self _).trans_lt (hT S KA)
lemma xK (p:ℕ) (hp:0<p):
  (1+Real.log p)/(p:ℝ)≤17*(p:ℝ)^(-15/16:ℝ):=by
 have zh:(0:ℝ)<p:=by exact_mod_cast hp
 rw [div_le_iff₀ zh]
 calc
  _≤_:=wd hp
  _=_:=by
   rw [mul_assoc,<-Real.rpow_add_one zh.ne'];norm_num
end OMA.af
end
section
namespace OMA.af
open Finset OMA.au
def ao (q:ℕ) [NeZero q] (t n:ZMod q) (b:Fin 4->ZMod q):ℂ:=
 ∑ s:(ZMod q)ˣ,ZMod.stdAddChar (t*(↑(s⁻¹):ZMod q))*
  (ZMod.stdAddChar (-(s:ZMod q)*n)*∏ i:Fin 4,aH q s (b i))
variable {q:ℕ} [NeZero q]
lemma cv (h:Odd q)
  (fourth:∀ s:(ZMod q)ˣ,(kY q s)^4=(q:ℂ)^2)
  (t n:ZMod q) (b:Fin 4->ZMod q):
  ao q t n b=(q:ℂ)^2*cW q (-n) (wR h b+t):=by
 unfold ao cW
 rw [Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro s _
 rw [pZ h fourth s b]
 rw [mul_left_comm (ZMod.stdAddChar (-(s:ZMod q)*n)),mul_left_comm _ ((q:ℂ)^2)]
 simp only [← AddChar.map_add_eq_mul]
 congr 2
 ring
lemma iy (h:Odd q)
  (fourth:∀ s:(ZMod q)ˣ,(kY q s)^4=(q:ℂ)^2)
  {T:ℝ} (bound:aN q T)
  (t n:ZMod q) (hn:IsUnit n) (b:Fin 4->ZMod q):
  ‖ao q t n b‖≤(q:ℝ)^2*T:=by
 rw [cv h fourth,norm_mul,norm_pow,Complex.norm_natCast]
 exact mul_le_mul_of_nonneg_left (bound _ _ hn.neg) (sq_nonneg _)
end OMA.af
end
section
namespace OMA.af
open Finset OMA.au
lemma w0 {p q:ℕ} (hp:p.Prime) (hq:0<q) (uP:q<p):
  IsUnit ((p:ZMod q)^2):=
 ((ZMod.isUnit_iff_coprime p q).mpr (hp.coprime_iff_not_dvd.mpr
  (Nat.not_dvd_of_pos_of_lt hq uP))).pow 2
lemma r5 {p:ℕ} [Fact p.Prime] (d:ZMod p):
  cW p 0 d=(if d=0 then (p:ℂ) else 0)-1:=by
 let f:=fun x:ZMod p=>ZMod.stdAddChar (d*x)
 let e:(ZMod p)ˣ ↪ ZMod p:=⟨Units.val,Units.val_injective⟩
 have er:univ.map e=univ \ {(0:ZMod p)}:=by
  ext x;simpa only [mem_map,mem_univ,Function.Embedding.coeFn_mk,true_and,mem_sdiff,
   mem_singleton,e] using! (isUnit_iff_ne_zero:IsUnit x↔x≠0)
 have tot:∑ x:ZMod p,f x=if d=0 then (p:ℂ) else 0:=by
  split_ifs with h
  ·simp [f,h]
  ·exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p h)
 calc
  _=∑ u:(ZMod p)ˣ,f ((u⁻¹:(ZMod p)ˣ):ZMod p):=by simp only [cW,f,zero_mul,zero_add]
  _=∑ u:(ZMod p)ˣ,f (u:ZMod p):=Equiv.sum_comp (Equiv.inv (ZMod p)ˣ) (fun u=>f (u:ZMod p))
  _=∑ x∈univ \ {(0:ZMod p)},f x:=by rw [← er,Finset.sum_map];rfl
  _=_:=by
   have eq:=Finset.sum_sdiff ({(0:ZMod p)}:Finset (ZMod p)).subset_univ (f:=f);rw [sum_singleton,tot] at eq;simpa only [f,mul_zero,AddChar.map_zero_eq_one] using eq_sub_of_add_eq eq
lemma c9 (p:ℕ) [Fact p.Prime] (kj:Odd p)
  (t:ZMod p) (b:Fin 4->ZMod p):
  ao p t ((p:ZMod p)^2) b=
   (p:ℂ)^2*((if wR kj b+t=0 then (p:ℂ) else 0)-1):=by
 rw [cv kj (fun s=>g8 kj _ s.isUnit)]
 simp only [ZMod.natCast_self,zero_pow (by decide:2≠0),neg_zero,r5]
lemma oq (p:ℕ) [Fact p.Prime] (kj:Odd p)
  (t:ZMod p) (b:Fin 4->ZMod p):
  ‖ao p t ((p:ZMod p)^2) b‖/(p:ℝ)^4≤(p:ℝ)⁻¹:=by
 have hp:0<(p:ℝ):=by exact_mod_cast (Fact.out:p.Prime).pos
 have sY:1≤(p:ℝ):=by exact_mod_cast (Fact.out:p.Prime).one_le
 rw [c9 p kj t b,norm_mul,norm_pow,Complex.norm_natCast]
 apply (div_le_iff₀ (pow_pos hp 4)).mpr
 have heq:(p:ℝ)⁻¹*(p:ℝ)^4=(p:ℝ)^2*p:=by field_simp
 rw [heq]
 apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
 split_ifs
 ·have h:‖(p:ℂ)-1‖=(p:ℝ)-1:=by
   rw [← Complex.ofReal_natCast,<-Complex.ofReal_one,<-Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  linarith [h]
 ·simpa using sY
end OMA.af
end
section
namespace OMA.af
open OMA.au
lemma da (ε:ℝ) (hε:0<ε):
  ∃ C>(0:ℝ),∀ (q:ℕ) [NeZero q],Odd q→
   ∀ t n:ZMod q,IsUnit n->∀ b:Fin 4->ZMod q,
    ‖ao q t n b‖/(q:ℝ)^4≤C*(q:ℝ)^(-5/4+ε):=by
 obtain ⟨C,hC,bounds⟩:=j9 ε hε
 refine ⟨C,hC,?_⟩
 intro q _ h t n hn b
 have hq:(0:ℝ)<q:=by exact_mod_cast NeZero.pos q
 have ord:ordProj[2] q=1:=by
  rw [Nat.factorization_eq_zero_of_not_dvd h.not_two_dvd_nat,pow_zero]
 have bound:aN q (C*(q:ℝ)^(3/4+ε:ℝ)):=by
  intro _ a b' ha;simpa only [ord,Nat.cast_one,Real.one_rpow,mul_one] using bounds q (NeZero.pos q) a b' ha
 apply (div_le_iff₀ (pow_pos hq 4)).mpr
 calc
  _≤_:=iy h (fun s=>g8 h _ s.isUnit) bound t n hn b
  _=C*((q:ℝ)^2*(q:ℝ)^(3/4+ε)):=by ring
  _=C*((q:ℝ)^(-5/4+ε)*(q:ℝ)^4):=by
   rw [← Real.rpow_natCast (q:ℝ) 2,<-Real.rpow_natCast (q:ℝ) 4,
    <-Real.rpow_add hq,<-Real.rpow_add hq]
   congr 2;ring
  _=_:=by ring
end OMA.af
end
section
namespace OMA.af
open Finset
variable {m n:ℕ} [NeZero m] [NeZero n]
lemma d5 {R:Type*} [CommRing R] (v u:Rˣ) (w:R):
  ((v:R)^2*w)*(↑((v*u)⁻¹):R)=(v:R)*(w*(↑(u⁻¹):R)):=by
 rw [mul_inv_rev,Units.val_mul]
 calc
  _=((v:R)*(↑(v⁻¹):R))*((v:R)*(w*(↑(u⁻¹):R))):=by ring
  _=_:=by rw [show (v:R)*(↑(v⁻¹):R)=1 from v.val_inv,one_mul]
lemma l1 (h:m.Coprime n) (r t:ℤ)
  (oo:(m:ℤ)*r+(n:ℤ)*t=1) (w N:ZMod (m*n)) (b:Fin 4->ZMod (m*n)):
  let e:=ZMod.chineseRemainder h
  ao (m*n) w N b=
   ao m ((t:ZMod m)^2*(e w).1) (e N).1 (fun i=>(t:ZMod m)*(e (b i)).1)*
   ao n ((r:ZMod n)^2*(e w).2) (e N).2 (fun i=>(r:ZMod n)*(e (b i)).2):=by
 classical
 let e:=ZMod.chineseRemainder h
 have ht:IsUnit (t:ZMod m):=by
  have eq:=congrArg (Int.castRingHom (ZMod m)) oo;have inv:(n:ZMod m)*(t:ZMod m)=1:=by simpa using eq
  exact (IsUnit.mul_iff.mp (inv▸isUnit_one)).2
 have hr:IsUnit (r:ZMod n):=by
  have eq:=congrArg (Int.castRingHom (ZMod n)) oo;have inv:(m:ZMod n)*(r:ZMod n)=1:=by simpa using eq
  exact (IsUnit.mul_iff.mp (inv▸isUnit_one)).2
 let φ:=(Units.mapEquiv e.toMulEquiv).trans MulEquiv.prodUnits
 let xL:=φ.toEquiv.trans (Equiv.prodCongr (Equiv.mulLeft ht.unit) (Equiv.mulLeft hr.unit))
 let f (u:(ZMod m)ˣ):=ZMod.stdAddChar (((t:ZMod m)^2*(e w).1)*(↑(u⁻¹):ZMod m))*
  (ZMod.stdAddChar (-(u:ZMod m)*(e N).1)*∏ i:Fin 4,aH m u ((t:ZMod m)*(e (b i)).1))
 let g (v:(ZMod n)ˣ):=ZMod.stdAddChar (((r:ZMod n)^2*(e w).2)*(↑(v⁻¹):ZMod n))*
  (ZMod.stdAddChar (-(v:ZMod n)*(e N).2)*∏ i:Fin 4,aH n v ((r:ZMod n)*(e (b i)).2))
 change _=(∑ u,f u)*(∑ v,g v)
 rw [Fintype.sum_mul_sum,<-Fintype.sum_prod_type
  (fun z:(ZMod m)ˣ ×(ZMod n)ˣ =>f z.1*g z.2)]
 apply Fintype.sum_equiv xL
 intro u
 have Od:(((xL u).1:(ZMod m)ˣ):ZMod m)=(t:ZMod m)*(e (u:ZMod (m*n))).1:=by
  change (ht.unit:ZMod m)*(e (u:ZMod (m*n))).1=_;rw [ht.unit_spec]
 have LU:(((xL u).2:(ZMod n)ˣ):ZMod n)=(r:ZMod n)*(e (u:ZMod (m*n))).2:=by
  change (hr.unit:ZMod n)*(e (u:ZMod (m*n))).2=_;rw [hr.unit_spec]
 have LV:((t:ZMod m)^2*(e w).1)*(↑(((xL u).1)⁻¹):ZMod m)=
   (t:ZMod m)*((e w).1*(e (↑(u⁻¹):ZMod (m*n))).1):=by
  rw [show (xL u).1=ht.unit*(φ u).1 from rfl,
   <-(show (↑(((φ u).1)⁻¹):ZMod m)=(e (↑(u⁻¹):ZMod (m*n))).1 from rfl)]
  simpa only [ht.unit_spec] using d5 ht.unit (φ u).1 (e w).1
 have LW:((r:ZMod n)^2*(e w).2)*(↑(((xL u).2)⁻¹):ZMod n)=
   (r:ZMod n)*((e w).2*(e (↑(u⁻¹):ZMod (m*n))).2):=by
  rw [show (xL u).2=hr.unit*(φ u).2 from rfl,
   <-(show (↑(((φ u).2)⁻¹):ZMod n)=(e (↑(u⁻¹):ZMod (m*n))).2 from rfl)]
  simpa only [hr.unit_spec] using d5 hr.unit (φ u).2 (e w).2
 change ZMod.stdAddChar (w*(↑(u⁻¹):ZMod (m*n)))*
  (ZMod.stdAddChar (-(u:ZMod (m*n))*N)*_)=f (xL u).1*g (xL u).2
 rw [OMA.au.ck h r t oo (w*(↑(u⁻¹):ZMod (m*n))),
  OMA.au.ck h r t oo (-(u:ZMod (m*n))*N)]
 simp_rw [vZ h r t oo]
 rw [Finset.prod_mul_distrib]
 dsimp only [f,g]
 rw [LV,LW]
 simp only [Od,LU,e,map_mul,map_neg,Prod.fst_mul,Prod.snd_mul,
  Prod.fst_neg,Prod.snd_neg,neg_mul,mul_neg,mul_assoc]
 ring
end OMA.af
end
section
open Finset
namespace OMA.af
lemma uc {q:ℕ} [NeZero q] (t n:ZMod q) (b:Fin 4->ZMod q):
  ‖ao q t n b‖≤4*(q:ℝ)^3:=by
 have n6:(Fintype.card (ZMod q)ˣ:ℝ)≤q:=by
  have h:=Fintype.card_le_of_injective _ (Units.val_injective (α:=ZMod q));rw [ZMod.card] at h;exact_mod_cast h
 unfold ao
 apply (norm_sum_le _ _).trans
 simp only [norm_mul,ZMod.stdAddChar_apply,Circle.norm_coe,one_mul,norm_prod]
 calc
  _≤∑ _:(ZMod q)ˣ,∏ _:Fin 4,Real.sqrt (2*(q:ℝ)):=by
   apply Finset.sum_le_sum;intro s _;apply Finset.prod_le_prod (fun _ _=>norm_nonneg _);exact fun i _=>Real.le_sqrt_of_sq_le (wZ s (b i))
  _=(Fintype.card (ZMod q)ˣ:ℝ)*(2*q)^2:=by
   simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,Finset.sum_const,nsmul_eq_mul];rw [show 4=2*2 by rfl,pow_mul,Real.sq_sqrt (by positivity)]
  _≤(q:ℝ)*(2*q)^2:=by gcongr
  _=_:=by ring
end OMA.af
end
section
namespace OMA.af
lemma gG {m k:ℕ} [NeZero m] [NeZero k]
  {C ε:ℝ} (hC:0≤C) (hε:0≤ε) {X Y:ℂ}
  (left:‖X‖≤4*(m:ℝ)^3) (right:‖Y‖/(k:ℝ)^4≤C*(k:ℝ)^(-5/4+ε)):
  ‖X*Y‖/((m*k:ℕ):ℝ)^4≤(4*C)*(m:ℝ)^(1/4:ℝ)*((m*k:ℕ):ℝ)^(-5/4+ε):=by
 have hm:(0:ℝ)< m:=by exact_mod_cast NeZero.pos m
 have gx:(1:ℝ)≤ m:=by exact_mod_cast NeZero.pos m
 have hk:(0:ℝ)<k:=by exact_mod_cast NeZero.pos k
 have small:‖X‖/(m:ℝ)^4≤4*(m:ℝ)^(-1:ℝ):=by
  apply (div_le_iff₀ (pow_pos hm 4)).mpr;apply left.trans;rw [Real.rpow_neg_one];field_simp;rfl
 have correction:(m:ℝ)^(-1:ℝ)≤(m:ℝ)^(1/4:ℝ)*(m:ℝ)^(-5/4+ε):=by
  rw [← Real.rpow_add hm];apply Real.rpow_le_rpow_of_exponent_le gx;linarith
 calc
  _=(‖X‖/(m:ℝ)^4)*(‖Y‖/(k:ℝ)^4):=by rw [norm_mul,Nat.cast_mul,mul_pow];ring
  _≤(4*(m:ℝ)^(-1:ℝ))*(C*(k:ℝ)^(-5/4+ε)):=mul_le_mul small right (by positivity) (by positivity)
  _≤(4*((m:ℝ)^(1/4:ℝ)*(m:ℝ)^(-5/4+ε)))*(C*(k:ℝ)^(-5/4+ε)):=by gcongr
  _=_:=by rw [Nat.cast_mul,Real.mul_rpow hm.le hk.le];ring
lemma l2 {m k:ℕ} [NeZero m] [NeZero k]
  (cop:m.Coprime k) {C ε:ℝ} (hC:0≤C) (hε:0≤ε)
  (Hi:∀ t n:ZMod k,IsUnit n->∀ b:Fin 4->ZMod k,
   ‖ao k t n b‖/(k:ℝ)^4≤C*(k:ℝ)^(-5/4+ε))
  (w n:ZMod (m*k)) (hn:IsUnit n) (b:Fin 4->ZMod (m*k)):
  ‖ao (m*k) w n b‖/(((m*k:ℕ):ℝ)^4)≤
   (4*C)*(m:ℝ)^(1/4:ℝ)*((m*k:ℕ):ℝ)^(-5/4+ε):=by
 let r:=m.gcdA k
 let t:=m.gcdB k
 have oo:(m:ℤ)*r+(k:ℤ)*t=1:=by
  rw [← Nat.gcd_eq_gcd_ab,cop.gcd_eq_one];rfl
 let e:=ZMod.chineseRemainder cop
 have UN:IsUnit (e n).2:=(hn.map e.toMonoidHom).map (MonoidHom.snd _ _)
 rw [l1 cop r t oo]
 exact gG hC hε (uc _ _ _) (Hi _ _ UN _)
lemma dY (ε:ℝ) (hε:0<ε):
  ∃ C>(0:ℝ),∀ q:ℕ,∀ [NeZero q] (t n:ZMod q),IsUnit n->∀ b:Fin 4->ZMod q,
   ‖ao q t n b‖/(q:ℝ)^4≤C*((ordProj[2] q:ℕ):ℝ)^(1/4:ℝ)*(q:ℝ)^(-5/4+ε):=by
 obtain ⟨C,hC,bounds⟩:=da ε hε
 refine ⟨4*C,by positivity, ?_⟩
 intro q inst t n hn b
 let m:= ordProj[2] q
 let k:= ordCompl[2] q
 let:NeZero m:=⟨(Nat.ordProj_pos q 2).ne'⟩
 let:NeZero k:=⟨(Nat.ordCompl_pos 2 (NeZero.ne q)).ne'⟩
 have hk:Nat.Coprime 2 k:=Nat.coprime_ordCompl Nat.prime_two (NeZero.ne q)
 have cop:Nat.Coprime m k:=hk.pow_left _
 have combined (q' :ℕ) [NeZero q'] (eq:q' =m*k) (T N:ZMod q') (hN:IsUnit N)
   (B:Fin 4->ZMod q'):
   ‖ao q' T N B‖/(q':ℝ)^4≤(4*C)*(m:ℝ)^(1/4:ℝ)*(q':ℝ)^(-5/4+ε):=by
  subst q'
  exact l2 cop hC.le hε.le (bounds k hk.odd_of_left) T N hN B
 exact combined q (Nat.ordProj_mul_ordCompl_eq_self q 2).symm t n hn b
end OMA.af
end
section
namespace OMA.af
open Finset Filter
open scoped Topology
def bH (p q:ℕ) (t:ZMod q) (b:Fin 4->ZMod q):ℝ:=
 if h:q=0 then 0 else
  letI:NeZero q:=⟨h⟩
  (1+Real.log q)*(‖ao q t ((p:ZMod q)^2) b‖/(q:ℝ)^4)
lemma i5:∃ C>(0:ℝ),∀ (p:ℕ) [Fact p.Prime],
  Odd p->∀ (S:Finset ℕ),(∀ q∈S,0<q∧q≤p)→
  ∀ (t:∀ q:ℕ,ZMod q) (b:∀ q:ℕ,Fin 4->ZMod q),
   (∑ q∈S,bH p q (t q) (b q))≤
    (∑ q∈S,C*bg q)+17*(p:ℝ)^(-15/16:ℝ):=by
 obtain ⟨C,hC,coeff⟩:=dY (1/16:ℝ) (by norm_num)
 refine ⟨C,hC,?_⟩
 intro p _ kj S hS t b
 let E:ℝ:=17*(p:ℝ)^(-15/16:ℝ)
 have hE:0≤E:=by dsimp [E];positivity
 calc
  _≤∑ q∈S,(C*bg q+if q=p then E else 0):=by
   apply sum_le_sum;intro q hq;obtain ⟨t6,uP⟩:=hS q hq;let:NeZero q:=⟨t6.ne'⟩;rw [bH,dif_neg t6.ne'];have iF:0≤1+Real.log q:=by positivity
   by_cases e:q=p
   ·subst q
    rw [if_pos rfl];have h:=mul_le_mul_of_nonneg_left (oq p kj (t p) (b p)) iF;rw [← div_eq_mul_inv] at h;have hW:0≤C*bg p:=by unfold bg;positivity
    exact (h.trans (xK p t6)).trans (le_add_of_nonneg_left hW)
   ·rw [if_neg e,add_zero]
    have h:=coeff q (t q) ((p:ZMod q)^2)
     (w0 Fact.out t6 (lt_of_le_of_ne uP e)) (b q)
    exact (mul_le_mul_of_nonneg_left h iF).trans_eq (by unfold bg;ring)
  _≤_:=by
   rw [sum_add_distrib];refine add_le_add le_rfl ?_;change (∑ q∈S,if q=p then E else 0)≤E;by_cases UO:p∈S<;>simp [UO,hE]
lemma iz (δ:ℝ) (kQ:0<δ):
  ∃ Q:ℕ,0<Q∧∀ (p:ℕ) [Fact p.Prime],Odd p->Q≤p→
   ∀ (S:Finset ℕ),(∀ q∈S,Q≤q∧q≤p)→
   ∀ (t:∀ q:ℕ,ZMod q) (b:∀ q:ℕ,Fin 4->ZMod q),
    (∑ q∈S,bH p q (t q) (b q))<δ:=by
 obtain ⟨C,_,bound⟩:=i5
 obtain ⟨Q,hQ,tail⟩:=lZ C (δ/2) (by linarith)
 have van:Tendsto (fun p:ℕ=>17*(p:ℝ)^(-15/16:ℝ)) atTop (𝓝 0):=by
  have h:=(tendsto_rpow_neg_atTop (by norm_num:(0:ℝ)<15/16)).comp tendsto_natCast_atTop_atTop;convert (tendsto_const_nhds (x:=(17:ℝ))).mul h using 1<;>norm_num
 obtain ⟨P,hP⟩:=eventually_atTop.mp (van.eventually_lt_const (show 0<δ/2 by linarith))
 refine ⟨max Q P,lt_of_lt_of_le hQ (le_max_left _ _), ?_⟩
 intro p _ ho hp S hs t b
 have qs (q) (hq:q∈S):=(le_max_left Q P).trans (hs q hq).1
 have H:=bound p ho S (fun q hq=>⟨hQ.trans_le (qs q hq),(hs q hq).2⟩) t b
 exact H.trans_lt (by linarith [tail S qs,hP p ((le_max_right Q P).trans hp)])
end OMA.af
end
section
namespace OMA.af
open Finset
def qt {q:ℕ} (k:ZMod q):Bool×ℕ:=
 (decide (k.valMinAbs<0),k.valMinAbs.natAbs)
lemma l3 (q:ℕ):Function.Injective (qt (q:=q)):=by
 intro k l eq;have mC:decide (k.valMinAbs<0)=decide (l.valMinAbs<0):=congrArg Prod.fst eq;have Rw:k.valMinAbs.natAbs=l.valMinAbs.natAbs:=congrArg Prod.snd eq;apply ZMod.valMinAbs_inj.mp;rcases Int.natAbs_eq_natAbs_iff.mp Rw with same | opposite
 ·exact same
 ·have Wz:k.valMinAbs<0↔l.valMinAbs<0:=by simpa using mC
  omega
lemma wG (q M:ℕ) [NeZero q] (hM:q/2≤M):
  (∑ k∈univ.erase (0:ZMod q),(2*(k.valMinAbs.natAbs:ℝ))⁻¹)≤(harmonic M:ℝ):=by
 let S:=univ.erase (0:ZMod q)
 let R:=(univ:Finset Bool)×ˢ Icc 1 M
 let w (z:Bool×ℕ):ℝ:=(2*(z.2:ℝ))⁻¹
 have subset:S.image qt⊆R:=by
  rintro z hz;obtain ⟨k,hk,rfl⟩:=mem_image.mp hz;have hn:k.valMinAbs≠0:=(ZMod.valMinAbs_eq_zero k).not.mpr (mem_erase.mp hk).1;exact mem_product.mpr ⟨mem_univ _,mem_Icc.mpr
   ⟨Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hn),k.natAbs_valMinAbs_le.trans hM⟩⟩
 change ∑ k∈S,w (qt k)≤_
 calc
  _=∑ z∈S.image qt,w z:=(sum_image (fun _ _ _ _ h=>l3 q h)).symm
  _≤∑ z∈R,w z:=sum_le_sum_of_subset_of_nonneg subset (fun _ _ _=>by
   dsimp [w];positivity)
  _=(harmonic M:ℝ):=by
   rw [Finset.sum_product];simp only [w,sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat,
    harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
   rw [Finset.mul_sum];apply sum_congr rfl;intro i _;rw [mul_inv_rev];ring
lemma wx (q:ℕ) [NeZero q]:
  (∑ k∈univ.erase (0:ZMod q),(2*(k.valMinAbs.natAbs:ℝ))⁻¹)≤1+Real.log q:=
 (wG q q (Nat.div_le_self _ _)).trans (harmonic_le_one_add_log q)
end OMA.af
end
section
open Finset
namespace OMA.a6
variable {q:ℕ} [NeZero q]
def aT (a:ZMod q) (L:ℕ) (y:ZMod q):ℂ:=
 ∑ j∈range L,if y=a+j then 1 else 0
def aU (a:ZMod q) (L:ℕ) (k:ZMod q):ℂ:=
 (q:ℂ)⁻¹*∑ j∈range L,ZMod.stdAddChar (k*(a+(j:ZMod q)))
lemma Bj (t:ZMod q):∑ k:ZMod q,ZMod.stdAddChar (t*k)=
  if t=0 then (q:ℂ) else 0:=by
 split_ifs with h
 ·simp [h]
 ·exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q h)
lemma v5 (a:ZMod q) (L:ℕ) (y:ZMod q):
  aT a L y=∑ k,aU a L k*ZMod.stdAddChar (-k*y):=by
 simp only [aT,aU,mul_assoc,<-Finset.mul_sum]
 simp only [Finset.sum_mul,<-AddChar.map_add_eq_mul]
 rw [Finset.sum_comm,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro j _
 simp_rw [show ∀ k:ZMod q,k*(a+(j:ZMod q))+-k*y=(a+(j:ZMod q)-y)*k by intro k;ring]
 rw [Bj]
 by_cases eq:y=a+j
 ·simp [eq,NeZero.ne q]
 ·simp [eq,sub_ne_zero.mpr (Ne.symm eq)]
lemma B2 (k:ZMod q):
  4*(k.valMinAbs.natAbs:ℝ)/q≤‖ZMod.stdAddChar k-1‖:=by
 let z:=k.valMinAbs
 have hq:0<(q:ℝ):=by exact_mod_cast NeZero.pos q
 have Ia: |(z:ℝ)|=(z.natAbs:ℝ):=by
  rw [← Int.cast_abs];rw [← Int.natCast_natAbs,Int.cast_natCast]
 have hz: |(z:ℝ)| ≤(q:ℝ)/2:=by
  rw [Ia];have h:=k.natAbs_valMinAbs_le;have hn:2*z.natAbs≤q:=by dsimp [z];omega
  exact (le_div_iff₀ (by norm_num)).2 (by exact_mod_cast (by omega:z.natAbs*2≤q))
 let x:ℝ:=Real.pi*(z:ℝ)/q
 have HQ: |x| =Real.pi* |(z:ℝ)| /q:=by simp [x,abs_div,abs_mul,abs_of_pos Real.pi_pos]
 have Rx: |x| ≤Real.pi/2:=by
  rw [HQ,div_le_iff₀ hq];nlinarith [mul_le_mul_of_nonneg_left hz Real.pi_pos.le]
 have Oe:ZMod.stdAddChar k=Complex.exp (Complex.I*(2*x:ℝ)):=by
  rw [← k.coe_valMinAbs,ZMod.stdAddChar_coe];congr 1;dsimp [x,z];push_cast;ring
 rw [Oe,Complex.norm_exp_I_mul_ofReal_sub_one]
 have h:=Real.mul_abs_le_abs_sin Rx
 rw [HQ] at h
 have Og:2/Real.pi*(Real.pi* |(z:ℝ)| /q)=2* |(z:ℝ)|/q:=by field_simp
 rw [Og] at h
 rw [Ia] at h
 simp only [mul_div_cancel_left₀ x (by norm_num:(2:ℝ)≠0),Real.norm_eq_abs,abs_mul,
  abs_of_pos (by norm_num:(0:ℝ)<2)]
 change 4*(z.natAbs:ℝ)/q≤2*|Real.sin x|
 calc
   _=2*(2*(z.natAbs:ℝ)/q):=by ring
   _≤_:=by linarith
lemma l4 (a:ZMod q) (L:ℕ) {k:ZMod q} (hk:k≠0):
  ‖aU a L k‖≤(2*(k.valMinAbs.natAbs:ℝ))⁻¹:=by
 have hq:0<(q:ℝ):=by exact_mod_cast NeZero.pos q
 have hn:0<(k.valMinAbs.natAbs:ℝ):=by
  have hn:k.valMinAbs≠0:=by simpa using hk
  exact_mod_cast Int.natAbs_pos.mpr hn
 let w:=ZMod.stdAddChar k
 have hw:‖w‖=1:=Circle.norm_coe _
 have repr:aU a L k=(q:ℂ)⁻¹*ZMod.stdAddChar (k*a)*∑ j∈range L,w^j:=by
  rw [aU,mul_assoc];apply congrArg ((q:ℂ)⁻¹* ·);rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro j _;rw [mul_add,AddChar.map_add_eq_mul];congr 1;simpa [w,nsmul_eq_mul,mul_comm] using (ZMod.stdAddChar (N:=q)).map_nsmul_eq_pow j k
 have dist:=B2 k
 have pos:0<‖w-1‖:=(div_pos (by positivity) hq).trans_le dist
 have Ry:‖∑ j∈range L,w^j‖*‖w-1‖≤2:=by
  rw [← norm_mul,geom_sum_mul];have bound:=norm_sub_le (w^L) (1:ℂ);simpa [norm_pow,hw,one_add_one_eq_two] using bound
 have small:(4*(k.valMinAbs.natAbs:ℝ)/q)*‖∑ j∈range L,w^j‖≤2:=
  (mul_le_mul_of_nonneg_right dist (norm_nonneg _)).trans (by simpa [mul_comm] using Ry)
 rw [repr,norm_mul,norm_mul,norm_inv,Complex.norm_natCast,ZMod.stdAddChar_apply,Circle.norm_coe,mul_one]
 rw [← div_eq_inv_mul,inv_eq_one_div,div_le_div_iff₀ hq (by positivity)]
 field_simp at small
 nlinarith
lemma r6 (a:ZMod q) (L:ℕ) (hL:L≤q):
  ‖aU a L 0‖≤1:=by
 simp only [aU,zero_mul,AddChar.map_zero_eq_one,Finset.sum_const,
  Finset.card_range,nsmul_eq_mul,mul_one,norm_mul,norm_inv,Complex.norm_natCast]
 rw [← div_eq_inv_mul,div_le_one (by exact_mod_cast NeZero.pos q)]
 exact_mod_cast hL
lemma d6 (a:ZMod q) (L:ℕ) (hL:L≤q) (y:ZMod q):
  aT a L y=if (y-a).val<L then 1 else 0:=by
 classical
 let j:=(y-a).val
 have vk:y=a+(j:ZMod q):=by rw [show (j:ZMod q)=y-a by exact ZMod.natCast_zmod_val _];ring
 have unique (i:ℕ) (hi:i<L) (eq:y=a+(i:ZMod q)):i=j:=by
  have e:(i:ZMod q)=(j:ZMod q):=add_left_cancel (eq.symm.trans vk);have h:=congrArg ZMod.val e;simpa [ZMod.val_natCast,Nat.mod_eq_of_lt (hi.trans_le hL),
   Nat.mod_eq_of_lt (show j<q from (y-a).val_lt)] using h
 rw [aT]
 by_cases hj:j<L
 ·rw [if_pos hj,Finset.sum_eq_single j]
  ·simp [vk]
  ·intro i hi hij
   exact if_neg (fun e=>hij (unique i (mem_range.mp hi) e))
  ·exact fun nh=>(nh (mem_range.mpr hj)).elim
 ·rw [if_neg hj]
  apply Finset.sum_eq_zero;intro i hi;apply if_neg;intro e;apply hj;simpa [← unique i (mem_range.mp hi) e] using mem_range.mp hi
lemma l5 {ι:Type*} (s:Finset ι) (a:ZMod q) (L:ℕ)
  (v:ι->ZMod q) (f:ι->ℂ):
  ∑ u∈s,aT a L (v u)*f u=
  ∑ k,aU a L k*∑ u∈s,ZMod.stdAddChar (-k*v u)*f u:=by
 simp_rw [v5,Finset.sum_mul,Finset.mul_sum,mul_assoc]
 exact Finset.sum_comm
end OMA.a6
end
section
namespace OMA.af
open Finset OMA.a6
variable {q:ℕ} [NeZero q]
lemma tU (a:ZMod q) (L:ℕ) (hL:L≤q):
  ∑ k:ZMod q,‖aU a L k‖≤2+Real.log q:=by
 rw [← Finset.sum_erase_add univ _ (mem_univ (0:ZMod q))]
 have nonzero:=Finset.sum_le_sum (s:=univ.erase (0:ZMod q))
  (fun k hk=>l4 a L (mem_erase.mp hk).1)
 linarith [nonzero.trans (wx q),r6 a L hL]
def aW (q:ℕ) [NeZero q] (a:ZMod q) (L:ℕ)
  (n:ZMod q) (b:Fin 4->ZMod q):ℂ:=
 ∑ s:(ZMod q)ˣ,aT a L (↑(s⁻¹):ZMod q)*
  (ZMod.stdAddChar (-(s:ZMod q)*n)*∏ i:Fin 4,aH q s (b i))
lemma gj (a:ZMod q) (L:ℕ) (n:ZMod q) (b:Fin 4->ZMod q):
  aW q a L n b=
   ∑ k:ZMod q,aU a L k*ao q (-k) n b:=
 l5 univ a L (fun s:(ZMod q)ˣ =>(↑(s⁻¹):ZMod q)) _
lemma cE (a:ZMod q) (L:ℕ) (hL:L≤q)
  (n:ZMod q) (b:Fin 4->ZMod q):∃ t:ZMod q,‖aW q a L n b‖≤
   2*(1+Real.log q)*‖ao q t n b‖:=by
 obtain ⟨t,_,ht⟩:=Finset.exists_max_image univ
  (fun t:ZMod q=>‖ao q t n b‖) univ_nonempty
 refine ⟨t,?_⟩
 rw [gj]
 have cG:(∑ k:ZMod q,‖aU a L k‖)≤2*(1+Real.log q):=by
  linarith [tU a L hL,Real.log_natCast_nonneg q]
 calc
  _≤∑ k:ZMod q,‖aU a L k*ao q (-k) n b‖:=norm_sum_le _ _
  _≤∑ k:ZMod q,‖aU a L k‖*‖ao q t n b‖:=by
   apply sum_le_sum;intro k _;rw [norm_mul];exact mul_le_mul_of_nonneg_left (ht (-k) (mem_univ _)) (norm_nonneg _)
  _=_:=Finset.sum_mul .. |>.symm
  _≤_:=mul_le_mul_of_nonneg_right cG (norm_nonneg _)
def aM (p q:ℕ) (a:ZMod q) (L:ℕ) (b:Fin 4->ZMod q):ℝ:=
 if h:q=0 then 0 else
  letI:NeZero q:=⟨h⟩
  ‖aW q a L ((p:ZMod q)^2) b‖/(q:ℝ)^4
lemma di (δ:ℝ) (kQ:0<δ):
  ∃ Q:ℕ,0<Q∧∀ (p:ℕ) [Fact p.Prime],Odd p->Q≤p→
   ∀ (S:Finset ℕ),(∀ q∈S,Q≤q∧q≤p)→
   ∀ (a:∀ q:ℕ,ZMod q) (L:ℕ->ℕ) (b:∀ q:ℕ,Fin 4->ZMod q),
    (∀ q∈S,L q≤q)->(∑ q∈S,aM p q (a q) (L q) (b q))<δ:=by
 obtain ⟨Q,hQ,tail⟩:=iz (δ/2) (by linarith)
 refine ⟨Q,hQ,?_⟩
 intro p _ ho hp S hs a L b hL
 have choice (q:ℕ):∃ t:ZMod q,q∈S→
   aM p q (a q) (L q) (b q)≤2*bH p q t (b q):=by
  by_cases hq:q∈S
  ·have kg:0<q:=hQ.trans_le (hs q hq).1
   let:NeZero q:=⟨kg.ne'⟩;obtain ⟨t,ht⟩:=cE (a q) (L q) (hL q hq) ((p:ZMod q)^2) (b q);refine ⟨t,fun _=> ?_⟩;rw [aM,bH,dif_neg kg.ne',dif_neg kg.ne']
   calc
    _≤_:=div_le_div_of_nonneg_right ht (by positivity:0≤(q:ℝ)^4)
    _=_:=by ring
  ·exact ⟨0,fun h=>(hq h).elim⟩
 choose t ht using choice
 have Fy:=Finset.sum_le_sum (s:=S) ht
 rw [← Finset.mul_sum] at Fy
 have small:=tail p ho hp S hs t b
 linarith
end OMA.af
end
section
namespace OMA.aI
open Finset OMA.af
abbrev oV (q:ℕ):=ZMod q×Fin (q+1)×(Fin 4->ZMod q)
def kO (p q:ℕ):oV q:=
 if h:q=0 then default else
  letI:NeZero q:=⟨h⟩
  Classical.choose (Finset.exists_max_image (univ:Finset (oV q))
   (fun D=>aM p q D.1 D.2.1.val D.2.2) univ_nonempty)
def eO (p q:ℕ):ℝ:=
 let D:=kO p q
 aM p q D.1 D.2.1.val D.2.2
lemma nM (p q:ℕ):0≤eO p q:=by
 by_cases hz:q=0
 ·simp only [eO,aM,dif_pos hz,le_refl]
 ·simp only [eO,aM,dif_neg hz]
  positivity
lemma gX (p q:ℕ) [NeZero q] (a:ZMod q) (L:ℕ)
  (hL:L≤q) (b:Fin 4->ZMod q):
  aM p q a L b≤eO p q:=by
 let S:=(univ:Finset (oV q))
 let f:=fun D:oV q=>aM p q D.1 D.2.1.val D.2.2
 let H:=Finset.exists_max_image S f univ_nonempty
 change _≤f (kO p q)
 rw [kO,dif_neg (NeZero.ne q)]
 exact (Classical.choose_spec H).2 (a,⟨L,Nat.lt_succ_of_le hL⟩,b) (mem_univ _)
lemma sO (δ:ℝ) (kQ:0<δ):
  ∃ Q:ℕ,0<Q∧∀ (p:ℕ) [Fact p.Prime],Odd p->Q≤p→
   ∀ S:Finset ℕ,(∀ q∈S,Q≤q∧q≤p)->(∑ q∈S,eO p q)<δ:=by
 obtain ⟨Q,hQ,tail⟩:=di δ kQ
 refine ⟨Q,hQ,?_⟩
 intro p _ kj hP S hS
 exact tail p kj hP S hS (fun q=>(kO p q).1) (fun q=>(kO p q).2.1.val)
  (fun q=>(kO p q).2.2) (fun q _=>Nat.le_of_lt_succ (kO p q).2.1.isLt)
lemma r7:
  ∃ K>(0:ℝ),∀ (p:ℕ) [Fact p.Prime],Odd p→
  ∀ S:Finset ℕ,(∀ q∈S,0<q∧q≤p)->∑ q∈S,eO p q≤K:=by
 obtain ⟨C,hC,bound⟩:=i5
 let T:=∑' q:ℕ,bg q
 have hT:0≤T:=tsum_nonneg (fun q=>by unfold bg;positivity)
 refine ⟨2*(C*T+17),by positivity, ?_⟩
 intro p _ kj S hS
 let b:=fun q:ℕ=>(kO p q).2.2
 have JF (q:ℕ):∃ t:ZMod q,q∈S->eO p q≤2*bH p q t (b q):=by
  by_cases hq:q∈S
  ·have kg:=(hS q hq).1
   let:NeZero q:=⟨kg.ne'⟩;let D:=kO p q;obtain ⟨t,ht⟩:=cE D.1 D.2.1.val (Nat.le_of_lt_succ D.2.1.isLt)
    ((p:ZMod q)^2) D.2.2
   refine ⟨t,fun _=> ?_⟩;simp only [eO,aM,bH,dif_neg kg.ne'];exact (div_le_div_of_nonneg_right ht (by positivity:0≤(q:ℝ)^4)).trans_eq (by dsimp [D,b];ring)
  ·exact ⟨0,fun H=>(hq H).elim⟩
 choose t ht using JF
 have Fz:=Finset.sum_le_sum (s:=S) ht
 rw [← Finset.mul_sum] at Fz
 have total:=bound p kj S hS t b
 rw [← Finset.mul_sum] at total
 have part:(∑ q∈S,bg q)≤T:=
  qz.sum_le_tsum S (fun q _=>by unfold bg;positivity)
 have pp:(1:ℝ)≤p:=by exact_mod_cast (Fact.out:p.Prime).one_le
 have ep:=Real.rpow_le_one_of_one_le_of_nonpos pp (by norm_num:(-15/16:ℝ)≤0)
 linarith [mul_le_mul_of_nonneg_left part hC.le]
end OMA.aI
end
section
namespace OMA.aI
open OMA.af
lemma sP (p q:ℕ) [NeZero q] (a:ZMod q) (L:ℕ) (hL:L≤q)
  (D:(Fin 4->ℤ)->ℂ) (hD:Summable fun k=>‖D k‖):
  ‖∑' k:Fin 4->ℤ,aW q a L ((p:ZMod q)^2) (fun i=>(k i:ZMod q))*D k‖≤
   (eO p q*(q:ℝ)^4)*∑' k,‖D k‖:=by
 let B:=eO p q*(q:ℝ)^4
 let W:=fun k:Fin 4->ℤ=>aW q a L ((p:ZMod q)^2) (fun i=>(k i:ZMod q))
 have hq:(0:ℝ)<q:=by exact_mod_cast NeZero.pos q
 have bound (k:Fin 4->ℤ):‖W k*D k‖≤B*‖D k‖:=by
  have h:=gX p q a L hL (fun i=>(k i:ZMod q));rw [aM,dif_neg (NeZero.ne q)] at h;have hW:‖W k‖≤B:=(div_le_iff₀ (pow_pos hq 4)).mp h;rw [norm_mul];exact mul_le_mul_of_nonneg_right hW (norm_nonneg _)
 have major:Summable (fun k=>B*‖D k‖):=hD.mul_left B
 have hm:=major.of_nonneg_of_le (fun k=>norm_nonneg (W k*D k)) bound
 calc
  _≤∑' k,‖W k*D k‖:=norm_tsum_le_tsum_norm hm
  _≤∑' k,B*‖D k‖:=hm.tsum_le_tsum bound major
  _=_:=tsum_mul_left
end OMA.aI
end
section
namespace OMA.ah
open Finset AddCircle MeasureTheory
def pa {I:Type*} [Fintype I] (deg:I->ℤ) (w:I->ℂ)
 (α:UnitAddCircle):ℂ:=∑ t:I,w t*fourier (deg t) α
lemma zQ {I:Type*} (s:Finset I) (k:I->ℤ) (α:UnitAddCircle):
  ∏ i∈s,fourier (k i) α=fourier (∑ i∈s,k i) α:=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp only [prod_empty,sum_empty,fourier_zero]
 | insert a s ha ih=>rw [prod_insert ha,sum_insert ha,ih,fourier_add]
lemma c0 {J I:Type*} [Fintype J] [DecidableEq J] [Fintype I] (deg:I->ℤ)
  (w:J->I->ℂ) (N:ℤ):
  fourierCoeff (fun α:UnitAddCircle=>∏ i:J,pa deg (w i) α) N=
   ∑ x∈univ.filter (fun x:J->I=>∑ i,deg (x i)=N),∏ i,w i (x i):=by
 classical
 let E (x:J->I) (α:UnitAddCircle):=(∏ i,w i (x i))*fourier (∑ i,deg (x i)) α
 have expand:(fun α:UnitAddCircle=>∏ i:J,pa deg (w i) α)=∑ x:J->I,E x:=by
  funext α;simp only [pa,Finset.sum_apply];rw [Fintype.prod_sum];apply sum_congr rfl;intro x _;rw [prod_mul_distrib,zQ]
 have integrable (x:J->I):Integrable (E x) haarAddCircle:=
  (continuous_const.mul (fourier (∑ i,deg (x i))).continuous).integrable_of_hasCompactSupport
   (HasCompactSupport.of_compactSpace _)
 rw [expand,fourierCoeff.sum univ E (fun x _=>integrable x),Finset.sum_apply,sum_filter]
 apply sum_congr rfl
 intro x _
 dsimp only [E]
 rw [fourierCoeff.const_mul,fourierCoeff_fourier]
 by_cases h:∑ i,deg (x i)=N<;>simp [Pi.single_apply,h,eq_comm]
end OMA.ah
end
section
section
namespace el
open Finset Quaternion
abbrev c7:=Quaternion ℤ
lemma normSq_mk (a b c d:ℤ):Quaternion.normSq (⟨a,b,c,d⟩:c7)=a^2+b^2+c^2+d^2:=Quaternion.normSq_def' _
abbrev j5:=Quaternion.equivProd ℤ
def eP (N:ℕ):Finset c7:=
 let I:=Icc (-(N:ℤ)) (N:ℤ)
 ((I×ˢ (I×ˢ (I×ˢ I))).map j5.symm.toEmbedding).filter (fun q=>Quaternion.normSq q=N)
@[simp] lemma aC {q:c7} {N:ℕ}:q∈eP N↔Quaternion.normSq q=N:=by
 simp only [eP,mem_filter,mem_map_equiv];refine ⟨And.right,fun hn=>⟨?_,hn⟩⟩;rw [Quaternion.normSq_def'] at hn;obtain ⟨a,b,c,d⟩:=q;change a^2+b^2+c^2+d^2=(N:ℤ) at hn;simp only [mem_product,mem_Icc];change (-(N:ℤ)≤a∧a≤N)∧(-(N:ℤ)≤b∧b≤N)∧
  (-(N:ℤ)≤c∧c≤N)∧-(N:ℤ)≤d∧d≤N
 have hb (x:ℤ) (h:x^2≤N):-(N:ℤ)≤x∧x≤N:=by
  constructor<;>by_contra! he
  ·have:=mul_nonneg_of_nonpos_of_nonpos (by omega:x≤0) (by omega:x+1≤0)
   nlinarith
  ·have:=mul_nonneg (by omega:0≤x) (by omega:0≤x-1)
   nlinarith
 exact ⟨hb _ (by nlinarith [sq_nonneg b,sq_nonneg c,sq_nonneg d]),
  hb _ (by nlinarith [sq_nonneg a,sq_nonneg c,sq_nonneg d]),
  hb _ (by nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg d]),
  hb _ (by nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg c])⟩
end el
end
section
namespace el
open Matrix Quaternion
variable {K:Type*} [Field K]
def matrixOf (a b:K) (x:Quaternion K):Matrix (Fin 2) (Fin 2) K:=
 !![x.re+a*x.imJ+b*x.imK,x.imI+b*x.imJ-a*x.imK;
  -x.imI+b*x.imJ-a*x.imK,x.re-a*x.imJ-b*x.imK]
def os (a b:K) (hab:a^2+b^2=-1):Quaternion K→+*Matrix (Fin 2) (Fin 2) K where
 toFun:=matrixOf a b
 map_zero' :=by ext i j;fin_cases i<;>fin_cases j<;>simp [matrixOf]
 map_one' :=by ext i j;fin_cases i<;>fin_cases j<;>simp [matrixOf]
 map_add' x y:=by ext i j;fin_cases i<;>fin_cases j<;>simp [matrixOf]<;>ring
 map_mul' x y:=by
  have hb:b^2=-1-a^2:=by linear_combination hab
  ext i j;fin_cases i<;>fin_cases j<;>
   simp [matrixOf,Matrix.mul_apply,Fin.sum_univ_two]<;>ring_nf<;>rw [hb]<;>ring
lemma FA (a b:K) (hab:a^2+b^2=-1) (x:Quaternion K):
  (os a b hab x).det=normSq x:=by
 change (matrixOf a b x).det=_
 simp [Matrix.det_fin_two,matrixOf,normSq_def']
 linear_combination-(x.imJ^2+x.imK^2)*hab
lemma B3 (a b:K) (hab:a^2+b^2=-1) (x:Quaternion K):
  (os a b hab x).trace=2*x.re:=by
 change (matrixOf a b x).trace=_
 simp [Matrix.trace_fin_two,matrixOf]
 ring
lemma DS (a b:K) (hab:a^2+b^2=-1) (x:Quaternion K):
  os a b hab (star x)=(os a b hab x).adjugate:=by
 change matrixOf a b (star x)=(matrixOf a b x).adjugate
 rw [Matrix.adjugate_fin_two]
 ext i j
 fin_cases i<;>fin_cases j<;>simp [matrixOf]<;>ring
def n5 (a b:K) (m:Matrix (Fin 2) (Fin 2) K):Quaternion K:=
 ⟨(m 0 0+m 1 1)/2,(m 0 1-m 1 0)/2,
  -(a*(m 0 0-m 1 1)+b*(m 0 1+m 1 0))/2,
  -(b*(m 0 0-m 1 1)-a*(m 0 1+m 1 0))/2⟩
lemma FB (a b:K) (hab:a^2+b^2=-1) (DQ:(2:K)≠0):
  Function.Bijective (os a b hab):=by
 have hb:b^2=-1-a^2:=by linear_combination hab
 have left:Function.LeftInverse (n5 a b) (os a b hab):=by
  intro x;change n5 a b (matrixOf a b x)=x;ext<;>dsimp [matrixOf,n5]<;>field_simp<;>ring_nf<;>rw [hb]<;>ring
 have right:Function.RightInverse (n5 a b) (os a b hab):=by
  intro M;change matrixOf a b (n5 a b M)=M;ext i j;fin_cases i<;>fin_cases j<;>dsimp [matrixOf,n5]<;>field_simp<;>ring_nf<;>rw [hb]<;>ring
 exact ⟨left.injective,right.surjective⟩
lemma tV (p:ℕ) [Fact p.Prime] (hp:p≠2):
  ∃ a b:ZMod p,a^2+b^2=-1∧(2:ZMod p)≠0:=by
 obtain ⟨a,b,ha,hb,h⟩:=Nat.sq_add_sq_zmodEq p (-1)
 refine ⟨a,b,?_,?_⟩
 ·exact_mod_cast ((ZMod.intCast_eq_intCast_iff _ _ _).mpr h)
 ·intro he
  have hh:=(ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using he);have:=(Nat.dvd_prime Nat.prime_two).mp hh;have:=(Fact.out:p.Prime).ne_one;tauto
end el
end
section
namespace el
open Matrix
variable {K:Type*} [Field K]
abbrev M2 (K:Type*):=Matrix (Fin 2) (Fin 2) K
abbrev V2 (K:Type*):=Fin 2->K
def a7 (l:Option K) (M:M2 K):Prop:=
 match l with
 | none=>∀ j,M 0 j=0
 | some r=>∀ j,M 1 j=r*M 0 j
def direction (l:Option K):V2 K:=match l with
 | none=> ![0,1]
 | some r=> ![1,r]
def DT (l:Option K) (M:M2 K):V2 K:=match l with
 | none=>M 1
 | some _=>M 0
lemma zR {l:Option K} {M:M2 K} (h:a7 l M):
  vecMulVec (direction l) (DT l M)=M:=by
 ext i j
 cases l<;>fin_cases i<;>fin_cases j<;>simp_all [a7,DT,direction,vecMulVec]
lemma pb {l:Option K} {M:M2 K} (h:a7 l M) (B:M2 K):
  a7 l (M*B):=by
 cases l with
 | none=>change ∀ j,M 0 j=0 at h;intro j;simp [Matrix.mul_apply,h]
 | some r=>
  intro j
  change ∀ j,M 1 j=r*M 0 j at h
  simp [Matrix.mul_apply,h,mul_assoc,mul_add]
lemma FC {l:Option K} {M:M2 K} (h:a7 l M) (t:K):
  a7 l (t•M):=by
 cases l with
 | none=>change ∀ j,M 0 j=0 at h;intro j;simp [h]
 | some r=>intro j;change ∀ j,M 1 j=r*M 0 j at h;simp [h,mul_left_comm]
lemma Hj {l:Option K} {M:M2 K} (h:a7 l M):M.det=0:=by
 cases l<;>simp_all [a7,Matrix.det_fin_two]<;>ring
lemma line_unique (M:M2 K) (h:M≠0) (hd:M.det=0):∃! l,a7 l M:=by
 by_cases h0:∀ j,M 0 j=0
 ·refine ⟨none,h0,?_⟩
  rintro (_|r) he
  ·rfl
  ·change ∀ j,M 1 j=r*M 0 j at he;exfalso;apply h;ext i j;fin_cases i<;>simp [h0,he]
 ·obtain ⟨j,hj⟩:=not_forall.mp h0
  refine ⟨some (M 1 j/M 0 j),?_,?_⟩
  ·intro k
   rw [div_mul_eq_mul_div,eq_div_iff hj];rw [Matrix.det_fin_two] at hd;fin_cases j<;>fin_cases k
   ·rfl
   ·change M 1 1*M 0 0=M 1 0*M 0 1;linear_combination hd
   ·change M 1 0*M 0 1=M 1 1*M 0 0;linear_combination-hd
   ·rfl
  ·rintro (_|r) he
   ·exact False.elim (hj (he j))
   ·congr 1
    exact (eq_div_iff hj).mpr (he j).symm
lemma xh {l:Option K} {A:M2 K} (hA:A≠0)
  (Bk:a7 l A) (B:M2 K):A.adjugate *B=0↔a7 l B:=by
 by_cases hr:DT l A=0
 ·have:=zR Bk
  rw [hr,Matrix.vecMulVec_zero] at this;exact False.elim (hA this.symm)
 obtain ⟨i,hi⟩:=Function.ne_iff.mp hr
 rw [Matrix.adjugate_fin_two]
 cases l with
 | none=>
  change ∀ j,A 0 j=0 at Bk
  change A 1 i≠0 at hi
  constructor
  ·intro h j
   have h₀ :=congrArg (fun M:M2 K=>M 0 j) h;have h₁ :=congrArg (fun M:M2 K=>M 1 j) h;simp [Matrix.mul_apply,Fin.sum_univ_two,Bk] at h₀ h₁;fin_cases i<;>grind
  ·intro h;change ∀ j,B 0 j=0 at h;ext i j;fin_cases i<;>simp [Matrix.mul_apply,Fin.sum_univ_two,Bk,h]
 | some r=>
  change ∀ j,A 1 j=r*A 0 j at Bk
  change A 0 i≠0 at hi
  constructor
  ·intro h j
   have h₀ :=congrArg (fun M:M2 K=>M 0 j) h;have h₁ :=congrArg (fun M:M2 K=>M 1 j) h;simp [Matrix.mul_apply,Fin.sum_univ_two,Bk] at h₀ h₁;fin_cases i
   ·apply mul_left_cancel₀ hi
    change A 0 0*B 1 j=A 0 0*(r*B 0 j);linear_combination h₁
   ·apply mul_left_cancel₀ hi
    change A 0 1*B 1 j=A 0 1*(r*B 0 j);linear_combination-h₀
  ·intro h;change ∀ j,B 1 j=r*B 0 j at h
   ext i j;fin_cases i<;>simp [Matrix.mul_apply,Fin.sum_univ_two,Bk,h]<;>ring
end el
end
section
namespace el
open Quaternion
def nK (p:ℕ) (q:Quaternion ℤ):Quaternion (ZMod p):=⟨q.re,q.imI,q.imJ,q.imK⟩
def red (p:ℕ):Quaternion ℤ→+*Quaternion (ZMod p) where
 toFun:=nK p
 map_add' x y:=by apply QuaternionAlgebra.ext<;>simp only [Quaternion.re_add,Quaternion.imI_add,Quaternion.imJ_add,Quaternion.imK_add]<;>simp [nK]
 map_mul' x y:=by
  apply QuaternionAlgebra.ext<;>simp only [Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul]<;>simp [nK]
 map_zero' :=by ext<;>simp [nK]
 map_one' :=by ext<;>simp [nK]
lemma FD (p:ℕ) (x:Quaternion ℤ):red p x=nK p x:=rfl
lemma Bl (p:ℕ) (x:Quaternion ℤ):red p (star x)=star (red p x):=by
 change nK p (star x)=star (nK p x);apply QuaternionAlgebra.ext<;>simp only [Quaternion.re_star,Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star]<;>simp [nK]
lemma qi (p:ℕ) (x:Quaternion ℤ):((normSq x:ℤ):ZMod p)=normSq (red p x):=by
 rw [normSq_def',normSq_def'];simp [FD,nK]
lemma tW (p:ℕ) (t:ℤ) (x:Quaternion ℤ):
  red p (t•x)=(t:ZMod p)•red p x:=by
 change nK p (t•x)=(t:ZMod p)•nK p x
 apply QuaternionAlgebra.ext<;>simp only [Quaternion.re_smul,Quaternion.imI_smul,Quaternion.imJ_smul,Quaternion.imK_smul]<;>simp [nK,smul_eq_mul]
lemma norm_smul (t:ℤ) (x:Quaternion ℤ):normSq (t•x)=t^2*normSq x:=by
 rw [← coe_mul_eq_smul,map_mul,normSq_coe]
lemma qj (m:ℕ) (q:Quaternion ℤ):red m q=0↔∃ v:Quaternion ℤ,q=(m:ℤ)•v:=by
 constructor
 ·intro h
  have hd (a:ℤ) (ha:(a:ZMod m)=0):a=(m:ℤ)*(a/m):=
   (Int.mul_ediv_cancel' (ZMod.intCast_zmod_eq_zero_iff_dvd a m |>.mp ha)).symm
  refine ⟨⟨q.re/m,q.imI/m,q.imJ/m,q.imK/m⟩,?_⟩;cases q with | mk a b c d=>
   exact QuaternionAlgebra.ext (hd a (congrArg (fun q:Quaternion (ZMod m)=>q.re) h)) (hd b (congrArg (fun q:Quaternion (ZMod m)=>q.imI) h))
    (hd c (congrArg (fun q:Quaternion (ZMod m)=>q.imJ) h)) (hd d (congrArg (fun q:Quaternion (ZMod m)=>q.imK) h))
 ·rintro ⟨v,rfl⟩
  rw [tW];simp
def lift (m:ℕ) (x:Quaternion (ZMod m)):Quaternion ℤ:=
 ⟨x.re.valMinAbs,x.imI.valMinAbs,x.imJ.valMinAbs,x.imK.valMinAbs⟩
@[simp] lemma Bm (m:ℕ) (x:Quaternion (ZMod m)):red m (lift m x)=x:=by
 change nK m (lift m x)=x;apply QuaternionAlgebra.ext<;>dsimp only [nK,lift]<;>simp
lemma r8 {m:ℕ} [NeZero m] (hm:Odd m) (x:Quaternion (ZMod m)):
  normSq (lift m x)<(m:ℤ)^2:=by
 have hn:0<(m:ℤ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
 have h (a:ZMod m):4*a.valMinAbs^2<(m:ℤ)^2:=by
  obtain ⟨hl,hu⟩:=a.valMinAbs_mem_Ioc;have Ca:=hm;rcases Ca with ⟨k,hk⟩
  have UR:a.valMinAbs*2<(m:ℤ):=by omega
  nlinarith [mul_pos (sub_pos.mpr UR) (by linarith [hl]:0<(m:ℤ)+a.valMinAbs*2)]
 rw [normSq_def']
 dsimp only [lift]
 linarith [h x.re,h x.imI,h x.imJ,h x.imK]
lemma Bn (x:Quaternion ℤ) (h:Even (normSq x)):
  ∃ r:Quaternion ℤ,normSq r=2∧red 2 (x*r)=0:=by
 let i:Quaternion ℤ:=⟨1,1,0,0⟩
 let j:Quaternion ℤ:=⟨1,0,1,0⟩
 let k:Quaternion ℤ:=⟨1,0,0,1⟩
 have ee:normSq (red 2 x)=0:=by rw [←qi];exact h.intCast_zmod_two
 letI:DecidableEq (Quaternion (ZMod 2)):=(Quaternion.equivProd _).decidableEq
 have Oi:∀ w:Quaternion (ZMod 2),normSq w=0→
   w*red 2 i=0∨w*red 2 j=0∨w*red 2 k=0:=by
  intro ⟨a,b,c,d⟩
  revert a b c d
  decide
 rcases Oi _ ee with h|h|h
 ·exact ⟨i,by decide,by simpa using h⟩
 ·exact ⟨j,by decide,by simpa using h⟩
 ·exact ⟨k,by decide,by simpa using h⟩
lemma y4 {p:ℕ} (hp:p.Prime) (ho:p≠2) (S:Set (Quaternion (ZMod p)))
  (hS:∀ a∈S,∀ b,a*b∈S)
  (US:∀ (r:ZMod p) a,a∈S->r•a∈S)
  (hzero:∀ a∈S,normSq a=0) (h7:∃ a∈S,a≠0):
  ∃ q:Quaternion ℤ,normSq q=p∧red p q∈S:=by
 classical
 letI:Fact p.Prime:=⟨hp⟩
 have kj:=hp.odd_of_ne_two ho
 have initial:∃ m:ℕ,0< m∧m<p∧∃ x:Quaternion ℤ,normSq x=(m:ℤ)*p∧red p x∈S:=by
  obtain ⟨a,ha,EB⟩:=h7;let x:=lift p a;have hr:red p x=a:=Bm p a;have hd:(p:ℤ)∣normSq x:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
   (by rw [qi,hr,hzero _ ha])
  obtain ⟨v,hv⟩:=hd;have hx:0<normSq x:=(normSq_nonneg (a:=x)).lt_of_ne' (normSq_ne_zero.mpr
   (fun he=>EB (by rw [←hr,he,map_zero])))
  have kg:0<v:=pos_of_mul_pos_right (hv▸hx) (by positivity:(0:ℤ)≤p);have bw:=r8 kj a;change normSq x<(p:ℤ)^2 at bw;refine ⟨v.toNat,by omega,?_,x,?_,hr▸ha⟩
  ·rw [hv,sq] at bw
   have:=lt_of_mul_lt_mul_left bw (by positivity:(0:ℤ)≤p);omega
  ·rw [Int.toNat_of_nonneg kg.le,hv,mul_comm]
 obtain ⟨m,⟨LX,LM,x,hx,Pd⟩,minimal⟩:=Nat.findX initial
 by_cases gx:m=1
 ·subst m;exact ⟨x,by simpa using hx,Pd⟩
 have hm:1< m:=by omega
 have UT:(0:ℤ)<p:=by exact_mod_cast hp.pos
 have DU:(0:ℤ)< m:=by exact_mod_cast LX
 have preserve {d:ℕ} (hd:0<d) (UW:d<p) {r y:Quaternion ℤ}
   (hy:x*r=(d:ℤ)•y):red p y∈S:=by
  have UX:(d:ZMod p)≠0:=fun hh=>
   have UY:=(ZMod.natCast_eq_zero_iff _ _).mp hh
   (Nat.not_dvd_of_pos_of_lt hd UW) UY
  have hs:=hS _ Pd (red p r)
  rw [←map_mul,hy,tW] at hs
  have:=US ((d:ZMod p)⁻¹) _ hs
  simpa [smul_smul,UX] using this
 exfalso
 by_cases he:Even m
 ·obtain ⟨u,hu⟩:=he
  have UZ:Even (normSq x):=by rw [hx];exact (by exact_mod_cast (show Even m from ⟨u,hu⟩):Even (m:ℤ)).mul_right _
  obtain ⟨r,hr,D9⟩:=Bn x UZ;obtain ⟨y,hy⟩:=(qj 2 _).mp D9;have bB:=congrArg normSq hy;rw [map_mul,hx,hr,norm_smul] at bB;have lz:(m:ℤ)=u+u:=by exact_mod_cast hu
  refine minimal u (by omega) ⟨by omega,by omega,y,?_,preserve (d:=2) (by decide) (by omega) hy⟩;norm_num at bB;nlinarith [congrArg (fun k:ℤ=>k*p) lz]
 ·have Oj:=Nat.not_even_iff_odd.mp he
  letI:NeZero m:=⟨LX.ne'⟩;let r:=lift m (red m x);have hr:red m r=red m x:=Bm m _;have Cq:((normSq x:ℤ):ZMod m)=0:=by simp [hx]
  have hd:(m:ℤ)∣normSq r:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by
   rw [qi,hr,←qi];exact Cq)
  obtain ⟨u,hu⟩:=hd;have D9:r≠0:=by
   intro hz;have AI:red m x=0:=by rw [←hr,hz,map_zero]
   obtain ⟨w,hw⟩:=(qj m x).mp AI;rw [hw,norm_smul] at hx;have hdiv:(m:ℤ)∣p:=⟨normSq w,by
    apply mul_left_cancel₀ DU.ne' (b:=(p:ℤ))
    nlinarith [hx]⟩
   have dT:m∣p:=by exact_mod_cast hdiv
   rcases (Nat.dvd_prime hp).mp dT with ee|ee<;>omega
  have Ol:0<u:=pos_of_mul_pos_right (hu▸(normSq_nonneg (a:=r)).lt_of_ne' (normSq_ne_zero.mpr D9)) DU.le;have DV:=r8 Oj (red m x);change normSq r<(m:ℤ)^2 at DV;rw [hu,sq] at DV;have WB:=lt_of_mul_lt_mul_left DV DU.le;have hz:red m (x*star r)=0:=by
   rw [map_mul,Bl,hr,self_mul_star,←qi,Cq,coe_zero]
  obtain ⟨y,hy⟩:=(qj m _).mp hz;have bB:=congrArg normSq hy;rw [map_mul,normSq_star,norm_smul,hx,hu] at bB;refine minimal u.toNat (by omega) ⟨by omega,by omega,y,?_,preserve LX LM hy⟩;rw [Int.toNat_of_nonneg Ol.le];apply mul_left_cancel₀ (pow_ne_zero 2 DU.ne') (b:=normSq y);linear_combination-bB
end el
end
section
namespace sQ
open Matrix
abbrev Mat (p:ℕ):=Matrix (Fin 2) (Fin 2) (ZMod p)
def invariant {p:ℕ} (W:Mat p):Option (ZMod p)->Prop
 | none=>W 0 1=0
 | some r=>W 1 0+W 1 1*r=r*(W 0 0+W 0 1*r)
instance {p:ℕ} [NeZero p] (W:Mat p) (l:Option (ZMod p)):Decidable (invariant W l):=by
 cases l<;>unfold invariant<;>infer_instance
end sQ
end
section
namespace el
open Matrix Quaternion
variable {p:ℕ} [Fact p.Prime]
structure Model (p:ℕ) where
 f:Quaternion (ZMod p)≃+*M2 (ZMod p)
 det (x):(f x).det=normSq x
 trace (x):(f x).trace=2*x.re
 bar (x):f (star x)=(f x).adjugate
 smul (t:ZMod p) (x):f (t•x)=t•f x
def xM (hp:p≠2):Model p:=Classical.choice<| by
 classical
 obtain ⟨a,b,hab,h2⟩:=tV p hp;refine ⟨?_⟩;exact ⟨RingEquiv.ofBijective (os a b hab) (FB a b hab h2),FA a b hab,
  B3 a b hab,DS a b hab,fun t x=>by
   change matrixOf a b (t•x)=t•matrixOf a b x;ext i j;fin_cases i<;>fin_cases j<;>simp [matrixOf]<;>ring⟩
variable (M:Model p)
def residue:Quaternion ℤ→+*M2 (ZMod p):=M.f.toRingHom.comp (red p)
lemma oW (x:Quaternion ℤ):residue M x=0↔red p x=0:=
 M.f.map_eq_zero_iff
lemma Bo (x:Quaternion ℤ):residue M (star x)=(residue M x).adjugate:=by
 change M.f (red p (star x))=_;rw [Bl,M.bar];rfl
lemma s9 (x:Quaternion ℤ):(residue M x).det=(normSq x:ℤ):=
 (M.det _).trans (qi p x).symm
lemma qA {x:Quaternion ℤ} (hx:normSq x=p):residue M x≠0:=by
 intro h;obtain ⟨v,hv⟩:=(qj p x).mp ((oW M x).mp h);have pp:=Fact.out (p:=p.Prime);have hh:=congrArg normSq hv;rw [hx,norm_smul,pow_two,mul_assoc] at hh;have eq:=mul_left_cancel₀ (by exact_mod_cast pp.ne_zero:(p:ℤ)≠0)
  (show (p:ℤ)*1=p*((p:ℤ)*normSq v) by simpa using hh)
 have hd:(p:ℤ)∣1:=⟨_,eq⟩;have OS:p∣1:=by exact_mod_cast hd
 exact pp.not_dvd_one OS
lemma y5 (hp:p≠2) (l:Option (ZMod p)):
  ∃ x:Quaternion ℤ,normSq x=p∧a7 l (residue M x):=by
 let S:={a:Quaternion (ZMod p) | a7 l (M.f a)}
 apply y4 Fact.out hp S
 ·intro a ha b;change a7 l (M.f (a*b));rw [map_mul];exact pb ha _
 ·intro r a ha;change a7 l (M.f (r•a));rw [M.smul];exact FC ha _
 ·intro a ha;rw [←M.det];exact Hj ha
 ·let B:M2 (ZMod p):=vecMulVec (direction l) ![1,0]
  refine ⟨M.f.symm B,?_,?_⟩
  ·change a7 l (M.f (M.f.symm B))
   rw [M.f.apply_symm_apply];cases l<;>intro j<;>fin_cases j<;>simp [B,vecMulVec,direction]
  ·intro h
   have:=congrArg M.f h;rw [M.f.apply_symm_apply,map_zero] at this;cases l with
   | none=>simpa [B,vecMulVec,direction] using congrArg (fun m:M2 (ZMod p)=>m 1 0) this
   | some r=>simpa [B,vecMulVec,direction] using congrArg (fun m:M2 (ZMod p)=>m 0 0) this
lemma dQ (d:ℤ) (hd:d≠0) {x y:Quaternion ℤ} (h:d•x=d•y):x=y:=by
 apply QuaternionAlgebra.ext;all_goals
  first
  | exact mul_left_cancel₀ hd (congrArg (fun x:Quaternion ℤ=>x.re) h)
  | exact mul_left_cancel₀ hd (congrArg (fun x:Quaternion ℤ=>x.imI) h)
  | exact mul_left_cancel₀ hd (congrArg (fun x:Quaternion ℤ=>x.imJ) h)
  | exact mul_left_cancel₀ hd (congrArg (fun x:Quaternion ℤ=>x.imK) h)
lemma lb {q w:Quaternion ℤ} (hq:normSq q=p) {l:Option (ZMod p)}
  (hl:a7 l (residue M q)) (hw:a7 l (residue M w)):
  ∃ x,w=q*x:=by
 have hz:=(xh (qA M hq) hl (residue M w)).mpr hw
 rw [←Bo,←map_mul,oW] at hz
 obtain ⟨x,hx⟩:=(qj p _).mp hz
 refine ⟨x,?_⟩
 apply dQ (p:ℤ) (by exact_mod_cast (Fact.out:p.Prime).ne_zero)
 have he:=congrArg (q*·) hx
 simpa only [←mul_assoc,self_mul_star,hq,coe_mul_eq_smul,Algebra.mul_smul_comm] using he
lemma zS {q w:Quaternion ℤ} (hq:normSq q=p) (hw:normSq w=p)
  {l:Option (ZMod p)} (hl:a7 l (residue M q)):
  a7 l (residue M w)↔∃ u:Quaternion ℤ,normSq u=1∧w=q*u:=by
 constructor
 ·intro hh
  obtain ⟨u,hu⟩:=lb M hq hl hh;have h:=hw;rw [hu,map_mul,hq] at h;refine ⟨u,?_,hu⟩;apply mul_left_cancel₀ (by exact_mod_cast (Fact.out:p.Prime).ne_zero:(p:ℤ)≠0);simpa using h
 ·rintro ⟨u,_,rfl⟩;rw [map_mul];exact pb hl _
end el
end
section
namespace el
open Finset Quaternion
variable {p:ℕ} [Fact p.Prime] (M:Model p)
lemma ua {q:c7} (hq:normSq q=p):∃! l,a7 l (residue M q):=by
 apply line_unique _ (qA M hq);rw [s9,hq];simp
def qV (q:c7):Option (ZMod p):=
 if h:normSq q=p then (ua M h).exists.choose else none
lemma class_eq_iff {q:c7} (hq:normSq q=p) (l:Option (ZMod p)):
  qV M q=l↔a7 l (residue M q):=by
 rw [qV,dif_pos hq]
 have h:=(ua M hq).exists.choose_spec
 constructor
 ·rintro rfl
  exact h
 ·exact fun h' =>(ua M hq).unique h h'
lemma gH:(eP 1).card=8:=by decide
lemma i6 (hp:p≠2) (l:Option (ZMod p)):
  ((eP p).filter (fun q=>qV M q=l)).card=8:=by
 classical
 obtain ⟨q,hq,hl⟩:=y5 M hp l
 rw [←gH]
 symm
 apply card_nbij (fun u=>q*u)
 ·intro u hu
  have lz:=aC.mp hu;have Pe:normSq (q*u)=p:=by rw [map_mul,hq,lz];simp
  refine mem_filter.mpr ⟨aC.mpr Pe,(class_eq_iff M Pe l).mpr ?_⟩;rw [map_mul];exact pb hl _
 ·intro u hu v hv h
  apply dQ (p:ℤ) (by exact_mod_cast (Fact.out:p.Prime).ne_zero);have he:=congrArg (star q* ·) h;simpa only [←mul_assoc,star_mul_self,hq,coe_mul_eq_smul] using he
 ·intro w hw
  obtain ⟨hn,he⟩:=mem_filter.mp hw;have Av:=aC.mp hn;obtain ⟨u,hu,hw⟩:=(zS M hq Av hl).mp ((class_eq_iff M Av l).mp he);exact ⟨u,aC.mpr hu,hw.symm⟩
lemma y6 (hp:p≠2) (L:Finset (Option (ZMod p))):
  ((eP p).filter (fun q=>qV M q∈L)).card=8*L.card:=by
 classical
 have h:=Finset.sum_fiberwise_eq_sum_filter (eP p) L (qV M) (fun _=>(1:ℕ))
 simp only [sum_const,nsmul_eq_mul,mul_one] at h
 simpa [i6 M hp,mul_comm] using h.symm
end el
end
section
namespace el
open Finset Quaternion
open scoped Classical
section
lemma xj {q u v:c7} (hq:normSq q≠0) (h:q*u=q*v):u=v:=by
 apply dQ (normSq q) hq;have he:=congrArg (star q* ·) h;simpa only [←mul_assoc,star_mul_self,coe_mul_eq_smul] using he
lemma r9 {α:Type*} [DecidableEq α] (D:Finset α) (q:α→c7) {d:ℕ}
  (hd:d≠0) (hq:∀ a∈D,normSq (q a)=d) (n:ℕ):
  D.card*(eP n).card=∑ w∈eP (d*n),
   (D.filter (fun a=>∃ u:c7,w=q a*u)).card:=by
 classical
 let S:=D×ˢ eP n
 let f (a:α×c7):=q a.1*a.2
 have h:(S:Set _).MapsTo f (eP (d*n)):=by
  rintro ⟨a,u⟩ h;obtain ⟨ha,hu⟩:=mem_product.mp h;exact aC.mpr (by simp [f,hq a ha,aC.mp hu])
 rw [←card_product,card_eq_sum_card_fiberwise h]
 apply sum_congr rfl
 intro w hw
 apply card_nbij Prod.fst
 ·rintro ⟨a,u⟩ h
  obtain ⟨hu,hf⟩:=mem_filter.mp h;exact mem_filter.mpr ⟨(mem_product.mp hu).1,u,hf.symm⟩
 ·rintro ⟨a,u⟩ hu ⟨b,v⟩ hv he
  change a=b at he;subst b;obtain ⟨U0,B4⟩:=mem_filter.mp hu;have ha:=(mem_product.mp U0).1;exact Prod.ext rfl (xj (by rw [hq a ha];exact_mod_cast hd) (B4.trans (mem_filter.mp hv).2.symm))
 ·intro a ha
  obtain ⟨KH,u,rfl⟩:=mem_filter.mp ha;have B4:=aC.mp hw;rw [map_mul,hq a KH,Nat.cast_mul] at B4;have hu:=mul_left_cancel₀ (by exact_mod_cast hd:(d:ℤ)≠0) B4;exact ⟨(a,u),mem_filter.mpr ⟨mem_product.mpr ⟨KH,aC.mpr hu⟩,rfl⟩,rfl⟩
lemma cK {p:ℕ} [Fact p.Prime] (hp:p≠2):(eP p).card=8*(p+1):=by
 simpa using y6 (xM hp) hp univ
lemma xk {p:ℕ} [Fact p.Prime] (hp:p≠2) (n:ℕ) (w:c7)
  (hw:w∈eP (p*n)):
  ((eP p).filter (fun q=>∃ u:c7,w=q*u)).card=
   if red p w=0 then 8*(p+1) else 8:=by
 classical
 let M:=xM hp
 have Rz:(residue M w).det=0:=by
  rw [s9,aC.mp hw];simp
 split_ifs with h
 ·have LL:=(oW M w).mpr h
  have Cv:∀ q∈eP p,∃ u:c7,w=q*u:=by
   intro q hq;have ze:=aC.mp hq;apply lb M ze ((class_eq_iff M ze _).mp rfl);rw [LL];cases qV M q<;>simp [a7]
  simpa [filter_eq_self.mpr Cv] using cK hp
 ·obtain ⟨l,hl,hu⟩:=line_unique _ (fun he=>h ((oW M w).mp he)) Rz
  rw [←i6 M hp l];congr 1;apply filter_congr;intro q hq;have ze:=aC.mp hq;constructor
  ·rintro ⟨u,rfl⟩
   apply hu;rw [map_mul];exact pb ((class_eq_iff M ze _).mp rfl) _
  ·intro iI
   exact lb M ze ((class_eq_iff M ze l).mp iI) hl
lemma l6 {p:ℕ} (hp:p≠0) (n:ℕ):
  ((eP (p*n)).filter (fun w=>red p w=0)).card=
   if p∣n then (eP (n/p)).card else 0:=by
 classical
 split_ifs with h
 ·symm
  apply card_nbij (fun u=>(p:ℤ)•u)
  ·intro u hu
   apply mem_filter.mpr ⟨aC.mpr ?_,by rw [tW];simp⟩;rw [norm_smul,aC.mp hu,pow_two,mul_assoc,←Nat.cast_mul,Nat.mul_div_cancel' h];simp
  ·intro u _ v _ s4
   exact dQ p (by exact_mod_cast hp) s4
  ·intro w hw
   obtain ⟨hn,Hk⟩:=mem_filter.mp hw;obtain ⟨u,rfl⟩:=(qj p w).mp Hk;refine ⟨u,aC.mpr ?_,rfl⟩;have hh:=aC.mp hn;rw [norm_smul,Nat.cast_mul,←Nat.mul_div_cancel' h] at hh;simp only [Nat.cast_mul] at hh;apply mul_left_cancel₀ (pow_ne_zero 2 (by exact_mod_cast hp:(p:ℤ)≠0));simpa [pow_two,mul_assoc] using hh
 ·apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr;intro w hw;obtain ⟨hn,Hk⟩:=mem_filter.mp hw;obtain ⟨u,rfl⟩:=(qj p w).mp Hk;have hh:=aC.mp hn;rw [norm_smul,pow_two,mul_assoc,Nat.cast_mul] at hh;have e:=mul_left_cancel₀ (by exact_mod_cast hp:(p:ℤ)≠0) hh;exact h (by exact_mod_cast (show (p:ℤ)∣(n:ℤ) from ⟨_,e.symm⟩))
lemma i7 {p:ℕ} [Fact p.Prime] (hp:p≠2) (n:ℕ):
  (p+1)*(eP n).card=(eP (p*n)).card+
   (if p∣n then p*(eP (n/p)).card else 0):=by
 classical
 have h:=r9 (eP p) id (Fact.out:p.Prime).ne_zero (fun q hq=>aC.mp hq) n
 change _=∑ w∈eP (p*n),((eP p).filter (fun q=>∃ u:c7,w=q*u)).card at h
 rw [sum_congr rfl (xk hp n),cK hp] at h
 have split (w:c7):(if red p w=0 then 8*(p+1) else 8)=8+(if red p w=0 then 8*p else 0):=by
  split_ifs<;>omega
 simp_rw [split] at h
 rw [sum_add_distrib,←sum_filter,sum_const,sum_const,l6 (Fact.out:p.Prime).ne_zero] at h
 simp only [nsmul_eq_mul] at h
 split_ifs at h ⊢<;>nlinarith
end
end el
end
namespace el
lemma l7 {p:ℕ} (hp:p.Prime) (kj:2<p):
  Fintype.card ↥(eP (p^2))=8*(1+p+p^2):=by
 letI:Fact p.Prime:=⟨hp⟩
 have DQ:p≠2:=by omega
 have h:=i7 DQ p
 rw [cK DQ,if_pos (dvd_refl p),Nat.div_self hp.pos,
  gH,<-pow_two] at h
 rw [Fintype.card_coe]
 nlinarith
end el
end
section
namespace OMA.aB
open Finset
def e7 (k:ℕ) (θ:Fin 4->ℝ):ℝ:=
 sInf (Set.range fun z:Fin 4->ℤ=>Real.sqrt (∑ i,(θ i-(z i:ℝ)/k)^2))
lemma o3 (k:ℕ) (θ:Fin 4->ℝ):0≤e7 k θ:=
 le_csInf (Set.range_nonempty _) (fun _ ⟨_,h⟩=>h▸Real.sqrt_nonneg _)
lemma gJ {k q:ℕ} (hk:0<k) (hq:0<q) (hdiv:k∣q)
  {R:ℝ} {θ:Fin 4->ℝ} (Ha:∀ z:Fin 4->ℤ,R^2≤∑ i,(θ i-(z i:ℝ)/q)^2):
  R≤e7 k θ:=by
 apply le_csInf (Set.range_nonempty _)
 rintro _ ⟨z,rfl⟩
 obtain ⟨m,hm⟩:=hdiv
 have W5:(k:ℝ)≠0:=by exact_mod_cast hk.ne'
 have iI:(q:ℝ)≠0:=by exact_mod_cast hq.ne'
 have Ca:(q:ℝ)=(k:ℝ)*m:=by exact_mod_cast hm
 have same (i:Fin 4):(((z i*(m:ℤ):ℤ):ℝ)/q)=(z i:ℝ)/k:=by
  push_cast;field_simp;rw [Ca];ring
 have H:=Ha (fun i=>z i*(m:ℤ))
 simp_rw [same] at H
 exact Real.le_sqrt_of_sq_le H
def decay (p:ℕ) (r:ℝ):ℝ:=(1+(p:ℝ)*r)^(-(3/2:ℝ))
end OMA.aB
end
section
namespace OMA.aB
open Finset
open scoped BigOperators
abbrev kG (p:ℕ):=↥(el.eP (p^2))
def coordinates (z:Quaternion ℤ):Fin 4->ℤ:= ![z.re,z.imI,z.imJ,z.imK]
def u9 (p:ℕ) (θ:Fin 4->ℝ) (z:kG p):ℝ:=
 2*Real.pi*∑ i,(coordinates z.val i:ℝ)*θ i
def i8 (p:ℕ) (θ:Fin 4->ℝ):ℝ:=
 (1/(Fintype.card (kG p):ℝ))*∑ z,Real.cos (u9 p θ z)
def o4 (p:ℕ) (θ:Fin 4->ℝ):ℂ:=
 ∑ z,Complex.exp (((u9 p θ z:ℝ):ℂ)*Complex.I)
end OMA.aB
end
section
namespace OMA.aB
open Finset Filter
open scoped Topology
def se (M:ℕ->(Fin 4->ℝ)->ℝ):Prop:=
 ∀ e:ℝ,0<e->∃ (q:ℕ) (C:ℝ),0<q∧0<C∧
  ∃ P:ℕ,∀ p:ℕ,P≤p->p.Prime->2<p->∀ θ:Fin 4->ℝ,
   (∀ z:Fin 4->ℤ,(C/p)^2≤∑ i,(θ i-(z i:ℝ)/q)^2)-> |M p θ| ≤e
end OMA.aB
end
section
end
section
namespace OMA.aB
def nq (N:ℕ) (θ:Fin 4->ℝ):ℂ:=
 ∑ z:↥(el.eP N),Complex.exp
  (((2*Real.pi*∑ i,(coordinates z.val i:ℝ)*θ i:ℝ):ℂ)*Complex.I)
end OMA.aB
end
section
namespace OMA.ah
open Finset
open OMA.aB
def box (N:ℕ):Finset ℤ:=Icc (-(N:ℤ)) (N:ℤ)
def nL (N:ℕ):Finset (Fin 4->↥(box N)):=
 univ.filter (fun x=>∑ i,(x i).val^2=(N:ℤ))
lemma sg {N:ℕ} (z:↥(el.eP N)) (i:Fin 4):
  coordinates z.val i∈box N:=by
 have h:=z.property
 simp only [el.eP,mem_filter,mem_map_equiv,mem_product] at h
 obtain ⟨h0,h1,h2,h3⟩:=h.1
 fin_cases i
 ·exact h0
 ·exact h1
 ·exact h2
 ·exact h3
lemma y7 (z:Quaternion ℤ):
  ∑ i,(coordinates z i)^2=Quaternion.normSq z:=by
 rw [Quaternion.normSq_def']
 simp [Fin.sum_univ_succ,coordinates]
 ring
def qI (N:ℕ):↥(el.eP N)≃↥(nL N) where
 toFun z:=⟨fun i=>⟨coordinates z.val i,sg z i⟩,by
  apply mem_filter.mpr
  exact ⟨mem_univ _,(y7 z.val).trans (el.aC.mp z.property)⟩⟩
 invFun x:=⟨⟨(x.val 0).val,(x.val 1).val,(x.val 2).val,(x.val 3).val⟩,by
  apply el.aC.mpr
  apply (el.normSq_mk _ _ _ _).trans
  have h:=(mem_filter.mp x.property).2
  simpa [Fin.sum_univ_succ,add_assoc] using h⟩
 left_inv z:=by rfl
 right_inv x:=by
  apply Subtype.ext;funext i;apply Subtype.ext;fin_cases i<;>rfl
lemma gY (N:ℕ) (θ:Fin 4->ℝ):
  (∑ x∈nL N,Complex.exp (((2*Real.pi*∑ i,((x i).val:ℝ)*θ i:ℝ):ℂ)*Complex.I))=
   OMA.aB.nq N θ:=by
 let f (x:Fin 4->↥(box N)):=Complex.exp (((2*Real.pi*∑ i,((x i).val:ℝ)*θ i:ℝ):ℂ)*Complex.I)
 symm
 calc
  _=∑ z:↥(el.eP N),f ((qI N z).val):=rfl
  _=∑ x:↥(nL N),f x.val:=(qI N).sum_comp (fun x=>f x.val)
  _=_:=Finset.sum_coe_sort (nL N) f
end OMA.ah
end
section
namespace OMA.ah
open Finset AddCircle MeasureTheory
def bP (θ:ℝ) (k:ℤ):ℂ:=
 Complex.exp (((2*Real.pi*((k:ℝ)*θ):ℝ):ℂ)*Complex.I)
def pe (N:ℕ) (c:ℂ) (θ:ℝ) (α:UnitAddCircle):ℂ:=
 pa (fun k:↥(box N)=>k.val^2)
  (fun k=>Complex.exp (c*(k.val:ℂ)^2)*bP θ k.val) α
lemma pg (N:ℕ) (θ:Fin 4->ℝ) (x:Fin 4->↥(box N)):
  ∏ i,bP (θ i) (x i).val=
   Complex.exp (((2*Real.pi*∑ i,((x i).val:ℝ)*θ i:ℝ):ℂ)*Complex.I):=by
 unfold bP
 rw [← Complex.exp_sum,<-Finset.sum_mul,<-Complex.ofReal_sum,<-Finset.mul_sum]
lemma tX {N:ℕ} (c:ℂ) {x:Fin 4->↥(box N)} (hx:x∈nL N):
  ∏ i,Complex.exp (c*((x i).val:ℂ)^2)=Complex.exp (c*(N:ℂ)):=by
 have deg:∑ i,(x i).val^2=(N:ℤ):=(mem_filter.mp hx).2
 have RA:∑ i,((x i).val:ℂ)^2=(N:ℂ):=by exact_mod_cast deg
 rw [← Complex.exp_sum,<-Finset.mul_sum,RA]
lemma ld (N:ℕ) (c:ℂ) (θ:Fin 4->ℝ):
  fourierCoeff (fun α:UnitAddCircle=>∏ i,pe N c (θ i) α) (N:ℤ)=
   Complex.exp (c*(N:ℂ))*OMA.aB.nq N θ:=by
 classical
 unfold pe
 rw [c0]
 rw [← gY,Finset.mul_sum]
 change ∑ x∈nL N,_=_
 apply sum_congr rfl
 intro x hx
 rw [prod_mul_distrib,tX c hx,pg]
end OMA.ah
end
section
namespace OMA.ah
def kl (ρ:ℝ) (n:ℤ):ℝ:=Real.exp (-ρ*(n:ℝ)^2)
lemma e6 (ρ:ℝ) (n:ℤ):0≤kl ρ n:=
 (Real.exp_pos _).le
lemma kR (ρ:ℝ) (k1:0<ρ):Summable (kl ρ):=by
 have hs:=summable_pow_mul_jacobiTheta₂_term_bound 0 (T:=ρ/Real.pi) (div_pos k1 Real.pi_pos) 0;apply hs.congr;intro n;simp only [pow_zero,one_mul,mul_zero,zero_mul,sub_zero,kl];congr 1;field_simp<;>ring
def zl (I:Type*):(Fin 4->I)≃(((I×I)×I)×I) where
 toFun x:=(((x 0,x 1),x 2),x 3)
 invFun z:= ![z.1.1.1,z.1.1.2,z.1.2,z.2]
 left_inv x:=by funext i;fin_cases i<;>rfl
 right_inv _:=rfl
lemma ot (ρ:ℝ) (k1:0<ρ):
  Summable (fun x:Fin 4->ℤ=>∏ i,kl ρ (x i)):=by
 let g:=kl ρ
 have h:=kR ρ k1
 have h₂ :=h.mul_of_nonneg h (e6 ρ) (e6 ρ)
 have h₃ :=h₂.mul_of_nonneg h (fun z=>mul_nonneg (e6 ρ _) (e6 ρ _))
  (e6 ρ)
 have RB:=h₃.mul_of_nonneg h (fun z=>mul_nonneg (mul_nonneg (e6 ρ _)
  (e6 ρ _)) (e6 ρ _)) (e6 ρ)
 exact (RB.comp_injective (zl ℤ).injective).congr
  (fun x=>(Fin.prod_univ_four (fun i=>g (x i))).symm)
lemma l8 (w:Fin 4->ℤ->ℂ) (hw:∀ i,Summable (fun k=>‖w i k‖)):
  (∏ i,(∑' k,w i k))=∑' x:Fin 4->ℤ,∏ i,w i (x i):=by
 let f₂ (z:ℤ×ℤ):=w 0 z.1*w 1 z.2
 let f₃ (z:(ℤ×ℤ)×ℤ):=f₂ z.1*w 2 z.2
 let f₄ (z:((ℤ×ℤ)×ℤ)×ℤ):=f₃ z.1*w 3 z.2
 have h₂ :Summable (fun z=>‖f₂ z‖):=(hw 0).mul_norm (hw 1)
 have h₃ :Summable (fun z=>‖f₃ z‖):=h₂.mul_norm (hw 2)
 have e₂ :(∑' n,w 0 n)*(∑' n,w 1 n)=∑' z,f₂ z:=tsum_mul_tsum_of_summable_norm (hw 0) (hw 1)
 have e₃ :(∑' z,f₂ z)*(∑' n,w 2 n)=∑' z,f₃ z:=tsum_mul_tsum_of_summable_norm h₂ (hw 2)
 have RD:(∑' z,f₃ z)*(∑' n,w 3 n)=∑' z,f₄ z:=tsum_mul_tsum_of_summable_norm h₃ (hw 3)
 rw [Fin.prod_univ_four,e₂,e₃,RD,← (zl ℤ).tsum_eq f₄]
 exact tsum_congr (fun x=>(Fin.prod_univ_four (fun i=>w i (x i))).symm)
end OMA.ah
end
section
namespace OMA.ah
open AddCircle MeasureTheory
lemma jw {I:Type*} [Countable I] (k:I->ℤ) (w:I->ℂ)
  (hw:Summable (fun x=>‖w x‖)) (N:ℤ):
  fourierCoeff (fun α:UnitAddCircle=>∑' x:I,w x*fourier (k x) α) N=
   ∑' x:I,if k x=N then w x else 0:=by
 let F (x:I) (α:UnitAddCircle):=fourier (-N) α*(w x*fourier (k x) α)
 have vl (x:I):Integrable (F x) haarAddCircle:=
  ((fourier (-N)).continuous.mul (continuous_const.mul (fourier (k x)).continuous)).integrable_of_hasCompactSupport
   (HasCompactSupport.of_compactSpace _)
 have Om (x:I):∫ α:UnitAddCircle,‖F x α‖ ∂haarAddCircle=‖w x‖:=by
  simp [F,norm_mul,fourier_apply,Circle.norm_coe]
 have Hl:Summable (fun x:I=>∫ α:UnitAddCircle,‖F x α‖ ∂haarAddCircle):=by
  simpa only [Om] using hw
 have each (x:I):(∫ α:UnitAddCircle,F x α ∂haarAddCircle)=if k x=N then w x else 0:=by
  change fourierCoeff (fun α:UnitAddCircle=>w x*fourier (k x) α) N=_;rw [fourierCoeff.const_mul,fourierCoeff_fourier];by_cases h:k x=N<;>simp [h]
 unfold fourierCoeff
 simp only [smul_eq_mul,<-tsum_mul_left]
 change (∫ α:UnitAddCircle,∑' x:I,F x α ∂haarAddCircle)=_
 rw [← integral_tsum_of_summable_integral_norm vl Hl]
 simp only [each]
end OMA.ah
end
section
namespace OMA.ah
open Finset
def energy (x:Fin 4->ℤ):ℤ:=∑ i,(x i)^2
def unbox {N:ℕ} (v:Fin 4->↥(box N)):Fin 4->ℤ:=fun i=>(v i).val
lemma v7 (N:ℕ):Function.Injective (@unbox N):=by
 intro x y eq;funext i;exact Subtype.ext (congrFun eq i)
lemma wh (N:ℕ) (x:Fin 4->ℤ):
  energy x=(N:ℤ)↔x∈(nL N).image unbox:=by
 classical
 constructor
 ·intro hx
  let z:Quaternion ℤ:=⟨x 0,x 1,x 2,x 3⟩;have hz:z∈el.eP N:=by
   apply el.aC.mpr;rw [el.normSq_mk];simpa [energy,Fin.sum_univ_succ,add_assoc] using hx
  let v:=qI N ⟨z,hz⟩;refine mem_image.mpr ⟨v.val,v.property,?_⟩;funext i;fin_cases i<;>rfl
 ·rintro hx
  obtain ⟨y,hy,rfl⟩:=mem_image.mp hx;exact (mem_filter.mp hy).2
lemma DW (N:ℕ) (a:(Fin 4->ℤ)->ℂ):
  (∑' x:Fin 4->ℤ,if energy x=(N:ℤ) then a x else 0)=∑ y∈nL N,a (unbox y):=by
 classical
 let S:=(nL N).image unbox
 rw [tsum_eq_sum (s:=S) (fun x hx=>if_neg (fun he=>hx ((wh N x).mp he)))]
 calc
  _=∑ x∈S,a x:=sum_congr rfl (fun x hx=>if_pos ((wh N x).mpr hx))
  _=_:=sum_image (fun _ _ _ _ h=>v7 N h)
end OMA.ah
end
section
namespace OMA.ah
open Finset AddCircle MeasureTheory
def aR (ρ θ:ℝ) (k:ℤ):ℂ:=
 (kl ρ k:ℂ)*bP θ k
def kA (ρ θ:ℝ) (α:UnitAddCircle):ℂ:=
 ∑' k:ℤ,aR ρ θ k*fourier (k^2) α
lemma dO (ρ θ:ℝ) (k:ℤ):
  ‖aR ρ θ k‖=kl ρ k:=by
 simp [aR,bP,Complex.norm_exp,Complex.mul_re,e6]
lemma nO (ρ θ:ℝ) (k:ℤ) (α:UnitAddCircle):
  ‖aR ρ θ k*fourier (k^2) α‖=kl ρ k:=by
 rw [norm_mul,dO,fourier_apply,Circle.norm_coe,mul_one]
lemma tY (ρ θ:ℝ) (k:ℤ):aR ρ θ k=
  Complex.exp (-(ρ:ℂ)*(k:ℂ)^2)*bP θ k:=by
 simp [aR,kl,Complex.ofReal_exp]
lemma d9 (N:ℕ) (ρ:ℝ) (k1:0<ρ) (θ:Fin 4->ℝ):
  fourierCoeff (fun α:UnitAddCircle=>∏ i,kA ρ (θ i) α) (N:ℤ)=
   Complex.exp (-(ρ:ℂ)*(N:ℂ))*OMA.aB.nq N θ:=by
 classical
 let A (x:Fin 4->ℤ):=∏ i,aR ρ (θ i) (x i)
 have hA:Summable (fun x:Fin 4->ℤ=>‖A x‖):=by
  simpa only [A,norm_prod,dO] using ot ρ k1
 have expand:(fun α:UnitAddCircle=>∏ i,kA ρ (θ i) α)=
   fun α:UnitAddCircle=>∑' x:Fin 4->ℤ,A x*fourier (energy x) α:=by
  funext α
  unfold kA
  rw [l8 _ (fun i=>by simpa only [nO] using kR ρ k1)]
  apply tsum_congr
  intro x
  rw [prod_mul_distrib]
  congr 1
  simp only [energy,Fin.prod_univ_four,Fin.sum_univ_four,fourier_add]
 rw [expand,jw _ _ hA,DW]
 rw [← ld N (-(ρ:ℂ)) θ]
 unfold pe
 rw [c0]
 change ∑ y∈nL N,A (unbox y)=∑ y∈nL N,_
 apply sum_congr rfl
 intro y _
 simp only [A,unbox,tY]
end OMA.ah
end
section
namespace OMA.aI
open OMA.ah OMA.aB AddCircle MeasureTheory Finset
open scoped Interval
def kP (p:ℕ) (θ:Fin 4->ℝ) (x:ℝ):ℂ:=
 fourier (-((p^2:ℕ):ℤ)) (x:UnitAddCircle)*
  ∏ i:Fin 4,kA (1/(p:ℝ)^2) (θ i) (x:UnitAddCircle)
lemma ub (ρ θ:ℝ) (k1:0<ρ):
  Continuous (kA ρ θ):=
 continuous_tsum (fun k=>continuous_const.mul (map_continuous (fourier (k^2))))
  (kR ρ k1) (fun k x=>(nO ρ θ k x).le)
lemma qT {p:ℕ} (hp:0<p) (θ:Fin 4->ℝ):
  Continuous (kP p θ):=by
 have hc:=AddCircle.continuous_mk' (1:ℝ)
 apply ((map_continuous (fourier (-((p^2:ℕ):ℤ)))).comp hc).mul
 apply continuous_finsetProd
 intro i _
 exact (ub _ _ (by positivity)).comp hc
lemma uf (p:ℕ) (θ:Fin 4->ℝ):
  Function.Periodic (kP p θ) 1:=by
 intro x
 simp only [kP,AddCircle.coe_add_period]
lemma oX {p:ℕ} (hp:0<p) (θ:Fin 4->ℝ):
  (∫ x in (0:ℝ)..1,kP p θ x)=
   Complex.exp (-1)*nq (p^2) θ:=by
 have h:=d9 (p^2) (1/(p:ℝ)^2) (by positivity) θ
 rw [fourierCoeff_eq_intervalIntegral _ _ 0] at h
 have hc:-(((1/(p:ℝ)^2:ℝ):ℂ))*((p^2:ℕ):ℂ)=-1:=by
  have hn:(p:ℂ)≠0:=by exact_mod_cast hp.ne'
  push_cast;field_simp
 rw [hc] at h
 simpa only [kP,zero_add,div_one,one_smul,smul_eq_mul] using h
end OMA.aI
end
section
namespace OMA.ah
open Finset AddCircle
lemma ph (q:ℕ) [NeZero q] (f:ℤ->ℂ) (hf:Summable f):
  (∑' n:ℤ,f n)=∑ r:Fin q,∑' m:ℤ,f ((r.val:ℤ)+(q:ℤ)*m):=by
 let e:ℤ≃Fin q×ℤ:=(Int.divModEquiv q).trans (Equiv.prodComm _ _)
 let g:=fun p:Fin q×ℤ=>f (e.symm p)
 have hg:Summable g:=e.symm.summable_iff.mpr hf
 calc
  _=∑' p,g p:=(e.symm.tsum_eq f).symm
  _=_:=by
   rw [hg.tsum_prod,tsum_fintype];apply sum_congr rfl;intro r _;apply tsum_congr;intro m;change f (m*(q:ℤ)+(r.val:ℤ))=_;congr 1;ring
def eB (ρ β:ℝ):ℂ:=(ρ:ℂ)/Real.pi-2*(β:ℂ)*Complex.I
lemma nc {ρ:ℝ} (k1:0<ρ) (β:ℝ):0<(eB ρ β).re:=by
 simpa [eB,←Complex.ofReal_div,Complex.mul_re] using div_pos k1 Real.pi_pos
def gk (t:ℂ) (θ:ℝ) (k:ℤ):ℂ:=
 Complex.exp (-(Real.pi:ℂ)*t*(k:ℂ)^2+2*Real.pi*Complex.I*(θ:ℂ)*(k:ℂ))
lemma zT (q:ℕ) [NeZero q] (a k:ℤ) (ρ θ β:ℝ):
  aR ρ θ k*fourier (k^2) ((((a:ℝ)/q+β:ℝ)):UnitAddCircle)=
   ZMod.stdAddChar ((a*k^2:ℤ):ZMod q)*gk (eB ρ β) θ k:=by
 rw [aR,kl,bP,Complex.ofReal_exp,
  fourier_coe_apply,ZMod.stdAddChar_coe,gk,←Complex.exp_add,←Complex.exp_add,←Complex.exp_add]
 congr 1
 push_cast
 have hq:(q:ℂ)≠0:=by exact_mod_cast (NeZero.ne q)
 have hπ:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
 unfold eB
 field_simp
 ring
lemma lf (q:ℕ) [NeZero q] (a:ℤ) (ρ θ β:ℝ) (k1:0<ρ):
  kA ρ θ ((((a:ℝ)/q+β:ℝ)):UnitAddCircle)=
   ∑ r:Fin q,ZMod.stdAddChar ((a*(r.val:ℤ)^2:ℤ):ZMod q)*
    (∑' m:ℤ,gk (eB ρ β) θ ((r.val:ℤ)+(q:ℤ)*m)):=by
 let α:UnitAddCircle:=(((a:ℝ)/q+β:ℝ):UnitAddCircle)
 let f (k:ℤ):=aR ρ θ k*fourier (k^2) α
 have hf:Summable f:=Summable.of_norm (by simpa only [f,nO] using kR ρ k1)
 rw [kA,ph q f hf]
 apply sum_congr rfl
 intro r _
 rw [← tsum_mul_left]
 apply tsum_congr
 intro m
 dsimp only [f,α]
 rw [zT]
 push_cast
 simp
end OMA.ah
end
section
namespace OMA.ah
open Complex
lemma zU (P t q r θ k:ℂ) (hq:q≠0) (ht:t≠0):
  (-P*t*r^2+2*P*I*θ*r)+(-P/(q^2*t)*(k+I*(I*q*θ-q*r*t))^2)=
   2*P*I*k*r/q+-P/t*(k/q-θ)^2:=by
 have shift:k+I*(I*q*θ-q*r*t)=k-q*θ-I*q*r*t:=by
  rw [mul_sub];simp only [← mul_assoc,I_mul_I];ring
 rw [shift]
 field_simp
 ring_nf
 simp [I_sq]<;>ring
lemma v8 (q:ℕ) (hq:0<q) (r:ℤ) (θ:ℝ) (t:ℂ) (ht:0<t.re):
  (∑' m:ℤ,exp (-(Real.pi:ℂ)*t*((r:ℂ)+(q:ℂ)*(m:ℂ))^2
   +2*(Real.pi:ℂ)*I*(θ:ℂ)*((r:ℂ)+(q:ℂ)*(m:ℂ))))=
   1/((q:ℂ)^2*t)^(1/2:ℂ)*∑' k:ℤ,
    exp (2*(Real.pi:ℂ)*I*(k:ℂ)*(r:ℂ)/(q:ℂ))*
    exp (-(Real.pi:ℂ)/t*((k:ℂ)/(q:ℂ)-(θ:ℂ))^2):=by
 let A:=(q:ℂ)^2*t
 let B:=I*(q:ℂ)*(θ:ℂ)-(q:ℂ)*(r:ℂ)*t
 let c:=-(Real.pi:ℂ)*t*(r:ℂ)^2+2*(Real.pi:ℂ)*I*(θ:ℂ)*(r:ℂ)
 have iI:(q:ℂ)≠0:=by exact_mod_cast hq.ne'
 have rJ:t≠0:=by rintro rfl;simpa using ht
 have hA:0<A.re:=by
  have ar:A.re=(q:ℝ)^2*t.re:=by simp [A,pow_two,mul_re,mul_im]
  rw [ar];positivity
 let F (m:ℤ):=exp (-(Real.pi:ℂ)*A*m^2+2*(Real.pi:ℂ)*B*m)
 let G (k:ℤ):=exp (-(Real.pi:ℂ)/A*(k+I*B)^2)
 have ps:(∑' m,F m)=1/A^(1/2:ℂ)*(∑' k,G k):=Complex.tsum_exp_neg_quadratic hA B
 calc
  _=exp c*(∑' m,F m):=by
   rw [← tsum_mul_left];apply tsum_congr;intro m;dsimp only [F];rw [← Complex.exp_add];congr 1;dsimp [c,A,B];ring
  _=(1/A^(1/2:ℂ))*(exp c*(∑' k,G k)):=by rw [ps];ring
  _=_:=by
   congr 1;rw [← tsum_mul_left];apply tsum_congr;intro k;dsimp only [G];simp only [← Complex.exp_add];exact congrArg Complex.exp (zU _ _ _ _ _ _ iI rJ)
end OMA.ah
end
section
namespace OMA.ah
open Finset
def aK (q:ℕ) (t:ℂ) (θ:ℝ) (k:ℤ):ℂ:=
 Complex.exp (-(Real.pi:ℂ)/t*((k:ℂ)/(q:ℂ)-(θ:ℂ))^2)
def e3 (q:ℕ) (t:ℂ):ℂ:=1/((q:ℂ)^2*t)^(1/2:ℂ)
lemma fE (q:ℕ) [NeZero q] (a:ℤ) (ρ θ β:ℝ) (k1:0<ρ):
  kA ρ θ ((((a:ℝ)/q+β:ℝ)):UnitAddCircle)=
   e3 q (eB ρ β)*∑ r:Fin q,∑' k:ℤ,
    ZMod.stdAddChar ((a*(r.val:ℤ)^2+k*r.val:ℤ):ZMod q)*aK q (eB ρ β) θ k:=by
 let t:=eB ρ β
 have hq:0<q:=Nat.pos_of_ne_zero (NeZero.ne q)
 have ht:0<t.re:=nc k1 β
 rw [lf q a ρ θ β k1,mul_sum]
 apply sum_congr rfl
 intro r _
 have single:=v8 q hq (r.val:ℤ) θ t ht
 have FE (k:ℤ):ZMod.stdAddChar ((k*(r.val:ℤ):ℤ):ZMod q)=
   Complex.exp (2*(Real.pi:ℂ)*Complex.I*(k:ℂ)*(r.val:ℂ)/(q:ℂ)):=by
  rw [ZMod.stdAddChar_coe]
  push_cast
  ring_nf
 have qw:(∑' m:ℤ,gk t θ ((r.val:ℤ)+(q:ℤ)*m))=
   e3 q t *∑' k:ℤ,ZMod.stdAddChar ((k*(r.val:ℤ):ℤ):ZMod q)*aK q t θ k:=by
  simp_rw [FE]
  simpa only [gk,e3,aK,
   Int.cast_add,Int.cast_mul,Int.cast_natCast,mul_assoc] using single
 change _*(∑' m:ℤ,gk t θ _)=e3 q t*_
 rw [qw,mul_left_comm]
 congr 1
 rw [← tsum_mul_left]
 apply tsum_congr
 intro k
 rw [Int.cast_add,AddChar.map_add_eq_mul,mul_assoc]
end OMA.ah
end
section
namespace OMA.ah
open Complex
lemma jI (q:ℕ) (t:ℂ) (θ:ℝ) (k:ℤ):
  ‖aK q t θ k‖=Real.exp (-(Real.pi*t⁻¹.re)*((k:ℝ)/(q:ℝ)-θ)^2):=by
 rw [aK,Complex.norm_exp]
 congr 1
 have eq:((k:ℂ)/(q:ℂ)-(θ:ℂ))^2=((((k:ℝ)/(q:ℝ)-θ)^2:ℝ):ℂ):=by push_cast;rfl
 have JG (w:ℂ) (x:ℝ):(w*(x:ℂ)).re=w.re*x:=by
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
 rw [eq,JG,div_eq_mul_inv,Complex.mul_re]
 simp only [Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,neg_zero,zero_mul,sub_zero]
 ring
lemma k6 (q:ℕ) [NeZero q] (t:ℂ) (ht:0<t.re) (θ:ℝ):
  Summable (fun k:ℤ=>‖aK q t θ k‖):=by
 let δ:=Real.pi*t⁻¹.re
 have q2:t≠0:=by intro h;simp [h] at ht
 have kQ:0<δ:=mul_pos Real.pi_pos (by rw [Complex.inv_re];exact div_pos ht (Complex.normSq_pos.mpr q2))
 have hq:(0:ℝ)<q:=by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne q))
 let si:=δ/(2*(q:ℝ)^2)
 have Oo:0<si:=by dsimp [si];positivity
 have major (k:ℤ):‖aK q t θ k‖≤Real.exp (δ*θ^2)*kl si k:=by
  rw [jI,kl,← Real.exp_add];apply Real.exp_le_exp.mpr;change-δ*((k:ℝ)/q-θ)^2≤δ*θ^2+-si*(k:ℝ)^2;have norm:si*(k:ℝ)^2=(δ/2)*((k:ℝ)/q)^2:=by dsimp [si];field_simp
  rw [neg_mul si,norm];nlinarith [mul_nonneg kQ.le (sq_nonneg ((k:ℝ)/q-2*θ))]
 exact ((kR si Oo).mul_left (Real.exp (δ*θ^2))).of_nonneg_of_le
  (fun k=>norm_nonneg _) major
end OMA.ah
end
section
namespace OMA.ah
open Finset OMA.af
lemma zV {q:ℕ} [NeZero q] (r:Fin q):
  ZMod.finEquiv q r=(r.val:ZMod q):=by
 cases q with
 | zero=>exact Fin.elim0 r
 | succ n=>
  apply ZMod.val_injective
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt r.isLt]
  rfl
lemma Bp (q:ℕ) [NeZero q] (a k:ℤ):
  (∑ r:Fin q,ZMod.stdAddChar ((a*(r.val:ℤ)^2+k*r.val:ℤ):ZMod q))=
   aH q a k:=by
 calc
  _=∑ r:Fin q,ZMod.stdAddChar ((a:ZMod q)*(ZMod.finEquiv q r)^2+(k:ZMod q)*(ZMod.finEquiv q r)):=by
   apply sum_congr rfl;intro r _;simp [zV]
  _=_:=Equiv.sum_comp (ZMod.finEquiv q).toEquiv
   (fun x:ZMod q=>ZMod.stdAddChar ((a:ZMod q)*x^2+(k:ZMod q)*x))
lemma wy (q:ℕ) [NeZero q] (a k:ZMod q):
  ‖aH q a k‖≤(q:ℝ):=by
 calc
  _≤∑ r:ZMod q,‖ZMod.stdAddChar (a*r^2+k*r)‖:=norm_sum_le _ _
  _=_:=by simp [ZMod.stdAddChar_apply,Circle.norm_coe,ZMod.card]
lemma fF (q:ℕ) [NeZero q] (a:ℤ) (ρ θ β:ℝ) (k1:0<ρ):
  kA ρ θ ((((a:ℝ)/q+β:ℝ)):UnitAddCircle)=
   e3 q (eB ρ β)*∑' k:ℤ,
    aH q (a:ZMod q) (k:ZMod q)*aK q (eB ρ β) θ k:=by
 let t:=eB ρ β
 let χ (r:Fin q) (k:ℤ):=ZMod.stdAddChar ((a*(r.val:ℤ)^2+k*r.val:ℤ):ZMod q)
 have Oq:=k6 q t (nc k1 β) θ
 have mw (r:Fin q):Summable (fun k:ℤ=>χ r k*aK q t θ k):=by
  apply Summable.of_norm;simpa only [χ,norm_mul,ZMod.stdAddChar_apply,Circle.norm_coe,one_mul] using Oq
 rw [fE q a ρ θ β k1]
 congr 1
 change (∑ r:Fin q,∑' k:ℤ,χ r k*aK q t θ k)=_
 rw [← Summable.tsum_finsetSum (s:=univ) (fun r _=>mw r)]
 apply tsum_congr
 intro k
 rw [← sum_mul]
 exact congrArg (· *aK q t θ k) (Bp q a k)
end OMA.ah
end
section
namespace OMA.ah
open Finset OMA.af
lemma dC (q:ℕ) [NeZero q] (a:ℤ) (ρ β:ℝ) (k1:0<ρ)
  (θ:Fin 4->ℝ):
  (∏ i,kA ρ (θ i) ((((a:ℝ)/q+β:ℝ)):UnitAddCircle))=
   e3 q (eB ρ β)^4*∑' k:Fin 4->ℤ,
    (∏ i,aH q (a:ZMod q) (k i:ZMod q))*(∏ i,aK q (eB ρ β) (θ i) (k i)):=by
 let t:=eB ρ β
 let f (i:Fin 4) (k:ℤ):=aH q a k*aK q t (θ i) k
 have row (i:Fin 4):Summable (fun k=>‖f i k‖):=by
  apply ((k6 q t (nc k1 β) (θ i)).mul_left (q:ℝ)).of_nonneg_of_le
   (fun k=>norm_nonneg _)
  intro k;change ‖aH q a k*aK q t (θ i) k‖≤_;rw [norm_mul];exact mul_le_mul_of_nonneg_right (wy q _ _) (norm_nonneg _)
 simp_rw [fF q a ρ _ β k1]
 rw [prod_mul_distrib]
 simp only [prod_const,card_univ,Fintype.card_fin]
 congr 1
 change (∏ i,∑' k:ℤ,f i k)=_
 rw [l8 f row]
 apply tsum_congr
 intro k
 exact prod_mul_distrib
end OMA.ah
end
section
namespace OMA.ah
open Finset OMA.af
def bu (q:ℕ) [NeZero q] (a:(ZMod q)ˣ) (ρ β:ℝ)
  (θ:Fin 4->ℝ):ℂ:=
 ∏ i,kA ρ (θ i) ((((a:ZMod q).val:ℝ)/q+β:ℝ):UnitAddCircle)
lemma cS (w:Fin 4->ℤ->ℂ) (hw:∀ i,Summable (fun k=>‖w i k‖)):
  Summable (fun k:Fin 4->ℤ=>‖∏ i,w i (k i)‖):=by
 let pair (k:Fin 4->ℤ):=(((k 0,k 1),k 2),k 3)
 have inj:Function.Injective pair:=by
  intro x y h;funext i;fin_cases i
  ·exact congrArg (fun z:((ℤ×ℤ)×ℤ)×ℤ=>z.1.1.1) h
  ·exact congrArg (fun z:((ℤ×ℤ)×ℤ)×ℤ=>z.1.1.2) h
  ·exact congrArg (fun z:((ℤ×ℤ)×ℤ)×ℤ=>z.1.2) h
  ·exact congrArg (fun z:((ℤ×ℤ)×ℤ)×ℤ=>z.2) h
 have hp:=(((hw 0).mul_norm (hw 1)).mul_norm (hw 2)).mul_norm (hw 3)
 exact (hp.comp_injective inj).congr (fun k=>congrArg norm (Fin.prod_univ_four (fun i=>w i (k i))).symm)
lemma qJ (q:ℕ) [NeZero q] (A:(Fin 4->ZMod q)->ℂ)
  (t:ℂ) (ht:0<t.re) (θ:Fin 4->ℝ):
  Summable (fun k:Fin 4->ℤ=>‖A (fun i=>(k i:ZMod q))*
   (∏ i,aK q t (θ i) (k i))‖):=by
 let B:=∑ s:Fin 4->ZMod q,‖A s‖
 have bounded (s:Fin 4->ZMod q):‖A s‖≤B:=
  single_le_sum (fun z _=>norm_nonneg (A z)) (mem_univ s)
 have h:=cS _ (fun i=>k6 q t ht (θ i))
 apply (h.mul_left B).of_nonneg_of_le (fun k=>norm_nonneg _)
 intro k
 rw [norm_mul]
 exact mul_le_mul_of_nonneg_right (bounded _) (norm_nonneg _)
lemma fa (q:ℕ) [NeZero q] (S:Finset (ZMod q)ˣ)
  (W:(ZMod q)ˣ ->ℂ) (ρ β:ℝ) (k1:0<ρ) (θ:Fin 4->ℝ):
  (∑ a∈S,W a*bu q a ρ β θ)=
   e3 q (eB ρ β)^4*∑' k:Fin 4->ℤ,
    (∑ a∈S,W a*∏ i,aH q a (k i:ZMod q))*
     (∏ i,aK q (eB ρ β) (θ i) (k i)):=by
 let t:=eB ρ β
 let C (a:(ZMod q)ˣ) (k:Fin 4->ℤ):=∏ i,aH q a (k i:ZMod q)
 let D (k:Fin 4->ℤ):=∏ i,aK q t (θ i) (k i)
 let P:=e3 q t^4
 have row (a:(ZMod q)ˣ):bu q a ρ β θ=P*(∑' k,C a k*D k):=by
  simpa only [bu,P,C,D,t,Int.cast_natCast,ZMod.natCast_zmod_val] using
   dC q (((a:ZMod q).val:ℕ):ℤ) ρ β k1 θ
 have AU (a:(ZMod q)ˣ):Summable (fun k=>W a*(C a k*D k)):=by
  exact ((qJ q (fun y=>∏ i,aH q a (y i))
   t (nc k1 β) θ).of_norm).mul_left (W a)
 change _=P*(∑' k,(∑ a∈S,W a*C a k)*D k)
 calc
  _=∑ a∈S,P*(∑' k,W a*(C a k*D k)):=by
   apply sum_congr rfl;intro a _;rw [row,tsum_mul_left];ring
  _=P*(∑' k,∑ a∈S,W a*(C a k*D k)):=by
   rw [← mul_sum,Summable.tsum_finsetSum (fun a _=>AU a)]
  _=_:=by
   congr 1;apply tsum_congr;intro k;rw [sum_mul];apply sum_congr rfl;intro a _;ring
end OMA.ah
end
section
namespace OMA.ah
open Finset OMA.af OMA.a6
lemma lg (q:ℕ) [NeZero q] (a:(ZMod q)ˣ) (N:ℤ) (β:ℝ):
  fourier (-N) ((((a:ZMod q).val:ℝ)/q+β:ℝ):UnitAddCircle)=
   fourier (-N) ((β:ℝ):UnitAddCircle)*ZMod.stdAddChar (-(a:ZMod q)*(N:ZMod q)):=by
 have rep:((-((a:ZMod q).val:ℤ)*N:ℤ):ZMod q)=-(a:ZMod q)*(N:ZMod q):=by simp
 rw [← rep,ZMod.stdAddChar_coe,fourier_coe_apply,fourier_coe_apply,← Complex.exp_add]
 congr 1
 push_cast
 ring
lemma fb (q:ℕ) [NeZero q] (start:ZMod q) (L:ℕ)
  (n:ZMod q) (ρ β:ℝ) (k1:0<ρ) (θ:Fin 4->ℝ):
  (∑ a:(ZMod q)ˣ,aT start L ((a⁻¹:(ZMod q)ˣ):ZMod q)*
   (ZMod.stdAddChar (-(a:ZMod q)*n)*bu q a ρ β θ))=
   e3 q (eB ρ β)^4*∑' k:Fin 4->ℤ,
    aW q start L n (fun i=>(k i:ZMod q))*
     (∏ i,aK q (eB ρ β) (θ i) (k i)):=by
 simpa only [aW,mul_assoc] using fa q univ
  (fun a=>aT start L ((a⁻¹:(ZMod q)ˣ):ZMod q)*
   ZMod.stdAddChar (-(a:ZMod q)*n)) ρ β k1 θ
lemma cT (q:ℕ) [NeZero q] (start:ZMod q) (L:ℕ)
  (N:ℤ) (ρ β:ℝ) (k1:0<ρ) (θ:Fin 4->ℝ):
  (∑ a:(ZMod q)ˣ,aT start L ((a⁻¹:(ZMod q)ˣ):ZMod q)*
   (fourier (-N) ((((a:ZMod q).val:ℝ)/q+β:ℝ):UnitAddCircle)*bu q a ρ β θ))=
   fourier (-N) ((β:ℝ):UnitAddCircle)*(e3 q (eB ρ β)^4*
    ∑' k:Fin 4->ℤ,aW q start L (N:ZMod q) (fun i=>(k i:ZMod q))*
     (∏ i,aK q (eB ρ β) (θ i) (k i))):=by
 rw [← fb q start L (N:ZMod q) ρ β k1 θ,mul_sum]
 apply sum_congr rfl
 intro a _
 rw [lg]
 ring
end OMA.ah
end
section
open MeasureTheory Filter
open scoped Topology
namespace OMA.bE
def kh (a b c R u:ℝ):ℝ:=
 (a+b*u^2)⁻¹*Real.exp ((-c/(a+b*u^2))*R^2)
lemma o5 {a b:ℝ} (ha:0<a) (hb:0<b) (c R u:ℝ):
 0≤kh a b c R u:=by unfold kh;positivity
lemma oy {a b:ℝ} (ha:0<a) (hb:0<b) (c R:ℝ):
  Continuous (kh a b c R):=by
 unfold kh
 have h:∀ u:ℝ,a+b*u^2≠0:=fun u=>(by positivity:0<a+b*u^2).ne'
 fun_prop (disch:=assumption)
lemma qB {a b c:ℝ} (ha:0<a) (hb:0<b) (hc:0≤c) (R u:ℝ):
  ‖kh a b c R u‖≤(min a b)⁻¹*(1+u^2)⁻¹:=by
 have hm:=lt_min ha hb
 have den:(min a b)*(1+u^2)≤a+b*u^2:=by
  nlinarith [min_le_left a b,mul_le_mul_of_nonneg_right (min_le_right a b) (sq_nonneg u)]
 rw [Real.norm_of_nonneg (o5 ha hb _ _ _)]
 calc
  kh a b c R u≤(a+b*u^2)⁻¹*1:=by
   apply mul_le_mul_of_nonneg_left _ (by positivity);exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) (sq_nonneg _))
  _=(a+b*u^2)⁻¹:=mul_one _
  _≤((min a b)*(1+u^2))⁻¹:=inv_anti₀ (by positivity) den
  _=_:=by rw [mul_inv_rev,mul_comm]
lemma nP {a b c:ℝ} (ha:0<a) (hb:0<b) (hc:0≤c) (R:ℝ):
  Integrable (kh a b c R):=
 (integrable_inv_one_add_sq.const_mul ((min a b)⁻¹)).mono'
  (oy ha hb c R).aestronglyMeasurable
  (ae_of_all _ (qB ha hb hc R))
lemma fN {a b c:ℝ} (ha:0<a) (hb:0<b) (hc:0<c):
  Tendsto (fun R:ℝ=>∫ u:ℝ,kh a b c R u) atTop (𝓝 0):=by
 have qW (u:ℝ):Tendsto (fun R=>kh a b c R u) atTop (𝓝 0):=by
  have U1:-c/(a+b*u^2)<0:=div_neg_of_neg_of_pos (neg_neg_of_pos hc) (by positivity);have h:=Real.tendsto_exp_atBot.comp
   ((tendsto_pow_atTop (by decide:(2:ℕ)≠0)).const_mul_atTop_of_neg U1)
  simpa only [kh,Function.comp_apply,mul_zero] using h.const_mul ((a+b*u^2)⁻¹)
 simpa only [integral_zero] using
  (tendsto_integral_filter_of_dominated_convergence (μ:=volume)
   (F:=fun R:ℝ=>kh a b c R) (f:=fun _:ℝ=>(0:ℝ))
   (fun u=>(min a b)⁻¹*(1+u^2)⁻¹)
   (Eventually.of_forall fun R=>(oy ha hb c R).aestronglyMeasurable)
   (Eventually.of_forall fun R=>ae_of_all _ (qB ha hb hc.le R))
   (integrable_inv_one_add_sq.const_mul _) (ae_of_all _ qW))
end OMA.bE
end
section
namespace OMA.ah
open Complex
def nN (ρ β:ℝ):ℂ:=((ρ/Real.pi:ℝ):ℂ)-2*(β:ℂ)*I
def a3 (ρ β q:ℝ):ℝ:=
 Real.pi*((nN ρ β)⁻¹).re/q^2
lemma cU (ρ β q:ℝ) (k1:0<ρ) (hq:0<q):
  a3 ρ β q=
   ρ/(q^2*((ρ/Real.pi)^2+4*β^2)):=by
 let t:ℂ:=((ρ/Real.pi:ℝ):ℂ)-2*(β:ℂ)*I
 have tr:t.re=ρ/Real.pi:=by simp [t,mul_re,mul_im]
 have ti:t.im=-2*β:=by simp [t,mul_re,mul_im]
 have ns:normSq t=(ρ/Real.pi)^2+4*β^2:=by rw [normSq_apply,tr,ti];ring
 change Real.pi*(t⁻¹).re/q^2=_
 rw [inv_re,tr,ns]
 have hp:=Real.pi_pos.ne'
 field_simp
lemma fO {ρ β q:ℝ} (k1:0<ρ) (hq:0<q)
  (DX:q^2*ρ≤1) (uV:q^2*β^2≤ρ):
  1/5≤a3 ρ β q:=by
 rw [cU ρ β q k1 hq]
 have hπ:1≤Real.pi:=by linarith [Real.pi_gt_three]
 have hb:ρ/Real.pi≤ρ:=div_le_self k1.le hπ
 have hs:=(sq_le_sq₀ (div_pos k1 Real.pi_pos).le k1.le).mpr hb
 have Ad:0<q^2*((ρ/Real.pi)^2+4*β^2):=by positivity
 apply (le_div_iff₀ Ad).mpr
 nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg q),mul_le_mul_of_nonneg_right DX k1.le]
lemma fG {N q β:ℝ} (hN:0<N) (hq:0<q)
  (DX:q^2≤N) (uV: |β| ≤1/(q*Real.sqrt N)):
  1/5≤a3 (1/N) β q:=by
 apply fO (one_div_pos.mpr hN) hq
 ·rw [mul_one_div]
  exact (div_le_one hN).mpr DX
 ·have hi:=(le_div_iff₀ (mul_pos hq (Real.sqrt_pos.mpr hN))).mp uV
  have hs:=(sq_le_sq₀ (by positivity) (by norm_num:(0:ℝ)≤1)).mpr hi;rw [mul_pow,mul_pow,sq_abs,Real.sq_sqrt hN.le,one_pow] at hs;exact (le_div_iff₀ hN).mpr (by linarith only [hs,show q^2*β^2*N=β^2*(q^2*N) by ring])
end OMA.ah
end
section
open MeasureTheory Filter
open scoped Topology
namespace OMA.bE
def k9 (p d β:ℝ):ℝ:=
 let ρ:=1/p^2
 let D:=(ρ/Real.pi)^2+4*β^2
 D⁻¹*Real.exp (-(ρ/2)*d^2/D)
def a9 (R:ℝ):ℝ:=
 ∫ u:ℝ,kh (Real.pi⁻¹^2) 4 (1/2) R u
lemma i9 {p q:ℝ} (hp:0<p) (hq:0<q) (d β:ℝ):
  ((((1/p^2)/Real.pi)^2+4*β^2)⁻¹)*
   Real.exp (-(OMA.ah.a3 (1/p^2) β q/2)*(q*d)^2)=
   k9 p d β:=by
 rw [OMA.ah.cU _ _ _ (by positivity) hq]
 unfold k9
 congr 2
 field_simp
lemma qM {p:ℝ} (hp:0<p) (d β:ℝ):
  k9 p d β=p^4*kh (Real.pi⁻¹^2) 4 (1/2) (p*d) (p^2*β):=by
 have hπ:=Real.pi_pos.ne'
 have UT:=hp.ne'
 have den:((1/p^2)/Real.pi)^2+4*β^2=
   ((Real.pi⁻¹)^2+4*(p^2*β)^2)/p^4:=by field_simp
 unfold k9 kh
 dsimp only
 rw [den]
 have exp_eq:-(1/p^2/2)*d^2/(((Real.pi⁻¹)^2+4*(p^2*β)^2)/p^4)=
   (-(1/2)/((Real.pi⁻¹)^2+4*(p^2*β)^2))*(p*d)^2:=by
  field_simp
 rw [exp_eq,inv_div]
 ring
lemma oY {p:ℝ} (hp:0<p) (d:ℝ):Integrable (k9 p d):=by
 simp_rw [funext (qM hp d)];exact ((nP (by positivity:0<Real.pi⁻¹^2) (by norm_num:(0:ℝ)<4)
  (by norm_num:(0:ℝ)≤1/2) (p*d)).comp_mul_left' (pow_ne_zero 2 hp.ne')).const_mul _
lemma v9 {p:ℝ} (hp:0<p) (d:ℝ):
  (∫ β:ℝ,k9 p d β)/p^2=a9 (p*d):=by
 simp_rw [qM hp]
 rw [integral_const_mul,Measure.integral_comp_mul_left,abs_of_pos (by positivity),
  smul_eq_mul,a9]
 field_simp
lemma xm {p:ℝ} (hp:0<p) (d:ℝ) (s:Set ℝ):
  (∫ β in s,k9 p d β)/p^2≤a9 (p*d):=by
 rw [← v9 hp d]
 apply div_le_div_of_nonneg_right _ (sq_nonneg p)
 apply setIntegral_le_integral (oY hp d)
 exact ae_of_all _ fun β=>by unfold k9;positivity
lemma xN:Tendsto a9 atTop (𝓝 0):=
 fN (by positivity) (by norm_num) (by norm_num)
end OMA.bE
end
section
open MeasureTheory
namespace OMA.bE
open OMA.ah
def lh (p:ℝ) (q:ℕ) (θ:Fin 4->ℝ) (β:ℝ):ℝ:=
 (‖eB (1/p^2) β‖^2)⁻¹*
 ∑' k:Fin 4->ℤ,‖∏ i,aK q (eB (1/p^2) β) (θ i) (k i)‖
end OMA.bE
end
section
namespace OMA.ah
lemma lj (q:ℕ) (t:ℂ):
  e3 q t^4=(((q:ℂ)^2*t)^2)⁻¹:=by
 let z:=(q:ℂ)^2*t
 have half:(z^(1/2:ℂ))^2=z:=by
  rw [one_div];exact Complex.cpow_nat_inv_pow z (by decide:(2:ℕ)≠0)
 change (1/z^(1/2:ℂ))^4=_
 rw [one_div,inv_pow,show (4:ℕ)=2*2 by decide,pow_mul,half]
lemma gL (q:ℕ) (t:ℂ):
  ‖e3 q t^4‖=((q:ℝ)^4*‖t‖^2)⁻¹:=by
 rw [lj,norm_inv,norm_pow,norm_mul,norm_pow,Complex.norm_natCast,mul_pow,←pow_mul]
end OMA.ah
end
section
namespace OMA.ah
open Finset OMA.aB
def cA (w:Fin 4->ℝ) (k:Fin 4->ℤ):ℝ:=
 ∑ i,((k i:ℝ)-w i)^2
lemma sR (a:ℝ) (ha:0<a):
  Summable (fun k:Fin 4->ℤ=>Real.exp (-a*∑ i,(k i:ℝ)^2)):=by
 apply (ot a ha).congr
 intro k
 change (∏ i,Real.exp (-a*(k i:ℝ)^2))=_
 rw [Finset.mul_sum,Real.exp_sum]
lemma l9 (a:ℝ) (ha:0<a):
  ∃ C>(0:ℝ),∀ w:Fin 4->ℝ,
   Summable (fun k:Fin 4->ℤ=>Real.exp (-a*∑ i,((k i:ℝ)-w i)^2))∧
   (∑' k:Fin 4->ℤ,Real.exp (-a*∑ i,((k i:ℝ)-w i)^2))≤C:=by
 let g (k:Fin 4->ℤ):=Real.exp (-(a/2)*∑ i,(k i:ℝ)^2)
 have hg:Summable g:=sR (a/2) (by positivity)
 have hsum:0≤∑' k,g k:=tsum_nonneg fun k=>(Real.exp_pos _).le
 refine ⟨Real.exp (4*a)*(∑' k,g k)+1,by positivity,fun w=> ?_⟩
 let R (i:Fin 4):=round (w i)
 let E:(Fin 4->ℤ)≃(Fin 4->ℤ):=
  {
   toFun:=fun k=>k-R
   invFun:=fun k=>k+R
   left_inv:=by intro k;simp
   right_inv:=by intro k;simp}
 let F (k:Fin 4->ℤ):=Real.exp (-a*cA w k)
 have Pf (k:Fin 4->ℤ):F k≤Real.exp (4*a)*g (E k):=by
  have one (i:Fin 4):((E k i:ℤ):ℝ)^2/2≤((k i:ℝ)-w i)^2+1:=by
   change (((k i-R i:ℤ):ℝ)^2)/2≤_;rw [Int.cast_sub];have nZ:(w i-(R i:ℝ))^2≤1:=by
    have b: |w i-(R i:ℝ)| ≤1:=(abs_sub_round (w i)).trans (by norm_num)
    simpa using sq_le_sq' (abs_le.mp b).1 (abs_le.mp b).2
   nlinarith [sq_nonneg ((k i:ℝ)-2*w i+R i)]
  have s:=Finset.sum_le_sum (s:=univ) (fun i _=>one i);rw [← Finset.sum_div,sum_add_distrib] at s;simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,mul_one] at s;rw [← Real.exp_add];apply Real.exp_le_exp.mpr;dsimp [F,g,cA];nlinarith [mul_le_mul_of_nonneg_left s ha.le]
 have zm:Summable fun k=>Real.exp (4*a)*g (E k):=(hg.comp_injective E.injective).mul_left _
 have Bq:Summable F:=Summable.of_nonneg_of_le (fun k=>(Real.exp_pos _).le) Pf zm
 refine ⟨Bq,?_⟩
 calc
  _≤∑' k,Real.exp (4*a)*g (E k):=Bq.tsum_le_tsum Pf zm
  _=Real.exp (4*a)*(∑' k,g k):=by rw [tsum_mul_left,E.tsum_eq]
  _≤_:=by linarith
lemma DY (q:ℕ) (hq:0<q) (θ:Fin 4->ℝ) (k:Fin 4->ℤ):
  ((q:ℝ)*e7 q θ)^2≤cA (fun i=>q*θ i) k:=by
 let U (z:Fin 4->ℤ):=∑ i,(θ i-(z i:ℝ)/q)^2
 have hn:0≤U k:=sum_nonneg fun i _=>sq_nonneg _
 have lo:e7 q θ≤Real.sqrt (U k):=
  csInf_le ⟨0,Set.forall_mem_range.mpr (fun z=>Real.sqrt_nonneg _)⟩ (Set.mem_range_self k)
 have sq:=(sq_le_sq₀ (o3 _ _) (Real.sqrt_nonneg _)).mpr lo
 rw [Real.sq_sqrt hn] at sq
 have qn:(q:ℝ)≠0:=by exact_mod_cast hq.ne'
 calc
  _=(q:ℝ)^2*(e7 q θ)^2:=mul_pow _ _ _
  _≤(q:ℝ)^2*U k:=mul_le_mul_of_nonneg_left sq (sq_nonneg _)
  _=_:=by
   unfold U cA;rw [mul_sum];apply sum_congr rfl;intro i _;field_simp;ring
lemma gZ (z3:ℝ) (LY:0<z3):
  ∃ C>(0:ℝ),∀ (η:ℝ),z3≤η->∀ (q:ℕ),0<q->∀ θ:Fin 4->ℝ,
   (∑' k:Fin 4->ℤ,Real.exp (-η*∑ i,((k i:ℝ)-(q:ℝ)*θ i)^2))≤
    C*Real.exp (-(η/2)*((q:ℝ)*e7 q θ)^2):=by
 obtain ⟨C,hC,uniform⟩:=l9 (z3/2) (by positivity)
 refine ⟨C,hC,fun η hη q hq θ=> ?_⟩
 let w (i:Fin 4):=(q:ℝ)*θ i
 let D:=cA w
 let δ:=(q:ℝ)*e7 q θ
 let A:=Real.exp (-(η/2)*δ^2)
 let G (k:Fin 4->ℤ):=Real.exp (-(z3/2)*D k)
 let F (k:Fin 4->ℤ):=Real.exp (-η*D k)
 obtain ⟨hg,hbound⟩:=uniform w
 have major (k:Fin 4->ℤ):F k≤A*G k:=by
  have h₁ :δ^2≤D k:=DY q hq θ k;have h₂ :0≤D k:=sum_nonneg fun i _=>sq_nonneg _
  have hp:0≤η:=LY.le.trans hη;dsimp only [F,A,G];rw [← Real.exp_add];apply Real.exp_le_exp.mpr;nlinarith [mul_le_mul_of_nonneg_left h₁ hp,mul_le_mul_of_nonneg_right hη h₂]
 have hG:Summable G:=hg
 have mg:Summable (fun k=>A*G k):=hG.mul_left _
 have hF:Summable F:=Summable.of_nonneg_of_le (fun k=>(Real.exp_pos _).le) major mg
 calc
  _≤∑' k,A*G k:=hF.tsum_le_tsum major mg
  _=A*(∑' k,G k):=tsum_mul_left
  _≤A*C:=mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le
  _=_:=mul_comm _ _
end OMA.ah
end
section
namespace OMA.ah
open Finset OMA.aB
lemma fH (ρ β:ℝ):eB ρ β=nN ρ β:=by
 simp [eB,nN]
lemma pj (q:ℕ) [NeZero q] (ρ β:ℝ) (θ:Fin 4->ℝ) (k:Fin 4->ℤ):
  ‖∏ i,aK q (eB ρ β) (θ i) (k i)‖=
   Real.exp (-a3 ρ β (q:ℝ)*∑ i,((k i:ℝ)-(q:ℝ)*θ i)^2):=by
 rw [norm_prod]
 simp_rw [jI]
 rw [← Real.exp_sum]
 congr 1
 rw [Finset.mul_sum]
 apply sum_congr rfl
 intro i _
 rw [fH,a3]
 have hq:(q:ℝ)≠0:=by exact_mod_cast (NeZero.ne q)
 field_simp
lemma pk (ρ β:ℝ):
  ‖eB ρ β‖^2=(ρ/Real.pi)^2+4*β^2:=by
 rw [Complex.sq_norm,Complex.normSq_apply,fH]
 simp [nN,Complex.mul_re,Complex.mul_im]<;>ring
end OMA.ah
end
section
open MeasureTheory Filter
open scoped Topology
namespace OMA.bE
open OMA.ah OMA.aB
lemma mb:
  ∃ K>(0:ℝ),∀ (p:ℝ) (q:ℕ) [NeZero q] (θ:Fin 4->ℝ) (β:ℝ),
   0<p->(q:ℝ)≤p-> |β|≤1/((q:ℝ)*p)→
   lh p q θ β≤K*k9 p (e7 q θ) β:=by
 obtain ⟨K,hK,loc⟩:=gZ (1/5) (by norm_num)
 refine ⟨K,hK,?_⟩
 intro p q inst θ β hp uP uV
 have hq:(0:ℝ)<q:=by exact_mod_cast NeZero.pos q
 have hη:=fG (N:=p^2) (q:=(q:ℝ)) (β:=β)
  (sq_pos_of_pos hp) hq ((sq_le_sq₀ hq.le hp.le).mpr uP)
  (by simpa only [Real.sqrt_sq hp.le] using uV)
 have mass:=loc _ hη q (NeZero.pos q) θ
 rw [lh,pk,<-i9 hp hq]
 simp_rw [pj]
 calc
  _≤((((1/p^2)/Real.pi)^2+4*β^2)⁻¹)*_:=
   mul_le_mul_of_nonneg_left mass (by positivity)
  _=_:=by ring
end OMA.bE
end
section
namespace OMA.aD
variable {q:ℕ} [NeZero q]
def kD (P q:ℕ):ℕ:=P+1-q
def eD (P:ℕ) (r:ZMod q):ℕ:=
 kD P q+(r-(kD P q:ZMod q)).val
lemma ou {P:ℕ} (hq:q≤P) (r:ZMod q):
  P-q<eD P r∧eD P r≤P:=by
 have hl:=ZMod.val_lt (r-(kD P q:ZMod q))
 unfold eD kD at *
 omega
omit [NeZero q] in
lemma gM {P d:ℕ} (hq:q≤P) (r:ZMod q)
  (lo:P-q<d) (hi:d≤P) (hd:(d:ZMod q)=r):
  eD P r=d:=by
 have Os:kD P q≤d:=by unfold kD;omega
 have Ot:d-kD P q<q:=by unfold kD;omega
 have e:r-(kD P q:ZMod q)=((d-kD P q:ℕ):ZMod q):=by
  rw [Nat.cast_sub Os,hd]
 rw [eD,e,ZMod.val_natCast_of_lt Ot]
 omega
def eU (left:Bool) (a:(ZMod q)ˣ):ZMod q:=
 if left then ↑(a⁻¹) else-↑(a⁻¹)
omit [NeZero q] in
lemma g9 (left:Bool) (a:(ZMod q)ˣ):
  (a:ZMod q)*eU left a=if left then 1 else-1:=by
 have hi:(a:ZMod q)*(↑(a⁻¹):ZMod q)=1:=a.val_inv
 cases left<;>simp [eU,hi]
lemma xO {P:ℕ} (r:ZMod 1):eD P r=P:=by
 have hval:=ZMod.val_lt (r-(kD P 1:ZMod 1));unfold eD kD at *;omega
def k7 (P q K:ℕ):ℕ:=min q (K+1-kD P q)
lemma nU (P q K:ℕ):k7 P q K≤q:=Nat.min_le_left _ _
lemma wH (P K:ℕ) (r:ZMod q):
  eD P r≤K↔(r-(kD P q:ZMod q)).val<k7 P q K:=by
 have hl:=ZMod.val_lt (r-(kD P q:ZMod q))
 unfold eD k7
 omega
lemma wj {L:ℕ} (hL:L≤q) (r a:ZMod q):
  (r-a).val<L↔∃ j:ℕ,j<L∧r=a+j:=by
 constructor
 ·intro hl
  refine ⟨(r-a).val,hl, ?_⟩;rw [ZMod.natCast_zmod_val];abel
 ·rintro ⟨j,hj,rfl⟩
  rw [add_sub_cancel_left,ZMod.val_natCast_of_lt (hj.trans_le hL)];exact hj
lemma uu (P K:ℕ) (r:ZMod q):
  eD P r≤K↔∃ j:ℕ,j<k7 P q K∧r=(kD P q:ZMod q)+j:=
 (wH P K r).trans (wj (nU P q K) _ _)
omit [NeZero q] in
lemma wI (a y:ZMod q) (L:ℕ):
  (∃ j:ℕ,j<L∧-y=a+j)↔
  (∃ k:ℕ,k<L∧y=(-a-((L-1:ℕ):ZMod q))+k):=by
 constructor
 ·rintro ⟨j,hj,he⟩
  refine ⟨L-1-j,by omega, ?_⟩;rw [Nat.cast_sub (by omega:j≤L-1)];linear_combination-he
 ·rintro ⟨k,hk,he⟩
  refine ⟨L-1-k,by omega, ?_⟩;rw [Nat.cast_sub (by omega:k≤L-1)];linear_combination-he
def oZ (left:Bool) (P q K:ℕ):ZMod q:=
 if left then kD P q else-(kD P q:ZMod q)-((k7 P q K-1:ℕ):ZMod q)
lemma uA (left:Bool) (P K:ℕ) (a:(ZMod q)ˣ):
  eD P (eU left a)≤K↔
   ∃ j:ℕ,j<k7 P q K∧(↑(a⁻¹):ZMod q)= oZ left P q K+j:=by
 cases left
 ·exact (uu P K _).trans (wI _ _ _)
 ·exact uu P K _
def ov (q:ℕ) (β:ℝ):ℕ:=⌊(1:ℝ)/(q*|β|)-q⌋₊
def ay (q d:ℕ):ℝ:=1/((q:ℝ)*(q+d))
lemma mh {β:ℝ} (Cr:β≠0) {d:ℕ} (hd:0<d):
  |β| ≤ay q d↔d≤ov q β:=by
 have hq:(0:ℝ)<q:=by exact_mod_cast NeZero.pos q
 have vj:(0:ℝ)<d:=by exact_mod_cast hd
 have hb:=abs_pos.mpr Cr
 rw [ov,Nat.le_floor_iff' hd.ne',le_sub_iff_add_le,le_div_iff₀ (mul_pos hq hb),
  ay,le_div_iff₀ (mul_pos hq (add_pos hq vj))]
 rw [show ((d:ℝ)+q)*(q*|β|)= |β| *(q*(q+d)) by ring]
def ow (q:ℕ) (β:ℝ):ℕ:=⌈(1:ℝ)/(q*|β|)-q⌉₊-1
lemma mj {β:ℝ} (Cr:β≠0) {d:ℕ} (hd:0<d):
  |β| <ay q d↔d≤ow q β:=by
 have hq:(0:ℝ)<q:=by exact_mod_cast NeZero.pos q
 have vj:(0:ℝ)<d:=by exact_mod_cast hd
 have hb:=abs_pos.mpr Cr
 rw [ow,show ∀ c:ℕ,d≤c-1↔d<c by intro c;omega,
  Nat.lt_ceil,lt_sub_iff_add_lt,lt_div_iff₀ (mul_pos hq hb),
  ay,lt_div_iff₀ (mul_pos hq (add_pos hq vj))]
 rw [show ((d:ℝ)+q)*(q*|β|)= |β| *(q*(q+d)) by ring]
lemma ja (left:Bool) (P K:ℕ) (a:(ZMod q)ˣ):
  (if eD P (eU left a)≤K then (1:ℂ) else 0)=
   OMA.a6.aT (oZ left P q K) (k7 P q K)
    (↑(a⁻¹):ZMod q):=by
 rw [OMA.a6.d6 _ _ (nU P q K)]
 have iff:=(uA left P K a).trans
  (wj (nU P q K) _ _).symm
 simp only [iff]
lemma k8 (d:ℕ):0<ay q d:=by
 have hq:(0:ℝ)<q:=by exact_mod_cast NeZero.pos q
 unfold ay;positivity
def nt (P q:ℕ) (β:ℝ):ZMod q×ℕ:=
 if β<0 then (oZ true P q (ow q β),k7 P q (ow q β))
 else if β=0 then (0,q)
 else (oZ false P q (ov q β),k7 P q (ov q β))
lemma uw {P:ℕ} (hq:q≤P) (β:ℝ):
  (nt P q β).2≤q∧∀ a:(ZMod q)ˣ,
   (if-ay q (eD P (eU true a))<β∧
    β≤ay q (eD P (eU false a)) then (1:ℂ) else 0)=
     OMA.a6.aT (nt P q β).1 (nt P q β).2
      (↑(a⁻¹):ZMod q):=by
 rcases lt_trichotomy β 0 with neg | rfl | pos
 ·let K:= ow q β
  simp only [nt,if_pos neg];refine ⟨nU _ _ _,?_⟩;intro a;rw [← ja];have hd:=(Nat.zero_le _).trans_lt (ou hq (eU true a)).1;have hr:β≤ay q (eD P (eU false a)):=
   neg.le.trans (k8 _).le
  have xP:eD P (eU true a)≤K↔
    -ay q (eD P (eU true a))<β:=by
   dsimp only [K]
   rw [← mj neg.ne hd,abs_of_neg neg]
   constructor<;>intro bound<;>linarith
  dsimp only [K] at xP;simp only [xP,hr,and_true]
 ·simp only [nt,lt_self_iff_false,if_false,if_true]
  refine ⟨le_rfl,?_⟩;intro a;rw [OMA.a6.d6 _ _ le_rfl];simp only [neg_lt_zero,k8,(k8 _).le,and_self,if_true,
   sub_zero,ZMod.val_lt]
 ·let K:= ov q β
  simp only [nt,if_neg pos.not_gt,if_neg pos.ne'];refine ⟨nU _ _ _,?_⟩;intro a;rw [← ja];have hd:=(Nat.zero_le _).trans_lt (ou hq (eU false a)).1;have hl:-ay q (eD P (eU true a))<β:=
   (neg_lt_zero.mpr (k8 _)).trans pos
  have xP:eD P (eU false a)≤K↔
    β≤ay q (eD P (eU false a)):=by
   dsimp only [K]
   rw [← mh pos.ne' hd,abs_of_pos pos]
  dsimp only [K] at xP;simp only [xP,hl,true_and]
lemma uQ {P:ℕ} (hq:q≤P) (r:ZMod q):
  1/((q:ℝ)*(q+P))≤ay q (eD P r)∧
   ay q (eD P r)≤1/((q:ℝ)*(P+1)):=by
 obtain ⟨HB,H4⟩:= ou hq r
 have iI:(0:ℝ)<q:=by exact_mod_cast NeZero.pos q
 have hu:(eD P r:ℝ)≤P:=by exact_mod_cast H4
 have Hc:((P:ℝ)+1)≤q+eD P r:=by
  exact_mod_cast (show P+1≤q+eD P r by omega)
 unfold ay
 constructor<;>apply one_div_le_one_div_of_le (by positivity)<;>gcongr
end OMA.aD
end
section
namespace OMA.aD
open MeasureTheory Set Finset OMA.a6
variable {q P:ℕ} [NeZero q]
def kT (P:ℕ) (a:(ZMod q)ˣ):ℝ:=
 -ay q (eD P (eU true a))
def kK (P:ℕ) (a:(ZMod q)ˣ):ℝ:=
 ay q (eD P (eU false a))
def eW (P q:ℕ):ℝ:=1/((q:ℝ)*P)
def cL (P:ℕ) (β:ℝ) (a:(ZMod q)ˣ):ℂ:=
 aT (nt P q β).1 (nt P q β).2 (↑(a⁻¹):ZMod q)
lemma xQ (hq:q≤P) (β:ℝ) (a:(ZMod q)ˣ):
  cL P β a=if β∈Ioc (kT P a) (kK P a) then 1 else 0:=
 ((uw hq β).2 a).symm
lemma wJ (hq:q≤P) (a:(ZMod q)ˣ):
  Ioc (kT P a) (kK P a)⊆Ioc (-eW P q) (eW P q):=by
 have h1:(0:ℝ)<q:=by exact_mod_cast NeZero.pos q
 have h2:(0:ℝ)<P:=by exact_mod_cast (NeZero.pos q).trans_le hq
 have small (r:ZMod q):ay q (eD P r)≤eW P q:=by
  apply (uQ hq r).2.trans;unfold eW;apply one_div_le_one_div_of_le (by positivity);gcongr;linarith
 exact Ioc_subset_Ioc (neg_le_neg (small _)) (small _)
lemma dZ (hq:q≤P):0<eW P q:=by
 have h1:(0:ℝ)<q:=by exact_mod_cast NeZero.pos q
 have h2:(0:ℝ)<P:=by exact_mod_cast (NeZero.pos q).trans_le hq
 unfold eW;positivity
lemma cF (hq:q≤P) (a:(ZMod q)ˣ) (f:ℝ->ℂ):
  (fun β=>cL P β a*f β)=(Ioc (kT P a) (kK P a)).indicator f:=by
 funext β
 rw [xQ hq]
 by_cases m:β∈Ioc (kT P a) (kK P a)<;>simp [m]
lemma jb (hq:q≤P) (a:(ZMod q)ˣ) {f:ℝ->ℂ}
  (hf:Continuous f):
  IntervalIntegrable (fun β=>cL P β a*f β) volume (-eW P q)
   (eW P q):=by
 rw [cF hq]
 have hC:=dZ hq
 apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
 exact (hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self).indicator measurableSet_Ioc
lemma sj (hq:q≤P) (f:(ZMod q)ˣ ->ℝ->ℂ)
  (hf:∀ a,Continuous (f a)):
  (∑ a:(ZMod q)ˣ,∫ β in (kT P a)..(kK P a),f a β)=
   ∫ β in (-eW P q)..(eW P q),∑ a:(ZMod q)ˣ,
    cL P β a*f a β:=by
 rw [intervalIntegral.integral_finsetSum (fun a _=>jb hq a (hf a))]
 apply Finset.sum_congr rfl
 intro a _
 rw [cF hq]
 have hC:=dZ hq
 have hl:0< -kT P a:=by
  simp only [kT,neg_neg];exact k8 _
 have hr:0<kK P a:=k8 _
 rw [intervalIntegral.integral_of_le (by linarith:kT P a≤kK P a),
  intervalIntegral.integral_of_le (by linarith:-eW P q≤eW P q),
  setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr (wJ hq a)]
end OMA.aD
end
section
namespace OMA.aI
open OMA.ah OMA.bE OMA.af OMA.aD OMA.aB
open Finset MeasureTheory AddCircle Set
open scoped Interval
def gN (p q:ℕ) [NeZero q] (θ:Fin 4->ℝ) (β:ℝ):ℂ:=
 ∑ s:(ZMod q)ˣ,cL p β s*kP p θ (β+((s:ZMod q).val:ℝ)/q)
lemma w1 {p q:ℕ} [NeZero q] (hp:0<p) (uP:q≤p) (θ:Fin 4->ℝ) (β:ℝ):
  ‖gN p q θ β‖≤eO p q*lh p q θ β:=by
 let ρ:=1/(p:ℝ)^2
 have k1:0<ρ:=by dsimp [ρ];positivity
 let a:=(nt p q β).1
 let L:=(nt p q β).2
 let D (k:Fin 4->ℤ):=∏ i:Fin 4,aK q (eB ρ β) (θ i) (k i)
 let M (k:Fin 4->ℤ):=aW q a L ((p:ZMod q)^2) (fun i=>(k i:ZMod q))
 have hd:Summable (fun k=>‖D k‖):=cS _
  (fun i=>k6 q _ (nc k1 β) (θ i))
 have hL:L≤q:=(uw uP β).1
 have hsum:‖∑' k:Fin 4->ℤ,M k*D k‖≤
   (eO p q*(q:ℝ)^4)*∑' k,‖D k‖:=sP p q a L hL D hd
 have eq:gN p q θ β=
   fourier (-((p^2:ℕ):ℤ)) (β:UnitAddCircle)*
    (e3 q (eB ρ β)^4*∑' k:Fin 4->ℤ,M k*D k):=by
  have hcast:(((p^2:ℕ):ℤ):ZMod q)=(p:ZMod q)^2:=by norm_cast
  have four:=cT q a L ((p^2:ℕ):ℤ) ρ β k1 θ
  rw [hcast] at four
  simpa only [gN,kP,cL,bu,ρ,M,D,a,L,
   add_comm β] using four
 rw [eq,norm_mul,norm_mul,fourier_apply,Circle.norm_coe,one_mul,gL]
 have hq:(0:ℝ)<q:=by exact_mod_cast NeZero.pos q
 calc
  _≤((q:ℝ)^4*‖eB ρ β‖^2)⁻¹*
    ((eO p q*(q:ℝ)^4)*∑' k,‖D k‖):=
   mul_le_mul_of_nonneg_left hsum (by positivity)
  _=_:=by
   change _=eO p q*((‖eB ρ β‖^2)⁻¹*∑' k,‖D k‖);rw [mul_inv_rev];field_simp
def ta (p q:ℕ) [NeZero q] (θ:Fin 4->ℝ):ℂ:=
 ∫ β in (-eW p q)..eW p q,gN p q θ β
lemma sV:∃ K>(0:ℝ),∀ (p q:ℕ) [NeZero q],0<p->q≤p→
  ∀ θ:Fin 4->ℝ,‖ta p q θ‖/(p:ℝ)^2≤
   K*eO p q*a9 ((p:ℝ)*e7 q θ):=by
 obtain ⟨K,hK,major⟩:=mb
 refine ⟨K,hK,?_⟩
 intro p q _ hp uP θ
 have zh:0<(p:ℝ):=by exact_mod_cast hp
 have RF:(q:ℝ)≤p:=by exact_mod_cast uP
 let I:=Set.Ioc (-eW p q) (eW p q)
 let d:=e7 q θ
 have hr:=dZ uP
 have vl:=((oY zh d).const_mul (K*eO p q)).restrict (s:=I)
 have estimate:‖∫ β in I,gN p q θ β‖≤∫ β in I,(K*eO p q)*k9 p d β:=by
  apply norm_integral_le_of_norm_le vl;filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc:MeasurableSet I)] with β Cr
  have RG: |β|≤1/((q:ℝ)*p):=abs_le.mpr ⟨Cr.1.le,Cr.2⟩
  exact (w1 hp uP θ β).trans
   ((mul_le_mul_of_nonneg_left (major p q θ β zh RF RG) (nM p q)).trans_eq (by ring))
 rw [ta,intervalIntegral.integral_of_le (by linarith:-eW p q≤eW p q)]
 calc
  _≤(∫ β in I,(K*eO p q)*k9 p d β)/(p:ℝ)^2:=
   div_le_div_of_nonneg_right estimate (sq_nonneg _)
  _=(K*eO p q)*((∫ β in I,k9 p d β)/(p:ℝ)^2):=by rw [integral_const_mul];ring
  _≤_:=mul_le_mul_of_nonneg_left (xm zh d I) (mul_nonneg hK.le (nM p q))
end OMA.aI
end
section
namespace OMA.aI
open Finset Filter OMA.aB
open scoped Topology
lemma oB {p:ℕ} (hp:p.Prime) (kj:2<p)
  (θ:Fin 4->ℝ):
  |i8 p θ| ≤‖nq (p^2) θ‖/(p:ℝ)^2:=by
 have Hm:0<(p:ℝ):=by exact_mod_cast hp.pos
 have card:(Fintype.card (kG p):ℝ)=8*(1+p+(p:ℝ)^2):=by
  exact_mod_cast el.l7 hp kj
 have LZ:(p:ℝ)^2≤(Fintype.card (kG p):ℝ):=by
  rw [card];nlinarith [sq_nonneg (p:ℝ)]
 have Ou:(nq (p^2) θ).re=∑ z:kG p,Real.cos (u9 p θ z):=by
  change (o4 p θ).re=_;simp only [o4,Complex.re_sum,Complex.exp_ofReal_mul_I_re]
 have RH: |(Fintype.card (kG p):ℝ)| =(Fintype.card (kG p):ℝ):=
  abs_of_nonneg (Nat.cast_nonneg _)
 rw [i8,<-Ou,one_div_mul_eq_div,abs_div,RH]
 exact (div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) (Nat.cast_nonneg _)).trans
  (div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos Hm) LZ)
lemma p5 (E:ℝ->ℝ) (anti:AntitoneOn E (Set.Ici 0))
  (S:Finset ℕ) (w radius:ℕ->ℝ) {R:ℝ} (hR:0≤R)
  (hw:∀ q∈S,0≤w q) (far:∀ q∈S,R≤radius q):
  (∑ q∈S,w q*E (radius q))≤(∑ q∈S,w q)*E R:=by
 rw [Finset.sum_mul]
 exact sum_le_sum fun q hq=>mul_le_mul_of_nonneg_left
  (anti hR (hR.trans (far q hq)) (far q hq)) (hw q hq)
def xR (E:ℝ->ℝ):Prop:=
 ∀ δ:ℝ,0<δ->∃ Q:ℕ,0<Q∧∃ A:ℝ,∃ P:ℕ,
  ∀ p:ℕ,P≤p->p.Prime->2<p->∀ R:ℝ,0<R->∀ θ:Fin 4->ℝ,
   (∀ k:ℕ,0<k->k≤Q->R≤(p:ℝ)*e7 k θ)→
   ‖nq (p^2) θ‖/(p:ℝ)^2≤A*E R+δ
lemma pl (E:ℝ->ℝ) (hE:Tendsto E atTop (𝓝 0))
  (split:xR E):OMA.aV.H1:=by
 change se i8
 intro e he
 obtain ⟨Q,hQ,A,P,Fz⟩:=split (e/2) (by linarith)
 have small:Tendsto (fun R:ℝ=>A*E R) atTop (𝓝 0):=by
  simpa using hE.const_mul A
 obtain ⟨RI,Ov⟩:=eventually_atTop.mp (small.eventually_lt_const (show 0<e/2 by linarith))
 let R:=max RI 1
 have hR:0<R:=lt_of_lt_of_le zero_lt_one (le_max_right _ _)
 have cG:A*E R<e/2:= Ov R (le_max_left _ _)
 refine ⟨Q.factorial,R,Nat.factorial_pos _,hR,P,?_⟩
 intro p U3 hp kj θ outside
 have Hm:(0:ℝ)<p:=by exact_mod_cast hp.pos
 have far (k:ℕ) (hk:0<k) (U4:k≤Q):R≤(p:ℝ)*e7 k θ:=by
  have g:=gJ hk (Nat.factorial_pos _) (Nat.dvd_factorial hk U4) outside;simpa only [mul_comm (e7 k θ)] using (div_le_iff₀ Hm).mp g
 exact (oB hp kj θ).trans<|
  (Fz p U3 hp kj R hR θ far).trans (by linarith)
end OMA.aI
end
section
namespace OMA.aI
open Finset MeasureTheory OMA.aB OMA.bE
lemma uR (R:ℝ):0≤a9 R:=
 integral_nonneg fun u=>o5 (by positivity) (by norm_num) _ _ u
lemma gO:AntitoneOn a9 (Set.Ici 0):=by
 intro R hR T hT U5;have nZ:R^2≤T^2:=(sq_le_sq₀ hR hT).mpr U5;apply integral_mono (nP (by positivity) (by norm_num) (by norm_num) T)
  (nP (by positivity) (by norm_num) (by norm_num) R)
 intro u;unfold kh;apply mul_le_mul_of_nonneg_left _ (by positivity);apply Real.exp_le_exp.mpr;exact mul_le_mul_of_nonpos_left nZ (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
def lk:Prop:=
 ∃ K>(0:ℝ),∀ p:ℕ,p.Prime->2<p->∀ θ:Fin 4->ℝ,
  ‖nq (p^2) θ‖/(p:ℝ)^2≤
   K*∑ q∈Icc 1 p,eO p q*a9 ((p:ℝ)*e7 q θ)
lemma o0 (bound:lk):xR a9:=by
 obtain ⟨K,hK,bound⟩:=bound;obtain ⟨B,hB,total⟩:=r7;let M:=a9 0+1;have hM:0<M:=by dsimp [M];linarith [uR 0]
 intro δ kQ;let τ:=δ/(K*M);have p8:0<τ:=div_pos kQ (mul_pos hK hM);obtain ⟨Q,hQ,tail⟩:=sO τ p8;refine ⟨Q,hQ,K*B,Q,?_⟩;intro p U6 hp kj R hR θ far;let:Fact p.Prime:=⟨hp⟩;have L0:=hp.odd_of_ne_two (by omega);let S:=Icc 1 p;let H:=S.filter (fun q=>q≤Q);let T:=S.filter (fun q=>¬ q≤Q);let r (q:ℕ):=(p:ℝ)*e7 q θ;let w:=eO p;let f (q:ℕ):=w q*a9 (r q);have bounds {q:ℕ} (hq:q∈S):0<q∧q≤p:=mem_Icc.mp hq;have JH (q:ℕ) (hq:q∈H):R≤r q:=by
  obtain ⟨hs,hle⟩:=mem_filter.mp hq;exact far q (bounds hs).1 hle
 have head:∑ q∈H,f q≤B*a9 R:=by
  calc
   _≤(∑ q∈H,w q)*a9 R:=p5 a9 gO
    H w r hR.le (fun q _=>nM _ _) JH
   _≤_:=mul_le_mul_of_nonneg_right
    (total p L0 H (fun _ hq=>bounds (mem_filter.mp hq).1)) (uR R)
 have DZ:∑ q∈T,w q≤τ:=by
  apply le_of_lt (tail p L0 U6 T ?_);intro q hq;obtain ⟨hs,hn⟩:=mem_filter.mp hq;exact ⟨by omega,(bounds hs).2⟩
 have FF:∑ q∈T,f q≤τ*M:=by
  calc
   _≤∑ q∈T,w q*M:=by
    apply sum_le_sum;intro q _;have hr:0≤r q:=mul_nonneg (Nat.cast_nonneg _) (o3 _ _);have small:=gO (Set.mem_Ici.mpr (le_refl (0:ℝ))) (Set.mem_Ici.mpr hr) hr;exact mul_le_mul_of_nonneg_left (small.trans (by dsimp [M];linarith)) (nM _ _)
   _=(∑ q∈T,w q)*M:=(Finset.sum_mul ..).symm
   _≤_:=mul_le_mul_of_nonneg_right DZ hM.le
 have split:(∑ q∈H,f q)+(∑ q∈T,f q)=∑ q∈S,f q:=sum_filter_add_sum_filter_not S _ _;have major:‖nq (p^2) θ‖/(p:ℝ)^2≤K*(∑ q∈S,f q):=bound p hp kj θ;rw [← split] at major
 calc
  _≤K*(B*a9 R+τ*M):=major.trans (mul_le_mul_of_nonneg_left (add_le_add head FF) hK.le)
  _=_:=by dsimp [τ];field_simp
lemma gq (bound:lk):
  OMA.aV.H1:=
 pl a9 xN (o0 bound)
end OMA.aI
end
section
namespace OMA.aI
open Finset MeasureTheory OMA.aB OMA.bE
def dH:Prop:=
 ∃ K>(0:ℝ),∀ p:ℕ,p.Prime->2<p->∀ θ:Fin 4->ℝ,
  ∃ I:ℕ->ℂ,
   (∫ x in (0:ℝ)..1,kP p θ x)=∑ q∈Icc 1 p,I q∧
   ∀ q∈Icc 1 p,‖I q‖/(p:ℝ)^2≤
    K*eO p q*a9 ((p:ℝ)*e7 q θ)
lemma o1 (cells:dH):lk:=by
 obtain ⟨K,hK,cells⟩:=cells;refine ⟨Real.exp 1*K,mul_pos (Real.exp_pos _) hK,?_⟩;intro p hp kj θ;obtain ⟨I,hI,Fz⟩:=cells p hp kj θ;have shell:=(oX hp.pos θ).symm.trans hI;have sn:=congrArg norm shell;rw [norm_mul,Complex.norm_exp] at sn;simp only [Complex.neg_re,Complex.one_re] at sn;have cancel:Real.exp 1*Real.exp (-1)=1:=by rw [← Real.exp_add];norm_num
 have remove:‖nq (p^2) θ‖=Real.exp 1*‖∑ q∈Icc 1 p,I q‖:=by
  rw [← sn,<-mul_assoc,cancel,one_mul]
 rw [remove,mul_div_assoc,mul_assoc];apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
 calc
  ‖∑ q∈Icc 1 p,I q‖/(p:ℝ)^2≤(∑ q∈Icc 1 p,‖I q‖)/(p:ℝ)^2:=
   div_le_div_of_nonneg_right (norm_sum_le _ _) (sq_nonneg _)
  _=∑ q∈Icc 1 p,‖I q‖/(p:ℝ)^2:=Finset.sum_div ..
  _≤∑ q∈Icc 1 p,K*eO p q*a9 ((p:ℝ)*e7 q θ):=
   sum_le_sum Fz
  _=K*∑ q∈Icc 1 p,eO p q*a9 ((p:ℝ)*e7 q θ):=by
   simp only [Finset.mul_sum,mul_assoc]
lemma fI (cells:dH):
  OMA.aV.H1:=
 gq (o1 cells)
end OMA.aI
end
section
namespace OMA.aD
def km (a:ℤ) (q:ℕ):ℝ:=(a:ℝ)/(q:ℝ)
lemma uB {a b c:ℤ} {q r s:ℕ}
  (hq:0<q) (hr:0<r) (hs:0<s)
  (det:b*q-a*r=1)
  (left:km a q<km c s) (right:km c s<km b r):
  q+r≤ s:=by
 have iI:(0:ℝ)<q:=by exact_mod_cast hq
 have H7:(0:ℝ)<r:=by exact_mod_cast hr
 have Pg:(0:ℝ)<s:=by exact_mod_cast hs
 have left' :a*(s:ℤ)<c*(q:ℤ):=by
  exact_mod_cast (div_lt_div_iff₀ iI Pg).mp left
 have right' :c*(r:ℤ)<b*(s:ℤ):=by
  exact_mod_cast (div_lt_div_iff₀ Pg H7).mp right
 have l:1≤c*(q:ℤ)-a*s:=by omega
 have u:1≤b*(s:ℤ)-c*r:=by omega
 have L:=mul_le_mul_of_nonneg_left l (show (0:ℤ)≤r by positivity)
 have U:=mul_le_mul_of_nonneg_left u (show (0:ℤ)≤q by positivity)
 have eq:(q:ℤ)*(b*s-c*r)+(r:ℤ)*(c*q-a*s)=s:=by
  linear_combination (s:ℤ)*det
 exact_mod_cast (show (q:ℤ)+(r:ℤ)≤ s by linarith [U,L,eq])
lemma Br {a b:ℤ} {q r:ℕ} (hq:0<q) (hr:0<r)
  (det:b*q-a*r=1):
  km b r-km a q=1/((q:ℝ)*r):=by
 have h:(b:ℝ)*q-a*r=1:=by exact_mod_cast det
 unfold km
 field_simp
 linear_combination h
lemma jJ {a b:ℤ} {q r:ℕ} (hq:0<q) (hr:0<r)
  (det:b*q-a*r=1):
  km (a+b) (q+r)-km a q=1/((q:ℝ)*(q+r))∧
  km b r-km (a+b) (q+r)=1/((r:ℝ)*(q+r)):=by
 have h₁ :(a+b)*(q:ℤ)-a*((q+r:ℕ):ℤ)=1:=by push_cast;linear_combination det
 have h₂ :b*((q+r:ℕ):ℤ)-(a+b)*r=1:=by push_cast;linear_combination det
 constructor
 ·simpa only [Nat.cast_add] using Br hq (by omega:0<q+r) h₁
 ·simpa only [Nat.cast_add,mul_comm (r:ℝ)] using Br (by omega:0<q+r) hr h₂
structure jc (P:ℕ) where
 a:ℤ
 q:ℕ
 b:ℤ
 r:ℕ
 hq:0<q
 hr:0<r
 Hn:q≤P
 r_le:r≤P
 det:b*q-a*r=1
 maximal:P<q+r
lemma jc.D0 {P:ℕ} (g:jc P) {c:ℤ} {s:ℕ}
  (hs:0<s) (hP:s≤P):
  ¬(km g.a g.q<km c s∧km c s<km g.b g.r):=by
 intro ⟨hl,hr⟩
 exact (Nat.not_lt_of_ge ((uB g.hq g.hr hs g.det hl hr).trans hP)) g.maximal
lemma g0 (P:ℕ) (x:ℝ) (a b:ℤ) (q r:ℕ)
  (hq:0<q) (hr:0<r) (Ph:q≤P) (Pj:r≤P) (det:b*q-a*r=1)
  (xl:km a q≤x) (xr:x≤km b r):
  ∃ g:jc P,km a q≤km g.a g.q∧
   km g.a g.q≤x∧x≤km g.b g.r∧km g.b g.r≤km b r:=by
 by_cases last:P<q+r
 ·exact ⟨⟨a,q,b,r,hq,hr,Ph,Pj,det,last⟩,le_rfl,xl,xr,le_rfl⟩
 ·have hsum:q+r≤P:=by omega
  have hm:0<q+r:=by omega
  obtain ⟨lower,upper⟩:=jJ hq hr det;have hl:km a q≤km (a+b) (q+r):=by linarith [show 0≤1/((q:ℝ)*(q+r)) by positivity]
  have hu:km (a+b) (q+r)≤km b r:=by linarith [show 0≤1/((r:ℝ)*(q+r)) by positivity]
  by_cases hit:x≤km (a+b) (q+r)
  ·have d:(a+b)*(q:ℤ)-a*((q+r:ℕ):ℤ)=1:=by push_cast;linear_combination det
   obtain ⟨g,ha,hx,hy,hb⟩:=g0 P x a (a+b) q (q+r) hq hm Ph hsum d xl hit;exact ⟨g,ha,hx,hy,hb.trans hu⟩
  ·have d:b*((q+r:ℕ):ℤ)-(a+b)*r=1:=by push_cast;linear_combination det
   obtain ⟨g,ha,hx,hy,hb⟩:=g0 P x (a+b) b (q+r) r hm hr hsum Pj d (le_of_not_ge hit) xr;exact ⟨g,hl.trans ha,hx,hy,hb⟩
termination_by P+1-(q+r)
decreasing_by all_goals omega
lemma xS {P:ℕ} (hP:0<P) {x:ℝ} (hx:x∈Set.Icc (0:ℝ) 1):
  ∃ g:jc P,0≤km g.a g.q∧km g.a g.q≤x∧
   x≤km g.b g.r∧km g.b g.r≤1:=by
 simpa [km] using g0 P x 0 1 1 1 (by decide) (by decide) hP hP (by decide)
  (by simpa [km] using hx.1) (by simpa [km] using hx.2)
end OMA.aD
end
section
namespace OMA.aD
open Finset MeasureTheory
open scoped Interval
def fractions (P:ℕ):Finset ℚ:=
 (Icc 1 P).biUnion fun q=>(range (q+1)).image fun a:ℕ=>(a:ℚ)/q
lemma aZ {P:ℕ} {x:ℚ}:
  x∈fractions P↔∃ q:ℕ,0<q∧q≤P∧∃ a:ℕ,a≤q∧(a:ℚ)/q=x:=by
 simp only [fractions,mem_biUnion,mem_Icc,mem_image,mem_range,Nat.lt_succ_iff]
 grind
lemma kL {P:ℕ} {x:ℚ} (hx:x∈fractions P):0≤x∧x≤1:=by
 obtain ⟨q,hq,_,a,ha,rfl⟩:=aZ.mp hx;have iI:(0:ℚ)<q:=by exact_mod_cast hq
 exact ⟨by positivity,(div_le_iff₀ iI).mpr (by simpa using (show (a:ℚ)≤q by exact_mod_cast ha))⟩
structure Order (P:ℕ) where
 last:ℕ
 positive:0<last
 center:ℕ->ℚ
 pn:center 0=0
 mn:center last=1
 strict:∀ {i j},i<j->j≤last->center i<center j
 bounded:∀ i,center i∈fractions P
 exhaustive:∀ x∈fractions P,∃ i≤last,center i=x
def order (P:ℕ) (hP:0<P):Order P:=by
 let s:=fractions P;have hz:(0:ℚ)∈s:=aZ.mpr ⟨1,by decide,hP,0,by decide,by norm_num⟩;have hu:(1:ℚ)∈s:=aZ.mpr ⟨1,by decide,hP,1,by decide,by norm_num⟩;have hn:1<s.card:=Finset.one_lt_card.mpr ⟨0,hz,1,hu,by norm_num⟩;let N:=s.card-1;have n6:s.card=N+1:=by dsimp [N];omega
 let e:=s.orderEmbOfFin n6;let idx (i:ℕ):Fin (N+1):=⟨min i N,by omega⟩;let f (i:ℕ):ℚ:=e (idx i);have all (x:ℚ) (h:x∈s):∃ i≤N,f i=x:=by
  have h' :x∈Set.range e:=by rw [show Set.range e=(s:Set ℚ) from s.range_orderEmbOfFin n6];exact h
  obtain ⟨j,hj⟩:=h';have Pk:j.val≤N:=by have:=j.isLt;omega
  refine ⟨j.val,Pk,?_⟩;have eq:idx j.val=j:=Fin.ext (min_eq_left Pk);exact (congrArg e eq).trans hj
 have mem (i:ℕ):f i∈s:=s.orderEmbOfFin_mem n6 _;have mono:Monotone f:=by
  intro i j hij;exact e.monotone (show (idx i).val≤(idx j).val from min_le_min_right N hij)
 refine ⟨N,by dsimp [N];omega,f,?_,?_,?_,mem,all⟩
 ·obtain ⟨j,_,hj⟩:=all 0 hz
  exact le_antisymm ((mono (Nat.zero_le j)).trans hj.le) (kL (mem _)).1
 ·obtain ⟨j,hj,he⟩:=all 1 hu
  exact le_antisymm (kL (mem _)).2 (he.ge.trans (mono hj))
 ·intro i j hij hj
  apply e.strictMono;change min i N< min j N;simpa only [min_eq_left hj,min_eq_left (le_trans hij.le hj)] using hij
lemma Order.xT {P:ℕ} (o:Order P) {i:ℕ} (hi:i<o.last)
  {x:ℚ} (hx:x∈fractions P):¬(o.center i<x∧x<o.center (i+1)):=by
 obtain ⟨j,hj,rfl⟩:= o.exhaustive _ hx
 intro h
 rcases lt_trichotomy j i with hl|rfl|hr
 ·exact (o.strict hl hi.le).not_gt h.1
 ·exact h.1.false
 ·rcases lt_or_eq_of_le (show i+1≤j by omega) with hl|rfl
  ·exact (o.strict hl hj).not_gt h.2
  ·exact h.2.false
def mediant (x y:ℚ):ℝ:=
 ((x:ℝ)*x.den+(y:ℝ)*y.den)/((x.den:ℝ)+y.den)
lemma xU (x y:ℚ):
  mediant x y=((x.num:ℝ)+y.num)/((x.den:ℝ)+y.den):=by
 have hx:(x.den:ℝ)≠0:=by exact_mod_cast x.den_nz
 have hy:(y.den:ℝ)≠0:=by exact_mod_cast y.den_nz
 simp [mediant,Rat.cast_def,hx,hy]
lemma xV {x y:ℚ} (h:x<y):(x:ℝ)< mediant x y∧mediant x y<(y:ℝ):=by
 have h' :(x:ℝ)<(y:ℝ):=by exact_mod_cast h
 have hx:(0:ℝ)<x.den:=by exact_mod_cast x.den_pos
 have hy:(0:ℝ)<y.den:=by exact_mod_cast y.den_pos
 rw [mediant,lt_div_iff₀ (add_pos hx hy),div_lt_iff₀ (add_pos hx hy)];constructor
 ·nlinarith [mul_lt_mul_of_pos_right h' hy]
 ·nlinarith [mul_lt_mul_of_pos_right h' hx]
def Order.cut {P:ℕ} (o:Order P) (i:ℕ):ℝ:=
 if i=0 then 0 else if i≤o.last then mediant (o.center (i-1)) (o.center i) else 1
@[simp] theorem Order.Ho {P:ℕ} (o:Order P):o.cut 0=0:=by simp [Order.cut]
@[simp] theorem Order.Ct {P:ℕ} (o:Order P):o.cut (o.last+1)=1:=by simp [Order.cut]
lemma Order.Bs {P:ℕ} (o:Order P) {i:ℕ} (hi:i<o.last):
 o.cut (i+1)=mediant (o.center i) (o.center (i+1)):=by simp [Order.cut,hi]
lemma Order.Cu {P:ℕ} (o:Order P) (i:ℕ):o.cut i∈Set.Icc (0:ℝ) 1:=by
 cases i with
 | zero=>simp
 | succ j=>
  by_cases h:j<o.last
  ·have ht:=xV (o.strict (Nat.lt_succ_self j) h)
   rw [o.Bs h];have h1:=(kL (o.bounded j)).1;have h2:=(kL (o.bounded (j+1))).2;exact ⟨(show (0:ℝ)≤o.center j by exact_mod_cast h1).trans ht.1.le,
    ht.2.le.trans (by exact_mod_cast h2)⟩
  ·simp [Order.cut,show ¬(j+1≤o.last) by omega]
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma Order.integral_eq_sum {P:ℕ} (o:Order P) {f:ℝ->E}
  (hf:IntervalIntegrable f volume 0 1):
  (∫ x in (0:ℝ)..1,f x)=
  ∑ i∈range (o.last+1),∫ β in (o.cut i-(o.center i:ℝ))..(o.cut (i+1)-(o.center i:ℝ)),
   f (β+(o.center i:ℝ)):=by
 simp only [intervalIntegral.integral_comp_add_right,sub_add_cancel]
 have hint (i:ℕ) (_:i<o.last+1):IntervalIntegrable f volume (o.cut i) (o.cut (i+1)):=by
  apply hf.mono_set;rw [Set.uIcc_of_le (by norm_num:(0:ℝ)≤1)];exact Set.uIcc_subset_Icc (o.Cu _) (o.Cu _)
 simpa only [o.Ho,o.Ct] using (intervalIntegral.sum_integral_adjacent_intervals hint).symm
end OMA.aD
end
section
namespace OMA.aD
open Finset MeasureTheory
def nQ (a:ℤ) (q:ℕ):ℚ:=(a:ℚ)/q
lemma tf (a:ℤ) (q:ℕ):km a q=(nQ a q:ℝ):=by
 simp [km,nQ]
lemma tg {P q:ℕ} {a:ℤ} (hq:0<q) (hp:q≤P)
  (h0:0≤km a q) (h1:km a q≤1):nQ a q∈fractions P:=by
 have p:(0:ℝ)<q:=by exact_mod_cast hq
 have a0:0≤a:=by
  exact_mod_cast (nonneg_of_mul_nonneg_left (show (0:ℝ)≤a*(q:ℝ)⁻¹ by simpa [km,div_eq_mul_inv] using h0) (inv_pos.mpr p))
 have aq:a≤q:=by
  exact_mod_cast (show (a:ℝ)≤q by simpa using (div_le_iff₀ p).mp h1)
 have ca:(a.toNat:ℤ)=a:=Int.toNat_of_nonneg a0
 refine aZ.mpr ⟨q,hq,hp,a.toNat,by omega,?_⟩
 unfold nQ
 congr 1
 exact_mod_cast ca
lemma pJ {a:ℤ} {q:ℕ} (hq:0<q)
  (h:IsCoprime a (q:ℤ)):
  (nQ a q).num=a∧(nQ a q).den=q:=by
 have hc:=Int.isCoprime_iff_nat_coprime.mp h
 have hp:(0:ℤ)<q:=by exact_mod_cast hq
 constructor
 ·simpa [nQ] using Rat.num_div_eq_of_coprime hp hc
 ·have e:((nQ a q).den:ℤ)=q:=by simpa [nQ] using Rat.den_div_eq_of_coprime hp hc
  exact_mod_cast e
lemma Order.c3 {P:ℕ} (o:Order P) {i:ℕ} (hi:i<o.last):
  ∃ g:jc P,g.a=(o.center i).num∧g.q=(o.center i).den∧
   g.b=(o.center (i+1)).num∧g.r=(o.center (i+1)).den:=by
 let l:= o.center i
 let r:= o.center (i+1)
 let x:=((l:ℝ)+(r:ℝ))/2
 have hp:0<P:=by
  obtain ⟨q,hq,hle,_⟩:=aZ.mp (o.bounded 0);omega
 have lr:(l:ℝ)<(r:ℝ):=by exact_mod_cast o.strict (Nat.lt_succ_self i) hi
 have lx:(l:ℝ)<x:=by dsimp [x];linarith
 have xr:x<(r:ℝ):=by dsimp [x];linarith
 have l0:(0:ℝ)≤l:=by exact_mod_cast (kL (o.bounded i)).1
 have r1:(r:ℝ)≤1:=by exact_mod_cast (kL (o.bounded (i+1))).2
 obtain ⟨g,ga,gl,gr,gb⟩:=xS hp (show x∈Set.Icc 0 1 from ⟨l0.trans lx.le,xr.le.trans r1⟩)
 let A:=nQ g.a g.q
 let B:=nQ g.b g.r
 have am:A∈fractions P:=tg g.hq g.Hn ga (gl.trans (gr.trans gb))
 have bm:B∈fractions P:=tg g.hr g.r_le (ga.trans (gl.trans gr)) gb
 rw [tf] at gl
 rw [tf] at gr
 change (A:ℝ)≤x at gl
 change x≤(B:ℝ) at gr
 have gn (v:ℚ) (hv:v∈fractions P):¬((A:ℝ)<(v:ℝ)∧(v:ℝ)<(B:ℝ)):=by
  obtain ⟨d,hd,hp,c,_,rfl⟩:=aZ.mp hv;simpa [A,B,nQ,km] using g.D0 (c:=(c:ℤ)) hd hp
 have on (v:ℚ) (hv:v∈fractions P):¬((l:ℝ)<(v:ℝ)∧(v:ℝ)<(r:ℝ)):=by
  exact_mod_cast o.xT hi hv
 have al:(A:ℝ)=(l:ℝ):=by
  apply le_antisymm
  ·by_contra! h
   exact on A am ⟨h,gl.trans_lt xr⟩
  ·by_contra! h
   exact gn l (o.bounded _) ⟨h,lx.trans_le gr⟩
 have br:(B:ℝ)=(r:ℝ):=by
  apply le_antisymm
  ·by_contra! h
   exact gn r (o.bounded _) ⟨gl.trans_lt xr,h⟩
  ·by_contra! h
   exact on B bm ⟨lx.trans_le gr,h⟩
 have Er:A=l:=by exact_mod_cast al
 have KF:B=r:=by exact_mod_cast br
 have hA:=pJ g.hq (show IsCoprime g.a (g.q:ℤ) from
  ⟨-(g.r:ℤ),g.b,by linear_combination g.det⟩)
 have hB:=pJ g.hr (show IsCoprime g.b (g.r:ℤ) from
  ⟨(g.q:ℤ),-g.a,by linear_combination g.det⟩)
 change A.num=g.a∧A.den=g.q at hA
 change B.num=g.b∧B.den=g.r at hB
 rw [Er] at hA
 rw [KF] at hB
 exact ⟨g,hA.1.symm,hA.2.symm,hB.1.symm,hB.2.symm⟩
lemma Order.dS {P:ℕ} (o:Order P) {i:ℕ} (hi:i<o.last):
  let q:=(o.center i).den
  let r:=(o.center (i+1)).den
  o.cut (i+1)-(o.center i:ℝ)=1/((q:ℝ)*(q+r))∧
  (o.center (i+1):ℝ)-o.cut (i+1)=1/((r:ℝ)*(q+r)):=by
 obtain ⟨g,ha,hq,hb,hr⟩:= o.c3 hi
 have L4:=jJ g.hq g.hr g.det
 rw [ha,hq,hb,hr] at L4
 rw [o.Bs hi,xU]
 simpa [km,Rat.cast_def,Int.cast_add,Nat.cast_add] using L4
end OMA.aD
end
section
namespace OMA.aD
open Finset MeasureTheory
def kU (P:ℕ):ℝ:=1/((P:ℝ)+1)
lemma Order.FH {P:ℕ} (o:Order P):o.cut 1=kU P:=by
 obtain ⟨g,ha,hq,hb,hr⟩:= o.c3 o.positive;have q1:g.q=1:=by simpa [o.pn] using hq
 have rP:g.r=P:=by have hm:=g.maximal;have hu:=g.r_le;omega
 have small:(o.center 1).den=P:=hr.symm.trans rP;have eq:=(o.dS o.positive).1;simpa [o.pn,small,kU,add_comm] using eq
lemma Order.Hp {P:ℕ} (o:Order P):(1:ℝ)-o.cut o.last=kU P:=by
 let j:= o.last-1;have hj:j+1=o.last:=by have:= o.positive;dsimp [j];omega
 have jl:j<o.last:=by omega
 obtain ⟨g,ha,hq,hb,hr⟩:= o.c3 jl;have r1:g.r=1:=by simpa [hj,o.mn] using hr
 have qP:g.q=P:=by have hm:=g.maximal;have hu:=g.Hn;omega
 have small:(o.center j).den=P:=hq.symm.trans qP;have eq:=(o.dS jl).2;simpa [hj,o.mn,small,kU,add_comm] using eq
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma Order.sW {P:ℕ} (o:Order P) {f:ℝ->E}
  (uz:Function.Periodic f 1) (hf:IntervalIntegrable f volume 0 1):
  (∫ x in (0:ℝ)..1,f x)=(∫ β in-kU P..kU P,f β)+
  ∑ i∈Ioo 0 o.last,∫ β in (o.cut i-(o.center i:ℝ))..(o.cut (i+1)-(o.center i:ℝ)),
   f (β+(o.center i:ℝ)):=by
 let A (i:ℕ):=∫ β in (o.cut i-(o.center i:ℝ))..(o.cut (i+1)-(o.center i:ℝ)),
   f (β+(o.center i:ℝ))
 have z:A 0=∫ β in (0:ℝ)..kU P,f β:=by simp [A,o.FH]
 have top:A o.last=∫ β in-kU P..(0:ℝ),f β:=by
  have neg:o.cut o.last-1=-kU P:=by linarith [o.Hp]
  have shift:∀ β,f (β+1)=f β:=uz;simp only [A,o.mn,Rat.cast_one,o.Ct,sub_self,neg,shift]
 have bound (a b:ℝ):=uz.intervalIntegrable₀ (by norm_num:(1:ℝ)≠0) hf a b
 have joined:=intervalIntegral.integral_add_adjacent_intervals
  (bound (-kU P) 0) (bound 0 (kU P))
 have inner:Ico 1 o.last=Ioo 0 o.last:=by ext i;simp only [mem_Ico,mem_Ioo];omega
 have mid:∑ i∈range o.last,A i=A 0+∑ i∈Ioo 0 o.last,A i:=by
  rw [← Nat.Ico_zero_eq_range,Finset.sum_eq_sum_Ico_succ_bot o.positive,inner]
 calc
  _=∑ i∈range (o.last+1),A i:= o.integral_eq_sum hf
  _=A 0+(∑ i∈Ioo 0 o.last,A i)+A o.last:=by rw [sum_range_succ,mid]
  _=_:=by rw [z,top,← joined];abel
end OMA.aD
end
section
namespace OMA.aD
def numeratorUnit (x:ℚ):(ZMod x.den)ˣ :=ZMod.unitOfCoprime x.num.natAbs x.reduced
lemma ic {x:ℚ} (h:0≤x):(numeratorUnit x:ZMod x.den)=(x.num:ZMod x.den):=by
 have hn:=Int.natAbs_of_nonneg (Rat.num_nonneg.mpr h);rw [numeratorUnit,ZMod.coe_unitOfCoprime,<-Int.cast_natCast,hn]
def bJ (P:ℕ) (x:ℚ) (left:Bool):ℝ:=
 ay x.den (eD P (eU left (numeratorUnit x)))
lemma Order.pK {P:ℕ} (o:Order P) {i:ℕ} (hi:i<o.last):
  let x:= o.center i
  let y:= o.center (i+1)
  eD P (eU false (numeratorUnit x))=y.den∧
  eD P (eU true (numeratorUnit y))=x.den:=by
 obtain ⟨g,ha,hq,hb,hr⟩:= o.c3 hi
 let x:= o.center i
 let y:= o.center (i+1)
 have xs:x.den≤P:=hq▸g.Hn
 have ys:y.den≤P:=hr▸g.r_le
 have big:P<x.den+y.den:=by simpa only [hq,hr] using g.maximal
 have xp:=x.den_pos
 have yp:=y.den_pos
 have e:y.num*(x.den:ℤ)-x.num*y.den=1:=by simpa only [ha,hb,hq,hr] using g.det
 have lr:=congrArg (Int.castRingHom (ZMod x.den)) e
 simp only [map_sub,map_mul,map_natCast,map_one,ZMod.natCast_self,mul_zero,zero_sub] at lr
 have rl:=congrArg (Int.castRingHom (ZMod y.den)) e
 simp only [map_sub,map_mul,map_natCast,map_one,ZMod.natCast_self,mul_zero,sub_zero] at rl
 have xx:0≤x:=(kL (o.bounded i)).1
 have yy:0≤y:=(kL (o.bounded (i+1))).1
 constructor
 ·apply gM xs _ (by omega) ys
  apply (numeratorUnit x).mulLeft_bijective.injective;change (numeratorUnit x:ZMod x.den)*(y.den:ZMod x.den)=
   (numeratorUnit x:ZMod x.den)*eU false (numeratorUnit x)
  rw [g9,ic xx];exact neg_eq_iff_eq_neg.mp lr
 ·apply gM ys _ (by omega) xs
  apply (numeratorUnit y).mulLeft_bijective.injective;change (numeratorUnit y:ZMod y.den)*(x.den:ZMod y.den)=
   (numeratorUnit y:ZMod y.den)*eU true (numeratorUnit y)
  rw [g9,ic yy];exact rl
lemma Order.xW {P:ℕ} (o:Order P) {i:ℕ} (h0:0< i) (hP:i<o.last):
  o.cut i-(o.center i:ℝ)=-bJ P (o.center i) true∧
  o.cut (i+1)-(o.center i:ℝ)=bJ P (o.center i) false:=by
 obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero h0.ne'
 have hl:j<o.last:=by omega
 have L:=(o.dS hl).2
 have R:=(o.dS hP).1
 constructor
 ·unfold bJ ay
  rw [(o.pK hl).2,add_comm ((o.center (j+1)).den:ℝ)];linarith
 ·unfold bJ ay
  rw [(o.pK hP).1];exact R
end OMA.aD
end
section
namespace OMA.aD
open Finset
abbrev dj (P:ℕ):=↥(Icc 2 P)
instance {P:ℕ} (q:dj P):NeZero q.val:=
 ⟨by have h:=(mem_Icc.mp q.property).1;omega⟩
abbrev su (P:ℕ):=(q:dj P)×(ZMod q.val)ˣ
abbrev g3 (P:ℕ):=↥((fractions P).filter (fun x=>0<x∧x<1))
def kV {P:ℕ} (q:dj P) (u:(ZMod q.val)ˣ):ℚ:=
 ⟨Int.ofNat (u:ZMod q.val).val,q.val,NeZero.ne _,ZMod.val_coe_unit_coprime u⟩
lemma nY {P:ℕ} (q:dj P) (u:(ZMod q.val)ˣ):
  kV q u=((u:ZMod q.val).val:ℚ)/(q.val:ℚ):=by
 calc
  _=((kV q u).num:ℚ)/(kV q u).den:=(Rat.num_div_den _).symm
  _=_:=by
   exact congrArg (fun z:ℚ=>z/(q.val:ℚ)) (Int.cast_natCast (R:=ℚ) (u:ZMod q.val).val)
@[simp] theorem jK {P:ℕ} (q:dj P) (u:(ZMod q.val)ˣ):
  ZMod.unitOfCoprime (kV q u).num.natAbs (kV q u).reduced=u:=
 Units.ext (ZMod.natCast_zmod_val _)
def wK {P:ℕ} (v:su P):g3 P:=by
 let q:=v.1;let u:=v.2;let a:=(u:ZMod q.val).val;have qa:=mem_Icc.mp q.property;have aq:a<q.val:=ZMod.val_lt _;have az:0<a:=by
  have H:=ZMod.val_coe_unit_coprime u;change a.Coprime q.val at H;by_contra! h;rw [Nat.le_zero.mp h,Nat.coprime_zero_left] at H;omega
 have qp:(0:ℚ)<q.val:=by exact_mod_cast (by omega:0<q.val)
 refine ⟨kV q u,mem_filter.mpr ⟨?_,?_,?_⟩⟩
 ·exact aZ.mpr ⟨q.val,by omega,qa.2,a,aq.le,(nY q u).symm⟩
 ·rw [nY]
  exact div_pos (by exact_mod_cast az) qp
 ·rw [nY,div_lt_one qp]
  exact_mod_cast aq
lemma p6 {P:ℕ}:Function.Injective (wK (P:=P)):=by
 rintro ⟨⟨q,hq⟩,u⟩ ⟨⟨r,hr⟩,v⟩ h;have eq:=congrArg Subtype.val h;have den:q=r:=congrArg Rat.den eq;subst r;let:NeZero q:=⟨by have h:=(mem_Icc.mp hq).1;omega⟩;have num:(((u:ZMod q).val):ℤ)=(v:ZMod q).val:=congrArg Rat.num eq;have uv:u=v:=Units.ext (ZMod.val_injective q (by exact_mod_cast num));subst v;rfl
lemma tZ {P:ℕ} {x:ℚ} (hx:x∈fractions P):x.den≤P:=by
 obtain ⟨d,hd,Vc,a,_,rfl⟩:=aZ.mp hx;have D:=Rat.den_dvd (a:ℤ) (d:ℤ);rw [Rat.divInt_eq_div,Int.cast_natCast,Int.cast_natCast] at D;exact (Nat.le_of_dvd hd (Int.natCast_dvd_natCast.mp D)).trans Vc
lemma pq {P:ℕ}:Function.Surjective (wK (P:=P)):=by
 rintro ⟨x,hx⟩;obtain ⟨mem,lo,hi⟩:=mem_filter.mp hx;have RK:0<x.num:=Rat.num_pos.mpr lo;have RL:(0:ℚ)<x.den:=by exact_mod_cast x.den_pos
 have small:x.num<(x.den:ℤ):=by
  have H:(x.num:ℚ)/(x.den:ℚ)<1:=by simpa only [Rat.num_div_den] using hi
  exact_mod_cast (div_lt_one RL).mp H
 have L5:(x.num.natAbs:ℤ)=x.num:=Int.natAbs_of_nonneg RK.le;have aq:x.num.natAbs<x.den:=by exact_mod_cast (L5.trans_lt small)
 let q:dj P:=⟨x.den,mem_Icc.mpr ⟨by omega,tZ mem⟩⟩;let u:(ZMod q.val)ˣ :=ZMod.unitOfCoprime x.num.natAbs x.reduced;refine ⟨⟨q,u⟩,Subtype.ext ?_⟩;change kV q u=x;apply Rat.ext
 ·change ((ZMod.unitOfCoprime x.num.natAbs x.reduced:ZMod x.den).val:ℤ)=x.num
  rw [ZMod.coe_unitOfCoprime,ZMod.val_natCast_of_lt aq,L5]
 ·rfl
def xX (P:ℕ):su P≃ g3 P:=
 Equiv.ofBijective wK ⟨p6,pq⟩
abbrev pv {P:ℕ} (o:Order P):=↥(Ioo 0 o.last)
def Order.px {P:ℕ} (o:Order P) (i:pv o):g3 P:=
 ⟨o.center i.val,by
  obtain ⟨hi,hj⟩:=mem_Ioo.mp i.property
  exact mem_filter.mpr ⟨o.bounded _,o.pn▸o.strict hi hj.le,
   o.mn▸o.strict hj le_rfl⟩⟩
lemma Order.pz {P:ℕ} (o:Order P):
  Function.Bijective o.px:=by
 constructor
 ·intro a b eq
  have he:o.center a.val= o.center b.val:=congrArg Subtype.val eq;apply Subtype.ext;rcases lt_trichotomy a.val b.val with hl|heq|hr
  ·exact False.elim ((o.strict hl (mem_Ioo.mp b.property).2.le).ne he)
  ·exact heq
  ·exact False.elim ((o.strict hr (mem_Ioo.mp a.property).2.le).ne he.symm)
 ·rintro ⟨x,hx⟩
  obtain ⟨hm,hl,hr⟩:=mem_filter.mp hx;obtain ⟨i,hi,ei⟩:= o.exhaustive x hm;have nz:i≠0:=by rintro rfl;rw [o.pn] at ei;linarith
  have ne:i≠o.last:=by rintro rfl;rw [o.mn] at ei;linarith
  exact ⟨⟨i,mem_Ioo.mpr ⟨Nat.pos_of_ne_zero nz,lt_of_le_of_ne hi ne⟩⟩,Subtype.ext ei⟩
def Order.g4 {P:ℕ} (o:Order P):pv o≃su P:=
 (Equiv.ofBijective o.px o.pz).trans (xX P).symm
lemma Order.pA {P:ℕ} (o:Order P) (i:pv o):
  kV (o.g4 i).1 (o.g4 i).2= o.center i.val:=by
 have eq:=(xX P).apply_symm_apply (o.px i)
 exact congrArg Subtype.val eq
lemma Order.sv {P:ℕ} (o:Order P) {E:Type*} [AddCommMonoid E] (f:ℚ→E):
  ∑ i∈Ioo 0 o.last,f (o.center i)=∑ q:dj P,∑ u:(ZMod q.val)ˣ,f (kV q u):=by
 classical
 rw [← Finset.sum_attach (f:=fun i=>f (o.center i)),<-Fintype.sum_sigma']
 exact Fintype.sum_equiv o.g4 _ _ (fun i=>congrArg f (o.pA i).symm)
end OMA.aD
end
section
namespace OMA.aD
open Finset MeasureTheory
abbrev ll (P:ℕ):=↥(Icc 1 P)
instance {P:ℕ} (q:ll P):NeZero q.val:=
 ⟨by have h:=(mem_Icc.mp q.property).1;omega⟩
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def mo (P:ℕ) (f:ℝ→E) (x:ℚ):E:=
 ∫ β in-bJ P x true..bJ P x false,f (β+(x:ℝ))
def k4 (P:ℕ) (f:ℝ→E) (q:ℕ):E:=
 if hz:q=0 then 0 else
  letI:NeZero q:=⟨hz⟩
  ∑ a:(ZMod q)ˣ,∫ β in (kT P a)..(kK P a),f (β+((a:ZMod q).val:ℝ)/q)
lemma fJ {q:ℕ} [NeZero q] (P:ℕ) (f:ℝ→E):
  k4 P f q=
  ∑ a:(ZMod q)ˣ,∫ β in (kT P a)..(kK P a),f (β+((a:ZMod q).val:ℝ)/q):=by
 simp only [k4,NeZero.ne q,↓reduceDIte]
lemma xY (P:ℕ) (f:ℝ→E):
  k4 P f 1=∫ β in-kU P..kU P,f β:=by
 rw [fJ]
 let:Unique (ZMod 1)ˣ :=Unique.mk' _
 rw [Fintype.sum_unique]
 have hv:((default:(ZMod 1)ˣ):ZMod 1).val=0:=by have:=ZMod.val_lt ((default:(ZMod 1)ˣ):ZMod 1);omega
 rw [hv]
 simp [kT,kK,xO,ay,kU,add_comm]
lemma Bt {P:ℕ} (q:dj P) (a:(ZMod q.val)ˣ) (f:ℝ→E):
  mo P f (kV q a)=
  ∫ β in (kT P a)..(kK P a),f (β+((a:ZMod q.val).val:ℝ)/q.val):=by
 have left:-bJ P (kV q a) true=kT P a:=by
  simp only [bJ,kT,numeratorUnit,jK];rfl
 have right:bJ P (kV q a) false=kK P a:=by
  simp only [bJ,kK,numeratorUnit,jK];rfl
 rw [mo,left,right,nY]
 push_cast
 rfl
lemma p7 (P:ℕ) (hP:0<P) {f:ℝ→E}
  (uz:Function.Periodic f 1) (hf:IntervalIntegrable f volume 0 1):
  (∫ x in (0:ℝ)..1,f x)=
   ∑ q:ll P,∑ a:(ZMod q.val)ˣ,∫ β in (kT P a)..(kK P a),
    f (β+((a:ZMod q.val).val:ℝ)/q.val):=by
 let o:= order P hP
 have D1:(∑ i∈Ioo 0 o.last,∫ β in (o.cut i-(o.center i:ℝ))..(o.cut (i+1)-(o.center i:ℝ)),
   f (β+(o.center i:ℝ)))=∑ i∈Ioo 0 o.last,mo P f (o.center i):=by
  apply sum_congr rfl
  intro i hi
  obtain ⟨lo,high⟩:=mem_Ioo.mp hi
  obtain ⟨L,R⟩:= o.xW lo high
  rw [mo,L,R]
 have Hq:(∑ i∈Ioo 0 o.last,mo P f (o.center i))=
   ∑ q∈Icc 2 P,k4 P f q:=by
  rw [o.sv,<-Finset.sum_coe_sort (Icc 2 P) (k4 P f)]
  apply sum_congr rfl
  intro q _
  rw [fJ]
  exact sum_congr rfl (fun a _=>Bt q a f)
 have fin:Icc 1 P=insert 1 (Icc 2 P):=by ext q;simp only [mem_Icc,mem_insert];omega
 have sep:(∑ q∈Icc 1 P,k4 P f q)=
   k4 P f 1+∑ q∈Icc 2 P,k4 P f q:=by rw [fin,sum_insert (by simp)]
 calc
  _=(∫ β in-kU P..kU P,f β)+_:= o.sW uz hf
  _=∑ q∈Icc 1 P,k4 P f q:=by rw [D1,Hq,sep,xY]
  _=_:=by
   rw [← Finset.sum_coe_sort (Icc 1 P) (k4 P f)];exact sum_congr rfl (fun q _=>fJ P f)
end OMA.aD
end
section
namespace OMA.aD
open Finset MeasureTheory
def je (P q:ℕ) [NeZero q] (f:ℝ->ℂ) (β:ℝ):ℂ:=
 ∑ a:(ZMod q)ˣ,cL P β a*f (β+((a:ZMod q).val:ℝ)/q)
def bK (P q:ℕ) (f:ℝ->ℂ):ℂ:=
 if h:q=0 then 0 else
  letI:NeZero q:=⟨h⟩
  ∫ β in (-eW P q)..(eW P q),je P q f β
lemma mq {q:ℕ} [NeZero q] (P:ℕ) (f:ℝ->ℂ):
  bK P q f=
   ∫ β in (-eW P q)..(eW P q),je P q f β:=by
 simp only [bK,NeZero.ne q,↓reduceDIte]
lemma iA {P q:ℕ} [NeZero q] (hq:q≤P) {f:ℝ->ℂ} (hf:Continuous f):
  (∑ a:(ZMod q)ˣ,∫ β in (kT P a)..(kK P a),
   f (β+((a:ZMod q).val:ℝ)/q))=bK P q f:=by
 rw [mq]
 exact sj hq _ (fun _=>hf.comp (continuous_id.add continuous_const))
end OMA.aD
end
section
namespace OMA.aD
open MeasureTheory Finset
lemma iB (P:ℕ) (hP:0<P) {f:ℝ->ℂ}
  (uz:Function.Periodic f 1) (hf:Continuous f):
  (∫ x in (0:ℝ)..1,f x)=∑ q∈Finset.Icc 1 P,bK P q f:=by
 rw [p7 P hP uz (hf.intervalIntegrable 0 1)]
 calc
  _=∑ q:ll P,bK P q.val f:=by
   apply Finset.sum_congr rfl;intro q _;exact iA (Finset.mem_Icc.mp q.property).2 hf
  _=_:=Finset.sum_coe_sort (Finset.Icc 1 P) (fun q=>bK P q f)
end OMA.aD
end
section
namespace OMA.aI
open Finset MeasureTheory OMA.aD
lemma jf:dH:=by
 obtain ⟨K,hK,bounds⟩:=sV;refine ⟨K,hK,?_⟩;intro p hp _ θ;let f:=kP p θ;refine ⟨fun q=>bK p q f,iB p hp.pos
  (uf p θ) (qT hp.pos θ), ?_⟩
 intro q hq;obtain ⟨t6,uP⟩:=Finset.mem_Icc.mp hq;let:NeZero q:=⟨by omega⟩;change ‖bK p q f‖/(p:ℝ)^2≤_;rw [mq (q:=q) p f];exact bounds p q hp.pos uP θ
lemma gu:
  OMA.aV.H1:=
 fI jf
end OMA.aI
end
end
lemma dn.JJ:OMA.ek.H2:=
 _root_.OMA.aV.main _root_.OMA.aI.gu
  _root_.aE.Child.j6
end
open OMA in
theorem OMA.solution : type_of% @Erdos704.erdos_704.variants.davies_lower :=
 av.main
  (eM.main dn.IW dn.Jc)
  dn.M1
  (ek.main dn.Jw dn.JJ)
