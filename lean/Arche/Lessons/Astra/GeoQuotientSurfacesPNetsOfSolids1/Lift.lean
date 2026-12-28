import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Cyclic
import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Atlas

namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Lift
noncomputable section
open Atlas Cyclic Filter Topology MvPolynomial

lemma root {n : ℕ} (hn : 2 ≤ n) (s : ℂ) (hs : s ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableAt ℂ g (s^n) ∧ (∀ᶠ z in 𝓝 s, g (z^n) = z) ∧
      (∀ᶠ y in 𝓝 (s^n), g y ^ n = y) := by
  have d := hasStrictDerivAt_pow n s
  have ne : (n : ℂ) * s^(n-1) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hs)
  exact ⟨_, (d.to_localInverse ne).hasDerivAt.differentiableAt,
    d.eventually_left_inverse ne,d.eventually_right_inverse ne⟩

/-- Local lift taking the chosen value, in the chart A ≠ 0 or B ≠ 0.
It is a holomorphic inverse on the hypersurface germ. -/
def Local (n : ℕ) (p : P) :=
    ∃ f : Triple → P, DifferentiableAt ℂ f (invariants n p) ∧
      (∀ᶠ x in 𝓝 p, f (invariants n x) = x) ∧
      ∀ᶠ q in 𝓝 (invariants n p), q.1*q.2.1 = q.2.2^n → invariants n (f q) = q

lemma localLift {n : ℕ} (hn : 2 ≤ n) (p : P) (hp : p ≠ 0) : Local n p := by
  obtain ⟨s,t⟩ := p
  by_cases hs : s ≠ 0
  · obtain ⟨g,d,l,r⟩ := root hn s hs
    have e : g (s^n) = s := l.self_of_nhds
    have ne : g (s^n) ≠ 0 := by rwa [e]
    refine ⟨fun q => (g q.1,q.2.2*(g q.1)⁻¹),?_,?_,?_⟩
    · have h : DifferentiableAt ℂ (fun q : Triple => g q.1) (invariants n (s,t)) :=
        DifferentiableAt.comp (f := Prod.fst) (invariants n (s,t)) d differentiableAt_fst
      exact h.prodMk ((show DifferentiableAt ℂ (fun q : Triple => q.2.2) (invariants n (s,t)) by fun_prop).mul (h.inv ne))
    · filter_upwards [continuousAt_fst.eventually l, continuousAt_fst.eventually_ne hs] with x h hx
      simp only [← div_eq_mul_inv,invariants,h,mul_div_cancel_left₀ _ hx]
    · filter_upwards [continuousAt_fst.eventually r,
        continuousAt_fst.eventually (d.continuousAt.eventually_ne ne)] with q h hq rel
      simp only [← div_eq_mul_inv,invariants,div_pow,h,mul_div_cancel₀ _ hq,← rel]
      rw [mul_div_cancel_left₀ _ (show q.1 ≠ 0 by rw [← h]; exact pow_ne_zero _ hq)]
  · have ht : t ≠ 0 := fun he => hp (Prod.ext (not_ne_iff.mp hs) he)
    obtain ⟨g,d,l,r⟩ := root hn t ht
    have e : g (t^n) = t := l.self_of_nhds
    have ne : g (t^n) ≠ 0 := by rwa [e]
    refine ⟨fun q => (q.2.2*(g q.2.1)⁻¹,g q.2.1),?_,?_,?_⟩
    · have h : DifferentiableAt ℂ (fun q : Triple => g q.2.1) (invariants n (s,t)) :=
        DifferentiableAt.comp (f := fun q : Triple => q.2.1) (invariants n (s,t)) d (by fun_prop)
      exact ((show DifferentiableAt ℂ (fun q : Triple => q.2.2) (invariants n (s,t)) by fun_prop).mul (h.inv ne)).prodMk h
    · filter_upwards [continuousAt_snd.eventually l,continuousAt_snd.eventually_ne ht] with x h hx
      simp only [← div_eq_mul_inv,invariants,h,mul_div_cancel_right₀ _ hx]
    · have cont : ContinuousAt (fun q : Triple => q.2.1) (invariants n (s,t)) := by fun_prop
      filter_upwards [cont.eventually r,cont.eventually (d.continuousAt.eventually_ne ne)] with q h hq rel
      simp only [← div_eq_mul_inv,invariants,div_pow,h,div_mul_cancel₀ _ hq,← rel]
      rw [mul_div_cancel_right₀ _ (show q.2.1 ≠ 0 by rw [← h]; exact pow_ne_zero _ hq)]

lemma ratio {n k : ℕ} (hk : k < n) (s t : ℂ) (hs : s ≠ 0) (ht : t ≠ 0) :
    proj n (patch k (coordinates n k s t)) = invariants n (s,t) := by
  have h : s^(k+1) / t^(n-k-1) * (t^(n-k)/s^k) = s*t := by
    rw [show n-k=n-k-1+1 by omega,Nat.add_sub_cancel,pow_succ t,pow_succ s]
    field_simp
  rw [formula hk]
  simp only [coordinates,h,mul_pow,invariants]
  apply Prod.ext
  · rw [← show s^(k+1)*s^(n-k-1)=s^n by rw [← pow_add];congr 1;omega]
    field_simp
  · refine Prod.ext ?_ rfl
    dsimp
    rw [← show t^(n-k)*t^k=t^n by rw [← pow_add,Nat.sub_add_cancel hk.le]]
    field_simp

lemma exponent {n k a b : ℕ} (hn : 2 ≤ n) (hk : k ≤ n)
    (hab : (n : ℤ) ∣ (a:ℤ)-b) (u v d : ℕ) (ha : a = d + n*u) (hb : b = d + n*v) :
    Cyclic.order n k a b = d+(n-k)*u+k*v := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < n by omega)
  rw [scaledOrder hn hab hk,ha,hb]
  have e := Nat.sub_add_cancel hk
  calc
    _ = (n-k+k)*d + n*((n-k)*u+k*v) := by ring
    _ = _ := by rw [e]; ring

lemma mono_eq {n k a b : ℕ} (hn : 2 ≤ n) (hk : k < n)
    (hab : (n : ℤ) ∣ (a:ℤ)-b) (p q : P) (e : proj n (patch k p) = invariants n q) :
    mono (Cyclic.order n k a b) (Cyclic.order n (k+1) a b) p.1 p.2 =
      mono a b q.1 q.2 := by
  obtain ⟨u,v,d,ha,hb⟩ : ∃ u v d, a = d+n*u ∧ b = d+n*v :=
    ⟨a/n,b/n,a%n,(Nat.mod_add_div a n).symm,by
      rw [show a%n=b%n from (Nat.modEq_iff_dvd.mpr hab : b ≡ a [MOD n]).symm,
        Nat.mod_add_div]⟩
  rw [formula hk] at e
  simp only [invariants,Prod.mk.injEq] at e
  rw [mono,mono,exponent hn hk.le hab u v d ha hb,exponent hn hk hab u v d ha hb,
      ha,hb,pow_add q.1,pow_add q.2,pow_mul q.1,pow_mul q.2,
      ← e.1,← e.2.1]
  rw [show n-k = (n-k-1)+1 by omega, Nat.add_sub_cancel,show n-(k+1) = n-k-1 by omega]
  have ed := congrArg (· ^ d) e.2.2
  simp only [mul_pow] at ed
  rw [add_mul k 1 v,one_mul]
  simp only [add_mul,one_mul,pow_add,pow_mul,mul_pow]
  linear_combination (p.1^u * (p.1^(n-k-1))^u * (p.2^(n-k-1))^u *
    p.2^v * (p.1^k)^v * (p.2^k)^v) * ed

lemma everywhere {n k : ℕ} (hn : 2 ≤ n) (hk : k < n)
    {F : Form} (hf : invariant n F) (p q : P) (e : proj n (patch k p) = invariants n q) :
    eval ![p.1,p.2] (pull n k F) = eval ![q.1,q.2] F := by
  conv_rhs => rw [F.as_sum]
  rw [pull,map_sum,map_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [evalMono,evalMono]
  exact congrArg (F.coeff d * ·) (mono_eq hn hk (support_congruent hn hf hd) p q e)

end
end Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Lift
