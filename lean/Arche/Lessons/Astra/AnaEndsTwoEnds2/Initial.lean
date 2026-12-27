import Arche.Lessons.Astra.AnaEndsTwoEnds2.OneEnd
open Filter Topology
namespace Arche.Lessons.Astra.AnaEndsTwoEnds2.Initial
open Set MeasureTheory Shared OneEnd
noncomputable section
variable {P : Coeff} {q : ℝ → ℝ} {f u v y z : F} {c : ℝ}

lemma flux (cq : ContinuousOn q P.I) (cf : ContinuousOn f P.I) (hc : c ∈ P.I)
    (A B : ℂ) : ∃ u v, Sol P (cx q) f u v ∧ u c = A ∧ v c = B := by
  have cr := P.cont.inv₀ (fun x hx => (P.pos x hx).ne')
  obtain ⟨s,t,a,b,h⟩ := Forward.both P.lt hc cr cq
    (Complex.continuous_re.comp_continuousOn cf) A.re B.re
  obtain ⟨m,n,d,e,k⟩ := Forward.both P.lt hc cr cq
    (Complex.continuous_im.comp_continuousOn cf) A.im B.im
  refine ⟨fun x => (s x : ℂ) + m x * Complex.I, fun x => (t x : ℂ) + n x * Complex.I,
    ?_,by simp only [a,d,Complex.re_add_im],by simp only [b,e,Complex.re_add_im]⟩
  intro x hx
  constructor
  · convert ((h x hx).1.ofReal_comp.add ((k x hx).1.ofReal_comp.mul_const Complex.I)).hasDerivWithinAt
      (s := P.I) using 1
    simp [Coeff.r,mul_add,mul_assoc]
  · convert ((h x hx).2.ofReal_comp.add ((k x hx).2.ofReal_comp.mul_const Complex.I)).hasDerivWithinAt
      (s := P.I) using 1
    simp only [cx,Function.comp_apply,Complex.ofReal_sub,Complex.ofReal_mul]
    linear_combination Complex.re_add_im (f x)

lemma ivp (cq : ContinuousOn q P.I) (cf : ContinuousOn f P.I) (hc : c ∈ P.I)
    (A B : ℂ) : ∃ u v, Sol P (cx q) f u v ∧ u c = A ∧ P.r c * v c = B ∧
      (∃ d : F, ContinuousOn d P.I ∧ ∀ x ∈ P.I,
        HasDerivWithinAt (fun t => P.r t * v t) (d x) P.I x) ∧
      ∀ y z, Sol P (cx q) f y z → y c = A → P.r c * z c = B →
        EqOn y u P.I ∧ EqOn z v P.I := by
  obtain ⟨u,v,h,a,b⟩ := flux cq cf hc A (B/P.r c)
  have e : P.r c * v c = B := by rw [b,mul_div_cancel₀ _ (P.rne hc)]
  exact ⟨u,v,h,a,e,h.second (cc cq) cf,fun _ _ k i j =>
    Unique.unique (cc cq) hc k h (i.trans a.symm) (mul_left_cancel₀ (P.rne hc) (j.trans e.symm))⟩

def init (P : Coeff) (u v : F) : ℂ × ℂ := (u P.a,P.r P.a*v P.a)

lemma line (α β : ℂ) (nz : α ≠ 0 ∨ β ≠ 0) (s t : ℂ) :
    α*s + β*t = 0 ↔ ∃! c : ℂ, (s,t) = c • (-β,α) := by
  simp only [Prod.smul_mk,smul_eq_mul,Prod.mk.injEq]
  constructor
  · intro e
    rcases nz with h|h
    · refine ⟨t/α,⟨?_,(div_mul_cancel₀ t h).symm⟩,fun c hc => ?_⟩
      · field_simp; linear_combination e
      · exact (eq_div_iff h).mpr hc.2.symm
    · refine ⟨s/(-β),⟨(div_mul_cancel₀ s (neg_ne_zero.mpr h)).symm,?_⟩,fun c hc => ?_⟩
      · field_simp; linear_combination e
      · exact (eq_div_iff (neg_ne_zero.mpr h)).mpr hc.1.symm
  · rintro ⟨c,⟨rfl,rfl⟩,_⟩
    ring

-- The initial-data map gives linear coordinates, with uniqueness on the closed interval.
theorem certificate (cq : ContinuousOn q P.I) (cf : ContinuousOn f P.I) (hc : c ∈ P.I)
    (A B : ℂ) :
    (∃ u v, Sol P (cx q) f u v ∧ u c = A ∧ P.r c * v c = B ∧
      (∃ d : F, ContinuousOn d P.I ∧ ∀ x ∈ P.I,
        HasDerivWithinAt (fun t => P.r t * v t) (d x) P.I x) ∧
      ∀ y z, Sol P (cx q) f y z → y c = A → P.r c * z c = B →
        EqOn y u P.I ∧ EqOn z v P.I) ∧
    (∀ D : ℂ × ℂ, ∃ u v, Sol P (cx q) 0 u v ∧ init P u v = D ∧
      ∀ y z, Sol P (cx q) 0 y z → init P y z = D → EqOn y u P.I ∧ EqOn z v P.I) ∧
    (∀ u v y z, Sol P (cx q) 0 u v → Sol P (cx q) 0 y z → ∀ t : ℂ,
      Sol P (cx q) 0 (u+t • y) (v+t • z) ∧
      init P (u+t • y) (v+t • z) = init P u v + t • init P y z) ∧
    (∀ α β : ℂ, α ≠ 0 ∨ β ≠ 0 → ∀ s t : ℂ, α*s + β*t = 0 ↔ ∃! k : ℂ, (s,t) = k • (-β,α)) ∧
    (∀ d : BC, ∃ u v : ℝ → ℝ, Sol P (cx q) 0 (cx u) (cx v) ∧ d.holds P P.a (cx u) (cx v) ∧
      ¬ EqOn u 0 P.I) := by
  refine ⟨ivp cq cf hc A B,?_,?_,line,realEnd cq P.left⟩
  · rintro ⟨s,t⟩
    obtain ⟨u,v,h,a,b,_,uniq⟩ := ivp (f := 0) cq continuousOn_const P.left s t
    exact ⟨u,v,h,Prod.ext a b,fun y z k e => uniq y z k (congrArg Prod.fst e) (congrArg Prod.snd e)⟩
  · intro u v y z h k t
    constructor
    · simpa [sub_eq_add_neg] using h.sub (k.scale (-t))
    · ext <;> simp [init,mul_add,mul_left_comm]
end
end Arche.Lessons.Astra.AnaEndsTwoEnds2.Initial
