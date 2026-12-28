import Arche.Lessons.Forms.Winding
noncomputable section
open Set MeasureTheory Complex Arche.Lessons.Forms.Winding
open scoped ContDiff
namespace Arche.Lessons.Astra.ClaimsDevAnaFormsWindingTongsAroundACable2.Wires

def wire (p : ℂ) (f : ℝ → ℂ) (t : ℝ) :=
  atV angle (f t - p) (deriv f t)

/-- Integral of the combined field by summing over a finite subdivision. -/
inductive Total (γ : ℝ → ℂ) (p q : ℂ) (A B : ℝ) : ℝ → ℝ → ℝ → Prop
| segment {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℂ)
    (hf : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ f t) (eq : EqOn γ f (Icc a b)) :
    Total γ p q A B a b (∫ t in a..b, A * wire p f t + B * wire q f t)
| join {a b c u v : ℝ} : Total γ p q A B a b u → Total γ p q A B b c v →
    Total γ p q A B a c (u+v)

lemma one {a b : ℝ} {γ f : ℝ → ℂ} (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ f t) (eq : EqOn γ f (Icc a b))
    (p : ℂ) (h : ∀ t ∈ Icc a b, γ t ≠ p) :
    IntervalIntegrable (wire p f) volume a b ∧
    Pieces (fun t => γ t - p) a b (∫ t in a..b, wire p f t) := by
  constructor
  · apply ContinuousOn.intervalIntegrable_of_Icc hab
    intro t ht
    have hn : f t - p ≠ 0 := sub_ne_zero.mpr (by rw [← eq ht]; exact h t ht)
    change ContinuousWithinAt (fun y => L ((f y - p)⁻¹ * deriv f y)) _ _
    exact (L.continuous.continuousAt.comp ((((hf t ht).continuousAt.sub continuousAt_const).inv₀ hn).mul
      (show ContinuousAt (deriv f) t from
        ((hf t ht).fderiv_right (m := 1) (by simp)).continuousAt.clm_apply
          (continuousAt_const (y := (1:ℝ)))))).continuousWithinAt
  · have e : EqOn (fun t => γ t - p) (fun t => f t - p) (Icc a b) :=
      fun t ht => congrArg (· - p) (eq ht)
    simpa only [wire, deriv_sub_const] using
      Pieces.segment hab _ (fun t ht => (hf t ht).sub contDiffAt_const) e

lemma split {γ : ℝ → ℂ} {p q : ℂ} {A B a b u : ℝ} (h : Total γ p q A B a b u) :
    a ≤ b ∧ ((∀ t ∈ Icc a b, γ t ≠ p ∧ γ t ≠ q) →
      ∃ v w, Pieces (fun t => γ t-p) a b v ∧ Pieces (fun t => γ t-q) a b w ∧ u = A*v+B*w) := by
  induction h with
  | segment hab f hf eq =>
    refine ⟨hab,fun ha => ?_⟩
    obtain ⟨hv,hp⟩ := one hab hf eq p (fun t ht => (ha t ht).1)
    obtain ⟨hw,hq⟩ := one hab hf eq q (fun t ht => (ha t ht).2)
    refine ⟨_,_,hp,hq,?_⟩
    rw [intervalIntegral.integral_add (hv.const_mul A) (hw.const_mul B),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  | join _ _ ih ik =>
    refine ⟨ih.1.trans ik.1, fun ha => ?_⟩
    obtain ⟨_,_,h₁,h₂,e⟩ := ih.2 fun t ht => ha t (Icc_subset_Icc_right ik.1 ht)
    obtain ⟨_,_,h₃,h₄,d⟩ := ik.2 fun t ht => ha t (Icc_subset_Icc_left ih.1 ht)
    refine ⟨_,_,h₁.join h₃,h₂.join h₄,?_⟩
    rw [e,d]; ring

def Turns (γ : ℝ → ℂ) (p : ℂ) (m : ℤ) :=
  (∃ w, Continuous w ∧ EqOn (cexp ∘ w) (fun t => γ t-p) (Icc 0 1)) ∧
  ∀ w, Continuous w → EqOn (cexp ∘ w) (fun t => γ t-p) (Icc 0 1) →
    (m:ℝ) = L (w 1) - L (w 0)

theorem certificate (γ : ℝ → ℂ) (p q : ℂ) (A B u : ℝ)
    (hc : ContinuousOn γ (Icc 0 1)) (loop : γ 1 = γ 0)
    (avoid : ∀ t ∈ Icc (0:ℝ) 1, γ t ≠ p ∧ γ t ≠ q)
    (h : Total γ p q A B 0 1 u) :
    ∃ m n : ℤ, Turns γ p m ∧ Turns γ q n ∧ u = A*m + B*n := by
  obtain ⟨v,w,hv,hw,e⟩ := (split h).2 avoid
  have aux (z : ℂ) (a : ℝ) (ha : Pieces (fun t => γ t-z) 0 1 a)
      (hz : ∀ t ∈ Icc (0:ℝ) 1, γ t ≠ z) : ∃ m : ℤ, Turns γ z m ∧ a = m := by
    obtain ⟨_,ex,all,m,hm⟩ := winding (fun t => γ t-z) (hc.sub continuousOn_const)
      (fun t ht => sub_ne_zero.mpr (hz t ht)) (by simp [loop]) a ha
    exact ⟨m,⟨ex,fun f c d => hm.symm.trans (all f c d)⟩,hm⟩
  obtain ⟨m,hm,em⟩ := aux p v hv (fun t ht => (avoid t ht).1)
  obtain ⟨n,hn,en⟩ := aux q w hw (fun t ht => (avoid t ht).2)
  exact ⟨m,n,hm,hn,by rw [e,em,en]⟩


lemma unique {γ : ℝ → ℂ} {z : ℂ} {m n : ℤ} (hm : Turns γ z m) (hn : Turns γ z n) :
    m = n := by
  obtain ⟨w,c,h⟩ := hm.1
  exact_mod_cast (hm.2 w c h).trans (hn.2 w c h).symm

theorem two (γ : ℝ → ℂ) (p q : ℂ) (u : ℝ)
    (hc : ContinuousOn γ (Icc 0 1)) (loop : γ 1 = γ 0)
    (avoid : ∀ t ∈ Icc (0:ℝ) 1, γ t ≠ p ∧ γ t ≠ q)
    (hp : Turns γ p 2) (hq : Turns γ q (-1))
    (h : Total γ p q 3 (-2) 0 1 u) : u = 8 := by
  obtain ⟨m,n,a,b,e⟩ := certificate γ p q _ _ u hc loop avoid h
  rw [e,unique a hp,unique b hq]
  norm_num

end Arche.Lessons.Astra.ClaimsDevAnaFormsWindingTongsAroundACable2.Wires
