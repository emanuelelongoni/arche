import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.AnaEndsTwoEnds2.Shared
open Set MeasureTheory
noncomputable section
abbrev F := ℝ → ℂ
structure Coeff where
  a : ℝ
  b : ℝ
  lt : a < b
  p : ℝ → ℝ
  dp : ℝ → ℝ
  pos : ∀ x ∈ Icc a b, 0 < p x
  cp : ContinuousOn dp (Icc a b)
  deriv : ∀ x ∈ Icc a b, HasDerivWithinAt p (dp x) (Icc a b) x

structure BC where
  α : ℝ
  β : ℝ
  nz : α ≠ 0 ∨ β ≠ 0

abbrev Coeff.I (P : Coeff) := Icc P.a P.b
def Coeff.r (P : Coeff) (x : ℝ) : ℂ := (P.p x : ℂ)⁻¹
def BC.holds (d : BC) (P : Coeff) (x : ℝ) (u v : F) :=
  (d.α : ℂ) * u x + d.β * (P.r x * v x) = 0

-- v is the flux p u'. Using it keeps the boundary operations first-order.
def Sol (P : Coeff) (q f u v : F) :=
  ∀ x ∈ P.I, HasDerivWithinAt u (P.r x * v x) P.I x ∧
    HasDerivWithinAt v (q x * u x - f x) P.I x

def Adm (P : Coeff) (q : F) (l r : BC) (f u v : F) :=
  Sol P q f u v ∧ l.holds P P.a u v ∧ r.holds P P.b u v

def W (u v y z : F) (x : ℝ) := u x * z x - v x * y x

variable {P : Coeff} {q f g u v y z : F}
lemma Coeff.left (P : Coeff) : P.a ∈ P.I := left_mem_Icc.mpr P.lt.le
lemma Coeff.right (P : Coeff) : P.b ∈ P.I := right_mem_Icc.mpr P.lt.le
lemma Coeff.rne (P : Coeff) {x : ℝ} (hx : x ∈ P.I) : P.r x ≠ 0 :=
  inv_ne_zero (Complex.ofReal_ne_zero.mpr (P.pos x hx).ne')
lemma Coeff.cont (P : Coeff) : ContinuousOn P.p P.I :=
  fun x hx => (P.deriv x hx).continuousWithinAt
lemma Coeff.cr (P : Coeff) : ContinuousOn P.r P.I :=
  (Complex.continuous_ofReal.comp_continuousOn P.cont).inv₀
    (fun x hx => Complex.ofReal_ne_zero.mpr (P.pos x hx).ne')

lemma Sol.cu (h : Sol P q f u v) : ContinuousOn u P.I :=
  fun x hx => (h x hx).1.continuousWithinAt
lemma Sol.cv (h : Sol P q f u v) : ContinuousOn v P.I :=
  fun x hx => (h x hx).2.continuousWithinAt

lemma Sol.sub (h : Sol P q f u v) (k : Sol P q g y z) :
    Sol P q (f-g) (u-y) (v-z) := by
  intro x hx
  simp only [Pi.sub_apply]
  constructor
  · rw [mul_sub]; exact (h x hx).1.sub (k x hx).1
  · convert (h x hx).2.sub (k x hx).2 using 1
    ring

lemma Sol.scale (h : Sol P q f u v) (c : ℂ) :
    Sol P q (c • f) (c • u) (c • v) := by
  intro x hx
  simp only [Pi.smul_apply,smul_eq_mul]
  constructor
  · rw [mul_left_comm]; exact (h x hx).1.const_mul c
  · rw [mul_left_comm,← mul_sub]; exact (h x hx).2.const_mul c

lemma Sol.zero (P : Coeff) (q : F) : Sol P q 0 0 0 := by
  intro x hx
  simp only [Pi.zero_apply,mul_zero,sub_zero]
  exact ⟨hasDerivWithinAt_const x P.I 0,hasDerivWithinAt_const x P.I 0⟩

lemma ftc {a b : ℝ} (hab : a ≤ b) (sub : Icc a b ⊆ P.I)
    (dh : ∀ x ∈ P.I, HasDerivWithinAt u (v x) P.I x) (cv : ContinuousOn v P.I) :
    (∫ x in a..b, v x) = u b - u a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
  · exact fun x hx => (dh x (sub hx)).continuousWithinAt.mono sub
  · exact fun x hx => (dh x (sub (Ioo_subset_Icc_self hx))).hasDerivAt
      (mem_of_superset (Icc_mem_nhds hx.1 hx.2) sub)
  · exact (cv.mono sub).intervalIntegrable_of_Icc hab

lemma Sol.second (h : Sol P q f u v) (cq : ContinuousOn q P.I) (cf : ContinuousOn f P.I) :
    ∃ d : F, ContinuousOn d P.I ∧ ∀ x ∈ P.I,
      HasDerivWithinAt (fun t => P.r t * v t) (d x) P.I x := by
  have hn (x) (hx : x ∈ P.I) : (P.p x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (P.pos x hx).ne'
  refine ⟨fun t => -(P.dp t : ℂ) / (P.p t : ℂ)^2 * v t +
    P.r t * (q t * u t - f t), ?_, fun x hx =>
      (((P.deriv x hx).ofReal_comp.inv (hn x hx)).mul (h x hx).2)⟩
  exact (((Complex.continuous_ofReal.comp_continuousOn P.cp).neg.div
    ((Complex.continuous_ofReal.comp_continuousOn P.cont).pow 2) (fun x hx => pow_ne_zero 2 (hn x hx))).mul
    h.cv).add (P.cr.mul ((cq.mul h.cu).sub cf))
end
end Arche.Lessons.Astra.AnaEndsTwoEnds2.Shared
