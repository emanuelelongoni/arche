import Mathlib

namespace Arche.Lessons.Astra.ClaimsGluingSpaces1.Fork

noncomputable section
open Complex Set Topology

def total (p : Circle × Circle) := (p.1 : ℂ) + (p.2 : ℂ)
def ht (z : ℂ) := Real.sqrt (1/‖z‖^2 - 1/4)
def arm (z : ℂ) (b : Bool) := z * Complex.mk (1/2) (if b then ht z else -ht z)

lemma sq (z : ℂ) (h : 0 < ‖z‖) (h2 : ‖z‖ ≤ 2) :
    ht z ^ 2 = 1/‖z‖^2 - 1/4 := by
  apply Real.sq_sqrt
  field_simp
  nlinarith

lemma unit (z : ℂ) (b : Bool) (h : 0 < ‖z‖) (h2 : ‖z‖ ≤ 2) :
    ‖arm z b‖ = 1 := by
  have hs : ‖arm z b‖^2 = 1 := by
    rw [arm, norm_mul, mul_pow, Complex.sq_norm (Complex.mk (1/2) (if b then ht z else -ht z)), normSq_apply]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, neg_sq, ← pow_two, sq z h h2] <;>
      field_simp <;> ring
  nlinarith [norm_nonneg (arm z b)]

def pt (z : ℂ) (b : Bool) : Circle × Circle :=
  if h : 0 < ‖z‖ ∧ ‖z‖ ≤ 2 then
    (⟨arm z b, mem_sphere_zero_iff_norm.mpr (unit z b h.1 h.2)⟩,
     ⟨arm z (!b), mem_sphere_zero_iff_norm.mpr (unit z (!b) h.1 h.2)⟩)
  else (1,1)

lemma total_pt (z : ℂ) (b : Bool) (h : 0 < ‖z‖) (h2 : ‖z‖ ≤ 2) :
    total (pt z b) = z := by
  rw [pt, dite_eq_left ⟨h,h2⟩]
  change arm z b + arm z (!b) = z
  unfold arm
  rw [← mul_add]
  convert mul_one z using 2
  cases b <;> apply Complex.ext <;> norm_num

lemma same (z : ℂ) (h : 0 < ‖z‖) (h2 : ‖z‖ ≤ 2) (a b : Bool) :
    pt z a = pt z b ↔ a = b ∨ ‖z‖ = 2 := by
  constructor
  · intro e
    by_cases he : a = b
    · exact Or.inl he
    right
    rw [pt, pt, dite_eq_left ⟨h,h2⟩, dite_eq_left ⟨h,h2⟩] at e
    have ea : arm z a = arm z b := congrArg (fun p : Circle × Circle => (p.1 : ℂ)) e
    have ei := congrArg Complex.im (mul_left_cancel₀ (norm_pos_iff.mp h) ea)
    have t : ht z = 0 := by
      cases a <;> cases b <;> simp at ei he <;> linarith
    have hs := sq z h h2
    rw [t] at hs
    field_simp at hs
    nlinarith
  · rintro (rfl | hn)
    · rfl
    have hz : ht z = 0 := by norm_num [ht, hn]
    simp [pt, arm, hz]

lemma arm_cont (b : Bool) : ContinuousOn (fun z => arm z b) {z | 0 < ‖z‖ ∧ ‖z‖ ≤ 2} := by
  intro z hz
  change 0 < ‖z‖ ∧ ‖z‖ ≤ 2 at hz
  apply ContinuousAt.continuousWithinAt
  cases b <;> simp only [arm, ht, Bool.false_eq_true, ↓reduceIte, mk_eq_add_mul_I] <;>
    fun_prop (disch := have := hz.1; positivity)

lemma cont (b : Bool) : ContinuousOn (fun z => pt z b) {z | 0 < ‖z‖ ∧ ‖z‖ ≤ 2} := by
  apply ContinuousOn.prodMk
  · apply IsInducing.subtypeVal.continuousOn_iff.mpr
    apply (arm_cont b).congr
    intro z hz
    change ((pt z b).1 : ℂ) = arm z b
    rw [pt, dite_eq_left (show 0 < ‖z‖ ∧ ‖z‖ ≤ 2 from hz)]
  · apply IsInducing.subtypeVal.continuousOn_iff.mpr
    apply (arm_cont (!b)).congr
    intro z hz
    change ((pt z b).2 : ℂ) = arm z (!b)
    rw [pt, dite_eq_left (show 0 < ‖z‖ ∧ ‖z‖ ≤ 2 from hz)]

lemma cover (p : Circle × Circle) (hp : total p ≠ 0) : ∃ b, pt (total p) b = p := by
  let z := total p
  have h : 0 < ‖z‖ := norm_pos_iff.mpr hp
  have h2 : ‖z‖ ≤ 2 := by
    simpa [z, total, one_add_one_eq_two] using norm_add_le (p.1 : ℂ) (p.2 : ℂ)
  let w := (p.1 : ℂ) / z
  have ew : 1-w = (p.2 : ℂ) / z := by
    unfold w
    rw [show (1:ℂ) = z/z from (div_self hp).symm, ← sub_div]
    simp [z,total]
  have f : w.re ^ 2 + w.im ^ 2 = 1/‖z‖^2 := by
    rw [show w.re ^ 2 + w.im ^ 2 = normSq w by rw [normSq_apply]; ring, Complex.normSq_eq_norm_sq]
    simp [w]
  have g : (1-w.re)^2 + w.im^2 = 1/‖z‖^2 := by
    have m : normSq (1-w) = 1/‖z‖^2 := by rw [ew, Complex.normSq_eq_norm_sq]; simp
    simpa [normSq_apply, pow_two] using m
  have r : w.re = 1/2 := by linarith
  have s : w.im ^ 2 = ht z ^ 2 := by rw [sq z h h2]; rw [r] at f; linarith
  obtain ⟨b, hb⟩ : ∃ b : Bool, w.im = (if b then ht z else -ht z) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp s with e | e
    · exact ⟨true,e⟩
    · exact ⟨false,e⟩
  have first : ((pt z b).1 : ℂ) = p.1 := by
    rw [pt, dite_eq_left ⟨h,h2⟩]
    change arm z b = p.1
    rw [arm, ← hb, ← r]
    exact mul_div_cancel₀ _ hp
  have both := total_pt z b h h2
  change ((pt z b).1 : ℂ) + (pt z b).2 = (p.1 : ℂ) + p.2 at both
  rw [first] at both
  exact ⟨b, Prod.ext (Circle.ext first) (Circle.ext (add_left_cancel both))⟩

end
end Arche.Lessons.Astra.ClaimsGluingSpaces1.Fork
