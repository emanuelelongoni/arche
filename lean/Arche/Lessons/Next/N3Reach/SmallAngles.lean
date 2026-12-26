import Arche.Lessons.Constructions.Pentagon
import Arche.Lessons.Constructions.Trisect

/-! Which whole numbers of degrees can be drawn with ruler and compass? -/

noncomputable section
namespace Arche.Lessons.Next.N3Reach.SmallAngles

open Arche.Straightedge Arche.Lessons.Constructions

/-- An angle can be drawn if its cosine can be constructed. -/
def Drawable (α : ℝ) : Prop := Xmark (Real.cos α)

/-- `t` degrees. -/
def deg (t : ℝ) : ℝ := t * (Real.pi / 180)

variable {α β : ℝ}

/-- Step 1. With the cosine one has the sine. -/
lemma sine (h : Drawable α) : Real.sin α ∈ drawn := by
  apply squareMark
  rw [Real.sin_sq]
  exact drawn.sub_mem drawn.one_mem (drawn.pow_mem h 2)

lemma add (h : Drawable α) (k : Drawable β) : Drawable (α + β) := by
  change Real.cos (α + β) ∈ drawn
  rw [Real.cos_add]
  exact drawn.sub_mem (drawn.mul_mem h k) (drawn.mul_mem (sine h) (sine k))

lemma sub (h : Drawable α) (k : Drawable β) : Drawable (α - β) := by
  change Real.cos (α - β) ∈ drawn
  rw [Real.cos_sub]
  exact drawn.add_mem (drawn.mul_mem h k) (drawn.mul_mem (sine h) (sine k))

lemma half (h : Drawable α) : Drawable (α / 2) := by
  apply squareMark
  rw [show Real.cos (α / 2) ^ 2 = (1 + Real.cos α) / 2 by
    rw [Real.cos_sq, mul_div_cancel₀ α two_ne_zero]; ring]
  exact drawn.div_mem (drawn.add_mem drawn.one_mem h) (by norm_num)

lemma zero : Drawable 0 := by
  change Real.cos 0 ∈ drawn
  rw [Real.cos_zero]
  exact drawn.one_mem

/-- Whole multiples, by repeated addition or subtraction. -/
lemma multiple (h : Drawable α) (n : ℤ) : Drawable (n * α) := by
  induction n using Int.induction_on with
  | zero => simpa using zero
  | succ n ih => convert add ih h using 1; push_cast; ring
  | pred n ih => convert sub ih h using 1; push_cast; ring

/-- Step 2. The angles of 60 and 72 degrees. -/
lemma sixty : Drawable (deg 60) := by
  change Real.cos (deg 60) ∈ drawn
  rw [show deg 60 = Real.pi / 3 by unfold deg; ring, Real.cos_pi_div_three]
  exact drawn.div_mem drawn.one_mem (by norm_num)

lemma seventy_two : Drawable (deg 72) := by
  have two : (2 : ℝ) ∈ drawn := by norm_num
  have m : 2 * Real.cos (2 * Real.pi / 5) ∈ drawn :=
    squareTrick squareMark drawn.one_mem drawn.one_mem (drawn.neg_mem drawn.one_mem) one_ne_zero
      (by linear_combination Pentagon.pentagon.1.1)
  have := drawn.div_mem m two
  rw [mul_div_cancel_left₀ _ two_ne_zero] at this
  rwa [Drawable, show deg 72 = 2 * Real.pi / 5 by unfold deg; ring]

lemma three : Drawable (deg 3) := by
  have twelve := sub seventy_two sixty
  have := half (half twelve)
  rwa [show (deg 72 - deg 60) / 2 / 2 = deg 3 by unfold deg; ring] at this

lemma not_twenty : ¬ Drawable (deg 20) := by
  rw [Drawable, show deg 20 = Real.pi / 9 by unfold deg; ring]
  exact Trisect.cos_not_marked

lemma not_one : ¬ Drawable (deg 1) := fun h =>
  not_twenty (by convert multiple h 20 using 1; unfold deg; push_cast; ring)

lemma not_ten : ¬ Drawable (deg 10) := fun h =>
  not_twenty (by convert multiple h 2 using 1; unfold deg; push_cast; ring)

/-- Step 3. -/
lemma iff_three (n : ℤ) : Drawable (deg n) ↔ 3 ∣ n := by
  constructor
  · intro h
    by_contra d
    obtain ⟨v, u, e⟩ := (Int.prime_three.coprime_iff_not_dvd).mpr d
    apply not_one
    have r : (v : ℝ) * 3 + u * n = 1 := by exact_mod_cast e
    convert add (multiple h u) (multiple three v) using 1
    unfold deg
    linear_combination (-(Real.pi / 180)) * r
  · rintro ⟨k, rfl⟩
    convert multiple three k using 1
    unfold deg
    push_cast
    ring

/-- x.fld.reach.small-angles.solution. Of 1°, 3° and 10° only 3° can be drawn, and `n` degrees can
be drawn exactly for the multiples of 3. The first part is Step 1 of the solution. -/
theorem small_angles :
    (∀ α β : ℝ, Drawable α → Drawable β →
      Drawable (α + β) ∧ Drawable (α - β) ∧ Drawable (α / 2)) ∧
    (¬ Drawable (deg 1) ∧ Drawable (deg 3) ∧ ¬ Drawable (deg 10)) ∧
    ∀ n : ℤ, Drawable (deg n) ↔ 3 ∣ n :=
  ⟨fun _ _ h k => ⟨add h k, sub h k, half h⟩, ⟨not_one, three, not_ten⟩, iff_three⟩

end Arche.Lessons.Next.N3Reach.SmallAngles
