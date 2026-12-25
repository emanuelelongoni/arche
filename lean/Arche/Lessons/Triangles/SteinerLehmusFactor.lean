import Arche.Lessons.Triangles.SteinerLehmus
import Mathlib.Basic.Sign.Basic

noncomputable section
namespace Arche.Lessons.Triangles.SteinerLehmusFactor
open EuclideanGeometry RealInnerProductSpace
open Arche.Lessons.Triangles.SteinerLehmus (EndsIn endsIn_iff length_sq ne_left rotate)
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The square of the bisector between the sides `b` and `c`, as an expression in the sides. -/
def square (a b c : ℝ) : ℝ := b * c * ((b + c)^2 - a^2) / (b + c)^2

/-- The last factor of the difference. -/
def Q (a b c : ℝ) : ℝ := a * b * (a + b) + 3 * a * b * c + (a + b) * c^2 + c^3

/-- Step 1. The formula (a), over one denominator. -/
lemma length_eq {A B C W : V} (tri : ¬ Collinear ℝ {A, B, C}) (h : EndsIn A B C W) :
    dist A W ^ 2 = square (dist B C) (dist C A) (dist A B) := by
  obtain ⟨hc, hb⟩ := ne_left tri
  rw [← dist_eq_norm, dist_comm] at hc
  rw [← dist_eq_norm] at hb
  have s : dist C A + dist A B ≠ 0 := by positivity
  rw [length_sq tri h, square]
  field_simp

/-- Step 2, the numerator. It changes its sign if `a` and `b` are exchanged. -/
lemma numerator (a b c : ℝ) :
    b * (b + c - a) * (a + c)^2 - a * (a + c - b) * (b + c)^2 = (b - a) * Q a b c := by
  unfold Q; ring

/-- Step 2. The identity, for all real numbers for which the denominators are not zero. -/
lemma factor {a b c : ℝ} (h1 : a + c ≠ 0) (h2 : b + c ≠ 0) :
    square a b c - square b a c =
      (b - a) * (c * (a + b + c) * Q a b c / ((a + c)^2 * (b + c)^2)) := by
  have e1 : square a b c = c * (a + b + c) * (b * (b + c - a) / (b + c)^2) := by
    unfold square; ring
  have e2 : square b a c = c * (a + b + c) * (a * (a + c - b) / (a + c)^2) := by
    unfold square; ring
  have e3 : b * (b + c - a) / (b + c)^2 - a * (a + c - b) / (a + c)^2 =
      (b * (b + c - a) * (a + c)^2 - a * (a + c - b) * (b + c)^2) /
        ((a + c)^2 * (b + c)^2) := by
    field_simp
  rw [e1, e2, ← mul_sub, e3, numerator]
  ring

/-- Step 3. For positive numbers the second factor is positive. -/
lemma factor_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 < c * (a + b + c) * Q a b c / ((a + c)^2 * (b + c)^2) := by
  unfold Q; positivity

/-- The bisector has a positive length, because `A` is not on the side `BC`. -/
lemma bisector_pos {A B C W : V} (tri : ¬ Collinear ℝ {A, B, C}) (h : EndsIn A B C W) :
    0 < dist A W := by
  rw [dist_pos]
  rintro rfl
  apply tri
  rw [Set.insert_comm]
  exact (mem_segment_iff_wbtw.mp h.1).collinear

/-- geo.triangles.steiner-lehmus.proof-by-factoring-the-difference. In every real inner product
space, so in the plane. With `a = |BC|`, `b = |CA|`, `c = |AB|`. -/
theorem steiner_lehmus (A B C : V) (tri : ¬ Collinear ℝ {A, B, C}) :
    (∃! U, EndsIn A B C U) ∧ (∃! W, EndsIn B C A W) ∧
    ∀ U W, EndsIn A B C U → EndsIn B C A W →
      dist A U ^ 2 = dist C A * dist A B -
        dist B C ^ 2 * (dist C A * dist A B) / (dist C A + dist A B)^2 ∧
      dist A U ^ 2 - dist B W ^ 2 = (dist C A - dist B C) *
        (dist A B * (dist B C + dist C A + dist A B) * Q (dist B C) (dist C A) (dist A B) /
          ((dist B C + dist A B)^2 * (dist C A + dist A B)^2)) ∧
      SignType.sign (dist A U - dist B W) = SignType.sign (dist C A - dist B C) ∧
      (dist B C < dist C A → dist B W < dist A U) ∧
      (dist A U = dist B W → dist B C = dist C A) := by
  have t2 := rotate tri
  refine ⟨⟨_, (endsIn_iff tri _).mpr rfl, fun X h => (endsIn_iff tri X).mp h⟩,
    ⟨_, (endsIn_iff t2 _).mpr rfl, fun X h => (endsIn_iff t2 X).mp h⟩, fun U W hU hW => ?_⟩
  have ha : 0 < dist B C := by rw [dist_comm, dist_eq_norm]; exact (ne_left t2).1
  have hc : 0 < dist A B := by rw [dist_comm, dist_eq_norm]; exact (ne_left tri).1
  have hb : 0 < dist C A := by rw [dist_eq_norm]; exact (ne_left tri).2
  -- Step 2
  have diff : dist A U ^ 2 - dist B W ^ 2 = (dist C A - dist B C) *
        (dist A B * (dist B C + dist C A + dist A B) * Q (dist B C) (dist C A) (dist A B) /
          ((dist B C + dist A B)^2 * (dist C A + dist A B)^2)) := by
    have e : square (dist C A) (dist A B) (dist B C) =
        square (dist C A) (dist B C) (dist A B) := by
      unfold square; ring
    rw [length_eq tri hU, length_eq t2 hW, e]
    exact factor (by positivity) (by positivity)
  -- Step 3
  have s : SignType.sign (dist A U - dist B W) = SignType.sign (dist C A - dist B C) := by
    have sum : 0 < dist A U + dist B W := add_pos (bisector_pos tri hU) (bisector_pos t2 hW)
    have := congrArg SignType.sign diff
    rwa [sq_sub_sq, sign_mul, sign_mul, sign_pos sum, sign_pos (factor_pos ha hb hc), one_mul,
      mul_one] at this
  refine ⟨length_sq tri hU, diff, s, fun h => ?_, fun h => ?_⟩
  · rw [sign_pos (sub_pos.mpr h), sign_eq_one_iff] at s
    exact sub_pos.mp s
  · rw [h, sub_self, sign_zero, eq_comm, sign_eq_zero_iff] at s
    exact (sub_eq_zero.mp s).symm

end Arche.Lessons.Triangles.SteinerLehmusFactor
