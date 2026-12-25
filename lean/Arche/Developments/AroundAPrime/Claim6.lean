import Arche.Lessons.First.W6Points.LocalPrime
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.AroundAPrime.Claim6

/-!
Certificate for the claim `m6` of `dev.ring.points.near.around-a-prime`, the problem "Functions near a point".
`C(ℝ, ℝ)` is the ring of the continuous functions from `ℝ` to `ℝ`, and `Localization.mk f 1` is `f/1`.
-/

open Localization
open Arche.Lessons.First.W6Points

/-- The value at `0`, a ring homomorphism. -/
def value : C(ℝ, ℝ) →+* ℝ where
  toFun f := f 0
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The functions with `f(0) = 0`. -/
def P : Ideal C(ℝ, ℝ) := RingHom.ker value

theorem mem_P {f : C(ℝ, ℝ)} : f ∈ P ↔ f 0 = 0 := Iff.rfl

instance maximal : P.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective value fun c => ⟨ContinuousMap.const _ c, rfl⟩

/-- `f/1 = 0` exactly if `f` is zero on an interval around `0`. -/
theorem zero_iff (f : C(ℝ, ℝ)) :
    (mk f 1 : Localization P.primeCompl) = 0 ↔ ∃ d > 0, ∀ x ∈ Set.Ioo (-d) d, f x = 0 := by
  rw [LocalPrime.mk_zero_iff]
  constructor
  · rintro ⟨u, hu, h⟩
    obtain ⟨d, hd, sub⟩ := Metric.isOpen_iff.1 (isOpen_ne_fun u.continuous continuous_const) 0 hu
    refine ⟨d, hd, fun x hx => ?_⟩
    have hx' : u x ≠ 0 := sub (by rwa [Real.ball_eq_Ioo, zero_sub, zero_add])
    exact (mul_eq_zero.1 (DFunLike.congr_fun h x)).resolve_left hx'
  · rintro ⟨d, hd, h⟩
    refine ⟨⟨fun x => max 0 (d - |x|), by fun_prop⟩, fun hu => ?_, ?_⟩
    · have : max 0 (d - |(0 : ℝ)|) = 0 := hu
      rw [abs_zero, sub_zero, max_eq_right hd.le] at this
      exact hd.ne' this
    · ext x
      change max 0 (d - |x|) * f x = 0
      by_cases hx : |x| < d
      · rw [h x (abs_lt.1 hx), mul_zero]
      · rw [max_eq_left (by linarith), zero_mul]

/-- The larger one of `0` and `x`. -/
def right : C(ℝ, ℝ) := ⟨fun x => max 0 x, by fun_prop⟩

/-- The larger one of `0` and `-x`. -/
def left : C(ℝ, ℝ) := ⟨fun x => max 0 (-x), by fun_prop⟩

/-- The larger one of `0` and `x - 1`. -/
def late : C(ℝ, ℝ) := ⟨fun x => max 0 (x - 1), by fun_prop⟩

theorem right_ne : (mk right 1 : Localization P.primeCompl) ≠ 0 := by
  rw [Ne, zero_iff]
  rintro ⟨d, hd, h⟩
  have : max 0 (d / 2) = 0 := h (d / 2) ⟨by linarith, by linarith⟩
  rw [max_eq_right (by linarith)] at this
  linarith

theorem left_ne : (mk left 1 : Localization P.primeCompl) ≠ 0 := by
  rw [Ne, zero_iff]
  rintro ⟨d, hd, h⟩
  have : max 0 (-(-(d / 2))) = 0 := h (-(d / 2)) ⟨by linarith, by linarith⟩
  rw [neg_neg, max_eq_right (by linarith)] at this
  linarith

theorem product : right * left = 0 := by
  ext x
  change max 0 x * max 0 (-x) = 0
  rcases le_total x 0 with h | h
  · rw [max_eq_left h, zero_mul]
  · rw [max_eq_left (by linarith : -x ≤ 0), mul_zero]

/-- The claim `m6`, with the examples of part (c). -/
theorem certificate :
    ((∀ f : C(ℝ, ℝ), f ∈ P ↔ f 0 = 0) ∧ P.IsMaximal) ∧
    (∀ f : C(ℝ, ℝ), (mk f 1 : Localization P.primeCompl) = 0 ↔ ∃ d > 0, ∀ x ∈ Set.Ioo (-d) d, f x = 0) ∧
    -- part (c): the function `x`, and the larger one of `0` and `x - 1`
    ((ContinuousMap.id ℝ ∈ P ∧ (mk (ContinuousMap.id ℝ) 1 : Localization P.primeCompl) ≠ 0) ∧
      (∀ x, late x = max 0 (x - 1)) ∧ (mk late 1 : Localization P.primeCompl) = 0 ∧ late ≠ 0) ∧
    ((∀ x, right x = max 0 x) ∧ (∀ x, left x = max 0 (-x)) ∧ right * left = 0 ∧
      (mk right 1 : Localization P.primeCompl) ≠ 0 ∧ (mk left 1 : Localization P.primeCompl) ≠ 0 ∧
      (mk right 1 : Localization P.primeCompl) * mk left 1 = 0 ∧ ¬ IsDomain (Localization P.primeCompl)) := by
  have prod : (mk right 1 : Localization P.primeCompl) * mk left 1 = 0 := by
    rw [mk_mul, product, mul_one, mk_zero]
  refine ⟨⟨fun f => mem_P, maximal⟩, zero_iff, ⟨⟨rfl, ?_⟩, fun _ => rfl, ?_, fun h => ?_⟩,
    fun _ => rfl, fun _ => rfl, product, right_ne, left_ne, prod, fun h => ?_⟩
  · rw [Ne, zero_iff]
    rintro ⟨d, hd, h⟩
    have : d / 2 = 0 := h (d / 2) ⟨by linarith, by linarith⟩
    linarith
  · rw [zero_iff]
    exact ⟨1, one_pos, fun x hx => max_eq_left (sub_nonpos.2 hx.2.le)⟩
  · have : max 0 ((2 : ℝ) - 1) = 0 := DFunLike.congr_fun h 2
    norm_num at this
  · exact (mul_eq_zero.1 prod).elim right_ne left_ne

end Arche.Developments.AroundAPrime.Claim6
