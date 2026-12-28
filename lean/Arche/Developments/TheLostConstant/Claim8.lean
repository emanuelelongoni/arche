import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.TheLostConstant.Claim8

/-!
Certificate for the claim `m8` of `dev.ring.cancel.one-shift.the-lost-constant`, stated in
the problem "A rule for sequences, once more".

A real sequence is a map from `ℕ` to the real numbers, and the maps are the linear maps from the
real sequences to themselves. In a product the map on the right acts first.
-/

open PowerSeries

/-- The ring of the linear maps from the real sequences to themselves. -/
abbrev Maps := Module.End ℝ (ℕ → ℝ)

/-- Drop the first term. -/
def drop : Maps where
  toFun x n := x (n + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Multiplication by a power series, on sequences: the sequence `x` is read as the series
`x₀ + x₁ t + x₂ t² + ⋯`, and the coefficients of the product are taken. -/
noncomputable def times (g : ℝ⟦X⟧) : Maps where
  toFun x n := coeff n (g * mk x)
  map_add' x y := funext fun n => by
    rw [show mk (x + y) = mk x + mk y from rfl, mul_add, map_add]; rfl
  map_smul' c x := funext fun n => by
    rw [show mk (c • x) = c • mk x from rfl, mul_smul_comm, map_smul]; rfl

theorem times_mul (g h : ℝ⟦X⟧) : times g * times h = times (g * h) := by
  refine LinearMap.ext fun x => funext fun n => ?_
  change coeff n (g * mk fun m => coeff m (h * mk x)) = coeff n (g * h * mk x)
  rw [show (mk fun m => coeff m (h * mk x)) = h * mk x from PowerSeries.ext fun m => coeff_mk _ _,
    mul_assoc]

theorem times_one : times 1 = 1 := by
  refine LinearMap.ext fun x => funext fun n => ?_
  change coeff n (1 * mk x) = x n
  rw [one_mul, coeff_mk]

theorem times_sub (g h : ℝ⟦X⟧) : times (g - h) = times g - times h := by
  refine LinearMap.ext fun x => funext fun n => ?_
  change coeff n ((g - h) * mk x) = coeff n (g * mk x) - coeff n (h * mk x)
  rw [sub_mul, map_sub]

/-- Write a `0` in front. -/
def prepend : Maps where
  toFun x n := match n with
    | 0 => 0
    | n + 1 => x n
  map_add' x y := by
    funext n
    cases n with
    | zero => exact (add_zero (0 : ℝ)).symm
    | succ n => rfl
  map_smul' c x := by
    funext n
    cases n with
    | zero => exact (mul_zero c).symm
    | succ n => rfl

theorem drop_mul_prepend : drop * prepend = 1 := rfl

/-- Writing a `0` in front is multiplication by the variable. -/
theorem prepend_eq : prepend = times X := by
  refine LinearMap.ext fun x => funext fun n => ?_
  cases n with
  | zero => exact (coeff_zero_X_mul (mk x)).symm
  | succ n => exact ((coeff_succ_X_mul n (mk x)).trans (coeff_mk n x)).symm

/-- If `a b = 1`, then `a² - a - 1 = a² (1 - b - b²)`. -/
theorem factor {R : Type*} [Ring R] {a b : R} (hab : a * b = 1) :
    a ^ 2 - a - 1 = a ^ 2 * (1 - b - b ^ 2) := by
  have h1 : a ^ 2 * b = a := by rw [pow_two, mul_assoc, hab, mul_one]
  have h2 : a ^ 2 * b ^ 2 = 1 := by rw [pow_two b, ← mul_assoc, h1, hab]
  rw [mul_sub, mul_sub, mul_one, h1, h2]

/-- The right inverse `c b²`, where `c` is multiplication by the inverse of `1 - t - t²`. -/
theorem right_inverse :
    (1 - X - X ^ 2 : ℝ⟦X⟧) * (1 - X - X ^ 2 : ℝ⟦X⟧)⁻¹ = 1 ∧
    (drop ^ 2 - drop - 1) * (times (1 - X - X ^ 2 : ℝ⟦X⟧)⁻¹ * prepend ^ 2) = 1 := by
  have h : (1 - X - X ^ 2 : ℝ⟦X⟧) * (1 - X - X ^ 2 : ℝ⟦X⟧)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  refine ⟨h, ?_⟩
  have h1 : (1 - prepend - prepend ^ 2 : Maps) = times (1 - X - X ^ 2) := by
    rw [prepend_eq, times_sub, times_sub, times_one, pow_two, pow_two, times_mul]
  rw [factor drop_mul_prepend, h1, mul_assoc, ← mul_assoc (times _), times_mul, h, times_one,
    one_mul]
  rfl

/-- The claim `m8`. The last two parts belong to the solution: the map kills the sequence
`1, 1, 2, 3, 5, 8, …`, and more generally exactly the sequences with `x (n + 2) = x (n + 1) + x n`,
of which there is exactly one for each choice of the first two terms. -/
theorem certificate :
    (∀ (R : Type*) [Ring R] (a b : R), a * b = 1 →
      a ^ 2 - a - 1 = a ^ 2 * (1 - b - b ^ 2)) ∧
    (∀ y : ℕ → ℝ, ∃ x : ℕ → ℝ, ∀ n, x (n + 2) = x (n + 1) + x n + y n) ∧
    (∀ a : Maps, (∀ x n, a x n = x (n + 1)) →
      (∃ c : Maps, (a ^ 2 - a - 1) * c = 1) ∧ (¬ ∃ c : Maps, c * (a ^ 2 - a - 1) = 1) ∧
      (a ^ 2 - a - 1 : Maps) (fun n => (Nat.fib (n + 1) : ℝ)) = 0 ∧
      (∀ x : ℕ → ℝ, (a ^ 2 - a - 1 : Maps) x = 0 ↔ ∀ n, x (n + 2) = x (n + 1) + x n)) ∧
    (∀ p q : ℝ, ∃! x : ℕ → ℝ, x 0 = p ∧ x 1 = q ∧ ∀ n, x (n + 2) = x (n + 1) + x n) := by
  have val : ∀ (x : ℕ → ℝ) (n : ℕ),
      (drop ^ 2 - drop - 1 : Maps) x n = x (n + 2) - x (n + 1) - x n :=
    fun _ _ => rfl
  have ker : ∀ x : ℕ → ℝ,
      (drop ^ 2 - drop - 1 : Maps) x = 0 ↔ ∀ n, x (n + 2) = x (n + 1) + x n := by
    intro x
    rw [funext_iff]
    refine forall_congr' fun n => ?_
    rw [val, Pi.zero_apply]
    constructor <;> intro h <;> linarith
  have fib : (drop ^ 2 - drop - 1 : Maps) (fun n => (Nat.fib (n + 1) : ℝ)) = 0 := by
    refine (ker _).2 fun n => ?_
    rw [show n + 2 + 1 = n + 1 + 2 from rfl, Nat.fib_add_two]
    push_cast
    ring
  refine ⟨fun R _ a b => factor, fun y => ?_, fun a ha => ?_, fun p q => ?_⟩
  · refine ⟨(times (1 - X - X ^ 2 : ℝ⟦X⟧)⁻¹ * prepend ^ 2) y, fun n => ?_⟩
    have h := congrFun (LinearMap.congr_fun right_inverse.2 y) n
    rw [mul_apply_eq_comp, val, one_apply_eq_self] at h
    linarith
  · obtain rfl : a = drop := LinearMap.ext fun x => funext fun n => ha x n
    refine ⟨⟨_, right_inverse.2⟩, ?_, fib, ker⟩
    rintro ⟨c, hc⟩
    have h := LinearMap.congr_fun hc fun n => (Nat.fib (n + 1) : ℝ)
    rw [mul_apply_eq_comp, fib, map_zero, one_apply_eq_self] at h
    have := congrFun h 0
    norm_num at this
  · -- the pair of two neighbours is moved on step by step
    let s : ℕ → ℝ × ℝ := fun n => n.rec (p, q) fun _ t => (t.2, t.2 + t.1)
    refine ⟨fun n => (s n).1, ⟨rfl, rfl, fun n => rfl⟩, ?_⟩
    rintro x ⟨h0, h1, hx⟩
    have h : ∀ n, x n = (s n).1 ∧ x (n + 1) = (s n).2 := by
      intro n
      induction n with
      | zero => exact ⟨h0, h1⟩
      | succ n ih => exact ⟨ih.2, by rw [hx, ih.1, ih.2]⟩
    exact funext fun n => (h n).1

end Arche.Developments.TheLostConstant.Claim8
