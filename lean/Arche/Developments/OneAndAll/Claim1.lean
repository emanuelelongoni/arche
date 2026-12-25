import Mathlib.Tactic.Ring
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arche.Developments.OneAndAll.Claim1

/-!
Certificate for the claim `m1` of `dev.lin.spaces.solutions.one-and-all`, stated in
the opening and in "Compare with the one that stands still".
-/

/-- The map of the fish: to a sequence `a` belongs the sequence with `a (n + 1) - 2 * a n` at the
place `n`. That it is linear is part of the definition. -/
def T : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun a n := a (n + 1) - 2 * a n
  map_add' a b := by
    funext n
    simp only [Pi.add_apply]
    ring
  map_smul' r a := by
    funext n
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- A sequence with `a (n + 1) = 2 * a n - 100` is `100 + (a 0 - 100) * 2 ^ n`. -/
theorem eq_of_rule {a : ℕ → ℝ} (h : ∀ n, a (n + 1) = 2 * a n - 100) (n : ℕ) :
    a n = 100 + (a 0 - 100) * 2 ^ n := by
  induction n with
  | zero => ring
  | succ n ih =>
    rw [h, ih]
    ring

/-- The claim `m1`. -/
theorem certificate :
    -- the sequences with the rule are exactly the `100 + c 2^n` with `c = a 0 - 100`
    (∀ a : ℕ → ℝ, (∀ n, a (n + 1) = 2 * a n - 100) ↔ ∀ n, a n = 100 + (a 0 - 100) * 2 ^ n) ∧
    -- every number `c` occurs
    (∀ c : ℝ, ∀ n : ℕ, 100 + c * 2 ^ (n + 1) = 2 * (100 + c * 2 ^ n) - 100) ∧
    -- from 100 the sequence stands still
    (∀ a : ℕ → ℝ, (∀ n, a (n + 1) = 2 * a n - 100) → a 0 = 100 → ∀ n, a n = 100) ∧
    -- from 101
    (∀ a : ℕ → ℝ, (∀ n, a (n + 1) = 2 * a n - 100) → a 0 = 101 →
      a 1 = 102 ∧ a 2 = 104 ∧ a 3 = 108 ∧ a 4 = 116 ∧ a 10 = 1124) ∧
    -- from 99
    (∀ a : ℕ → ℝ, (∀ n, a (n + 1) = 2 * a n - 100) → a 0 = 99 →
      a 1 = 98 ∧ a 2 = 96 ∧ a 3 = 92 ∧ a 4 = 84 ∧ a 5 = 68 ∧ a 6 = 36 ∧ a 7 < 0) ∧
    (2 * 36 - 100 : ℝ) < 0 ∧
    -- the map `T` (linear by its definition), what it does, and its kernel
    (∀ (a : ℕ → ℝ) (n : ℕ), T a n = a (n + 1) - 2 * a n) ∧
    (∀ a : ℕ → ℝ, a ∈ LinearMap.ker T ↔ ∃ c : ℝ, ∀ n, a n = c * 2 ^ n) := by
  refine ⟨fun a => ⟨eq_of_rule, fun h n => ?_⟩, fun c n => by ring, fun a h h0 n => ?_,
    fun a h h0 => ?_, fun a h h0 => ?_, by norm_num, fun _ _ => rfl, fun a => ⟨fun h => ?_, ?_⟩⟩
  · rw [h (n + 1), h n]
    ring
  · rw [eq_of_rule h, h0]
    ring
  · simp only [eq_of_rule h 1, eq_of_rule h 2, eq_of_rule h 3, eq_of_rule h 4, eq_of_rule h 10, h0]
    norm_num
  · simp only [eq_of_rule h 1, eq_of_rule h 2, eq_of_rule h 3, eq_of_rule h 4, eq_of_rule h 5,
      eq_of_rule h 6, eq_of_rule h 7, h0]
    norm_num
  · refine ⟨a 0, fun n => ?_⟩
    have hn : ∀ n, a (n + 1) - 2 * a n = 0 := fun n => congrFun (LinearMap.mem_ker.1 h) n
    induction n with
    | zero => ring
    | succ n ih => linear_combination hn n + 2 * ih
  · rintro ⟨c, hc⟩
    refine LinearMap.mem_ker.2 (funext fun n => ?_)
    change a (n + 1) - 2 * a n = 0
    rw [hc, hc]
    ring

end Arche.Developments.OneAndAll.Claim1
