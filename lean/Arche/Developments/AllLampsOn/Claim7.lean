import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

set_option autoImplicit false

namespace Arche.Developments.AllLampsOn.Claim7

/-!
Certificate for the claim `m7` of `dev.lin.dual.transpose.all-lamps-on`, stated in the problem
"Heat on a ring". The pieces of the ring are the remainders `ZMod n`.
-/

/-- The map `L` with `(L t)_i = 2 t_i - t_(i-1) - t_(i+1)`. -/
def heat (n : ℕ) : (ZMod n → ℝ) →ₗ[ℝ] (ZMod n → ℝ) where
  toFun t i := 2 * t i - t (i - 1) - t (i + 1)
  map_add' s t := by
    funext i
    simp only [Pi.add_apply]
    ring
  map_smul' c t := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- A sum round the ring does not change if one begins one piece later. -/
theorem sum_shift {n : ℕ} [NeZero n] (f : ZMod n → ℝ) : ∑ i, f (i + 1) = ∑ i, f i :=
  Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) f

/-- The sum of all `t_i (L t)_i` is the sum of the squares of the differences. -/
theorem sum_mul_heat {n : ℕ} [NeZero n] (t : ZMod n → ℝ) :
    ∑ i, t i * heat n t i = ∑ i, (t (i + 1) - t i) ^ 2 := by
  have h1 := sum_shift fun i => t i * t (i - 1)
  have h2 := sum_shift fun i => t i ^ 2
  simp only [add_sub_cancel_right] at h1
  have e1 : ∑ i, t i * heat n t i
      = 2 * ∑ i, t i ^ 2 - ∑ i, t i * t (i - 1) - ∑ i, t (i + 1) * t i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change t i * (2 * t i - t (i - 1) - t (i + 1)) = _
    ring
  have e2 : ∑ i, (t (i + 1) - t i) ^ 2
      = ∑ i, t (i + 1) ^ 2 + ∑ i, t i ^ 2 - 2 * ∑ i, t (i + 1) * t i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2, h2, ← h1]
  ring

/-- If the sum of all `t_i (L t)_i` is 0, then `t` is constant. -/
theorem constant_of_sum {n : ℕ} [NeZero n] (t : ZMod n → ℝ)
    (h : ∑ i, t i * heat n t i = 0) : ∀ i, t i = t 0 := by
  rw [sum_mul_heat, Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _] at h
  have hs : ∀ i, t (i + 1) = t i := fun i => by
    have := h i (Finset.mem_univ i)
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  have hk : ∀ k : ℕ, t (k : ZMod n) = t 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, hs, ih]
  intro i
  have := hk i.val
  rwa [ZMod.natCast_zmod_val] at this

/-- `L t = 0` exactly for the constant lists. -/
theorem heat_eq_zero_iff {n : ℕ} [NeZero n] (t : ZMod n → ℝ) :
    heat n t = 0 ↔ ∃ c, ∀ i, t i = c := by
  constructor
  · intro h
    exact ⟨t 0, constant_of_sum t (by simp [h])⟩
  · rintro ⟨c, hc⟩
    funext i
    change 2 * t i - t (i - 1) - t (i + 1) = 0
    rw [hc, hc, hc]
    ring

/-- The claim `m7`. It holds for every `n ≥ 1`, so in particular for `n ≥ 3`. -/
theorem certificate (n : ℕ) [NeZero n] :
    (∀ (t : ZMod n → ℝ) i, heat n t i = 2 * t i - t (i - 1) - t (i + 1)) ∧
    -- the kernel
    (∀ t : ZMod n → ℝ, heat n t = 0 ↔ ∃ c, ∀ i, t i = c) ∧
    -- solvability
    (∀ h : ZMod n → ℝ, (∃ t, heat n t = h) ↔ ∑ i, h i = 0) ∧
    -- two solutions differ by a constant, and adding a constant gives a solution again
    (∀ h s t : ZMod n → ℝ, heat n t = h → (heat n s = h ↔ ∃ c, ∀ i, s i = t i + c)) := by
  refine ⟨fun _ _ => rfl, heat_eq_zero_iff, fun h => ⟨?_, fun h0 => ?_⟩, fun h s t ht => ?_⟩
  · rintro ⟨t, rfl⟩
    have h1 := sum_shift t
    have h2 := sum_shift fun i => t (i - 1)
    simp only [add_sub_cancel_right] at h2
    change ∑ i, (2 * t i - t (i - 1) - t (i + 1)) = 0
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, ← h2]
    ring
  · refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff
      (LinearMap.range (heat n)) h).1 fun φ hφ => ?_
    obtain ⟨y, rfl⟩ := (dotProductEquiv ℝ (ZMod n)).surjective φ
    have hy := constant_of_sum y ((Submodule.mem_dualAnnihilator _).1 hφ _ ⟨y, rfl⟩)
    change ∑ i, y i * h i = 0
    simp only [hy]
    rw [← Finset.mul_sum, h0, mul_zero]
  · rw [← ht, ← sub_eq_zero, ← map_sub, heat_eq_zero_iff]
    refine exists_congr fun c => forall_congr' fun i => ?_
    rw [Pi.sub_apply, sub_eq_iff_eq_add']

end Arche.Developments.AllLampsOn.Claim7
