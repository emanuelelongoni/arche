import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaContractConverseWhatFixedPointsKnow1.Powers

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def Contracts (f : Plane → Plane) : Prop :=
  ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ ∀ x y, dist (f x) (f y) ≤ k * dist x y

/-- If an iterate contracts, so does its square. But that square is also
an iterate of the dilation, which cannot shrink distances when |d| ≥ 1. -/
theorem powers (f : Plane → Plane) (d : ℝ) (h : ∀ x, f^[2] x = d • x) :
    (∃ n : ℕ, 0 < n ∧ Contracts (f^[n])) ↔ |d| < 1 := by
  have scale (x y : Plane) : dist (f^[2] x) (f^[2] y) = |d| * dist x y := by
    rw [h, h, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, dist_eq_norm]
  constructor
  · rintro ⟨n, _, k, _, hk1, bound⟩
    by_contra! hd
    obtain ⟨x, y, hxy⟩ := exists_pair_ne Plane
    have grow (m : ℕ) : dist x y ≤ dist ((f^[2])^[m] x) ((f^[2])^[m] y) := by
      induction m with
      | zero => exact le_rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply' (f^[2]) m x, Function.iterate_succ_apply' (f^[2]) m y, scale]
        exact ih.trans (le_mul_of_one_le_left dist_nonneg hd)
    have hge := grow n
    rw [← Function.iterate_mul, Nat.mul_comm, Function.iterate_mul,
      Function.iterate_succ_apply (f^[n]) 1 x, Function.iterate_succ_apply (f^[n]) 1 y,
      Function.iterate_one] at hge
    have hs : dist (f^[n] x) (f^[n] y) < dist x y :=
      (bound x y).trans_lt (mul_lt_of_lt_one_left (dist_pos.mpr hxy) hk1)
    exact hs.not_ge (hge.trans ((bound _ _).trans (mul_le_of_le_one_left dist_nonneg hk1.le)))
  · intro hd
    exact ⟨2, by decide, |d|, abs_nonneg _, hd, fun x y => (scale x y).le⟩

end Arche.Lessons.Astra.ClaimsDevAnaContractConverseWhatFixedPointsKnow1.Powers
