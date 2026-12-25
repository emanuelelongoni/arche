import Mathlib
import Arche.Lessons.DiscreteGeometry.BorsukUlam

/-!
# top.dimension.opposite-points-collide.proof

A sphere inside the open set, with the coordinates of the map filled up by zeros, and the theorem of
Borsuk and Ulam.
-/

open Metric Set
noncomputable section
namespace Arche.Lessons.CoveringDimension.OppositePoints

/-- Step 1. Only the sphere has to lie in `U`; the set need not be open here. -/
theorem onSphere {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) {U : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : ContinuousOn f U)
    {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r) (hS : sphere c r ⊆ U) :
    ∃ v : EuclideanSpace ℝ (Fin n), ‖v‖ = r ∧ f (c + v) = f (c - v) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  let S := sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1
  have nm (u : S) : ‖r • u.1‖ = r := by
    rw [norm_smul, mem_sphere_zero_iff_norm.mp u.2, mul_one, Real.norm_of_nonneg hr.le]
  have cF : Continuous fun u : S => f (c + r • u.1) :=
    hf.comp_continuous (by fun_prop) fun u => hS (by simp [nm u])
  let g : S → EuclideanSpace ℝ (Fin d) := fun u =>
    WithLp.toLp 2 fun i => if h : i.1 < m then f (c + r • u.1) ⟨i.1, h⟩ else 0
  have cg : Continuous g := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    split_ifs with h
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (⟨i.1, h⟩ : Fin m)).continuous.comp cF
    · exact continuous_const
  obtain ⟨u, hu⟩ := Arche.Lessons.DiscreteGeometry.BorsukUlam.borsuk_ulam d (by omega) g cg
  refine ⟨r • u.1, nm u, ?_⟩
  ext i
  have h := congrArg (fun x => x.ofLp ⟨i.1, by omega⟩) hu
  simpa [g, sub_eq_add_neg] using h

/-- top.dimension.opposite-points-collide.proof. Parts (a) and (b). -/
theorem oppositePointsCollide {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : ContinuousOn f U) :
    (∀ c ∈ U, ∀ r > 0, sphere c r ⊆ U →
      ∃ v : EuclideanSpace ℝ (Fin n), ‖v‖ = r ∧ f (c + v) = f (c - v)) ∧
    (U.Nonempty → ¬ InjOn f U) := by
  refine ⟨fun c _ r hr hS => onSphere hm hmn hf hr hS, ?_⟩
  rintro ⟨c, hc⟩ hi
  obtain ⟨r, hr, hB⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hc)
  have hS : sphere c r ⊆ U := sphere_subset_closedBall.trans hB
  obtain ⟨v, hv, e⟩ := onSphere hm hmn hf hr hS
  have h := hi (hS (by simp [hv])) (hS (by simp [hv])) e
  have h2 : (2 : ℝ) • v = 0 := by
    rw [two_smul]
    have : c + v - (c - v) = 0 := sub_eq_zero.mpr h
    rw [← this]; abel
  have v0 : v = 0 := (smul_eq_zero.mp h2).resolve_left two_ne_zero
  rw [v0, norm_zero] at hv
  exact hr.ne hv

end Arche.Lessons.CoveringDimension.OppositePoints
