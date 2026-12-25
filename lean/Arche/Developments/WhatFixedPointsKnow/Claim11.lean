import Arche.Developments.WhatFixedPointsKnow.Claim9
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.WhatFixedPointsKnow.Claim11

/-!
Certificate for the claim `m11` of `dev.ana.contract.converse.what-fixed-points-know`, the problem
"A solution that looks the same in the mirror". `C(I, ℝ)` is the space of the continuous real
functions on `I`, with the largest gap as distance.
-/

/-- The numbers from `-1` to `1`. -/
abbrev I : Type := Set.Icc (-1 : ℝ) 1

/-- The point `-t`. -/
def flip : C(I, I) where
  toFun t := ⟨-t, by constructor <;> linarith [t.2.1, t.2.2]⟩
  continuous_toFun := by fun_prop

/-- `(Uf)(t) = f(-t)`. -/
def U (f : C(I, ℝ)) : C(I, ℝ) := f.comp flip

/-- `(Sf)(t) = f(-t)/2 + t²`. -/
noncomputable def S (f : C(I, ℝ)) : C(I, ℝ) where
  toFun t := 1 / 2 * f (flip t) + (t : ℝ) ^ 2
  continuous_toFun := by fun_prop

/-- The function `2t²`. -/
def twoSquares : C(I, ℝ) where
  toFun t := 2 * (t : ℝ) ^ 2
  continuous_toFun := by fun_prop

/-- The claim `m11`. -/
theorem certificate :
    -- the distance is the largest gap, and the space is complete
    (∀ f g : C(I, ℝ), (∃ t, dist f g = |f t - g t|) ∧ ∀ t, |f t - g t| ≤ dist f g) ∧
    CompleteSpace C(I, ℝ) ∧
    -- the meaning of `U`
    (∀ (f : C(I, ℝ)) (t : ℝ) (h : t ∈ Set.Icc (-1 : ℝ) 1) (h' : -t ∈ Set.Icc (-1 : ℝ) 1),
      U f ⟨t, h⟩ = f ⟨-t, h'⟩ ∧ S f ⟨t, h⟩ = 1 / 2 * f ⟨-t, h'⟩ + t ^ 2) ∧
    (∀ f g, dist (S f) (S g) ≤ 1 / 2 * dist f g) ∧
    (∀ f, U (S f) = S (U f)) ∧
    -- without computing it: there is exactly one fixed point, and it is even
    (∃! f, S f = f) ∧ (∀ f, S f = f → U f = f) ∧
    -- it is `2t²`
    ∀ f, S f = f ↔ f = twoSquares := by
  have : Nonempty I := ⟨⟨0, by norm_num, by norm_num⟩⟩
  have gap (f g : C(I, ℝ)) (t : I) : |f t - g t| ≤ dist f g := by
    rw [← Real.dist_eq]
    exact ContinuousMap.dist_apply_le_dist t
  have contr (f g : C(I, ℝ)) : dist (S f) (S g) ≤ 1 / 2 * dist f g := by
    refine (ContinuousMap.dist_le (by positivity)).2 fun t => ?_
    have e : S f t - S g t = 1 / 2 * (f (flip t) - g (flip t)) := by
      change 1 / 2 * f (flip t) + (t : ℝ) ^ 2 - (1 / 2 * g (flip t) + (t : ℝ) ^ 2) = _
      ring
    rw [Real.dist_eq, e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact mul_le_mul_of_nonneg_left (gap f g _) (by norm_num)
  have comm (f : C(I, ℝ)) : U (S f) = S (U f) := by
    ext t
    change 1 / 2 * f (flip (flip t)) + (-(t : ℝ)) ^ 2 = 1 / 2 * f (flip (flip t)) + (t : ℝ) ^ 2
    ring
  have c : ContractingWith ⟨1 / 2, by norm_num⟩ S :=
    ⟨(by norm_num : (1 / 2 : ℝ) < 1), LipschitzWith.of_dist_le_mul contr⟩
  have one : ∃! f, S f = f :=
    ⟨_, c.fixedPoint_isFixedPt, fun _ hg => c.fixedPoint_unique hg⟩
  have even (f : C(I, ℝ)) (hf : S f = f) : U f = f :=
    (Claim9.certificate.1 _ S U comm).1 f hf fun _ hg => one.unique hg hf
  refine ⟨fun f g => ⟨?_, gap f g⟩, inferInstance, fun f t h h' => ⟨rfl, rfl⟩, contr, comm, one,
    even, fun f => ⟨fun hf => ?_, ?_⟩⟩
  · obtain ⟨t, -, ht⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      (f.continuous.dist g.continuous).continuousOn
    refine ⟨t, le_antisymm ?_ (gap f g t)⟩
    rw [← Real.dist_eq]
    exact (ContinuousMap.dist_le dist_nonneg).2 fun s => ht (Set.mem_univ s)
  · ext t
    have a : 1 / 2 * f (flip t) + (t : ℝ) ^ 2 = f t := congrArg (fun g : C(I, ℝ) => g t) hf
    have b : f (flip t) = f t := congrArg (fun g : C(I, ℝ) => g t) (even f hf)
    change f t = 2 * (t : ℝ) ^ 2
    linarith
  · rintro rfl
    ext t
    change 1 / 2 * (2 * (-(t : ℝ)) ^ 2) + (t : ℝ) ^ 2 = 2 * (t : ℝ) ^ 2
    ring

end Arche.Developments.WhatFixedPointsKnow.Claim11
