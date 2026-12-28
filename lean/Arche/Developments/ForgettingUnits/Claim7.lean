import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.ForgettingUnits.Claim7

/-!
Certificate for the claim `m7` of `dev.ring.factors.associates.forgetting-units`, stated in the
problem "When only a few points are lost".
-/

/-- The interval from `0` to `1`. -/
abbrev I : Type := Set.Icc (0 : ℝ) 1

/-- Let `f` and `g` be continuous real functions on `[0, 1]` that divide each other. Suppose that
between any two points `p < q` of `[0, 1]`, ends included, there is a point at which `f` is not `0`.
Then `g = u f` with a unit `u` of the ring of continuous real functions on `[0, 1]`. -/
theorem certificate (f g : C(I, ℝ)) (hfg : f ∣ g) (hgf : g ∣ f)
    (hz : ∀ p q : I, p < q → ∃ t : I, p ≤ t ∧ t ≤ q ∧ f t ≠ 0) :
    ∃ u : C(I, ℝ), IsUnit u ∧ g = u * f := by
  obtain ⟨s, hs⟩ := hfg
  obtain ⟨t, ht⟩ := hgf
  have hd : Dense {x : I | f x ≠ 0} := by
    refine dense_of_exists_between fun p q hpq => ?_
    obtain ⟨p', h1, h2⟩ := exists_between hpq
    obtain ⟨q', h3, h4⟩ := exists_between h2
    obtain ⟨x, h5, h6, h7⟩ := hz p' q' h3
    exact ⟨x, h7, h1.trans_le h5, h6.trans_lt h4⟩
  have h1 : (s * t : C(I, ℝ)) = 1 := by
    refine DFunLike.coe_injective (Continuous.ext_on hd (map_continuous _) (map_continuous _) ?_)
    intro x hx
    have e1 : g x = f x * s x := DFunLike.congr_fun hs x
    have e2 : f x = g x * t x := DFunLike.congr_fun ht x
    rw [e1, mul_assoc] at e2
    exact mul_left_cancel₀ hx (by simpa using e2.symm)
  exact ⟨s, IsUnit.of_mul_eq_one t h1, by rw [hs, mul_comm]⟩

end Arche.Developments.ForgettingUnits.Claim7
