import Arche.Lessons.First.W4Topology.CompactByNets
import Arche.Developments.ManyEarlyStages.Claim3
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Compactness.Compact

set_option autoImplicit false

/-!
Certificate for the claim `m4` of `dev.top.filters.nets-suffice.many-early-stages`, stated in the
margin note on spaces where every sequence has a cluster point.

The space is `ℝ → Bool`, the product of copies of `{0, 1}` (`1 = true`), one for each real number,
with the product topology. The real numbers are used as names of the sequences of zeros and ones.
-/

namespace Arche.Developments.ManyEarlyStages.Claim4

open Set Arche.FilterNet Cardinal
open Arche.Lessons.First.W4Topology.Nets (Converges)
open Arche.Lessons.First.W4Topology.CompactByNets (compact_tests)
open Claim3 (Cluster cluster_iff)

/-- There are as many real numbers as sequences of zeros and ones. -/
theorem names : Nonempty (ℝ ≃ (ℕ+ → Bool)) := by
  rw [← Cardinal.eq, Cardinal.mk_real]
  simp

/-- If a net of pictures converges, then each lamp is finally constant. -/
theorem lamp {I : Type*} [Preorder I] {ι : Type*} {η : I → ι → Bool} {x : ι → Bool}
    (h : Converges η x) (t : ι) : ∃ i, ∀ j ≥ i, η j t = x t :=
  h ((fun z => z t) ⁻¹' {x t}) ((isOpen_discrete _).preimage (continuous_apply t)) rfl

/-- The claim `m4`. -/
theorem certificate :
    (∀ a : ℕ+ → ℝ → Bool, ∃ x, Cluster a x) ∧
    ∃ a : ℕ+ → ℝ → Bool, ∀ φ : ℕ+ → ℕ+, StrictMono φ → ¬ ∃ x, Converges (a ∘ φ) x := by
  classical
  constructor
  · intro a
    obtain ⟨x, hx⟩ := ((compact_tests.{0, 0, 0} (ℝ → Bool)).2.1 inferInstance).1 ℕ+ a
      Claim1.stages_pnat
    exact ⟨x, (cluster_iff a x).2 hx⟩
  · obtain ⟨e⟩ := names
    refine ⟨fun n t => e t n, fun φ hφ ⟨x, h⟩ => ?_⟩
    -- the lamp whose sequence is `1` at the places `φ 2, φ 4, …` only
    obtain ⟨i, hi⟩ := lamp h (e.symm fun n => decide (∃ k, φ (2 * k) = n))
    have h1 := hi (2 * i) (PNat.coe_le_coe _ _ |>.1 (by simp only [PNat.mul_coe, PNat.val_ofNat]; omega))
    have h0 := hi (2 * i + 1) (PNat.coe_le_coe _ _ |>.1 (by
      simp only [PNat.add_coe, PNat.mul_coe, PNat.val_ofNat]; omega))
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at h1 h0
    rw [← h0, decide_eq_true ⟨i, rfl⟩, eq_comm, decide_eq_true_iff] at h1
    obtain ⟨k, hk⟩ := h1
    have := congrArg PNat.val (hφ.injective hk)
    simp only [PNat.add_coe, PNat.mul_coe, PNat.val_ofNat] at this
    omega

end Arche.Developments.ManyEarlyStages.Claim4
