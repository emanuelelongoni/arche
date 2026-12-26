import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

/-! A nilpotent group with cyclic abelianisation is cyclic. -/

namespace Arche.Lessons.Nilpotent.CyclicAbelianisation

open Subgroup

variable {G : Type*} [Group G]

/-- If `G = H G'` then `G = H γ` for every term `γ` of the lower central series. -/
theorem sup_lowerCentralSeries {H : Subgroup G} (h : H ⊔ _root_.commutator G = ⊤) (n : ℕ) :
    H ⊔ (⊤ : Subgroup G).lowerCentralSeries n = ⊤ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [lowerCentralSeries_succ]
    have hN : ((⊤ : Subgroup G).lowerCentralSeries n).Normal := inferInstance
    generalize (⊤ : Subgroup G).lowerCentralSeries n = N at ih hN ⊢
    obtain ⟨K, eK⟩ : ∃ K, K = H ⊔ ⁅N, (⊤ : Subgroup G)⁆ := ⟨_, rfl⟩
    have hNK : ⁅N, (⊤ : Subgroup G)⁆ ≤ K := eK ▸ le_sup_right
    have hHK : H ≤ K := eK ▸ le_sup_left
    rw [← eK]
    -- `H` and `N` both normalise `K = H [N, G]`, so `K` is normal
    have hK : K.Normal := by
      refine normalizer_eq_top_iff.mp (eq_top_iff.mpr (ih ▸ sup_le ?_ ?_))
      · exact hHK.trans le_normalizer
      · exact le_normalizer_iff_commutator_le_right.mpr
          ((commutator_mono_right le_top).trans hNK)
    have top : K ⊔ N = ⊤ := eq_top_iff.mpr (ih ▸ sup_le_sup_right hHK N)
    have der : _root_.commutator G ≤ K := by
      have e : _root_.commutator G = ⁅K ⊔ N, (⊤ : Subgroup G)⁆ := by rw [top]; rfl
      rw [e, commutator_sup_right]
      exact sup_le (commutator_le_left K _) ((commutator_mono_right le_top).trans hNK)
    exact eq_top_iff.mpr (h ▸ sup_le hHK der)

/-- grp.nilpotent.no-proper-supplement-of-derived: in a nilpotent group, `H G' = G` only for
`H = G`. -/
theorem eq_top_of_sup_commutator [Group.IsNilpotent G] {H : Subgroup G}
    (h : H ⊔ _root_.commutator G = ⊤) : H = ⊤ := by
  obtain ⟨n, hn⟩ := nilpotent_iff_lowerCentralSeries.mp ‹Group.IsNilpotent G›
  simpa [hn] using sup_lowerCentralSeries h n

/-- grp.nilpotent.cyclic-abelianisation.proof-no-proper-supplement-of-the-derived-subgroup.
A nilpotent group, finite or infinite, whose abelianisation is cyclic is cyclic. -/
theorem noProperSupplementOfTheDerivedSubgroup (G : Type*) [Group G] [Group.IsNilpotent G]
    (h : IsCyclic (Group.Abelianization G)) : IsCyclic G := by
  obtain ⟨c, hc⟩ := h.exists_generator
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
  have sup : zpowers x ⊔ _root_.commutator G = ⊤ := by
    refine eq_top_iff.mpr fun g _ => ?_
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp (hc (QuotientGroup.mk g))
    have mem : (x ^ k)⁻¹ * g ∈ _root_.commutator G := QuotientGroup.eq.mp hk
    have := mul_mem (mem_sup_left (T := _root_.commutator G) (zpow_mem (mem_zpowers x) k))
      (mem_sup_right (S := zpowers x) mem)
    simpa using this
  have top := eq_top_of_sup_commutator sup
  exact ⟨x, fun g => (eq_top_iff.mp top) (mem_top g)⟩

end Arche.Lessons.Nilpotent.CyclicAbelianisation
