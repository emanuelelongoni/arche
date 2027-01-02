import Arche.Lessons.Astra.SeriesSubnormalSeries1.Chains

namespace Arche.Lessons.Astra.SeriesSubnormalSeries1.Product

open Arche.Lessons.GroupSeries.NormalClosureSeries Subgroup

theorem certificate {G : Type*} [Group G] (H N : Subgroup G) [N.Normal]
    {d : ℕ} (h : IsDefect H d) :
    (∀ g : G, g ∈ H ⊔ N ↔ ∃ x ∈ H, ∃ y ∈ N, x * y = g) ∧
    (H ⊔ N).IsSubnormal ∧ ∃ e ≤ d, IsDefect (H ⊔ N) e := by
  classical
  have pushed := Chains.push (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N) h.1
  have back := Chains.pull (QuotientGroup.mk' N) pushed
  rw [comap_map_eq, QuotientGroup.ker_mk'] at back
  have ex : ∃ e, HasChain (H ⊔ N) ⊤ e := ⟨d, back⟩
  exact ⟨fun _ => mem_sup_of_normal_right, isSubnormal_iff_chain.mpr ex,
    Nat.find ex, Nat.find_min' ex back, Nat.find_spec ex, fun _ ht => Nat.find_min' ex ht⟩

end Arche.Lessons.Astra.SeriesSubnormalSeries1.Product
