import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Algebra.Group.Subgroup.Basic

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.ProductsDirect2.CentreByCentralisers

/-- The centre of a group is the intersection of the centralisers of its elements. -/
theorem center_eq_iInf_centralizer (X : Type*) [Group X] :
    Subgroup.center X = ⨅ x : X, Subgroup.centralizer {x} := by
  ext z
  simp only [Subgroup.mem_iInf, Subgroup.mem_center_iff, Subgroup.mem_centralizer_singleton_iff]
  exact forall_congr' fun x => eq_comm

variable {G H : Type*} [Group G] [Group H]

/-- The centraliser of a pair is the product of the centralisers of its entries. -/
theorem centralizer_pair (g : G) (h : H) :
    Subgroup.centralizer {(g, h)} =
      (Subgroup.centralizer {g}).prod (Subgroup.centralizer {h}) := by
  ext ⟨x, y⟩
  rw [Subgroup.mem_prod, Subgroup.mem_centralizer_singleton_iff,
    Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff]
  exact Prod.ext_iff

/-- `grp.products.centre-of-product.proof-intersect-centralisers`: `Z(G × H) = Z(G) × Z(H)`, by
intersecting the centralisers of all pairs. -/
theorem center_prod_eq :
    Subgroup.center (G × H) = (Subgroup.center G).prod (Subgroup.center H) := by
  have all_pairs : Subgroup.center (G × H) =
      ⨅ p : G × H, (Subgroup.centralizer {p.1}).prod (Subgroup.centralizer {p.2}) := by
    rw [center_eq_iInf_centralizer]
    exact iInf_congr fun p => centralizer_pair p.1 p.2
  rw [all_pairs, center_eq_iInf_centralizer G, center_eq_iInf_centralizer H]
  ext ⟨x, y⟩
  simp only [Subgroup.mem_iInf, Subgroup.mem_prod]
  -- `g` and `h` range independently
  exact ⟨fun k => ⟨fun g => (k (g, 1)).1, fun h => (k (1, h)).2⟩, fun k p => ⟨k.1 p.1, k.2 p.2⟩⟩

end Arche.Lessons.GroupProofs.ProductsDirect2.CentreByCentralisers
