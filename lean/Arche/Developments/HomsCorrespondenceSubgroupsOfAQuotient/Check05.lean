import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Union

namespace Arche.Developments.HomsCorrespondenceSubgroupsOfAQuotient.Check05

open QuotientGroup

abbrev Z := ZMod 12
def A : Finset Z := {0, 6}
def B : Finset Z := {0, 4, 8}
def sums := A.biUnion fun a => B.image (a + ·)

theorem certificate {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (H : Subgroup G) :
    (∀ x, mk' N x ∈ H.map (mk' N) ↔ ∃ h ∈ H, ∃ n ∈ N, h * n = x) ∧
    (∀ x, ∃ h : G, mk' N h = mk' N x) ∧
    (N ≤ H → ∀ h ∈ H, ∀ n ∈ N, h * n ∈ H) ∧
    (¬ N ≤ H → H < (H.map (mk' N)).comap (mk' N)) ∧
    ((0 ∈ A ∧ ∀ x ∈ A, ∀ y ∈ A, x - y ∈ A) ∧
      (0 ∈ B ∧ ∀ x ∈ B, ∀ y ∈ B, x - y ∈ B)) ∧
    (6 ∈ A ∧ 6 ∉ B ∧ (∀ b ∈ B, ∀ n ∈ B, b + n ≠ (6 : Z))) ∧
    (1 : Z) ∉ sums ∧
    (4 ∈ B ∧ 0 + (4 : Z) ∉ A) ∧
    sums ≠ A ∧ sums ≠ B ∧ sums ≠ Finset.univ := by
  refine ⟨?_, fun x => ⟨x, rfl⟩, fun h _ ha _ hn => H.mul_mem ha (h hn), ?_, by decide +kernel⟩
  · intro x
    simp only [Subgroup.mem_map, mk'_eq_mk']
  · intro h
    rw [Subgroup.comap_map_eq, ker_mk']
    exact lt_of_le_of_ne le_sup_left (fun e => h (e.symm ▸ (le_sup_right : N ≤ H ⊔ N)))

#print axioms certificate

end Arche.Developments.HomsCorrespondenceSubgroupsOfAQuotient.Check05
