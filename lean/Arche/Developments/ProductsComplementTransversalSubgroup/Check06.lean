import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Quaternion

namespace Arche.Developments.ProductsComplementTransversalSubgroup.Check06

set_option maxHeartbeats 2000000

open QuaternionGroup
abbrev Q := QuaternionGroup 2
def I : Finset Q := {a 0, a 1, a 2, a 3}

def isComplement {G : Type} [AddGroup G] [DecidableEq G] [Fintype G] (N H : Finset G) : Prop :=
  0 ∈ H ∧ (∀ x ∈ H, ∀ y ∈ H, x-y ∈ H) ∧ N ∩ H = {0} ∧
    (N ×ˢ H).image (fun p => p.1 + p.2) = Finset.univ

def complements {G : Type} [AddGroup G] [DecidableEq G] [Fintype G] (N : Finset G) :=
  ((Finset.univ \ N).image fun x => ({0,x} : Finset G)).filter fun H =>
    0 ∈ H ∧ (∀ x ∈ H, ∀ y ∈ H, x-y ∈ H) ∧ N ∩ H = {0} ∧
      (N ×ˢ H).image (fun p => p.1 + p.2) = Finset.univ

-- For a subgroup N with two cosets, the filtered pairs are all the complements.
theorem mem_complements {G : Type} [AddGroup G] [DecidableEq G] [Fintype G] (N : Finset G)
    (add : ∀ x ∈ N, ∀ y ∈ N, x+y ∈ N) (two : ∀ x ∉ N, ∀ y ∉ N, x-y ∈ N)
    (out : ∃ g, g ∉ N) (H : Finset G) : H ∈ complements N ↔ isComplement N H := by
  simp only [complements, isComplement, Finset.mem_filter, and_iff_right_iff_imp]
  rintro ⟨h0, hs, hi, hp⟩
  obtain ⟨g, hg⟩ := out
  obtain ⟨⟨n,x⟩, hm, rfl⟩ := Finset.mem_image.mp (hp ▸ Finset.mem_univ g)
  obtain ⟨hn, hx⟩ := Finset.mem_product.mp hm
  have hxN : x ∉ N := fun h => hg (add n hn x h)
  have zero : ∀ y ∈ N, y ∈ H → y = 0 := fun y a b =>
    Finset.mem_singleton.mp (hi ▸ Finset.mem_inter.mpr ⟨a,b⟩)
  refine Finset.mem_image.mpr ⟨x, by simpa using hxN, ?_⟩
  ext y
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl)
    · exact h0
    · exact hx
  · intro hy
    by_cases h : y ∈ N
    · exact Or.inl (zero y h hy)
    · exact Or.inr (sub_eq_zero.mp (zero _ (two y h x hxN) (hs y hy x hx)))

def isComplementQ (H : Finset Q) : Prop :=
  1 ∈ H ∧ (∀ x ∈ H, ∀ y ∈ H, x*y⁻¹ ∈ H) ∧ I ∩ H = {1} ∧
    (I ×ˢ H).image (fun p => p.1 * p.2) = Finset.univ

-- Every element of Q₈ outside I has square different from 1, so no complement exists.
theorem no_complementQ (H : Finset Q) : ¬ isComplementQ H := by
  rintro ⟨-, hs, hi, hp⟩
  obtain ⟨⟨n,x⟩, hm, hx⟩ := Finset.mem_image.mp (hp ▸ Finset.mem_univ (xa 0 : Q))
  obtain ⟨hn, hxH⟩ := Finset.mem_product.mp hm
  have key : ∀ n ∈ I, ∀ x : Q, n * x = xa 0 → x * x ∈ I ∧ x * x ≠ 1 := by
    decide
  obtain ⟨a, b⟩ := key n hn x hx
  have one : (1 : Q) ∈ H := by rw [← mul_inv_cancel x]; exact hs x hxH x hxH
  have hinv : x⁻¹ ∈ H := by rw [← one_mul x⁻¹]; exact hs 1 one x hxH
  have sq : x * x ∈ H := by
    have h := hs x hxH _ hinv
    rwa [inv_inv] at h
  have : x * x ∈ I ∩ H := Finset.mem_inter.mpr ⟨a, sq⟩
  rw [hi] at this
  exact b (Finset.mem_singleton.mp this)

theorem certificate :
    ((Finset.univ \ ({0,2,4,6} : Finset (ZMod 8))).card = 4 ∧
      ∀ H, ¬ isComplement ({0,2,4,6} : Finset (ZMod 8)) H) ∧
    ((Finset.univ \ ({0,2,4,6,8} : Finset (ZMod 10))).card = 5 ∧
      ∃ C : Finset (Finset (ZMod 10)), C.card = 1 ∧
        ∀ H, H ∈ C ↔ isComplement {0,2,4,6,8} H) ∧
    ((Finset.univ \ (({0} : Finset (ZMod 2)) ×ˢ (Finset.univ : Finset (ZMod 4)))).card = 4 ∧
      ∃ C : Finset (Finset (ZMod 2 × ZMod 4)), C.card = 2 ∧
        ∀ H, H ∈ C ↔ isComplement ({0} ×ˢ Finset.univ) H) ∧
    ((Finset.univ \ I).card = 4 ∧ ∀ H, ¬ isComplementQ H) := by
  refine ⟨⟨by decide, fun H h => ?_⟩, ⟨by decide, complements {0,2,4,6,8}, by decide, ?_⟩,
    ⟨by decide, complements ({0} ×ˢ Finset.univ), by decide, ?_⟩, by decide, no_complementQ⟩
  · have h' := (mem_complements _ (by decide) (by decide) (by decide) H).mpr h
    have e : complements ({0,2,4,6} : Finset (ZMod 8)) = ∅ := by decide
    simp [e] at h'
  · exact mem_complements _ (by decide) (by decide) (by decide)
  · exact mem_complements _ (by decide) (by decide) (by decide)

#print axioms certificate
end Arche.Developments.ProductsComplementTransversalSubgroup.Check06
