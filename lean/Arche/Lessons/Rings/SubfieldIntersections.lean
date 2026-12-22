import Arche.Lessons.Foundations.SubgroupMeets

namespace Arche.SubfieldIntersections

open Arche.Lessons.Foundations
open OrderIsomorphismBounds

/-- Subfields viewed as a family of subsets, ordered by inclusion. -/
def carriers (K : Type*) [Field K] : Set (Set K) :=
  {S | ∃ L : Subfield K, (L : Set K) = S}

variable {K : Type*} [Field K]

theorem closed (F : Set (Set K)) (h : F ⊆ carriers K) : ⋂₀ F ∈ carriers K := by
  have every (x : K) (hx : ∀ L : Subfield K, (L : Set K) ∈ F → x ∈ L) :
      x ∈ ⋂₀ F := by
    apply Set.mem_sInter.mpr
    intro S hS
    obtain ⟨L, rfl⟩ := h hS
    exact hx L hS
  have zero : (0 : K) ∈ ⋂₀ F := every _ fun L _ => L.zero_mem
  have inverse (x : K) (_ : x ≠ 0) (hx : x ∈ ⋂₀ F) : x⁻¹ ∈ ⋂₀ F :=
    every _ fun L hL => L.inv_mem (Set.mem_sInter.mp hx _ hL)
  let L : Subfield K :=
    { carrier := ⋂₀ F
      zero_mem' := zero
      one_mem' := every _ fun L _ => L.one_mem
      add_mem' := fun hx hy => every _ fun L hL =>
        L.add_mem (Set.mem_sInter.mp hx _ hL) (Set.mem_sInter.mp hy _ hL)
      neg_mem' := fun hx => every _ fun L hL => L.neg_mem (Set.mem_sInter.mp hx _ hL)
      mul_mem' := fun hx hy => every _ fun L hL =>
        L.mul_mem (Set.mem_sInter.mp hx _ hL) (Set.mem_sInter.mp hy _ hL)
      inv_mem' := by
        intro x hx
        by_cases nz : x = 0
        · rw [nz, inv_zero]
          exact zero
        exact inverse x nz hx }
  exact ⟨L,rfl⟩

theorem subfields (K : Type*) [Field K] :
    (∀ F ⊆ carriers K, ⋂₀ F ∈ carriers K) ∧
    (⋂₀ (∅ : Set (Set K))) = Set.univ ∧ Set.univ ∈ carriers K ∧
    IsCompleteLatticeOrder (carriers K) ∧
    ∀ F : Set (carriers K),
      (∃ m : carriers K, (m : Set K) = ⋂₀ (Subtype.val '' F) ∧ IsGLB F m) ∧
      (∃ j : carriers K,
        (j : Set K) = ⋂₀ {A | A ∈ carriers K ∧ ⋃₀ (Subtype.val '' F) ⊆ A} ∧
        IsLUB F j ∧ ⋃₀ (Subtype.val '' F) ⊆ (j : Set K) ∧
        ((j : Set K) = ⋃₀ (Subtype.val '' F) ↔ ⋃₀ (Subtype.val '' F) ∈ carriers K)) := by
  have lattice := SubgroupMeets.intersection_family (carriers K) closed
  have empty : ⋂₀ (∅ : Set (Set K)) = Set.univ := by ext; simp
  exact ⟨closed, empty, empty ▸ closed ∅ (Set.empty_subset (carriers K)), lattice.1, lattice.2.1⟩

def UnionProperty (G : Type*) [Group G] : Prop :=
  (∀ H L : Subgroup G, H ≤ L ∨ L ≤ H) ∧
  ∀ F : Set (Subgroup G), F.Nonempty →
    ∃ U : Subgroup G, (U : Set G) = ⋃ H ∈ F, (H : Set G)

theorem cyclicUnions (G : Type*) [Group G] [IsCyclic G] [Finite G]
    {p n : ℕ} (hp : p.Prime) (size : Nat.card G = p ^ n) : UnionProperty G := by
  have powers (H : Subgroup G) : ∃ k ≤ n, Nat.card H = p ^ k :=
    (Nat.dvd_prime_pow hp).mp (size ▸ H.card_subgroup_dvd_card)
  have chain (H L : Subgroup G) : H ≤ L ∨ L ≤ H := by
    obtain ⟨i,_,hi⟩ := powers H
    obtain ⟨j,_,hj⟩ := powers L
    rw [IsCyclic.subgroup_le_iff_card_dvd, IsCyclic.subgroup_le_iff_card_dvd, hi, hj]
    exact (le_total i j).imp (pow_dvd_pow p) (pow_dvd_pow p)
  refine ⟨chain, ?_⟩
  intro F hF
  let : Nonempty F := hF.to_subtype
  obtain ⟨U,hu⟩ := Subgroups.subgroupChainUnion (fun H : F => H.val)
    (fun H L => chain H L)
  exact ⟨U, by simpa only [Set.iUnion_subtype] using hu⟩

theorem eight :
    IsCyclic (Multiplicative (ZMod 8)) ∧ Nat.card (Multiplicative (ZMod 8)) = 2^3 ∧
    UnionProperty (Multiplicative (ZMod 8)) := by
  have size : Nat.card (Multiplicative (ZMod 8)) = 2 ^ 3 := by
    change Nat.card (ZMod 8) = 2 ^ 3
    rw [Nat.card_eq_fintype_card,ZMod.card]
    rfl
  exact ⟨inferInstance,size,cyclicUnions _ Nat.prime_two size⟩

theorem counterexample :
    (∀ (G : Type*) [Group G] [IsCyclic G] [Finite G] (p n : ℕ),
      p.Prime → Nat.card G = p ^ n → UnionProperty G) ∧
    IsCyclic (Multiplicative (ZMod 8)) ∧ Nat.card (Multiplicative (ZMod 8)) = 2^3 ∧
    UnionProperty (Multiplicative (ZMod 8)) := by
  refine ⟨?_, eight⟩
  intro G _ _ _ p n hp h
  exact cyclicUnions G hp h

end Arche.SubfieldIntersections
