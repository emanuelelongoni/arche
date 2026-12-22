import Arche.Lessons.Subfields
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

theorem sixtyFour (K : Type*) [Field K] [Fintype K] (size : Fintype.card K = 64) :
    ∃ A B : Subfield K, Nat.card A = 4 ∧ Nat.card B = 8 ∧
      Nat.card ↥(A ⊓ B) = 2 ∧ ((A : Set K) ∪ (B : Set K)).ncard = 10 ∧
      A ⊔ B = ⊤ ∧ Nat.card ↥(A ⊔ B) = 64 := by
  obtain ⟨_, unique, sizes, realize, incl⟩ :=
    Arche.Subfields.classification K (p := 2) (n := 6) (by decide) size
  obtain ⟨A, ha, _⟩ := realize 2 (by decide)
  obtain ⟨B, hb, _⟩ := realize 3 (by decide)
  have meet : Nat.card ↥(A ⊓ B) = 2 := by
    obtain ⟨d,hd,h⟩ := sizes (A ⊓ B)
    have pos := Nat.pos_of_mem_divisors hd
    have a := (incl _ _ _ _ pos (by decide) h ha).mp inf_le_left
    have b := (incl _ _ _ _ pos (by decide) h hb).mp inf_le_right
    have e : d = 1 := Nat.eq_one_of_dvd_one (Nat.dvd_gcd a b)
    rw [h,e,pow_one]
  have join : Nat.card ↥(A ⊔ B) = 64 := by
    obtain ⟨d,hd,h⟩ := sizes (A ⊔ B)
    have pos := Nat.pos_of_mem_divisors hd
    have a := (incl _ _ _ _ (by decide) pos ha h).mp le_sup_left
    have b := (incl _ _ _ _ (by decide) pos hb h).mp le_sup_right
    have e : d = 6 := Nat.dvd_antisymm (Nat.mem_divisors.mp hd).1
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 3) a b)
    rw [h,e]
    decide
  refine ⟨A,B,ha,hb,meet,?_,?_,join⟩
  · have eq := Set.ncard_union_add_ncard_inter (A : Set K) (B : Set K)
    rw [← Nat.card_coe_set_eq (A : Set K), ← Nat.card_coe_set_eq (B : Set K),
      ← Nat.card_coe_set_eq ((A : Set K) ∩ (B : Set K))] at eq
    change ((A : Set K) ∪ (B : Set K)).ncard + Nat.card ↥(A ⊓ B) =
      Nat.card A + Nat.card B at eq
    rw [meet,ha,hb] at eq
    omega
  · apply unique
    change Nat.card ↥(A ⊔ B) = Nat.card ↥(⊤ : Subfield K)
    rw [join]
    change 64 = Nat.card ↥(Set.univ : Set K)
    rw [Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card, size]

end Arche.SubfieldIntersections
