import Arche.Lessons.GroupProofs.Foundations.FinitelyGenerated
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-!
# Unions of subgroups, the unique involution and the unique maximal subgroup
-/

namespace Arche.Lessons.GroupProofs.Foundations.UnionsAndUniqueElements

variable {G : Type*} [Group G]

/-! ### Unions -/

/-- The union of a chain: two elements of the union lie in one member, where the one-step subgroup
test is run. -/
theorem chain_union {I : Type*} [Nonempty I] (H : I → Subgroup G)
    (hchain : ∀ i j, (H i : Set G) ⊆ H j ∨ (H j : Set G) ⊆ H i) :
    ∃ U : Subgroup G, (U : Set G) = ⋃ i, (H i : Set G) := by
  refine ⟨Subgroup.ofDiv (⋃ i, (H i : Set G)) ?_ ?_, rfl⟩
  · obtain ⟨i⟩ := ‹Nonempty I›
    exact ⟨1, Set.mem_iUnion.mpr ⟨i, (H i).one_mem⟩⟩
  · intro a ha b hb
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hb
    obtain ⟨k, hak, hbk⟩ : ∃ k, a ∈ H k ∧ b ∈ H k := by
      rcases hchain i j with h | h
      · exact ⟨j, h hi, hj⟩
      · exact ⟨i, hi, h hj⟩
    exact Set.mem_iUnion.mpr ⟨k, (H k).mul_mem hak ((H k).inv_mem hbk)⟩

/-- Atom `grp.foundations.union-of-chain.proof-two-elements-in-one-member`. Two elements of the
union lie in the larger of two members, so the one-step test holds for the union. An increasing
sequence is a chain, by composing the inclusions between consecutive members. -/
theorem union_of_chain :
    (∀ {I : Type*} [Nonempty I] (H : I → Subgroup G),
      (∀ i j, (H i : Set G) ⊆ H j ∨ (H j : Set G) ⊆ H i) →
        ∃ U : Subgroup G, (U : Set G) = ⋃ i, (H i : Set G)) ∧
    ∀ H : ℕ → Subgroup G, (∀ n, (H n : Set G) ⊆ H (n + 1)) →
      ∃ U : Subgroup G, (U : Set G) = ⋃ n, (H n : Set G) := by
  refine ⟨fun H h => chain_union H h, fun H h => chain_union H fun i j => ?_⟩
  have up : ∀ i d, (H i : Set G) ⊆ H (i + d) := by
    intro i d
    induction d with
    | zero => exact subset_rfl
    | succ d ih => exact ih.trans (h (i + d))
  rcases le_total i j with hij | hij
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    exact Or.inl (up i d)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    exact Or.inr (up j d)

/-- Atom `grp.foundations.union-of-two-subgroups.proof-pick-one-from-each-difference`. If neither
subgroup contains the other, take `h` in `H` only and `k` in `K` only: the product `h k` lies in
neither. The consequence applies this to the subgroup `G = H ∪ K`. -/
theorem union_of_two (H K : Subgroup G) :
    ((∃ U : Subgroup G, (U : Set G) = (H : Set G) ∪ K) ↔ (H : Set G) ⊆ K ∨ (K : Set G) ⊆ H) ∧
    (H ≠ ⊤ → K ≠ ⊤ → (H : Set G) ∪ K ≠ Set.univ) := by
  have main : (∃ U : Subgroup G, (U : Set G) = (H : Set G) ∪ K) ↔
      (H : Set G) ⊆ K ∨ (K : Set G) ⊆ H := by
    constructor
    · rintro ⟨U, hU⟩
      by_contra hn
      obtain ⟨h1, h2⟩ := not_or.mp hn
      obtain ⟨h, hh, hk'⟩ := Set.not_subset.mp h1
      obtain ⟨k, hk, hh'⟩ := Set.not_subset.mp h2
      have hhU : h ∈ (U : Set G) := hU ▸ Or.inl hh
      have hkU : k ∈ (U : Set G) := hU ▸ Or.inr hk
      have hmem : h * k ∈ (H : Set G) ∪ K := hU ▸ U.mul_mem hhU hkU
      rcases hmem with hm | hm
      · apply hh'
        have := H.mul_mem (H.inv_mem hh) hm
        rwa [← mul_assoc, inv_mul_cancel, one_mul] at this
      · apply hk'
        have := K.mul_mem hm (K.inv_mem hk)
        rwa [mul_assoc, mul_inv_cancel, mul_one] at this
    · rintro (h | h)
      · exact ⟨K, (Set.union_eq_self_of_subset_left h).symm⟩
      · exact ⟨H, (Set.union_eq_self_of_subset_right h).symm⟩
  refine ⟨main, fun hH hK hall => ?_⟩
  rcases main.mp ⟨⊤, by rw [hall]; rfl⟩ with h | h
  · rw [Set.union_eq_self_of_subset_left h] at hall
    exact hK (SetLike.coe_injective hall)
  · rw [Set.union_eq_self_of_subset_right h] at hall
    exact hH (SetLike.coe_injective hall)

/-! ### Elements and subgroups that are alone of their kind -/

/-- Atom `grp.foundations.unique-involution-central.proof-conjugate-has-the-same-order`. The
conjugate `x t x⁻¹` has order 2, so it is `t`. The second part is the remark in the statement: an
element whose order is neither 1 nor 2 differs from its inverse, which has the same order. -/
theorem unique_involution_central :
    (∀ t : G, orderOf t = 2 → (∀ s : G, orderOf s = 2 → s = t) → ∀ x : G, x * t = t * x) ∧
    ∀ c : G, orderOf c ≠ 1 → orderOf c ≠ 2 → c⁻¹ ≠ c ∧ orderOf c⁻¹ = orderOf c := by
  constructor
  · intro t ht huniq x
    have hconj : orderOf (x * t * x⁻¹) = 2 := (MulEquiv.orderOf_eq (MulAut.conj x) t).trans ht
    have h : x * t * x⁻¹ = t := huniq _ hconj
    calc x * t = x * t * x⁻¹ * x := by rw [mul_assoc, inv_mul_cancel, mul_one]
      _ = t * x := by rw [h]
  · intro c h1 h2
    refine ⟨fun h => ?_, orderOf_inv c⟩
    have hsq : c ^ 2 = 1 := by
      rw [sq]
      nth_rewrite 1 [← h]
      exact inv_mul_cancel c
    rcases (Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hsq) with h | h
    · exact h1 h
    · exact h2 h

/-- Atom `grp.foundations.unique-maximal-subgroup.proof-element-outside-generates`. If `⟨g⟩` were
proper it would lie in a maximal subgroup, by the certified theorem on finitely generated groups;
this is `M`, which does not contain `g`. The prose claims this for finite groups and remarks that
finite generation is enough; both are stated. -/
theorem unique_maximal_subgroup (G : Type*) [Group G] (hG : Finite G ∨ Group.FG G)
    (M : Subgroup G) (hM : IsCoatom M) (huniq : ∀ N : Subgroup G, IsCoatom N → N = M) :
    (∀ g : G, g ∉ M → Subgroup.zpowers g = ⊤) ∧ ∃ g : G, Subgroup.zpowers g = ⊤ := by
  have max : ∀ H : Subgroup G, H ≠ ⊤ → ∃ N : Subgroup G, IsCoatom N ∧ H ≤ N :=
    hG.elim (FinitelyGenerated.has_maximal_union_of_chain G).2.2
      (FinitelyGenerated.has_maximal_union_of_chain G).1
  have main : ∀ g : G, g ∉ M → Subgroup.zpowers g = ⊤ := by
    intro g hg
    by_contra hne
    obtain ⟨N, hN, hle⟩ := max _ hne
    rw [huniq N hN] at hle
    exact hg (hle (Subgroup.mem_zpowers g))
  refine ⟨main, ?_⟩
  obtain ⟨g, hg⟩ : ∃ g, g ∉ M := by
    by_contra! h
    exact hM.1 ((Subgroup.eq_top_iff' M).mpr h)
  exact ⟨g, main g hg⟩

end Arche.Lessons.GroupProofs.Foundations.UnionsAndUniqueElements
