import Arche.Lessons.Astra.ClaimsGrpSylowCounting2.Elements
import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic
namespace Arche.Lessons.Astra.ClaimsGrpSylowCounting2.Table
open Equiv Equiv.Perm MulAction

private theorem single {n p : ℕ} [hp : Fact p.Prime] (hn : n < 2 * p)
    (g : Perm (Fin n)) : orderOf g = p ↔ g.cycleType = {p} := by
  constructor
  · intro h
    have hc := isCycle_of_prime_order' (σ := g) (h.symm ▸ hp.out)
      (by rw [Fintype.card_fin, h]; exact hn)
    rw [hc.cycleType, ← hc.orderOf, h]
  · intro h
    rw [← lcm_cycleType, h, Multiset.lcm_singleton, normalize_eq]

private theorem symm_count (n p : ℕ) [hp : Fact p.Prime] (hle : p ≤ n) (hn : n < 2 * p)
    (h : p ∣ n.factorial) (h2 : ¬ p ^ 2 ∣ n.factorial) :
    Nat.card (Sylow p (Perm (Fin n))) * (p - 1) = (p - 1).factorial * n.choose p := by
  rw [← Elements.elements p (by rwa [Nat.card_perm, Nat.card_fin])
    (by rwa [Nat.card_perm, Nat.card_fin])]
  simp_rw [single hn]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
    Perm.card_of_cycleType_singleton hp.out.two_le (by simpa), Fintype.card_fin]

private theorem alt_count (n p : ℕ) [Nontrivial (Fin n)] [hp : Fact p.Prime] (ho : Odd p)
    (hle : p ≤ n) (hn : n < 2 * p)
    (h : p ∣ n.factorial / 2) (h2 : ¬ p ^ 2 ∣ n.factorial / 2) :
    Nat.card (Sylow p (alternatingGroup (Fin n))) * (p - 1) =
      (p - 1).factorial * n.choose p := by
  rw [← Elements.elements p (by rwa [nat_card_alternatingGroup, Nat.card_fin])
    (by rwa [nat_card_alternatingGroup, Nat.card_fin])]
  have hh (g : alternatingGroup (Fin n)) : orderOf g = p ↔ g.val.cycleType = {p} := by
    rw [← single hn]
    simp
  simp_rw [hh]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
    AlternatingGroup.card_of_cycleType_singleton hp.out.two_le (by simpa),
    ite_eq_left ho, Fintype.card_fin]

theorem five_three : Nat.card (Sylow 3 (Perm (Fin 5))) = 10 := by
  have h := symm_count 5 3 (by decide) (by decide) (by decide) (by decide)
  change Nat.card (Sylow 3 (Perm (Fin 5))) * 2 = 20 at h
  omega

/-- Count a set of elements of 2-power order by covering it with Sylow subgroups. -/
private theorem cover {G : Type*} [Group G] [Finite G] (s : Finset G)
    (hs : ∀ g ∈ s, ∃ k : ℕ, orderOf g = 2 ^ k) (c : ℕ)
    (hc : ∀ S : Sylow 2 G, Nat.card S = c) :
    s.card ≤ Nat.card (Sylow 2 G) * c := by
  classical
  let := Fintype.ofFinite (Sylow 2 G)
  let t (S : Sylow 2 G) := (S : Set G).toFinite.toFinset
  have sub : s ⊆ Finset.univ.biUnion t := by
    intro g hg
    obtain ⟨k,hk⟩ := hs g hg
    have h : IsPGroup 2 (Subgroup.zpowers g) :=
      IsPGroup.of_card (Nat.card_zpowers g |>.trans hk)
    obtain ⟨S,hS⟩ := h.exists_le_sylow
    exact Finset.mem_biUnion.mpr ⟨S, Finset.mem_univ _, by
      simp only [t, Set.Finite.mem_toFinset]; exact hS (Subgroup.mem_zpowers g)⟩
  have card (S : Sylow 2 G) : (t S).card = c := by
    rw [← hc S]
    unfold t
    rw [← Set.ncard_eq_toFinset_card]
    rfl
  exact (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans
    (by simp [card, Nat.card_eq_fintype_card]))

private theorem double {n : ℕ} (g : Perm (Fin n)) (hg : g.cycleType = {2,2}) :
    orderOf g = 2 := by
  rw [← lcm_cycleType, hg]
  decide

private theorem symm_two (n : ℕ) (hn : n = 4 ∨ n = 5) :
    Nat.card (Sylow 2 (Perm (Fin n))) = n.factorial / 8 := by
  have hc (S : Sylow 2 (Perm (Fin n))) : Nat.card S = 8 := by
    rw [Sylow.card_eq_multiplicity, Nat.card_perm, Nat.card_fin]
    have he : n.factorial.factorization 2 = 3 := by
      apply le_antisymm
      · apply Nat.le_of_lt_succ
        rw [← not_le, ← Nat.prime_two.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero n)]
        rcases hn with rfl|rfl <;> decide
      · rw [← Nat.prime_two.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero n)]
        rcases hn with rfl|rfl <;> decide
    rw [he]; decide
  let a := Finset.univ.filter fun g : Perm (Fin n) => g.cycleType = {4}
  let b := Finset.univ.filter fun g : Perm (Fin n) => g.cycleType = {2,2}
  have dis : Disjoint a b := by
    simp only [Finset.disjoint_left, a, b, Finset.mem_filter]
    intro g hg hk
    exact (by decide : ({4} : Multiset ℕ) ≠ {2,2}) (hg.2.symm.trans hk.2)
  have bound := cover (a ∪ b) (by
    intro g hg
    rcases Finset.mem_union.mp hg with h | h
    · refine ⟨2, ?_⟩
      rw [← lcm_cycleType, (Finset.mem_filter.mp h).2, Multiset.lcm_singleton, normalize_eq]
      decide
    · exact ⟨1, double g (Finset.mem_filter.mp h).2⟩) 8 hc
  rw [Finset.card_union_of_disjoint dis] at bound
  unfold a b at bound
  rw [Perm.card_of_cycleType, Perm.card_of_cycleType, Fintype.card_fin] at bound
  obtain ⟨S⟩ := Sylow.nonempty (p := 2) (G := Perm (Fin n))
  have hi := S.toSubgroup.index_mul_card
  rw [hc S, Nat.card_perm, Nat.card_fin] at hi
  have hd := S.card_dvd_index
  generalize Nat.card (Sylow 2 (Perm (Fin n))) = m at *
  rcases hn with rfl|rfl
  · change 9 ≤ m * 8 at bound
    change _ * 8 = 24 at hi
    change m = 3
    rw [show S.toSubgroup.index = 3 by omega] at hd
    exact (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd |>.resolve_left (by omega)
  · change 45 ≤ m * 8 at bound
    change _ * 8 = 120 at hi
    change m = 15
    rw [show S.toSubgroup.index = 15 by omega] at hd
    have hu := Nat.le_of_dvd (by decide : 0 < 15) hd
    interval_cases m <;> first | rfl | contradiction

private theorem alt_upper : Nat.card (Sylow 2 (alternatingGroup (Fin 5))) ≤ 5 := by
  have h (S : Sylow 2 (alternatingGroup (Fin 5))) :=
    S.isPGroup.nonempty_fixed_point_of_prime_not_dvd_card (Fin 5) (by rw [Nat.card_fin]; decide)
  choose f hf using h
  conv_rhs => rw [← Nat.card_fin 5]
  apply Nat.card_le_card_of_injective f
  intro S T e
  let s := Finset.univ.erase (f S)
  have h4 : Nat.card s = 4 := by simp [Nat.card_eq_fintype_card, s]
  let := alternatingGroup.subsingleton_two_sylow h4
  let j := alternatingGroup.ofSubtype s
  have le (P : Sylow 2 (alternatingGroup (Fin 5))) (he : f P = f S) :
      P.toSubgroup ≤ j.range := by
    intro g hg
    rw [alternatingGroup.mem_range_ofSubtype_iff]
    intro x hx
    apply Finset.mem_erase.mpr
    refine ⟨?_,Finset.mem_univ _⟩
    rintro rfl
    apply mem_supportFinset_iff.mp hx
    rw [← he]
    exact mem_fixedPoints.mp (hf P) ⟨g,hg⟩
  have he := Subsingleton.elim
    (S.comapOfInjective j alternatingGroup.ofSubtype_injective (le S rfl))
    (T.comapOfInjective j alternatingGroup.ofSubtype_injective (le T e.symm))
  rw [Sylow.ext_iff] at he ⊢
  exact (Subgroup.map_comap_eq_self (le S rfl)).symm.trans
    ((congrArg (Subgroup.map j) he).trans (Subgroup.map_comap_eq_self (le T e.symm)))

private theorem alt_five_two : Nat.card (Sylow 2 (alternatingGroup (Fin 5))) = 5 := by
  let b := Finset.univ.filter fun g : alternatingGroup (Fin 5) => g.val.cycleType = {2,2}
  have bound := cover b (by
    intro g hg
    refine ⟨1, ?_⟩
    simpa using double g.val (Finset.mem_filter.mp hg).2) 4 (by
      intro S
      rw [Sylow.card_eq_multiplicity, nat_card_alternatingGroup, Nat.card_fin]
      have he : Nat.factorization 60 2 = 2 := by
        apply le_antisymm
        · apply Nat.le_of_lt_succ
          rw [← not_le, ← Nat.prime_two.pow_dvd_iff_le_factorization (by decide : 60 ≠ 0)]
          decide
        · rw [← Nat.prime_two.pow_dvd_iff_le_factorization (by decide : 60 ≠ 0)]
          decide
      change 2 ^ Nat.factorization 60 2 = 4
      rw [he]; decide)
  unfold b at bound
  rw [AlternatingGroup.card_of_cycleType, Fintype.card_fin] at bound
  have up := alt_upper
  have odd := card_sylow_modEq_one 2 (alternatingGroup (Fin 5))
  unfold Nat.ModEq at odd
  change 15 ≤ Nat.card (Sylow 2 (alternatingGroup (Fin 5))) * 4 at bound
  omega

/-- The second table, in page order. For odd primes (and 2 in S₃), every element
of order p here is a single p-cycle. For the other entries in the 2-column we
use the Klein four group in A₄, fixed points in A₅, and a count of elements
covered by the Sylow subgroups. -/
theorem table :
    Nat.card (Sylow 2 (Perm (Fin 3))) = 3 ∧
    Nat.card (Sylow 3 (Perm (Fin 3))) = 1 ∧
    Nat.card (Sylow 2 (alternatingGroup (Fin 4))) = 1 ∧
    Nat.card (Sylow 3 (alternatingGroup (Fin 4))) = 4 ∧
    Nat.card (Sylow 2 (Perm (Fin 4))) = 3 ∧
    Nat.card (Sylow 3 (Perm (Fin 4))) = 4 ∧
    Nat.card (Sylow 2 (alternatingGroup (Fin 5))) = 5 ∧
    Nat.card (Sylow 3 (alternatingGroup (Fin 5))) = 10 ∧
    Nat.card (Sylow 5 (alternatingGroup (Fin 5))) = 6 ∧
    Nat.card (Sylow 2 (Perm (Fin 5))) = 15 ∧
    Nat.card (Sylow 3 (Perm (Fin 5))) = 10 ∧
    Nat.card (Sylow 5 (Perm (Fin 5))) = 6 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨?_, ?_, ?_, ?_, symm_two 4 (.inl rfl), ?_, alt_five_two, ?_, ?_,
    symm_two 5 (.inr rfl), five_three, ?_⟩
  · exact Nat.mul_right_cancel (by decide : 0 < 1)
      (symm_count 3 2 (by decide) (by decide) (by decide) (by decide))
  · exact Nat.mul_right_cancel (by decide : 0 < 2)
      (symm_count 3 3 (by decide) (by decide) (by decide) (by decide))
  · let := alternatingGroup.subsingleton_two_sylow (Nat.card_fin 4)
    exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩
  · exact Nat.mul_right_cancel (by decide : 0 < 2)
      (alt_count 4 3 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact Nat.mul_right_cancel (by decide : 0 < 2)
      (symm_count 4 3 (by decide) (by decide) (by decide) (by decide))
  · exact Nat.mul_right_cancel (by decide : 0 < 2)
      (alt_count 5 3 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact Nat.mul_right_cancel (by decide : 0 < 4)
      (alt_count 5 5 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact Nat.mul_right_cancel (by decide : 0 < 4)
      (symm_count 5 5 (by decide) (by decide) (by decide) (by decide))

end Arche.Lessons.Astra.ClaimsGrpSylowCounting2.Table
