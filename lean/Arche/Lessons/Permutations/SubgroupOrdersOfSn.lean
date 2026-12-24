import Mathlib
import Arche.Lessons.Permutations.SymmetricNormal

/-! Small indices and the orders of subgroups of symmetric groups. -/

namespace Arche.Lessons.Permutations.SubgroupOrdersOfSn

open Equiv Subgroup

variable {n : ℕ}

/-- grp.permutations.small-index-in-sn. The coset kernel contains the alternating group. -/
theorem smallIndexInSn (hn : 5 ≤ n) (H : Subgroup (Perm (Fin n)))
    (hp : H ≠ ⊤) (hi : H.index < n) : H = alternatingGroup (Fin n) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  rcases (SymmetricNormal.normalSubgroupsFromFive hn H.normalCore).mp inferInstance with h|h|h
  · have hb := H.index_normalCore_le_factorial_index
    rw [h, index_bot, Nat.card_perm, Nat.card_fin] at hb
    exact False.elim ((Nat.factorial_lt H.index_pos |>.mpr hi).not_ge hb)
  · have ha : IsCoatom (alternatingGroup (Fin n)) :=
      isCoatom_of_index_prime (by rw [alternatingGroup.index_eq_two]; exact Nat.prime_two)
    exact le_antisymm ((isCoatom_iff_ge_of_le.mp ha).2 H hp (h ▸ H.normalCore_le))
      (h ▸ H.normalCore_le)
  · exact (hp (top_unique (h ▸ H.normalCore_le))).elim

/-- grp.permutations.small-index-in-an. Simplicity makes the proper coset action faithful. -/
theorem smallIndexInAn (hn : 5 ≤ n) (H : Subgroup (alternatingGroup (Fin n)))
    (hp : H ≠ ⊤) : n ≤ H.index := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  rcases alternatingGroup.normal_subgroup_eq_bot_or_eq_top
      (N := H.normalCore) (by simpa using hn) with h|h
  · by_contra! hi
    have hb := H.index_normalCore_le_factorial_index
    rw [h, index_bot, nat_card_alternatingGroup, Nat.card_fin] at hb
    have hle := Nat.factorial_le (show H.index ≤ n - 1 by omega)
    have he : n.factorial = n * (n - 1).factorial := by
      simpa [Nat.sub_add_cancel (show 1 ≤ n by omega)] using Nat.factorial_succ (n - 1)
    have hpos := Nat.factorial_pos (n - 1)
    have hlt := Nat.mul_lt_mul_of_pos_right (show 3 < n by omega) (Nat.factorial_pos (n - 1))
    omega
  · exact (hp (top_unique (h ▸ H.normalCore_le))).elim

/-- grp.permutations.false-sn-has-subgroups-of-every-order.witness. All intermediate indices. -/
theorem excludedIndex (hn : 5 ≤ n) (H : Subgroup (Perm (Fin n))) {m : ℕ}
    (hm : 2 < m) (hlt : m < n) : H.index ≠ m := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  intro he
  have hp : H ≠ ⊤ := mt index_eq_one.mpr (by omega)
  rw [smallIndexInSn hn H hp (by omega), alternatingGroup.index_eq_two] at he
  omega

/-- grp.permutations.false-sn-has-subgroups-of-every-order.witness. Index three never occurs. -/
theorem noIndexThree (hn : 5 ≤ n) (H : Subgroup (Perm (Fin n))) : H.index ≠ 3 :=
  excludedIndex hn H (by decide) (by omega)

/-- grp.permutations.false-sn-has-subgroups-of-every-order.witness. Excluded divisor orders. -/
theorem excludedOrder (hn : 5 ≤ n) (H : Subgroup (Perm (Fin n))) {m : ℕ}
    (hm : 2 < m) (hlt : m < n) : Nat.card H ≠ n.factorial / m := by
  intro he
  apply excludedIndex hn H hm hlt
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := H))
  rw [index_mul_card, Nat.card_perm, Nat.card_fin, he,
    Nat.mul_div_cancel' (Nat.dvd_factorial (by omega) hlt.le)]

/-- grp.permutations.false-sn-has-subgroups-of-every-order.witness. The uniform counterexample. -/
theorem noThirdFactorial (hn : 5 ≤ n) (H : Subgroup (Perm (Fin n))) :
    Nat.card H ≠ n.factorial / 3 :=
  excludedOrder hn H (by decide) (by omega)

/-- grp.permutations.false-sn-has-subgroups-of-every-order.witness. The intersection with
A₅ has relative index one or two in H. -/
private theorem intersectionSize (H : Subgroup (Perm (Fin 5))) :
    Nat.card (H ⊓ alternatingGroup (Fin 5) : Subgroup _) = Nat.card H ∨
    2 * Nat.card (H ⊓ alternatingGroup (Fin 5) : Subgroup _) = Nat.card H := by
  have hd := (alternatingGroup (Fin 5)).relIndex_dvd_index_of_normal H
  rw [alternatingGroup.index_eq_two] at hd
  have hc := (alternatingGroup (Fin 5)).relIndex_mul_card H
  rw [inf_comm] at hc
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with h|h
  · left
    simpa [h] using hc
  · exact Or.inr (h ▸ hc)

/-- grp.permutations.false-sn-has-subgroups-of-every-order.witness. All three omissions in S₅. -/
theorem missingOrdersS5 (H : Subgroup (Perm (Fin 5))) :
    Nat.card H ≠ 40 ∧ Nat.card H ≠ 30 ∧ Nat.card H ≠ 15 := by
  refine ⟨noThirdFactorial (n := 5) le_rfl H, ?_⟩
  let A := alternatingGroup (Fin 5)
  have hc := H.relIndex_mul_card A
  have ha : Nat.card A = 60 := by rw [nat_card_alternatingGroup, Nat.card_fin]; decide
  rw [ha] at hc
  have hd : H.relIndex A = 1 ∨ 5 ≤ H.relIndex A := by
    rcases eq_or_ne (H.subgroupOf A) ⊤ with h|h
    · exact Or.inl (index_eq_one.mpr h)
    · exact Or.inr (smallIndexInAn le_rfl _ h)
  have hi := intersectionSize H
  change Nat.card (H ⊓ A : Subgroup _) = _ ∨ 2 * Nat.card (H ⊓ A : Subgroup _) = _ at hi
  by_contra! bad
  have hs : Nat.card (H ⊓ A : Subgroup _) = 15 ∨ Nat.card (H ⊓ A : Subgroup _) = 30 := by omega
  rcases hs with h|h <;> rw [h] at hc <;> omega

/-- grp.permutations.eg-subgroup-orders-of-s5. The normalizer of a Sylow five-subgroup
has order twenty, and its intersection with A₅ has order ten. -/
private theorem ordersTwentyAndTen :
    (∃ H : Subgroup (Perm (Fin 5)), Nat.card H = 20) ∧
    (∃ H : Subgroup (Perm (Fin 5)), Nat.card H = 10) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hg : Nat.card (Perm (Fin 5)) = 120 := by rw [Nat.card_perm, Nat.card_fin]; decide
  obtain ⟨P⟩ := Sylow.nonempty (p := 5) (G := Perm (Fin 5))
  have hp : Nat.card P.toSubgroup = 5 := by
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp P.isPGroup
    have hd := P.toSubgroup.card_subgroup_dvd_card
    have he := P.dvd_card_of_dvd_card (by rw [hg]; decide)
    rw [hg, hk] at hd
    rw [hk] at he ⊢
    have hlt : k < 2 := by
      by_contra! h
      exact absurd ((pow_dvd_pow 5 h).trans hd) (by decide)
    interval_cases k
    · norm_num at he
    · decide
  let N := normalizer (P.toSubgroup : Set (Perm (Fin 5)))
  have hn : N.index ≠ 1 := by
    intro h
    have hnormal : P.toSubgroup.Normal := normalizer_eq_top_iff.mp (index_eq_one.mp h)
    rcases (SymmetricNormal.normalSubgroupsFromFive le_rfl _).mp hnormal with e|e|e
    · rw [e, card_bot] at hp
      contradiction
    · rw [e, nat_card_alternatingGroup, Nat.card_fin] at hp
      exact absurd hp (by decide)
    · rw [e, card_top, hg] at hp
      contradiction
  have hmod := card_sylow_modEq_one 5 (Perm (Fin 5))
  rw [P.card_eq_index_normalizer] at hmod
  have hd := N.index_dvd_card
  rw [hg] at hd
  have options : ∀ i ∈ Nat.divisors 120, i % 5 = 1 → i ≠ 1 → i = 6 := by decide
  have hi := options N.index (Nat.mem_divisors.mpr ⟨hd, by decide⟩) hmod hn
  have hc := N.index_mul_card
  rw [hi, hg] at hc
  have h20 : Nat.card N = 20 := by omega
  refine ⟨⟨N, h20⟩, N ⊓ alternatingGroup (Fin 5), ?_⟩
  rcases intersectionSize N with h|h
  · have hr := N.relIndex_mul_card (alternatingGroup (Fin 5))
    rw [h, h20, nat_card_alternatingGroup, Nat.card_fin, show Nat.factorial 5 = 120 from rfl] at hr
    have hl := smallIndexInAn (n := 5) le_rfl (N.subgroupOf (alternatingGroup (Fin 5)))
      (mt index_eq_one.mpr (show N.relIndex (alternatingGroup (Fin 5)) ≠ 1 by omega))
    change 5 ≤ N.relIndex (alternatingGroup (Fin 5)) at hl
    omega
  · omega

/-- grp.permutations.false-sn-has-subgroups-of-every-order.witness. Extend by fixed points. -/
private theorem liftOrder {m d : ℕ} (hm : m ≤ n)
    (h : ∃ H : Subgroup (Perm (Fin m)), Nat.card H = d) :
    ∃ H : Subgroup (Perm (Fin n)), Nat.card H = d := by
  obtain ⟨H, rfl⟩ := h
  exact ⟨H.map (Perm.viaEmbeddingHom (Fin.castLEEmb hm)),
    card_map_of_injective (Perm.viaEmbeddingHom_injective _)⟩

/-- grp.permutations.false-sn-has-subgroups-of-every-order.witness. All divisors up to
degree four, including the trivial permutation group on the empty set. -/
theorem allOrdersThroughFour (hn : n ≤ 4) {d : ℕ} (hd : d ∣ n.factorial) :
    ∃ H : Subgroup (Perm (Fin n)), Nat.card H = d := by
  have he : d = 1 ∨ d = n.factorial ∨ (2 ≤ n ∧ d = 2) ∨ (3 ≤ n ∧ d = 3) ∨
      (n = 4 ∧ (d = 4 ∨ d = 6 ∨ d = 8 ∨ d = 12)) := by
    have hmem := Nat.mem_divisors.mpr ⟨hd, n.factorial_pos.ne'⟩
    revert hmem
    generalize d = k
    clear hd
    interval_cases n <;> revert k <;> decide
  rcases he with rfl|rfl|⟨h,rfl⟩|⟨h,rfl⟩|⟨rfl,h⟩
  · exact ⟨⊥, card_bot⟩
  · exact ⟨⊤, by rw [card_top, Nat.card_perm, Nat.card_fin]⟩
  · exact liftOrder h ⟨⊤, by rw [card_top, Nat.card_perm, Nat.card_fin]; decide⟩
  · exact liftOrder h ⟨alternatingGroup (Fin 3), by rw [nat_card_alternatingGroup, Nat.card_fin]; decide⟩
  rcases h with rfl|rfl|rfl|rfl
  · exact Sylow.exists_subgroup_card_pow_prime 2 (n := 2) (by rw [Nat.card_perm, Nat.card_fin]; decide)
  · exact liftOrder (show 3 ≤ 4 by decide) ⟨⊤, by rw [card_top, Nat.card_perm, Nat.card_fin]; decide⟩
  · exact Sylow.exists_subgroup_card_pow_prime 2 (n := 3) (by rw [Nat.card_perm, Nat.card_fin]; decide)
  · exact ⟨alternatingGroup (Fin 4), by rw [nat_card_alternatingGroup, Nat.card_fin]; decide⟩

/-- grp.permutations.eg-subgroup-orders-of-s5. The cyclic subgroups that the table names for the
orders two to six. The points 1, ..., 5 of the text are 0, ..., 4 here. -/
theorem cyclicRowsS5 :
    Nat.card (zpowers (c[0, 1] : Perm (Fin 5))) = 2 ∧
    Nat.card (zpowers (c[0, 1, 2] : Perm (Fin 5))) = 3 ∧
    Nat.card (zpowers (c[0, 1, 2, 3] : Perm (Fin 5))) = 4 ∧
    Nat.card (zpowers (c[0, 1, 2, 3, 4] : Perm (Fin 5))) = 5 ∧
    Nat.card (zpowers (c[0, 1, 2] * c[3, 4] : Perm (Fin 5))) = 6 := by
  simp only [Nat.card_zpowers, ← Perm.lcm_cycleType]
  decide

/-- grp.permutations.eg-subgroup-orders-of-s5. Every listed order occurs. -/
theorem tableOrdersS5 {d : ℕ} (hd : d ∈ [1, 2, 3, 4, 5, 6, 8, 10, 12, 20, 24, 60, 120]) :
    ∃ H : Subgroup (Perm (Fin 5)), Nat.card H = d := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals try exact liftOrder (show 4 ≤ 5 by decide) (allOrdersThroughFour le_rfl (by decide))
  · have : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact Sylow.exists_subgroup_card_pow_prime 5 (n := 1) (by rw [Nat.card_perm, Nat.card_fin]; decide)
  · exact ordersTwentyAndTen.2
  · exact ordersTwentyAndTen.1
  · exact ⟨alternatingGroup (Fin 5), by rw [nat_card_alternatingGroup, Nat.card_fin]; decide⟩
  · exact ⟨⊤, by rw [card_top, Nat.card_perm, Nat.card_fin]; decide⟩

/-- grp.permutations.eg-subgroup-orders-of-s5. Every listed order occurs, and the cyclic subgroups
named in the table have the orders two to six. -/
theorem tableS5 :
    (∀ d ∈ [1, 2, 3, 4, 5, 6, 8, 10, 12, 20, 24, 60, 120],
      ∃ H : Subgroup (Perm (Fin 5)), Nat.card H = d) ∧
    Nat.card (zpowers (c[0, 1] : Perm (Fin 5))) = 2 ∧
    Nat.card (zpowers (c[0, 1, 2] : Perm (Fin 5))) = 3 ∧
    Nat.card (zpowers (c[0, 1, 2, 3] : Perm (Fin 5))) = 4 ∧
    Nat.card (zpowers (c[0, 1, 2, 3, 4] : Perm (Fin 5))) = 5 ∧
    Nat.card (zpowers (c[0, 1, 2] * c[3, 4] : Perm (Fin 5))) = 6 :=
  ⟨fun _ hd => tableOrdersS5 hd, cyclicRowsS5⟩

end Arche.Lessons.Permutations.SubgroupOrdersOfSn
