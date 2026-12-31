import Mathlib

/-!
Worked solutions of exercises on fixed points modulo `p` and on counting two ways.
-/

namespace Arche.Lessons.Sol.L8.B63

open Equiv Matrix
open scoped Pointwise LinearAlgebra.Projectivization MatrixGroups

universe u

/-! ### Groups of order `p ^ 2` -/

/-- `x.tech.count-fixed-points-mod-p.12.solution` -/
theorem order_p_sq (p : ℕ) [Fact p.Prime] :
    (∀ (G : Type u) [Group G], Nat.card G = p ^ 2 →
      Subgroup.center G ≠ ⊥ ∧
      (Nat.card (Subgroup.center G) = p ∨ Nat.card (Subgroup.center G) = p ^ 2) ∧
      (Nat.card (Subgroup.center G) = p →
        Nat.card (G ⧸ Subgroup.center G) = p ∧ IsCyclic (G ⧸ Subgroup.center G) ∧
          (∀ a b : G, a * b = b * a) ∧ False) ∧
      Nat.card (Subgroup.center G) = p ^ 2 ∧ Subgroup.center G = ⊤ ∧
      (∀ a b : G, a * b = b * a)) ∧
    (∃ x : Multiplicative (ZMod (p ^ 2)), orderOf x = p ^ 2 ∧ x ≠ 1 ∧ x ^ p ≠ 1) ∧
    (∃! H : Subgroup (Multiplicative (ZMod (p ^ 2))), Nat.card H = p) ∧
    (¬ ∃ H K : Subgroup (Multiplicative (ZMod (p ^ 2))),
      Nat.card H = p ∧ Nat.card K = p ∧ Nonempty (Multiplicative (ZMod (p ^ 2)) ≃* H × K)) := by
  have hp : p.Prime := Fact.out
  have hcyc : ∃ x : Multiplicative (ZMod (p ^ 2)), orderOf x = p ^ 2 ∧ x ≠ 1 ∧ x ^ p ≠ 1 := by
    have h1 : orderOf (Multiplicative.ofAdd (1 : ZMod (p ^ 2))) = p ^ 2 := by
      rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
    have hlt : p < p ^ 2 := by nlinarith [hp.two_le]
    have h2 : Multiplicative.ofAdd (1 : ZMod (p ^ 2)) ^ p ≠ 1 :=
      pow_ne_one_of_lt_orderOf hp.ne_zero (by rw [h1]; exact hlt)
    refine ⟨_, h1, ?_, h2⟩
    intro h
    exact h2 (by rw [h, one_pow])
  refine ⟨?_, hcyc, ?_, ?_⟩
  · intro G _ hG
    have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact pow_ne_zero _ hp.ne_zero)
    have : Nontrivial G := by
      rw [← Finite.one_lt_card_iff_nontrivial, hG]
      exact one_lt_pow₀ hp.one_lt two_ne_zero
    have hpg : IsPGroup p G := IsPGroup.of_card hG
    have hZ : Nontrivial (Subgroup.center G) := hpg.center_nontrivial
    have hbot : Subgroup.center G ≠ ⊥ := (Subgroup.nontrivial_iff_ne_bot _).1 hZ
    have hdvd : Nat.card (Subgroup.center G) ∣ p ^ 2 := hG ▸ Subgroup.card_subgroup_dvd_card _
    have hor : Nat.card (Subgroup.center G) = p ∨ Nat.card (Subgroup.center G) = p ^ 2 := by
      obtain ⟨k, hk, h⟩ := (Nat.dvd_prime_pow hp).1 hdvd
      have h1 : 1 < Nat.card (Subgroup.center G) := Finite.one_lt_card
      interval_cases k
      · simp [h] at h1
      · left; simpa using h
      · right; exact h
    have hbad : Nat.card (Subgroup.center G) = p →
        Nat.card (G ⧸ Subgroup.center G) = p ∧ IsCyclic (G ⧸ Subgroup.center G) ∧
          (∀ a b : G, a * b = b * a) ∧ False := by
      intro hc
      have hq : Nat.card (G ⧸ Subgroup.center G) = p := by
        have := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center G)
        rw [hG, hc, sq] at this
        exact (Nat.eq_of_mul_eq_mul_right hp.pos this).symm
      have hcy : IsCyclic (G ⧸ Subgroup.center G) := isCyclic_of_prime_card hq
      have hcomm : ∀ a b : G, a * b = b * a :=
        ((QuotientGroup.mk' (Subgroup.center G)).isMulCommutative_of_isCyclic_of_ker_le_center
          (by rw [QuotientGroup.ker_mk'])).is_comm.comm
      have htop : Subgroup.center G = ⊤ := by
        rw [eq_top_iff]
        intro x _
        exact Subgroup.mem_center_iff.2 fun g => hcomm g x
      rw [htop, Subgroup.card_top, hG, sq] at hc
      have : p * 1 < p * p := Nat.mul_lt_mul_of_pos_left hp.one_lt hp.pos
      exact ⟨hq, hcy, hcomm, by omega⟩
    have h2 : Nat.card (Subgroup.center G) = p ^ 2 := by
      rcases hor with h | h
      · exact (hbad h).2.2.2.elim
      · exact h
    have htop : Subgroup.center G = ⊤ := Subgroup.eq_top_of_card_eq _ (by rw [h2, hG])
    refine ⟨hbot, hor, hbad, h2, htop, fun a b => ?_⟩
    have : b ∈ Subgroup.center G := by rw [htop]; trivial
    exact Subgroup.mem_center_iff.1 this a
  · classical
    have : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
    obtain ⟨x, hx, -, -⟩ := hcyc
    have hK : Nat.card (Subgroup.zpowers (x ^ p)) = p := by
      rw [Nat.card_zpowers, orderOf_pow_of_dvd hp.ne_zero (by rw [hx]; exact dvd_pow_self p two_ne_zero),
        hx, sq, Nat.mul_div_cancel _ hp.pos]
    refine ⟨Subgroup.zpowers (x ^ p), hK, fun H hH => ?_⟩
    let S : Finset (Multiplicative (ZMod (p ^ 2))) := Finset.univ.filter fun a => a ^ p = 1
    have hS : S.card ≤ p := IsCyclic.card_pow_eq_one_le hp.pos
    have key : ∀ L : Subgroup (Multiplicative (ZMod (p ^ 2))), Nat.card L = p →
        (L : Set (Multiplicative (ZMod (p ^ 2)))).toFinset = S := by
      intro L hL
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro a ha
        rw [Set.mem_toFinset] at ha
        have : (⟨a, ha⟩ : L) ^ p = 1 := by
          have h := pow_card_eq_one' (G := L) (x := ⟨a, ha⟩)
          rwa [hL] at h
        simpa [S] using congrArg Subtype.val this
      · rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
        change S.card ≤ Nat.card L
        rw [hL]; exact hS
    apply SetLike.coe_injective
    exact Set.toFinset_inj.1 ((key H hH).trans (key _ hK).symm)
  · rintro ⟨H, K, hH, hK, ⟨e⟩⟩
    obtain ⟨x, -, -, hx⟩ := hcyc
    apply hx
    apply e.injective
    rw [map_pow, map_one]
    ext1
    · have h := pow_card_eq_one' (G := H) (x := (e x).1)
      rw [hH] at h
      exact h
    · have h := pow_card_eq_one' (G := K) (x := (e x).2)
      rw [hK] at h
      exact h

/-! ### Groups of order 12 -/

/-- `x.tech.count-fixed-points-mod-p.13.solution` -/
theorem order_twelve :
    (∀ (G : Type u) [Group G], Nat.card G = 12 →
      (∃ P : Sylow 2 G, (P : Subgroup G).Normal) ∨ (∃ P : Sylow 3 G, (P : Subgroup G).Normal)) ∧
    Nat.card (Sylow 3 (alternatingGroup (Fin 4))) = 4 ∧
    (∃ V : Sylow 2 (alternatingGroup (Fin 4)), (V : Subgroup (alternatingGroup (Fin 4))).Normal ∧
      ∀ x : alternatingGroup (Fin 4), x ∈ (V : Subgroup (alternatingGroup (Fin 4))) ↔
        (x : Perm (Fin 4)) = 1 ∨ (x : Perm (Fin 4)) = swap 0 1 * swap 2 3 ∨
        (x : Perm (Fin 4)) = swap 0 2 * swap 1 3 ∨ (x : Perm (Fin 4)) = swap 0 3 * swap 1 2) := by
  have h3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have f3 : Nat.factorization 12 3 = 1 := by
    rw [show (12 : ℕ) = 3 ^ 1 * 4 from rfl, Nat.factorization_mul (by norm_num) (by norm_num),
      add_apply, Nat.Prime.factorization_pow Nat.prime_three,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 4)]
    simp
  have f2 : Nat.factorization 12 2 = 2 := by
    rw [show (12 : ℕ) = 2 ^ 2 * 3 from rfl, Nat.factorization_mul (by norm_num) (by norm_num),
      add_apply, Nat.Prime.factorization_pow Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 3)]
    simp
  have count : ∀ (G : Type u) [Group G] [Finite G], Nat.card G = 12 →
      (∀ P : Sylow 3 G, Nat.card (P : Subgroup G) = 3) ∧
      (Nat.card (Sylow 3 G) = 1 ∨ Nat.card (Sylow 3 G) = 4) := by
    intro G _ _ hG
    have c : ∀ P : Sylow 3 G, Nat.card (P : Subgroup G) = 3 := fun P => by
      rw [P.card_eq_multiplicity, hG, f3, pow_one]
    refine ⟨c, ?_⟩
    obtain ⟨P⟩ : Nonempty (Sylow 3 G) := inferInstance
    have hi : (P : Subgroup G).index = 4 := by
      have := (P : Subgroup G).card_mul_index
      rw [c P, hG] at this; omega
    have hd : Nat.card (Sylow 3 G) ∣ 4 := hi ▸ P.card_dvd_index
    have hm := card_sylow_modEq_one 3 G
    have hle := Nat.le_of_dvd (by norm_num) hd
    unfold Nat.ModEq at hm
    interval_cases h : Nat.card (Sylow 3 G) <;> omega
  have uniq : ∀ (p : ℕ) [Fact p.Prime] (G : Type u) [Group G] [Finite G],
      Nat.card (Sylow p G) = 1 → ∃ P : Sylow p G, (P : Subgroup G).Normal := by
    intro p _ G _ _ h
    have := (Nat.card_eq_one_iff_unique.1 h).1
    obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
    exact ⟨P, inferInstance⟩
  refine ⟨?_, ?_, ?_⟩
  · intro G _ hG
    classical
    have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; norm_num)
    have := Fintype.ofFinite G
    obtain ⟨c, h1 | h4⟩ := count G hG
    · exact Or.inr (uniq 3 G h1)
    left
    apply uniq 2 G
    have := Fintype.ofFinite (Sylow 3 G)
    let S : Sylow 3 G → Finset G := fun P => ((P : Subgroup G) : Set G).toFinset.erase 1
    have hS : ∀ P, (S P).card = 2 := fun P => by
      have : ((P : Subgroup G) : Set G).toFinset.card = 3 := by
        rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]; exact c P
      simp only [S]
      rw [Finset.card_erase_of_mem (by simp), this]
    have gen : ∀ (P : Sylow 3 G) (x : G), x ∈ S P → orderOf x = 3 ∧
        Subgroup.zpowers x = (P : Subgroup G) := by
      intro P x hx
      simp only [S, Finset.mem_erase, Set.mem_toFinset, SetLike.mem_coe] at hx
      have ho : orderOf x = 3 := by
        have hd := Subgroup.orderOf_dvd_natCard (P : Subgroup G) hx.2
        rw [c P] at hd
        rcases (Nat.dvd_prime Nat.prime_three).1 hd with h | h
        · exact absurd (orderOf_eq_one_iff.1 h) hx.1
        · exact h
      refine ⟨ho, Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 hx.2) ?_⟩
      rw [c P, Nat.card_zpowers, ho]
    have hdis : (↑(Finset.univ : Finset (Sylow 3 G)) : Set (Sylow 3 G)).PairwiseDisjoint S := by
      intro P _ R _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hP hR
      exact hne (Sylow.ext ((gen P x hP).2.symm.trans (gen R x hR).2))
    have hU : (Finset.univ.biUnion S).card = 8 := by
      rw [Finset.card_biUnion hdis, Finset.sum_congr rfl fun P _ => hS P]
      rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, h4]
      rfl
    have hcompl : (Finset.univ.biUnion S)ᶜ.card = 4 := by
      rw [Finset.card_compl, hU, ← Nat.card_eq_fintype_card, hG]
    have T : ∀ Q : Sylow 2 G, ((Q : Subgroup G) : Set G).toFinset = (Finset.univ.biUnion S)ᶜ := by
      intro Q
      have hQ : Nat.card (Q : Subgroup G) = 4 := by
        rw [Q.card_eq_multiplicity, hG, f2]; rfl
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx
        rw [Set.mem_toFinset] at hx
        rw [Finset.mem_compl, Finset.mem_biUnion]
        rintro ⟨P, -, hP⟩
        have hd := Subgroup.orderOf_dvd_natCard (Q : Subgroup G) hx
        rw [hQ, (gen P x hP).1] at hd
        norm_num at hd
      · rw [hcompl, Set.toFinset_card, ← Nat.card_eq_fintype_card]
        exact hQ.ge
    refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun P Q => ?_⟩, inferInstance⟩
    apply Sylow.ext
    apply SetLike.coe_injective
    exact Set.toFinset_inj.1 ((T P).trans (T Q).symm)
  all_goals
    have hA : Nat.card (alternatingGroup (Fin 4)) = 12 := by
      rw [Nat.card_eq_fintype_card]; decide
  · have c3 : ∀ P : Sylow 3 (alternatingGroup (Fin 4)),
        Nat.card (P : Subgroup (alternatingGroup (Fin 4))) = 3 := fun P => by
      rw [P.card_eq_multiplicity, hA, f3, pow_one]
    obtain ⟨P⟩ : Nonempty (Sylow 3 (alternatingGroup (Fin 4))) := inferInstance
    have hi : (P : Subgroup (alternatingGroup (Fin 4))).index = 4 := by
      have := (P : Subgroup (alternatingGroup (Fin 4))).card_mul_index
      rw [c3 P, hA] at this; omega
    have hd := P.card_dvd_index
    rw [hi] at hd
    have hm := card_sylow_modEq_one 3 (alternatingGroup (Fin 4))
    have hne : Nat.card (Sylow 3 (alternatingGroup (Fin 4))) ≠ 1 := by
      intro h
      have := (Nat.card_eq_one_iff_unique.1 h).1
      have hmem : ∀ x : alternatingGroup (Fin 4), x ^ 3 = 1 →
          x ∈ (P : Subgroup (alternatingGroup (Fin 4))) := by
        intro x hx
        have hz : IsPGroup 3 (Subgroup.zpowers x) := by
          rcases (Nat.dvd_prime Nat.prime_three).1 (orderOf_dvd_of_pow_eq_one hx) with o | o
          · exact IsPGroup.of_card (n := 0) (by rw [Nat.card_zpowers, o, pow_zero])
          · exact IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, o, pow_one])
        obtain ⟨R, hR⟩ := hz.exists_le_sylow
        rw [Subsingleton.elim P R]
        exact hR (Subgroup.mem_zpowers x)
      let f : {x : alternatingGroup (Fin 4) // x ^ 3 = 1} →
          (P : Subgroup (alternatingGroup (Fin 4))) := fun x => ⟨x.1, hmem x.1 x.2⟩
      have := Nat.card_le_card_of_injective f
        (fun a b h => Subtype.ext (by simpa [f] using h))
      rw [c3 P, Nat.card_eq_fintype_card] at this
      have h9 : Fintype.card {x : alternatingGroup (Fin 4) // x ^ 3 = 1} = 9 := by decide
      omega
    have hle := Nat.le_of_dvd (by norm_num) hd
    unfold Nat.ModEq at hm
    interval_cases h : Nat.card (Sylow 3 (alternatingGroup (Fin 4))) <;> omega
  · let V : Subgroup (alternatingGroup (Fin 4)) :=
      { carrier := {x | x ^ 2 = 1}
        one_mem' := one_pow 2
        mul_mem' := by
          have : ∀ a b : alternatingGroup (Fin 4), a ^ 2 = 1 → b ^ 2 = 1 → (a * b) ^ 2 = 1 := by
            decide
          exact fun {a b} ha hb => this a b ha hb
        inv_mem' := fun {x} (h : x ^ 2 = 1) => show x⁻¹ ^ 2 = 1 by rw [inv_pow, h, inv_one] }
    have hV : Nat.card V = 2 ^ (Nat.card (alternatingGroup (Fin 4))).factorization 2 := by
      rw [hA, f2]
      change Nat.card {x : alternatingGroup (Fin 4) // x ^ 2 = 1} = 2 ^ 2
      rw [Nat.card_eq_fintype_card]; decide
    refine ⟨Sylow.ofCard V hV, ?_, ?_⟩
    · rw [Sylow.coe_ofCard]
      refine ⟨fun n (hn : n ^ 2 = 1) g => ?_⟩
      show (g * n * g⁻¹) ^ 2 = 1
      rw [conj_pow, hn, mul_one, mul_inv_cancel]
    · intro x
      rw [Sylow.coe_ofCard]
      change x ^ 2 = 1 ↔ _
      revert x
      decide

/-! ### Sylow subgroups containing a `p`-subgroup -/

/-- `x.tech.count-fixed-points-mod-p.14.solution` -/
theorem sylows_containing :
    (∀ (p : ℕ) [Fact p.Prime] (G : Type u) [Group G] [Finite G] (Q : Subgroup G), IsPGroup p Q →
      (∀ R : Sylow p G, (∀ x : Q, (x : G) • R = R) ↔ Q ≤ (R : Subgroup G)) ∧
      Nat.card {R : Sylow p G // Q ≤ (R : Subgroup G)} ≡ 1 [MOD p]) ∧
    (∀ (p : ℕ) [Fact p.Prime] (G : Type u) [Group G] [Finite G],
      Nat.card (Sylow p G) ≡ 1 [MOD p] ∧
      ∀ S : Sylow p G, Nat.card {R : Sylow p G // (S : Subgroup G) ≤ (R : Subgroup G)} = 1) ∧
    Nat.card (Sylow 2 (Perm (Fin 4))) = 3 ∧
    Nat.card {R : Sylow 2 (Perm (Fin 4)) //
      Subgroup.zpowers (swap 0 1) ≤ (R : Subgroup (Perm (Fin 4)))} = 1 ∧
    Nat.card {R : Sylow 2 (Perm (Fin 4)) //
      Subgroup.zpowers (swap 0 1 * swap 2 3) ≤ (R : Subgroup (Perm (Fin 4)))} = 3 ∧
    (∃ Q R : Subgroup (Perm (Fin 4)), IsPGroup 2 Q ∧ IsPGroup 2 R ∧
      Q ≤ Subgroup.normalizer (R : Set (Perm (Fin 4))) ∧ ¬ Q ≤ R) := by
  have main : ∀ (p : ℕ) [Fact p.Prime] (G : Type u) [Group G] [Finite G] (Q : Subgroup G),
      IsPGroup p Q →
      (∀ R : Sylow p G, (∀ x : Q, (x : G) • R = R) ↔ Q ≤ (R : Subgroup G)) ∧
      Nat.card {R : Sylow p G // Q ≤ (R : Subgroup G)} ≡ 1 [MOD p] := by
    intro p _ G _ _ Q hQ
    have fix : ∀ R : Sylow p G, R ∈ MulAction.fixedPoints Q (Sylow p G) ↔ Q ≤ (R : Subgroup G) :=
      fun R => hQ.sylow_mem_fixedPoints_iff
    refine ⟨fun R => fix R, ?_⟩
    have h := hQ.card_modEq_card_fixedPoints (Sylow p G)
    rw [Nat.card_congr (Equiv.subtypeEquivRight fix)] at h
    exact h.symm.trans (card_sylow_modEq_one p G)
  have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨main, ?_, ?_⟩
  · intro p _ G _ _
    refine ⟨card_sylow_modEq_one p G, fun S => ?_⟩
    have : ∀ R : Sylow p G, (S : Subgroup G) ≤ (R : Subgroup G) ↔ R = S := fun R =>
      ⟨fun h => Sylow.ext (Subgroup.eq_of_le_of_card_ge h
        (by rw [R.card_eq_multiplicity, S.card_eq_multiplicity])).symm, fun h => h ▸ le_rfl⟩
    rw [Nat.card_congr (Equiv.subtypeEquivRight this)]
    simp
  have hG : Nat.card (Perm (Fin 4)) = 24 := by
    rw [Nat.card_eq_fintype_card]; decide
  have f : Nat.factorization 24 2 = 3 := by
    rw [show (24 : ℕ) = 2 ^ 3 * 3 from rfl, Nat.factorization_mul (by norm_num) (by norm_num),
      add_apply, Nat.Prime.factorization_pow Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 3)]
    simp
  let t : Fin 3 → Perm (Fin 4) := ![swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2]
  have mem : ∀ (i : Fin 3) (x : Perm (Fin 4)),
      x ∈ Subgroup.centralizer {t i} ↔ t i * x = x * t i := fun i x => by
    simp [Subgroup.mem_centralizer_iff]
  have hc : ∀ i, Nat.card (Subgroup.centralizer {t i}) =
      2 ^ (Nat.card (Perm (Fin 4))).factorization 2 := by
    intro i
    rw [hG, f, Nat.card_congr (Equiv.subtypeEquivRight (mem i)), Nat.card_eq_fintype_card]
    revert i
    decide
  let D : Fin 3 → Sylow 2 (Perm (Fin 4)) := fun i => Sylow.ofCard _ (hc i)
  have memD : ∀ (i : Fin 3) (x : Perm (Fin 4)),
      x ∈ (D i : Subgroup (Perm (Fin 4))) ↔ t i * x = x * t i := fun i x => by
    simp only [D, Sylow.coe_ofCard]; exact mem i x
  have Dinj : Function.Injective D := by
    intro i j h
    have key : ∀ i j : Fin 3, (∀ x, t i * x = x * t i ↔ t j * x = x * t j) → i = j := by decide
    exact key i j fun x => by rw [← memD, ← memD, h]
  have n3 : Nat.card (Sylow 2 (Perm (Fin 4))) = 3 := by
    have ge : 3 ≤ Nat.card (Sylow 2 (Perm (Fin 4))) := by
      have := Nat.card_le_card_of_injective D Dinj
      simpa using this
    have hi : (D 0 : Subgroup (Perm (Fin 4))).index = 3 := by
      have h := (D 0 : Subgroup (Perm (Fin 4))).card_mul_index
      rw [(D 0).card_eq_multiplicity, hG, f] at h; omega
    have hd := (D 0).card_dvd_index
    rw [hi] at hd
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  have Dbij : Function.Bijective D := by
    refine (Nat.bijective_iff_injective_and_card D).2 ⟨Dinj, ?_⟩
    rw [n3, Nat.card_eq_fintype_card, Fintype.card_fin]
  have cnt : ∀ g : Perm (Fin 4), Nat.card {R : Sylow 2 (Perm (Fin 4)) //
      Subgroup.zpowers g ≤ (R : Subgroup (Perm (Fin 4)))} =
      Fintype.card {i : Fin 3 // t i * g = g * t i} := by
    intro g
    rw [← Nat.card_eq_fintype_card]
    refine (Nat.card_congr ?_).symm
    refine (Equiv.ofBijective D Dbij).subtypeEquiv fun i => ?_
    rw [Subgroup.zpowers_le]
    exact (memD i g).symm
  refine ⟨n3, ?_, ?_, ?_⟩
  · rw [cnt]; decide
  · rw [cnt]; decide
  · have o : ∀ g : Perm (Fin 4), g ^ 2 = 1 → g ≠ 1 → IsPGroup 2 (Subgroup.zpowers g) := by
      intro g h h'
      exact IsPGroup.of_card (n := 1) (by
        rw [Nat.card_zpowers, orderOf_eq_prime h h', pow_one])
    refine ⟨Subgroup.zpowers (t 0), Subgroup.zpowers (t 1), o _ (by decide) (by decide),
      o _ (by decide) (by decide), ?_, ?_⟩
    · rw [Subgroup.zpowers_le, Subgroup.mem_normalizer_iff]
      intro h
      have c : Commute (t 0) (t 1) := by unfold Commute SemiconjBy; decide
      have key : ∀ x ∈ Subgroup.zpowers (t 1), t 0 * x * (t 0)⁻¹ = x := by
        intro x hx
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
        rw [(c.zpow_right k).eq, mul_inv_cancel_right]
      constructor
      · intro hx; rw [key h hx]; exact hx
      · intro hx
        have := key _ hx
        have e : t 0 * h * (t 0)⁻¹ = h := by
          have := congrArg (fun y => (t 0)⁻¹ * y * t 0) this
          simpa [mul_assoc] using this
        rwa [e] at hx
    · rw [Subgroup.zpowers_le]
      intro h
      have o2 : orderOf (t 1) = 2 := orderOf_eq_prime (by decide) (by decide)
      have : t 0 ∈ Submonoid.powers (t 1) :=
        ((isOfFinOrder_of_finite (t 1)).mem_powers_iff_mem_zpowers).2 h
      rw [(isOfFinOrder_of_finite (t 1)).mem_powers_iff_mem_range_orderOf, o2] at this
      revert this
      decide

/-! ### The trace of a `p`-th power -/

/-- For the exercise `x.tech.count-fixed-points-mod-p.15`, with `p` assumed prime. -/
theorem trace_pow_prime (p : ℕ) [Fact p.Prime] (m : ℕ) (A : Matrix (Fin m) (Fin m) ℤ) :
    (A ^ p).trace ≡ A.trace [ZMOD p] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  have h := ZMod.trace_pow_card (A.map (Int.castRingHom (ZMod p)))
  rw [ZMod.pow_card, ← Matrix.map_pow] at h
  have t : ∀ M : Matrix (Fin m) (Fin m) ℤ,
      (M.map (Int.castRingHom (ZMod p))).trace = (M.trace : ZMod p) := fun M => by
    simp [Matrix.trace]
  rw [t, t] at h
  exact h

/-! ### Lines fixed by Sylow subgroups of `GL₂(𝔽_p)` -/

section Lines

variable (p : ℕ) [Fact p.Prime]

instance lineAction : MulAction (GL (Fin 2) (ZMod p)) (ℙ (ZMod p) (Fin 2 → ZMod p)) :=
  MulAction.compHom _ (Matrix.GeneralLinearGroup.toLin :
    GL (Fin 2) (ZMod p) ≃* LinearMap.GeneralLinearGroup (ZMod p) (Fin 2 → ZMod p)).toMonoidHom

theorem vec_ne (g : GL (Fin 2) (ZMod p)) {v : Fin 2 → ZMod p} (hv : v ≠ 0) :
    g.val *ᵥ v ≠ 0 := by
  intro h
  apply hv
  have := congrArg (fun w => (g⁻¹).val *ᵥ w) h
  rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at this
  exact this

theorem smul_line (g : GL (Fin 2) (ZMod p)) {v : Fin 2 → ZMod p} (hv : v ≠ 0) :
    g • Projectivization.mk (ZMod p) v hv =
      Projectivization.mk (ZMod p) (g.val *ᵥ v) (vec_ne p g hv) := rfl

theorem fix_line (g : GL (Fin 2) (ZMod p)) {v : Fin 2 → ZMod p} (hv : v ≠ 0)
    (h : g • Projectivization.mk (ZMod p) v hv = Projectivization.mk (ZMod p) v hv) :
    ∃ a : ZMod p, g.val *ᵥ v = a • v := by
  rw [smul_line, Projectivization.mk_eq_mk_iff'] at h
  obtain ⟨a, ha⟩ := h
  exact ⟨a, ha.symm⟩

theorem eigen_one (g : GL (Fin 2) (ZMod p)) (hg : g ^ p = 1) {v : Fin 2 → ZMod p} (hv : v ≠ 0)
    {a : ZMod p} (h : g.val *ᵥ v = a • v) : a = 1 := by
  have pw : ∀ n : ℕ, (g.val ^ n) *ᵥ v = a ^ n • v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul, ← pow_succ']
  have := pw p
  rw [← Units.val_pow_eq_pow_val, hg, Units.val_one, Matrix.one_mulVec, ZMod.pow_card] at this
  by_contra ha
  have h0 : (1 - a) • v = 0 := by rw [sub_smul, one_smul, ← this, sub_self]
  rcases smul_eq_zero.1 h0 with h1 | h1
  · exact ha (sub_eq_zero.1 h1).symm
  · exact hv h1

def uni (b : ZMod p) : GL (Fin 2) (ZMod p) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, b; 0, 1] (by simp [Matrix.det_fin_two_of])

def uniHom : Multiplicative (ZMod p) →* GL (Fin 2) (ZMod p) where
  toFun b := uni p b.toAdd
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [uni, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  map_mul' a b := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [uni, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two,
        add_comm]

def U : Subgroup (GL (Fin 2) (ZMod p)) := (uniHom p).range

theorem card_U : Nat.card (U p) = p := by
  have inj : Function.Injective (uniHom p) := by
    intro a b h
    have := congrArg (fun g : GL (Fin 2) (ZMod p) => g.val 0 1) h
    simpa [uniHom, uni, Matrix.GeneralLinearGroup.mkOfDetNeZero] using this
  rw [U, ← Nat.card_congr (MonoidHom.ofInjective inj).toEquiv]
  exact Nat.card_zmod p

theorem e1_ne : (![1, 0] : Fin 2 → ZMod p) ≠ 0 := fun h => by
  simpa using congrFun h 0

def l0 : ℙ (ZMod p) (Fin 2 → ZMod p) := Projectivization.mk (ZMod p) ![1, 0] (e1_ne p)

theorem U_fixed (x : ℙ (ZMod p) (Fin 2 → ZMod p)) :
    (∀ g ∈ U p, g • x = x) ↔ x = l0 p := by
  constructor
  · intro h
    induction x using Projectivization.ind with
    | h v hv =>
      obtain ⟨a, ha⟩ := fix_line p (uni p 1) hv (h _ ⟨Multiplicative.ofAdd 1, rfl⟩)
      have h0 := congrFun ha 0
      have h1 := congrFun ha 1
      simp [uni, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two] at h0 h1
      have hv1 : v 1 = 0 := by
        by_contra c
        have : a = 1 := mul_right_cancel₀ c (by rw [one_mul]; exact h1.symm)
        rw [this, one_mul] at h0
        exact c (by simpa using h0)
      rw [l0, Projectivization.mk_eq_mk_iff']
      refine ⟨v 0, ?_⟩
      ext i; fin_cases i <;> simp [hv1]
  · rintro rfl g ⟨b, rfl⟩
    rw [l0, smul_line, Projectivization.mk_eq_mk_iff']
    refine ⟨1, ?_⟩
    ext i; fin_cases i <;>
      simp [uniHom, uni, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]

theorem card_G : Nat.card (GL (Fin 2) (ZMod p)) = (p ^ 2 - 1) * (p ^ 2 - p) := by
  rw [Matrix.card_GL_field]
  simp [Fin.prod_univ_two, ZMod.card]

theorem fact_G : (Nat.card (GL (Fin 2) (ZMod p))).factorization p = 1 := by
  have hp : p.Prime := Fact.out
  have h2 := hp.two_le
  have e : (p ^ 2 - 1) * (p ^ 2 - p) = p ^ 1 * ((p - 1) * (p ^ 2 - 1)) := by
    have : p ^ 2 - p = p * (p - 1) := by rw [Nat.mul_sub_one, sq]
    rw [this, pow_one]; ring
  have hsq : 4 ≤ p ^ 2 := by nlinarith
  have a : ¬ p ∣ p - 1 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have b : ¬ p ∣ p ^ 2 - 1 := by
    intro h
    have h' : p ∣ p ^ 2 := dvd_pow_self p two_ne_zero
    have := Nat.dvd_sub h' h
    rw [show p ^ 2 - (p ^ 2 - 1) = 1 by omega] at this
    exact hp.not_dvd_one this
  have c : ¬ p ∣ (p - 1) * (p ^ 2 - 1) := fun h => (hp.dvd_mul.1 h).elim a b
  rw [card_G, e, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero)
      (Nat.mul_ne_zero (by omega) (by omega)), add_apply,
    Nat.Prime.factorization_pow hp, Nat.factorization_eq_zero_of_not_dvd c]
  simp

theorem card_syl (P : Sylow p (GL (Fin 2) (ZMod p))) :
    Nat.card (P : Subgroup (GL (Fin 2) (ZMod p))) = p := by
  rw [P.card_eq_multiplicity, fact_G, pow_one]

theorem syl_pow (P : Sylow p (GL (Fin 2) (ZMod p))) {g : GL (Fin 2) (ZMod p)}
    (hg : g ∈ (P : Subgroup (GL (Fin 2) (ZMod p)))) : g ^ p = 1 :=
  orderOf_dvd_iff_pow_eq_one.1 (by
    have := Subgroup.orderOf_dvd_natCard _ hg
    rwa [card_syl] at this)

theorem card_lines : Nat.card (ℙ (ZMod p) (Fin 2 → ZMod p)) = p + 1 := by
  rw [Projectivization.card_of_finrank_two (ZMod p) (Fin 2 → ZMod p) (by simp), Nat.card_zmod]

theorem unique_line (P : Sylow p (GL (Fin 2) (ZMod p))) :
    ∃! x : ℙ (ZMod p) (Fin 2 → ZMod p),
      ∀ g ∈ (P : Subgroup (GL (Fin 2) (ZMod p))), g • x = x := by
  have hp : p.Prime := Fact.out
  have some : ∃ x : ℙ (ZMod p) (Fin 2 → ZMod p),
      ∀ g ∈ (P : Subgroup (GL (Fin 2) (ZMod p))), g • x = x := by
    have h := P.isPGroup.nonempty_fixed_point_of_prime_not_dvd_card
      (ℙ (ZMod p) (Fin 2 → ZMod p)) (by
        rw [card_lines]
        intro c
        exact hp.not_dvd_one ((Nat.dvd_add_right dvd_rfl).1 c))
    obtain ⟨x, hx⟩ := h
    exact ⟨x, fun g hg => hx ⟨g, hg⟩⟩
  obtain ⟨x, hx⟩ := some
  refine ⟨x, hx, fun y hy => ?_⟩
  by_contra hne
  have triv : ∀ g ∈ (P : Subgroup (GL (Fin 2) (ZMod p))), g = 1 := by
    intro g hg
    have gp := syl_pow p P hg
    induction x using Projectivization.ind with
    | h v hv =>
    induction y using Projectivization.ind with
    | h w hw =>
      obtain ⟨a, ha⟩ := fix_line p g hv (hx g hg)
      obtain ⟨b, hb⟩ := fix_line p g hw (hy g hg)
      rw [eigen_one p g gp hv ha, one_smul] at ha
      rw [eigen_one p g gp hw hb, one_smul] at hb
      have li : LinearIndependent (ZMod p) ![v, w] := by
        rw [linearIndependent_fin2]
        refine ⟨by simpa using hw, fun c hc => ?_⟩
        apply hne
        rw [Projectivization.mk_eq_mk_iff']
        simp at hc
        have c0 : c ≠ 0 := by
          rintro rfl
          exact hv (by rw [← hc, zero_smul])
        exact ⟨c⁻¹, by rw [← hc, smul_smul, inv_mul_cancel₀ c0, one_smul]⟩
      let B := basisOfLinearIndependentOfCardEqFinrank li (by simp)
      have : Matrix.toLin' g.val = LinearMap.id := by
        apply B.ext
        intro i
        fin_cases i <;> simp [B, ha, hb]
      apply Units.ext
      apply Matrix.toLin'.injective
      rw [Units.val_one]
      exact this.trans Matrix.mulVecLin_one.symm
  have : (P : Subgroup (GL (Fin 2) (ZMod p))) = ⊥ := (Subgroup.eq_bot_iff_forall _).2 triv
  have c := card_syl p P
  rw [this, Subgroup.card_bot] at c
  exact hp.one_lt.ne c

theorem move (x y : ℙ (ZMod p) (Fin 2 → ZMod p)) :
    ∃ g : GL (Fin 2) (ZMod p), g • x = y := by
  have := MulAction.isPretransitive_of_is_two_pretransitive
    (G := LinearMap.GeneralLinearGroup (ZMod p) (Fin 2 → ZMod p))
    (α := ℙ (ZMod p) (Fin 2 → ZMod p))
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq
    (LinearMap.GeneralLinearGroup (ZMod p) (Fin 2 → ZMod p)) x y
  refine ⟨Matrix.GeneralLinearGroup.toLin.symm g, ?_⟩
  change (Matrix.GeneralLinearGroup.toLin (Matrix.GeneralLinearGroup.toLin.symm g)) • x = y
  rw [MulEquiv.apply_symm_apply]
  exact hg

theorem only_U (P : Sylow p (GL (Fin 2) (ZMod p)))
    (h : ∀ g ∈ (P : Subgroup (GL (Fin 2) (ZMod p))), g • l0 p = l0 p) :
    (P : Subgroup (GL (Fin 2) (ZMod p))) = U p := by
  refine Subgroup.eq_of_le_of_card_ge (fun g hg => ?_) (by rw [card_U, card_syl])
  have gp := syl_pow p P hg
  obtain ⟨a, ha⟩ := fix_line p g (e1_ne p) (h g hg)
  have a1 := eigen_one p g gp (e1_ne p) ha
  rw [a1, one_smul] at ha
  have g00 : g.val 0 0 = 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun ha 0
  have g10 : g.val 1 0 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun ha 1
  have pw : ∀ n : ℕ, (g.val ^ n) 1 0 = 0 ∧ (g.val ^ n) 1 1 = g.val 1 1 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      constructor <;> rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, ih.1, ih.2]
      · rw [g10]; ring
      · rw [pow_succ]; ring
  have d : g.val 1 1 = 1 := by
    have := (pw p).2
    rw [← Units.val_pow_eq_pow_val, gp, Units.val_one, ZMod.pow_card] at this
    simpa using this.symm
  refine ⟨Multiplicative.ofAdd (g.val 0 1), ?_⟩
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [uniHom, uni, Matrix.GeneralLinearGroup.mkOfDetNeZero, g00, g10, d]

theorem card_sylGL : Nat.card (Sylow p (GL (Fin 2) (ZMod p))) = p + 1 := by
  choose ell hell huniq using fun P => unique_line p P
  rw [← card_lines p]
  refine Nat.card_congr (Equiv.ofBijective ell ⟨?_, ?_⟩)
  · intro P Q h
    obtain ⟨g, hg⟩ := move p (l0 p) (ell P)
    have key : ∀ R : Sylow p (GL (Fin 2) (ZMod p)), ell R = ell P →
        ((g⁻¹ • R : Sylow p (GL (Fin 2) (ZMod p))) : Subgroup (GL (Fin 2) (ZMod p))) = U p := by
      intro R hR
      apply only_U
      intro k hk
      rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, map_inv,
        inv_inv, MulAut.smul_def, MulAut.conj_apply] at hk
      have := hell R _ hk
      rw [hR, ← hg, smul_smul, inv_mul_cancel_right, mul_smul] at this
      exact smul_left_cancel g this
    have : g⁻¹ • P = g⁻¹ • Q := Sylow.ext ((key P rfl).trans (key Q h.symm).symm)
    exact smul_left_cancel _ this
  · intro x
    obtain ⟨P⟩ : Nonempty (Sylow p (GL (Fin 2) (ZMod p))) := inferInstance
    obtain ⟨g, hg⟩ := move p (ell P) x
    refine ⟨g • P, (huniq (g • P) x fun k hk => ?_).symm⟩
    rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv,
      MulAut.smul_def, MulAut.conj_apply, inv_inv] at hk
    have := hell P _ hk
    rw [mul_smul, mul_smul, hg] at this
    have := congrArg (g • ·) this
    simpa [smul_smul, hg, mul_assoc] using this

theorem le_SL (H : Subgroup (GL (Fin 2) (ZMod p))) (hH : Nat.card H = p) :
    H ≤ (Matrix.SpecialLinearGroup.toGL : SL(2, ZMod p) →* GL (Fin 2) (ZMod p)).range := by
  intro g hg
  have gp : g ^ p = 1 := orderOf_dvd_iff_pow_eq_one.1 (by
    have := Subgroup.orderOf_dvd_natCard H hg
    rwa [hH] at this)
  have d : g.val.det = 1 := by
    have := congrArg (fun k : GL (Fin 2) (ZMod p) => k.val.det) gp
    simpa [Matrix.det_pow, ZMod.pow_card] using this
  exact ⟨⟨g.val, d⟩, Units.ext rfl⟩

theorem card_sylSL : Nat.card (Sylow p (SL(2, ZMod p))) = p + 1 := by
  have hp : p.Prime := Fact.out
  have h2 := hp.two_le
  set f := (Matrix.SpecialLinearGroup.toGL : SL(2, ZMod p) →* GL (Fin 2) (ZMod p))
  have inj : Function.Injective f := Matrix.SpecialLinearGroup.toGL_injective
  have mapcard : ∀ H : Subgroup SL(2, ZMod p), Nat.card (H.map f) = Nat.card H := fun H =>
    (Nat.card_congr (H.equivMapOfInjective f inj).toEquiv).symm
  obtain ⟨P⟩ : Nonempty (Sylow p (GL (Fin 2) (ZMod p))) := inferInstance
  have back : ∀ H : Subgroup (GL (Fin 2) (ZMod p)), Nat.card H = p →
      (H.comap f).map f = H := fun H hH =>
    Subgroup.map_comap_eq_self (le_SL p H hH)
  have hfac : (Nat.card SL(2, ZMod p)).factorization p = 1 := by
    have d1 : Nat.card SL(2, ZMod p) ∣ Nat.card (GL (Fin 2) (ZMod p)) := by
      have := mapcard ⊤
      rw [Subgroup.card_top] at this
      rw [← this]
      exact Subgroup.card_subgroup_dvd_card _
    have d2 : p ∣ Nat.card SL(2, ZMod p) := by
      have := mapcard ((P : Subgroup (GL (Fin 2) (ZMod p))).comap f)
      rw [back _ (card_syl p P), card_syl] at this
      have d := Subgroup.card_subgroup_dvd_card ((P : Subgroup (GL (Fin 2) (ZMod p))).comap f)
      rwa [← this] at d
    have n1 : Nat.card SL(2, ZMod p) ≠ 0 := Nat.card_pos.ne'
    have n2 : Nat.card (GL (Fin 2) (ZMod p)) ≠ 0 := Nat.card_pos.ne'
    have up := (Nat.factorization_le_iff_dvd n1 n2).2 d1 p
    rw [fact_G] at up
    have lo := (hp.dvd_iff_one_le_factorization n1).1 d2
    omega
  have cs : ∀ Q : Sylow p SL(2, ZMod p), Nat.card (Q : Subgroup SL(2, ZMod p)) = p := fun Q => by
    rw [Q.card_eq_multiplicity, hfac, pow_one]
  let F : Sylow p SL(2, ZMod p) → Sylow p (GL (Fin 2) (ZMod p)) := fun Q =>
    Sylow.ofCard ((Q : Subgroup SL(2, ZMod p)).map f) (by rw [mapcard, cs, fact_G, pow_one])
  rw [← card_sylGL p]
  refine Nat.card_congr (Equiv.ofBijective F ⟨fun Q R h => ?_, fun R => ?_⟩)
  · have := congrArg (fun S : Sylow p (GL (Fin 2) (ZMod p)) =>
      (S : Subgroup (GL (Fin 2) (ZMod p)))) h
    simp only [F, Sylow.coe_ofCard] at this
    exact Sylow.ext (Subgroup.map_injective inj this)
  · have h : Nat.card ((R : Subgroup (GL (Fin 2) (ZMod p))).comap f) =
        p ^ (Nat.card SL(2, ZMod p)).factorization p := by
      rw [← mapcard, back _ (card_syl p R), card_syl, hfac, pow_one]
    refine ⟨Sylow.ofCard _ h, Sylow.ext ?_⟩
    simp only [F, Sylow.coe_ofCard]
    exact back _ (card_syl p R)

end Lines

/-- The case `p = 2` of the next theorem. -/
theorem gl_two_two : Nonempty (GL (Fin 2) (ZMod 2) ≃* Perm (Fin 3)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have eL : ℙ (ZMod 2) (Fin 2 → ZMod 2) ≃ Fin 3 :=
    Finite.equivFinOfCardEq (card_lines 2)
  let f := (eL.permCongrHom.toMonoidHom).comp
    (MulAction.toPermHom (GL (Fin 2) (ZMod 2)) (ℙ (ZMod 2) (Fin 2 → ZMod 2)))
  have inj : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    intro g hg
    have fix : ∀ x : ℙ (ZMod 2) (Fin 2 → ZMod 2), g • x = x := by
      intro x
      have h : MulAction.toPermHom (GL (Fin 2) (ZMod 2)) (ℙ (ZMod 2) (Fin 2 → ZMod 2)) g = 1 :=
        eL.permCongrHom.injective (hg.trans (map_one _).symm)
      exact congrArg (fun σ : Perm (ℙ (ZMod 2) (Fin 2 → ZMod 2)) => σ x) h
    have fv : ∀ v : Fin 2 → ZMod 2, g.val *ᵥ v = v := by
      intro v
      by_cases hv : v = 0
      · simp [hv]
      obtain ⟨a, ha⟩ := fix_line 2 g hv (fix _)
      have two : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by
        intro a
        fin_cases a
        · left; rfl
        · right; rfl
      rcases two a with rfl | rfl
      · exact absurd (ha.trans (zero_smul _ _)) (vec_ne 2 g hv)
      · simpa using ha
    apply Units.ext
    apply Matrix.toLin'.injective
    rw [Units.val_one]
    refine Eq.trans ?_ Matrix.mulVecLin_one.symm
    exact LinearMap.ext fun v => by simpa using fv v
  have card : Nat.card (GL (Fin 2) (ZMod 2)) = Nat.card (Perm (Fin 3)) := by
    rw [card_G 2, Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
    rfl
  exact ⟨MulEquiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).2 ⟨inj, card⟩)⟩

/-- `x.tech.count-fixed-points-mod-p.16.solution` -/
theorem gl_two_lines (p : ℕ) [Fact p.Prime] :
    Nat.card (ℙ (ZMod p) (Fin 2 → ZMod p)) = p + 1 ∧
    Nat.card (GL (Fin 2) (ZMod p)) = (p ^ 2 - 1) * (p ^ 2 - p) ∧
    Nat.card (U p) = p ∧
    (∀ g, g ∈ U p ↔ ∃ b : ZMod p, g.val = !![1, b; 0, 1]) ∧
    (∀ x, (∀ g ∈ U p, g • x = x) ↔ x = l0 p) ∧
    (∀ P : Sylow p (GL (Fin 2) (ZMod p)),
      Nat.card (P : Subgroup (GL (Fin 2) (ZMod p))) = p ∧
      ∃! x : ℙ (ZMod p) (Fin 2 → ZMod p),
        ∀ g ∈ (P : Subgroup (GL (Fin 2) (ZMod p))), g • x = x) ∧
    (∀ x : ℙ (ZMod p) (Fin 2 → ZMod p), ∃! P : Sylow p (GL (Fin 2) (ZMod p)),
      ∀ g ∈ (P : Subgroup (GL (Fin 2) (ZMod p))), g • x = x) ∧
    Nat.card (Sylow p (GL (Fin 2) (ZMod p))) = p + 1 ∧
    (p + 1 ≡ 1 [MOD p]) ∧ p + 1 ∣ (p - 1) ^ 2 * (p + 1) ∧
    (∀ H : Subgroup (GL (Fin 2) (ZMod p)), Nat.card H = p →
      H ≤ (Matrix.SpecialLinearGroup.toGL : SL(2, ZMod p) →* GL (Fin 2) (ZMod p)).range) ∧
    Nat.card (Sylow p (SL(2, ZMod p))) = p + 1 ∧
    Nat.card {H : Subgroup (GL (Fin 2) (ZMod p)) // Nat.card H = p} = p + 1 ∧
    Nonempty (GL (Fin 2) (ZMod 2) ≃* Perm (Fin 3)) := by
  have ords : Nat.card {H : Subgroup (GL (Fin 2) (ZMod p)) // Nat.card H = p} = p + 1 := by
    rw [← card_sylGL p]
    refine (Nat.card_congr (Equiv.ofBijective
      (fun P : Sylow p (GL (Fin 2) (ZMod p)) => (⟨(P : Subgroup (GL (Fin 2) (ZMod p))),
        card_syl p P⟩ : {H : Subgroup (GL (Fin 2) (ZMod p)) // Nat.card H = p}))
      ⟨fun P Q h => Sylow.ext (congrArg Subtype.val h), fun H => ?_⟩)).symm
    exact ⟨Sylow.ofCard H.1 (by rw [H.2, fact_G, pow_one]),
      Subtype.ext rfl⟩
  refine ⟨card_lines p, card_G p, card_U p, ?_, U_fixed p,
    fun P => ⟨card_syl p P, unique_line p P⟩, ?_, card_sylGL p, ?_, dvd_mul_left _ _,
    le_SL p, card_sylSL p, ords, gl_two_two⟩
  · intro g
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨b.toAdd, rfl⟩
    · rintro ⟨b, hb⟩
      exact ⟨Multiplicative.ofAdd b, Units.ext hb.symm⟩
  · intro x
    choose ell hell huniq using fun P => unique_line p P
    have bij : Function.Bijective ell := by
      refine (Nat.bijective_iff_surjective_and_card ell).2 ⟨?_, by rw [card_sylGL, card_lines]⟩
      intro y
      obtain ⟨P⟩ : Nonempty (Sylow p (GL (Fin 2) (ZMod p))) := inferInstance
      obtain ⟨g, hg⟩ := move p (ell P) y
      refine ⟨g • P, (huniq (g • P) y fun k hk => ?_).symm⟩
      rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv,
        MulAut.smul_def, MulAut.conj_apply, inv_inv] at hk
      have := hell P _ hk
      rw [mul_smul, mul_smul, hg] at this
      have := congrArg (g • ·) this
      simpa [smul_smul, hg, mul_assoc] using this
    obtain ⟨P, rfl⟩ := bij.2 x
    exact ⟨P, hell P, fun Q hQ => bij.1 (huniq Q _ hQ).symm⟩
  · simp [Nat.ModEq]

/-! ### Products of two disjoint transpositions -/

/-- `x.tech.count-two-ways.01.solution` -/
theorem two_transpositions :
    let T : Set (Perm (Fin 5)) := {σ | ∃ a b c d : Fin 5, [a, b, c, d].Nodup ∧
      σ = swap a b * swap c d}
    Nat.card T = 15 ∧
    (∀ σ ∈ T, ∃! i, σ i = i) ∧
    (∀ i : Fin 5, Nat.card {σ : Perm (Fin 5) // σ ∈ T ∧ σ i = i} = 3) := by
  intro T
  let F : Finset (Perm (Fin 5)) :=
    ((Finset.univ : Finset (Fin 5 × Fin 5 × Fin 5 × Fin 5)).filter
      fun t => [t.1, t.2.1, t.2.2.1, t.2.2.2].Nodup).image
      fun t => Equiv.swap t.1 t.2.1 * Equiv.swap t.2.2.1 t.2.2.2
  have mem : ∀ σ, σ ∈ T ↔ σ ∈ F := by
    intro σ
    constructor
    · rintro ⟨a, b, c, d, h, rfl⟩
      exact Finset.mem_image.2 ⟨(a, b, c, d), Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, rfl⟩
    · intro h
      obtain ⟨⟨a, b, c, d⟩, ht, rfl⟩ := Finset.mem_image.1 h
      exact ⟨a, b, c, d, (Finset.mem_filter.1 ht).2, rfl⟩
  have h15 : F.card = 15 := by decide +kernel
  have h1 : ∀ σ ∈ F, ∃! i, σ i = i := by
    unfold ExistsUnique; decide +kernel
  have h3 : ∀ i : Fin 5, (F.filter fun σ => σ i = i).card = 3 := by decide +kernel
  refine ⟨?_, fun σ h => h1 σ ((mem σ).1 h), fun i => ?_⟩
  · change Nat.card {σ // σ ∈ T} = 15
    rw [Nat.card_congr (Equiv.subtypeEquivRight mem), Nat.card_eq_fintype_card,
      Fintype.card_coe, h15]
  · have : ∀ σ : Perm (Fin 5), (σ ∈ T ∧ σ i = i) ↔ σ ∈ F.filter fun σ => σ i = i := by
      intro σ; rw [Finset.mem_filter, mem]
    rw [Nat.card_congr (Equiv.subtypeEquivRight this), Nat.card_eq_fintype_card,
      Fintype.card_coe, h3]

/-! ### An exact factorisation of `S_5` -/

/-- `x.tech.count-two-ways.02.solution` -/
theorem exact_factorisation :
    (∀ (G : Type u) [Group G] [Finite G] (H K : Subgroup G),
      (∀ g : G, ∃! x : H × K, (x.1 : G) * x.2 = g) ↔
        H ⊓ K = ⊥ ∧ Nat.card H * Nat.card K = Nat.card G) ∧
    (∀ (G : Type u) [Group G] (H K : Subgroup G) (h : H) (k : K),
      Nat.card {x : H × K // (x.1 : G) * x.2 = h * k} = Nat.card (H ⊓ K : Subgroup G)) ∧
    (∀ (G : Type u) [Group G] [Finite G] (H K : Subgroup G), Nat.card H * Nat.card K =
      Nat.card ((H : Set G) * (K : Set G) : Set G) * Nat.card (H ⊓ K : Subgroup G)) ∧
    (let H := MulAction.stabilizer (Perm (Fin 5)) (4 : Fin 5)
     let K := Subgroup.zpowers (finRotate 5)
     H ≠ ⊤ ∧ K ≠ ⊤ ∧ Nat.card H = 24 ∧ Nat.card K = 5 ∧
       ∀ g : Perm (Fin 5), ∃! x : H × K, (x.1 : Perm (Fin 5)) * x.2 = g) ∧
    (let H := alternatingGroup (Fin 5)
     let K := Subgroup.zpowers (swap (0 : Fin 5) 1)
     H ≠ ⊤ ∧ K ≠ ⊤ ∧ Nat.card H = 60 ∧ Nat.card K = 2 ∧
       ∀ g : Perm (Fin 5), ∃! x : H × K, (x.1 : Perm (Fin 5)) * x.2 = g) ∧
    (let H := alternatingGroup (Fin 5)
     let K := Subgroup.zpowers (swap (0 : Fin 5) 1 * swap 2 3)
     Nat.card H * Nat.card K = 120 ∧ Nat.card (H ⊓ K : Subgroup (Perm (Fin 5))) = 2 ∧
       (H : Set (Perm (Fin 5))) * (K : Set (Perm (Fin 5))) = H ∧
       Nat.card ((H : Set (Perm (Fin 5))) * (K : Set (Perm (Fin 5))) : Set (Perm (Fin 5))) = 60 ∧
       ¬ ∀ g : Perm (Fin 5), ∃! x : H × K, (x.1 : Perm (Fin 5)) * x.2 = g) := by
  have crit : ∀ (G : Type) [Group G] [Finite G] (H K : Subgroup G),
      (∀ g : G, ∃! x : H × K, (x.1 : G) * x.2 = g) ↔
        H ⊓ K = ⊥ ∧ Nat.card H * Nat.card K = Nat.card G := by
    intro G _ _ H K
    have e : (∀ g : G, ∃! x : H × K, (x.1 : G) * x.2 = g) ↔ H.IsComplement' K :=
      (Function.bijective_iff_existsUnique (fun x : H × K => (x.1 : G) * x.2)).symm
    rw [e]
    constructor
    · exact fun h => ⟨h.disjoint.eq_bot, h.card_mul_card⟩
    · rintro ⟨h1, h2⟩
      exact Subgroup.isComplement'_of_card_mul_and_disjoint h2 (disjoint_iff.2 h1)
  have S5 : Nat.card (Perm (Fin 5)) = 120 := by
    rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]; rfl
  have A5 : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have ne_top : ∀ (L : Subgroup (Perm (Fin 5))), Nat.card L < 120 → L ≠ ⊤ := by
    intro L h e
    rw [e, Subgroup.card_top, S5] at h
    exact lt_irrefl _ h
  have fib : ∀ (G : Type u) [Group G] (H K : Subgroup G) (h : H) (k : K),
      Nat.card {x : H × K // (x.1 : G) * x.2 = h * k} = Nat.card (H ⊓ K : Subgroup G) := by
    intro G _ H K h k
    have m : ∀ x : {x : H × K // (x.1 : G) * x.2 = h * k},
        (h : G)⁻¹ * x.1.1 = k * (x.1.2 : G)⁻¹ := by
      intro x
      have := congrArg (fun y => (h : G)⁻¹ * y * (x.1.2 : G)⁻¹) x.2
      simpa [mul_assoc] using this
    refine Nat.card_congr
      { toFun := fun x => ⟨(h : G)⁻¹ * x.1.1, H.mul_mem (H.inv_mem h.2) x.1.1.2,
          by rw [m x]; exact K.mul_mem k.2 (K.inv_mem x.1.2.2)⟩
        invFun := fun y => ⟨(⟨h * y.1, H.mul_mem h.2 y.2.1⟩,
          ⟨(y.1)⁻¹ * k, K.mul_mem (K.inv_mem y.2.2) k.2⟩), by simp [mul_assoc]⟩
        left_inv := fun x => ?_
        right_inv := fun y => ?_ }
    · apply Subtype.ext
      apply Prod.ext <;> apply Subtype.ext
      · simp
      · change ((h : G)⁻¹ * x.1.1)⁻¹ * k = x.1.2
        rw [m x]; simp
    · apply Subtype.ext
      simp
  refine ⟨?_, fib, ?_, ?_, ?_, ?_⟩
  · intro G _ _ H K
    have e : (∀ g : G, ∃! x : H × K, (x.1 : G) * x.2 = g) ↔ H.IsComplement' K :=
      (Function.bijective_iff_existsUnique (fun x : H × K => (x.1 : G) * x.2)).symm
    rw [e]
    constructor
    · exact fun h => ⟨h.disjoint.eq_bot, h.card_mul_card⟩
    · rintro ⟨h1, h2⟩
      exact Subgroup.isComplement'_of_card_mul_and_disjoint h2 (disjoint_iff.2 h1)
  · intro G _ _ H K
    classical
    have := Fintype.ofFinite ((H : Set G) * (K : Set G) : Set G)
    let f : H × K → ((H : Set G) * (K : Set G) : Set G) :=
      fun x => ⟨x.1 * x.2, Set.mul_mem_mul x.1.2 x.2.2⟩
    have hf : ∀ y, Nat.card {x // f x = y} = Nat.card (H ⊓ K : Subgroup G) := by
      rintro ⟨_, a, ha, b, hb, rfl⟩
      rw [← fib G H K ⟨a, ha⟩ ⟨b, hb⟩]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun x => Subtype.ext_iff)
    rw [← Nat.card_prod, ← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma,
      Finset.sum_congr rfl fun y _ => hf y, Finset.sum_const, Finset.card_univ,
      Nat.card_eq_fintype_card (α := ((H : Set G) * (K : Set G) : Set G)), smul_eq_mul]
  · intro H K
    have cH : Nat.card H = 24 := by
      have e : ∀ σ : Perm (Fin 5), σ ∈ H ↔ σ 4 = 4 := fun σ => Iff.rfl
      rw [Nat.card_congr (Equiv.subtypeEquivRight e), Nat.card_eq_fintype_card]
      decide +kernel
    have cK : Nat.card K = 5 := by
      have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
      rw [Nat.card_zpowers]
      exact orderOf_eq_prime (by decide) (by decide)
    refine ⟨ne_top _ (by rw [cH]; norm_num), ne_top _ (by rw [cK]; norm_num), cH, cK,
      (crit _ H K).2 ⟨disjoint_iff.1 (Subgroup.disjoint_of_coprime_natCard (by rw [cH, cK]; decide)), by
        rw [cH, cK, S5]⟩⟩
  · intro H K
    have cK : Nat.card K = 2 := by
      rw [Nat.card_zpowers]
      exact orderOf_eq_prime (by decide) (by decide)
    refine ⟨ne_top _ (by rw [A5]; norm_num), ne_top _ (by rw [cK]; norm_num), A5, cK,
      (crit _ H K).2 ⟨?_, by rw [A5, cK, S5]⟩⟩
    have hs : swap (0 : Fin 5) 1 ∉ H := by
      rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_swap (by decide)]
      decide
    have d : Nat.card (H ⊓ K : Subgroup (Perm (Fin 5))) ∣ 2 :=
      cK ▸ Subgroup.card_dvd_of_le inf_le_right
    rcases (Nat.dvd_prime Nat.prime_two).1 d with o | o
    · exact Subgroup.card_eq_one.1 o
    · have : H ⊓ K = K := Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [o, cK])
      exact absurd (inf_eq_right.1 this (Subgroup.mem_zpowers _)) hs
  · intro H K
    have cK : Nat.card K = 2 := by
      rw [Nat.card_zpowers]
      exact orderOf_eq_prime (by decide) (by decide)
    have le : K ≤ H := by
      rw [Subgroup.zpowers_le, Equiv.Perm.mem_alternatingGroup, map_mul,
        Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
      decide
    have inf : H ⊓ K = K := inf_eq_right.2 le
    have prod : (H : Set (Perm (Fin 5))) * (K : Set (Perm (Fin 5))) = H := by
      apply Set.Subset.antisymm
      · rintro _ ⟨a, ha, b, hb, rfl⟩
        exact H.mul_mem ha (le hb)
      · exact fun a ha => ⟨a, ha, 1, K.one_mem, mul_one a⟩
    refine ⟨by rw [A5, cK], by rw [inf, cK], prod, by rw [prod]; exact A5, fun h => ?_⟩
    have := ((crit _ H K).1 h).1
    rw [inf] at this
    rw [this, Subgroup.card_bot] at cK
    exact absurd cK (by norm_num)

/-! ### Elements of order two -/

/-- `x.tech.count-two-ways.03.solution` -/
theorem odd_involutions (G : Type u) [Group G] [Finite G] (h : Even (Nat.card G)) :
    Odd (Nat.card {x : G // orderOf x = 2}) ∧ Even (Nat.card {x : G // x ^ 2 = 1}) ∧
      ∃ x : G, orderOf x = 2 := by
  classical
  have := Fintype.ofFinite G
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfix := Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) (f := Equiv.inv G) (by
    funext x
    simp)
  have e : ∀ x : G, x ∈ Function.fixedPoints (Equiv.inv G) ↔ x ^ 2 = 1 := by
    intro x
    change x⁻¹ = x ↔ _
    rw [sq, inv_eq_iff_mul_eq_one]
  have ev : Even (Nat.card {x : G // x ^ 2 = 1}) := by
    rw [← Nat.card_congr (Equiv.subtypeEquivRight e), Nat.card_eq_fintype_card, Nat.even_iff]
    rw [Nat.card_eq_fintype_card, Nat.even_iff] at h
    unfold Nat.ModEq at hfix
    rw [← h, ← hfix]
  have split : Nat.card {x : G // x ^ 2 = 1} = Nat.card {x : G // orderOf x = 2} + 1 := by
    have : (Finset.univ.filter fun x : G => x ^ 2 = 1) =
        insert 1 (Finset.univ.filter fun x : G => orderOf x = 2) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hx
        by_cases h1 : x = 1
        · exact Or.inl h1
        · exact Or.inr (orderOf_eq_prime hx h1)
      · rintro (rfl | hx)
        · exact one_pow 2
        · rw [← hx]; exact pow_orderOf_eq_one x
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Fintype.card_subtype, this, Finset.card_insert_of_notMem (by simp)]
  have od : Odd (Nat.card {x : G // orderOf x = 2}) := by
    rw [split, Nat.even_add_one, Nat.not_even_iff_odd] at ev
    exact ev
  refine ⟨od, ev, ?_⟩
  have : Nonempty {x : G // orderOf x = 2} := (Nat.card_pos_iff.1 od.pos).1
  obtain ⟨x, hx⟩ := this
  exact ⟨x, hx⟩

end Arche.Lessons.Sol.L8.B63
