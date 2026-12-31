import Mathlib

/-! Certificate of `x.grp.pgroups.counting-subgroups.02.solution`. Written by DeepSeek V4.1 Flash, read against the text by two Opus 5.6 readers. -/
set_option maxRecDepth 100000

namespace Arche.Lessons.EasyPieces.CountingInFourGroups
open scoped Classical

noncomputable def powPrimeEquiv (G : Type*) [Group G] (p : ℕ) [Fact p.Prime] :
    {x : G // x ^ p = 1} ≃ Unit ⊕ {x : G // orderOf x = p} := by
  classical
  refine
  { toFun := fun x =>
      if hx : x.1 = 1 then Sum.inl ()
      else Sum.inr ⟨x.1, ?_⟩
    invFun := fun y =>
      match y with
      | Sum.inl _ => ⟨1, by simp⟩
      | Sum.inr x => ⟨x.1, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · have hdvd : orderOf x.1 ∣ p := orderOf_dvd_of_pow_eq_one x.2
    rcases (Nat.dvd_prime Fact.out).mp hdvd with h | h
    · exact absurd ((orderOf_eq_one_iff).mp h) hx
    · exact h
  · simpa [x.2] using pow_orderOf_eq_one (x : G)
  · intro x
    apply Subtype.ext
    by_cases hx : x.1 = 1 <;> simp [hx]
  · intro y
    rcases y with ⟨⟨⟩⟩ | x
    · simp
    · have hxne : (x : G) ≠ 1 := by
        intro h
        have h1 : orderOf (x : G) = 1 := by rw [h, orderOf_one]
        have hp : p = 1 := by rw [← x.2, h1]
        exact (Fact.out : p.Prime).ne_one hp
      dsimp only
      rw [dif_neg hxne]

noncomputable def orderPrimeEquivSigma (G : Type*) [Group G] [Fintype G] (p : ℕ) [Fact p.Prime] :
    {x : G // orderOf x = p} ≃
      Σ H : {H : Subgroup G // Nat.card H = p}, {y : G // y ∈ (H : Subgroup G) ∧ y ≠ 1} := by
  classical
  have key : ∀ (H : Subgroup G), Nat.card H = p → ∀ {y : G}, y ∈ H → y ≠ 1 → orderOf y = p := by
    intro H hH y hyH hyne
    have hdvd : orderOf y ∣ p := by
      have hH' : Fintype.card H = p := by simpa using hH
      have := Subgroup.orderOf_dvd_natCard H hyH
      simpa [hH'] using this
    rcases (Nat.dvd_prime Fact.out).mp hdvd with h | h
    · exact absurd ((orderOf_eq_one_iff).mp h) hyne
    · exact h
  refine
  { toFun := fun x =>
      let H : Subgroup G := Subgroup.zpowers x.1
      have hH : Nat.card H = p := by
        dsimp [H]
        simpa using (Nat.card_zpowers (a := x.1)).trans x.2
      ⟨⟨H, hH⟩, ⟨x.1, Subgroup.mem_zpowers x.1, ?_⟩⟩
    invFun := fun z =>
      ⟨z.2.1, key z.1.1 z.1.2 z.2.2.1 z.2.2.2⟩
    left_inv := ?_
    right_inv := ?_ }
  · intro hx
    have hp1 : p = 1 := by rw [← x.2, hx, orderOf_one]
    exact (Fact.out : p.Prime).ne_one hp1
  · intro x
    apply Subtype.ext
    rfl
  · rintro ⟨⟨H, hH⟩, ⟨y, hyH, hyne⟩⟩
    have hord : orderOf y = p := key H hH hyH hyne
    have hzpow : Subgroup.zpowers y = H := by
      apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le_of_mem hyH)
      rw [Nat.card_zpowers, hord, hH]
    apply Sigma.subtype_ext (Subtype.ext hzpow)
    rfl

lemma card_inner_fiber (G : Type*) [Group G] [Fintype G] (H : Subgroup G) (p : ℕ)
    (hH : Nat.card H = p) : Nat.card {y : G // y ∈ H ∧ y ≠ 1} = p - 1 := by
  classical
  have : Fintype H := Fintype.ofFinite H
  rw [Nat.card_eq_fintype_card]
  let e : {y : G // y ∈ H ∧ y ≠ 1} ≃ {x : H // (x : G) ≠ 1} :=
  { toFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
    invFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have h1 : Fintype.card {x : H // (x : G) ≠ 1} = Fintype.card {x : H // x ≠ 1} := by
    apply Fintype.card_congr
    exact
    { toFun := fun x => ⟨x.1, by intro hx; exact x.2 (by rw [hx]; rfl)⟩
      invFun := fun x => ⟨x.1, by intro hG; exact x.2 (Subtype.ext (by simpa using hG))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, h1]
  have hcomp := Fintype.card_subtype_compl (α := H) (fun x : H => x = 1)
  have hsingle : Fintype.card {x : H // x = 1} = 1 := by simp
  have hH' : Fintype.card H = p := by simpa using hH
  rw [hH', hsingle] at hcomp
  simpa using hcomp

lemma card_orderPrime_eq_subgroup_count (G : Type*) [Group G] [Fintype G]
    (p : ℕ) [Fact p.Prime] :
    Nat.card {x : G // orderOf x = p} =
      (p - 1) * Nat.card {H : Subgroup G // Nat.card H = p} := by
  classical
  have : Fintype (Subgroup G) := Fintype.ofFinite _
  rw [Nat.card_congr (orderPrimeEquivSigma G p), Nat.card_sigma]
  have hconst : ∀ H : {H : Subgroup G // Nat.card H = p},
      Nat.card {y : G // y ∈ (H : Subgroup G) ∧ y ≠ 1} = p - 1 := by
    intro H; simpa using card_inner_fiber G H.1 p H.2
  simp_rw [hconst]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]
  conv_rhs => rw [Nat.card_eq_fintype_card]
  rw [mul_comm]

lemma card_pow_prime_eq_one_add_order (G : Type*) [Group G] [Fintype G]
    (p : ℕ) [Fact p.Prime] :
    Nat.card {x : G // x ^ p = 1} = 1 + Nat.card {x : G // orderOf x = p} := by
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_congr (powPrimeEquiv G p)]
  simp

lemma zmod_add_self_card_odd {n : ℕ} [NeZero n] (hn : Odd n) :
    Fintype.card {a : ZMod n // a + a = 0} = 1 := by
  classical
  rw [Fintype.card_congr (Equiv.subtypeEquivRight (fun a => ZMod.add_self_eq_zero_iff_eq_zero hn))]
  simp

lemma zmod_add_self_card_even {n : ℕ} [NeZero n] (hn3 : 3 ≤ n) (hn : Even n) :
    Fintype.card {a : ZMod n // a + a = 0} = 2 := by
  classical
  let m := n / 2
  let b : ZMod n := m
  rcases (show ∃ k, n = k + k from hn) with ⟨k, hk⟩
  have hm_eq : m = k := by dsimp [m]; omega
  have hmpos : 0 < m := by omega
  have hmlt : m < n := by omega
  have hbval : b.val = m := by dsimp [b]; rw [ZMod.val_cast_of_lt hmlt]
  have hbne : b ≠ 0 := by
    intro h
    have hv : b.val = 0 := by simpa using congrArg ZMod.val h
    rw [hbval] at hv; omega
  have hiff : ∀ a : ZMod n, a + a = 0 ↔ a = 0 ∨ a = b := by
    intro a
    have hchar : a + a = 0 ↔ a = 0 ∨ 2 * a.val = n := by
      rw [← eq_neg_iff_add_eq_zero]
      simpa [eq_comm] using ZMod.neg_eq_self_iff a
    rw [hchar]
    constructor
    · rintro (h0 | h2)
      · exact Or.inl h0
      · right
        have hval : a.val = m := by dsimp [m]; omega
        calc a = (a.val : ZMod n) := (ZMod.natCast_zmod_val a).symm
          _ = (m : ZMod n) := by rw [hval]
          _ = b := rfl
    · rintro (h0 | hb)
      · exact Or.inl h0
      · right
        rw [hb, hbval]
        dsimp [m]; omega
  rw [Fintype.card_congr (Equiv.subtypeEquivRight hiff)]
  exact Fintype.card_subtype_eq_or_eq_of_ne (a := (0 : ZMod n)) (b := b) (Ne.symm hbne)

noncomputable def dihedralSquareEquiv (n : ℕ) [NeZero n] :
    {x : DihedralGroup n // x ^ 2 = 1} ≃
      {i : ZMod n // i + i = 0} ⊕ ZMod n := by
  classical
  have hr : ∀ i : ZMod n, (DihedralGroup.r i) ^ 2 = 1 ↔ i + i = 0 := by
    intro i
    constructor
    · intro h
      have h2 : DihedralGroup.r (i + i) = DihedralGroup.r (0 : ZMod n) := by
        simpa [pow_two] using h
      exact DihedralGroup.r.inj h2
    · intro h
      rw [pow_two, DihedralGroup.r_mul_r]
      change DihedralGroup.r (i + i) = DihedralGroup.r 0
      rw [h]
  refine { toFun := ?_, invFun := ?_, left_inv := ?_, right_inv := ?_ }
  · rintro ⟨x, hx⟩
    cases x with
    | r i => exact Sum.inl ⟨i, (hr i).mp hx⟩
    | sr i => exact Sum.inr i
  · rintro (⟨i, hi⟩ | i)
    · exact ⟨DihedralGroup.r i, (hr i).mpr hi⟩
    · exact ⟨DihedralGroup.sr i, by simp [pow_two]⟩
  · rintro ⟨x, hx⟩; cases x <;> rfl
  · rintro (⟨i, hi⟩ | i) <;> rfl

lemma dihedral_square_count (n : ℕ) (hn : 3 ≤ n) :
    (Odd n → Nat.card {x : DihedralGroup n // x ^ 2 = 1} = n + 1) ∧
    (Even n → Nat.card {x : DihedralGroup n // x ^ 2 = 1} = n + 2) := by
  classical
  haveI : NeZero n := ⟨by omega⟩
  have hcard : Nat.card {x : DihedralGroup n // x ^ 2 = 1} =
      Fintype.card {a : ZMod n // a + a = 0} + n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr (dihedralSquareEquiv n),
      Fintype.card_sum]
    simp
  constructor
  · intro ho
    rw [hcard, zmod_add_self_card_odd ho]; omega
  · intro he
    rw [hcard, zmod_add_self_card_even (n := n) hn he]; omega

lemma dihedral_order2_count (n : ℕ) (hn : 3 ≤ n) :
    (Odd n → Nat.card {x : DihedralGroup n // orderOf x = 2} = n) ∧
    (Even n → Nat.card {x : DihedralGroup n // orderOf x = 2} = n + 1) := by
  classical
  haveI : NeZero n := ⟨by omega⟩
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have hrel := card_pow_prime_eq_one_add_order (DihedralGroup n) 2
  have hs := dihedral_square_count n hn
  constructor
  · intro ho; have h := hs.1 ho; omega
  · intro he; have h := hs.2 he; omega

lemma dihedral_subgroup_order2_count (n : ℕ) (hn : 3 ≤ n) :
    (Odd n → Nat.card {H : Subgroup (DihedralGroup n) // Nat.card H = 2} = n) ∧
    (Even n → Nat.card {H : Subgroup (DihedralGroup n) // Nat.card H = 2} = n + 1) := by
  classical
  haveI : NeZero n := ⟨by omega⟩
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have hsub := card_orderPrime_eq_subgroup_count (DihedralGroup n) 2
  have ho2 := dihedral_order2_count n hn
  rw [show 2 - 1 = 1 by norm_num, one_mul] at hsub
  constructor
  · intro ho; have h1 := ho2.1 ho; omega
  · intro he; have h2 := ho2.2 he; omega

lemma q8_square_count : Nat.card {x : QuaternionGroup 2 // x ^ 2 = 1} = 2 := by
  rw [Nat.card_eq_fintype_card]; decide
lemma q8_order2_count : Nat.card {x : QuaternionGroup 2 // orderOf x = 2} = 1 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have hrel := card_pow_prime_eq_one_add_order (QuaternionGroup 2) 2
  have hs := q8_square_count
  omega
lemma q8_subgroup_order2_count :
    Nat.card {H : Subgroup (QuaternionGroup 2) // Nat.card H = 2} = 1 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have hsub := card_orderPrime_eq_subgroup_count (QuaternionGroup 2) 2
  rw [show 2 - 1 = 1 by norm_num, one_mul] at hsub
  have h2 := q8_order2_count
  omega
lemma q8_all_pow_four : ∀ x : QuaternionGroup 2, x ^ 4 = 1 := by
  decide
lemma q8_order4_count : Nat.card {x : QuaternionGroup 2 // orderOf x = 4} = 6 := by
  classical
  have hcard := q8_square_count
  have hcomp := Fintype.card_subtype_compl (α := QuaternionGroup 2) (fun x => x ^ 2 = 1)
  rw [Nat.card_eq_fintype_card] at hcard
  have hQcard : Fintype.card (QuaternionGroup 2) = 8 := by
    rw [QuaternionGroup.card]
  rw [hQcard, hcard] at hcomp
  let e : {x : QuaternionGroup 2 // orderOf x = 4} ≃ {x : QuaternionGroup 2 // ¬ x ^ 2 = 1} :=
  { toFun := fun x => ⟨x.1, by
      intro hx2
      have hdvd : orderOf x.1 ∣ 2 := orderOf_dvd_of_pow_eq_one hx2
      rw [x.2] at hdvd
      norm_num at hdvd⟩
    invFun := fun x => ⟨x.1, by
      have hdvd : orderOf x.1 ∣ 2 ^ 2 := by
        simpa using orderOf_dvd_of_pow_eq_one (q8_all_pow_four x.1)
      rcases (Nat.dvd_prime_pow Nat.prime_two).mp hdvd with ⟨k, hk, hpow⟩
      interval_cases k
      · simp at hpow
        exact absurd (by rw [hpow]; rfl) x.2
      · have hx2 : x.1 ^ 2 = 1 := by simpa [hpow] using pow_orderOf_eq_one x.1
        exact absurd hx2 x.2
      · simpa using hpow⟩
    left_inv := fun x => by rfl
    right_inv := fun x => by rfl }
  rw [Nat.card_eq_fintype_card, Fintype.card_congr e, hcomp]

lemma s4_square_count : Nat.card {x : Equiv.Perm (Fin 4) // x ^ 2 = 1} = 10 := by
  rw [Nat.card_eq_fintype_card]; decide
lemma s4_cube_count : Nat.card {x : Equiv.Perm (Fin 4) // x ^ 3 = 1} = 9 := by
  rw [Nat.card_eq_fintype_card]; decide
lemma a4_cube_count : Nat.card {x : alternatingGroup (Fin 4) // x ^ 3 = 1} = 9 := by
  rw [Nat.card_eq_fintype_card]; decide
lemma s4_order2_count : Nat.card {x : Equiv.Perm (Fin 4) // orderOf x = 2} = 9 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have hrel := card_pow_prime_eq_one_add_order (Equiv.Perm (Fin 4)) 2
  have hs := s4_square_count
  omega
lemma s4_order3_count : Nat.card {x : Equiv.Perm (Fin 4) // orderOf x = 3} = 8 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hrel := card_pow_prime_eq_one_add_order (Equiv.Perm (Fin 4)) 3
  have hs := s4_cube_count
  omega
lemma s4_transposition_count :
    Nat.card {σ : Equiv.Perm (Fin 4) // σ.cycleType = ({2} : Multiset ℕ)} = 6 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Equiv.Perm.card_of_cycleType]
  norm_num
lemma s4_double_transposition_count :
    Nat.card {σ : Equiv.Perm (Fin 4) // σ.cycleType = ({2, 2} : Multiset ℕ)} = 3 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Equiv.Perm.card_of_cycleType]
  norm_num
lemma s4_three_cycle_count :
    Nat.card {σ : Equiv.Perm (Fin 4) // σ.cycleType = ({3} : Multiset ℕ)} = 8 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Equiv.Perm.card_of_cycleType]
  norm_num
lemma a4_order3_count : Nat.card {x : alternatingGroup (Fin 4) // orderOf x = 3} = 8 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hrel := card_pow_prime_eq_one_add_order (alternatingGroup (Fin 4)) 3
  have hs := a4_cube_count
  omega
lemma s4_subgroup_order2_count :
    Nat.card {H : Subgroup (Equiv.Perm (Fin 4)) // Nat.card H = 2} = 9 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have hsub := card_orderPrime_eq_subgroup_count (Equiv.Perm (Fin 4)) 2
  rw [show 2 - 1 = 1 by norm_num, one_mul] at hsub
  have h2 := s4_order2_count
  omega
lemma s4_subgroup_order3_count :
    Nat.card {H : Subgroup (Equiv.Perm (Fin 4)) // Nat.card H = 3} = 4 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hsub := card_orderPrime_eq_subgroup_count (Equiv.Perm (Fin 4)) 3
  rw [show 3 - 1 = 2 by norm_num] at hsub
  have h3 := s4_order3_count
  omega
lemma a4_subgroup_order3_count :
    Nat.card {H : Subgroup (alternatingGroup (Fin 4)) // Nat.card H = 3} = 4 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hsub := card_orderPrime_eq_subgroup_count (alternatingGroup (Fin 4)) 3
  rw [show 3 - 1 = 2 by norm_num] at hsub
  have h3 := a4_order3_count
  omega

lemma q8_card : Nat.card (QuaternionGroup 2) = 8 := by
  rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
lemma q8_isPGroup_two : IsPGroup 2 (QuaternionGroup 2) := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  rw [IsPGroup.iff_card]
  exact ⟨3, by rw [q8_card]; norm_num⟩
lemma q8_not_isPGroup_other {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ¬ IsPGroup p (QuaternionGroup 2) := by
  intro h
  have : Fact p.Prime := ⟨hp⟩
  rw [IsPGroup.iff_card] at h
  obtain ⟨k, hk⟩ := h
  rw [q8_card] at hk
  have hoddk : Odd (p ^ k) := (hp.odd_of_ne_two hp2).pow
  rw [← hk] at hoddk
  rcases hoddk with ⟨r, hr⟩
  omega
lemma dihedral_not_isPGroup_other (n : ℕ) (hn : 3 ≤ n) {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) : ¬ IsPGroup p (DihedralGroup n) := by
  haveI : NeZero n := ⟨by omega⟩
  intro h
  have : Fact p.Prime := ⟨hp⟩
  rw [IsPGroup.iff_card] at h
  obtain ⟨k, hk⟩ := h
  rw [DihedralGroup.nat_card] at hk
  have hoddk : Odd (p ^ k) := (hp.odd_of_ne_two hp2).pow
  rw [← hk] at hoddk
  rcases hoddk with ⟨r, hr⟩
  omega
lemma dihedral_isPGroup_two_iff (n : ℕ) (hn : 3 ≤ n) :
    IsPGroup 2 (DihedralGroup n) ↔ ∃ k : ℕ, n = 2 ^ k := by
  haveI : NeZero n := ⟨by omega⟩
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  rw [IsPGroup.iff_card]
  constructor
  · rintro ⟨m, hm⟩
    rw [DihedralGroup.nat_card] at hm
    cases m with
    | zero => norm_num at hm
    | succ m =>
        refine ⟨m, ?_⟩
        have hm' : 2 * n = 2 * 2 ^ m := by rw [hm, pow_succ]; ring
        exact Nat.mul_left_cancel (by norm_num) hm'
  · rintro ⟨k, rfl⟩
    refine ⟨k + 1, ?_⟩
    rw [DihedralGroup.nat_card, pow_succ]
    ring

lemma perm_fin4_card : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
  rw [Nat.card_eq_fintype_card]; decide
lemma alt_fin4_card : Nat.card (alternatingGroup (Fin 4)) = 12 := by
  rw [Nat.card_eq_fintype_card]; decide
lemma prime_eq_two_or_three_of_dvd_24 {p : ℕ} (hp : p.Prime) (hpdvd : p ∣ 24) :
    p = 2 ∨ p = 3 := by
  have h24 : (24 : ℕ) = 2 * 2 * 2 * 3 := by norm_num
  rw [h24] at hpdvd
  rcases hp.dvd_mul.mp hpdvd with h | h
  · rcases hp.dvd_mul.mp h with h | h
    · rcases hp.dvd_mul.mp h with h | h
      · left
        rcases (Nat.dvd_prime Nat.prime_two).mp h with h1 | h2
        · exact absurd h1 hp.ne_one
        · exact h2
      · left
        rcases (Nat.dvd_prime Nat.prime_two).mp h with h1 | h2
        · exact absurd h1 hp.ne_one
        · exact h2
    · left
      rcases (Nat.dvd_prime Nat.prime_two).mp h with h1 | h2
      · exact absurd h1 hp.ne_one
      · exact h2
  · right
    rcases (Nat.dvd_prime Nat.prime_three).mp h with h1 | h3
    · exact absurd h1 hp.ne_one
    · exact h3
lemma prime_eq_two_or_three_of_dvd_12 {p : ℕ} (hp : p.Prime) (hpdvd : p ∣ 12) :
    p = 2 ∨ p = 3 := by
  have h12 : (12 : ℕ) = 2 * 2 * 3 := by norm_num
  rw [h12] at hpdvd
  rcases hp.dvd_mul.mp hpdvd with h | h
  · rcases hp.dvd_mul.mp h with h | h
    · left
      rcases (Nat.dvd_prime Nat.prime_two).mp h with h1 | h2
      · exact absurd h1 hp.ne_one
      · exact h2
    · left
      rcases (Nat.dvd_prime Nat.prime_two).mp h with h1 | h2
      · exact absurd h1 hp.ne_one
      · exact h2
  · right
    rcases (Nat.dvd_prime Nat.prime_three).mp h with h1 | h3
    · exact absurd h1 hp.ne_one
    · exact h3
lemma not_isPGroup_perm_fin4 {p : ℕ} (hp : p.Prime) :
    ¬ IsPGroup p (Equiv.Perm (Fin 4)) := by
  intro h
  have : Fact p.Prime := ⟨hp⟩
  rw [IsPGroup.iff_card] at h
  obtain ⟨k, hk⟩ := h
  rw [perm_fin4_card] at hk
  have hkpos : k ≠ 0 := by rintro rfl; norm_num at hk
  have hpdvd : p ∣ 24 := by rw [hk]; exact dvd_pow_self p hkpos
  rcases prime_eq_two_or_three_of_dvd_24 hp hpdvd with rfl | rfl
  · have hklt : k < 5 := by
      by_contra hge
      have h5 : 5 ≤ k := by omega
      have hle : 2 ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h5
      norm_num at hle; omega
    interval_cases k <;> norm_num at hk
  · have hklt : k < 3 := by
      by_contra hge
      have h3 : 3 ≤ k := by omega
      have hle : 3 ^ 3 ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) h3
      norm_num at hle; omega
    interval_cases k <;> norm_num at hk
lemma not_isPGroup_alt_fin4 {p : ℕ} (hp : p.Prime) :
    ¬ IsPGroup p (alternatingGroup (Fin 4)) := by
  intro h
  have : Fact p.Prime := ⟨hp⟩
  rw [IsPGroup.iff_card] at h
  obtain ⟨k, hk⟩ := h
  rw [alt_fin4_card] at hk
  have hkpos : k ≠ 0 := by rintro rfl; norm_num at hk
  have hpdvd : p ∣ 12 := by rw [hk]; exact dvd_pow_self p hkpos
  rcases prime_eq_two_or_three_of_dvd_12 hp hpdvd with rfl | rfl
  · have hklt : k < 4 := by
      by_contra hge
      have h4 : 4 ≤ k := by omega
      have hle : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h4
      norm_num at hle; omega
    interval_cases k <;> norm_num at hk
  · have hklt : k < 3 := by
      by_contra hge
      have h3 : 3 ≤ k := by omega
      have hle : 3 ^ 3 ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) h3
      norm_num at hle; omega
    interval_cases k <;> norm_num at hk

theorem main :
    (∀ n : ℕ, 3 ≤ n →
      (Odd n → Nat.card {x : DihedralGroup n // x ^ 2 = 1} = n + 1) ∧
      (Even n → Nat.card {x : DihedralGroup n // x ^ 2 = 1} = n + 2) ∧
      (Odd n → Nat.card {x : DihedralGroup n // orderOf x = 2} = n) ∧
      (Even n → Nat.card {x : DihedralGroup n // orderOf x = 2} = n + 1) ∧
      (Odd n → Nat.card {H : Subgroup (DihedralGroup n) // Nat.card H = 2} = n) ∧
      (Even n → Nat.card {H : Subgroup (DihedralGroup n) // Nat.card H = 2} = n + 1) ∧
      (Odd n → 2 ∣ Nat.card {x : DihedralGroup n // x ^ 2 = 1}) ∧
      (Even n → 2 ∣ Nat.card {x : DihedralGroup n // x ^ 2 = 1}) ∧
      (Odd n → 2 ∣ (Nat.card {x : DihedralGroup n // orderOf x = 2} + 1)) ∧
      (Even n → 2 ∣ (Nat.card {x : DihedralGroup n // orderOf x = 2} + 1)) ∧
      (Odd n → 2 ∣ (Nat.card {H : Subgroup (DihedralGroup n) // Nat.card H = 2} - 1)) ∧
      (Even n → 2 ∣ (Nat.card {H : Subgroup (DihedralGroup n) // Nat.card H = 2} - 1)) ∧
      (IsPGroup 2 (DihedralGroup n) ↔ ∃ k : ℕ, n = 2 ^ k) ∧
      (∀ {p : ℕ}, p.Prime → p ≠ 2 → ¬ IsPGroup p (DihedralGroup n))) ∧
    (Nat.card {x : QuaternionGroup 2 // x ^ 2 = 1} = 2 ∧
      Nat.card {x : QuaternionGroup 2 // orderOf x = 2} = 1 ∧
      Nat.card {x : QuaternionGroup 2 // orderOf x = 4} = 6 ∧
      Nat.card {H : Subgroup (QuaternionGroup 2) // Nat.card H = 2} = 1 ∧
      2 ∣ Nat.card {x : QuaternionGroup 2 // x ^ 2 = 1} ∧
      2 ∣ (Nat.card {x : QuaternionGroup 2 // orderOf x = 2} + 1) ∧
      2 ∣ (Nat.card {H : Subgroup (QuaternionGroup 2) // Nat.card H = 2} - 1) ∧
      IsPGroup 2 (QuaternionGroup 2) ∧
      (∀ {p : ℕ}, p.Prime → p ≠ 2 → ¬ IsPGroup p (QuaternionGroup 2))) ∧
    (Nat.card {x : Equiv.Perm (Fin 4) // x ^ 2 = 1} = 10 ∧
      Nat.card {x : Equiv.Perm (Fin 4) // x ^ 3 = 1} = 9 ∧
      Nat.card {x : Equiv.Perm (Fin 4) // orderOf x = 2} = 9 ∧
      Nat.card {x : Equiv.Perm (Fin 4) // orderOf x = 3} = 8 ∧
      Nat.card {σ : Equiv.Perm (Fin 4) // σ.cycleType = ({2} : Multiset ℕ)} = 6 ∧
      Nat.card {σ : Equiv.Perm (Fin 4) // σ.cycleType = ({2, 2} : Multiset ℕ)} = 3 ∧
      Nat.card {σ : Equiv.Perm (Fin 4) // σ.cycleType = ({3} : Multiset ℕ)} = 8 ∧
      Nat.card {H : Subgroup (Equiv.Perm (Fin 4)) // Nat.card H = 2} = 9 ∧
      Nat.card {H : Subgroup (Equiv.Perm (Fin 4)) // Nat.card H = 3} = 4 ∧
      2 ∣ Nat.card {x : Equiv.Perm (Fin 4) // x ^ 2 = 1} ∧
      3 ∣ Nat.card {x : Equiv.Perm (Fin 4) // x ^ 3 = 1} ∧
      2 ∣ (Nat.card {x : Equiv.Perm (Fin 4) // orderOf x = 2} + 1) ∧
      3 ∣ (Nat.card {x : Equiv.Perm (Fin 4) // orderOf x = 3} + 1) ∧
      2 ∣ (Nat.card {H : Subgroup (Equiv.Perm (Fin 4)) // Nat.card H = 2} - 1) ∧
      3 ∣ (Nat.card {H : Subgroup (Equiv.Perm (Fin 4)) // Nat.card H = 3} - 1) ∧
      (∀ {p : ℕ}, p.Prime → ¬ IsPGroup p (Equiv.Perm (Fin 4)))) ∧
    (Nat.card {x : alternatingGroup (Fin 4) // x ^ 3 = 1} = 9 ∧
      Nat.card {x : alternatingGroup (Fin 4) // orderOf x = 3} = 8 ∧
      Nat.card {H : Subgroup (alternatingGroup (Fin 4)) // Nat.card H = 3} = 4 ∧
      3 ∣ Nat.card {x : alternatingGroup (Fin 4) // x ^ 3 = 1} ∧
      3 ∣ (Nat.card {x : alternatingGroup (Fin 4) // orderOf x = 3} + 1) ∧
      3 ∣ (Nat.card {H : Subgroup (alternatingGroup (Fin 4)) // Nat.card H = 3} - 1) ∧
      (∀ {p : ℕ}, p.Prime → ¬ IsPGroup p (alternatingGroup (Fin 4)))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn
    have hs := dihedral_square_count n hn
    have ho := dihedral_order2_count n hn
    have hsub := dihedral_subgroup_order2_count n hn
    refine ⟨hs.1, hs.2, ho.1, ho.2, hsub.1, hsub.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hodd
      rw [hs.1 hodd]
      rcases hodd with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩
    · intro heven
      rw [hs.2 heven]
      rcases heven with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩
    · intro hodd
      rw [ho.1 hodd]
      rcases hodd with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩
    · intro heven
      rw [ho.2 heven]
      rcases heven with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩
    · intro hodd
      rw [hsub.1 hodd]
      rcases hodd with ⟨k, hk⟩
      exact ⟨k, by omega⟩
    · intro heven
      rw [hsub.2 heven, Nat.add_sub_cancel]
      rcases heven with ⟨k, hk⟩
      exact ⟨k, by omega⟩
    · exact dihedral_isPGroup_two_iff n hn
    · intro p hp hp2
      exact dihedral_not_isPGroup_other n hn hp hp2
  · have h1 := q8_square_count
    have h2 := q8_order2_count
    have h4 := q8_order4_count
    have h3 := q8_subgroup_order2_count
    refine ⟨h1, h2, h4, h3, ?_, ?_, ?_, q8_isPGroup_two, ?_⟩
    · exact h1.symm ▸ (show 2 ∣ 2 by norm_num)
    · exact h2.symm ▸ (show 2 ∣ (1 + 1) by norm_num)
    · exact h3.symm ▸ (show 2 ∣ (1 - 1) by norm_num)
    · intro p hp hp2
      exact q8_not_isPGroup_other hp hp2
  · have h1 := s4_square_count
    have h2 := s4_cube_count
    have h3 := s4_order2_count
    have h4 := s4_order3_count
    have ht := s4_transposition_count
    have hd := s4_double_transposition_count
    have hc := s4_three_cycle_count
    have h5 := s4_subgroup_order2_count
    have h6 := s4_subgroup_order3_count
    refine ⟨h1, h2, h3, h4, ht, hd, hc, h5, h6, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact h1.symm ▸ (show 2 ∣ 10 by norm_num)
    · exact h2.symm ▸ (show 3 ∣ 9 by norm_num)
    · exact h3.symm ▸ (show 2 ∣ (9 + 1) by norm_num)
    · exact h4.symm ▸ (show 3 ∣ (8 + 1) by norm_num)
    · exact h5.symm ▸ (show 2 ∣ (9 - 1) by norm_num)
    · exact h6.symm ▸ (show 3 ∣ (4 - 1) by norm_num)
    · intro p hp
      exact not_isPGroup_perm_fin4 hp
  · have h1 := a4_cube_count
    have h2 := a4_order3_count
    have h3 := a4_subgroup_order3_count
    refine ⟨h1, h2, h3, ?_, ?_, ?_, ?_⟩
    · exact h1.symm ▸ (show 3 ∣ 9 by norm_num)
    · exact h2.symm ▸ (show 3 ∣ (8 + 1) by norm_num)
    · exact h3.symm ▸ (show 3 ∣ (4 - 1) by norm_num)
    · intro p hp
      exact not_isPGroup_alt_fin4 hp

end Arche.Lessons.EasyPieces.CountingInFourGroups
