import Mathlib

/-! Certificate of `x.grp.actions.cauchy.04.solution`. Written in River Pilot, set up with DeepSeek V4.1 Flash (the run does not record its model); read against the text by two Opus 5.6 sessions. -/

namespace Arche.Lessons.EasyPieces.ElementsOfOrderP

universe u

private lemma natCard_multiplicative (α : Type*) :
    Nat.card (Multiplicative α) = Nat.card α :=
  Nat.card_congr Multiplicative.toAdd

/-- If every element of a finite group satisfies `x ^ p = 1`, then every non-identity
element has order `p`, so there are `|G| - 1` elements of order `p`. -/
private lemma card_orderOf_eq_prime_of_forall_pow {G : Type u} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hpow : ∀ x : G, x ^ p = 1) :
    Nat.card {x : G // orderOf x = p} = Nat.card G - 1 := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  let e : {x : G // orderOf x = p} ≃ {x : G // x ≠ 1} :=
    { toFun := fun x => ⟨x.1, by
        intro h
        have hx := x.2
        rw [h, orderOf_one] at hx
        exact hp.ne_one hx.symm⟩
      invFun := fun x => ⟨x.1, orderOf_eq_prime (hpow x.1) x.2⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun x => Subtype.ext rfl }
  rw [Nat.card_congr e]
  haveI : Fintype G := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  rw [Fintype.card_subtype_compl (α := G) (fun x => x = 1)]
  simp

private lemma pow_eq_one_multiplicative_zmod (p : ℕ) (x : Multiplicative (ZMod p)) :
    x ^ p = 1 := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow]
  change p • x.toAdd = 0
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

private lemma pow_eq_one_multiplicative_zmod_prod (p : ℕ)
    (x : Multiplicative (ZMod p × ZMod p)) : x ^ p = 1 := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow]
  change p • x.toAdd = 0
  ext
  · change p • x.toAdd.1 = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  · change p • x.toAdd.2 = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

private lemma card_orderOf_eq_prime_multiplicative_zmod (p : ℕ) (hp : p.Prime) :
    Nat.card {x : Multiplicative (ZMod p) // orderOf x = p} = p - 1 := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  rw [card_orderOf_eq_prime_of_forall_pow hp (pow_eq_one_multiplicative_zmod p)]
  rw [natCard_multiplicative, Nat.card_zmod]

private lemma card_orderOf_eq_prime_multiplicative_zmod_prod (p : ℕ) (hp : p.Prime) :
    Nat.card {x : Multiplicative (ZMod p × ZMod p) // orderOf x = p} = p ^ 2 - 1 := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  rw [card_orderOf_eq_prime_of_forall_pow hp (pow_eq_one_multiplicative_zmod_prod p)]
  rw [natCard_multiplicative, Nat.card_prod, Nat.card_zmod, pow_two]

private lemma orderOf_eq_of_mem_subgroup_of_prime_card {G : Type u} [Group G]
    {H : Subgroup G} {p : ℕ} (hp : p.Prime) (hH : Nat.card H = p)
    {g : G} (hg : g ∈ H) (hne : g ≠ 1) : orderOf g = p := by
  have hdvd : orderOf g ∣ p := by
    have := Subgroup.orderOf_dvd_natCard H hg
    rwa [hH] at this
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | h2
  · exact absurd (orderOf_eq_one_iff.mp h1) hne
  · exact h2

private lemma card_orderOf_eq_mul_card_subgroups {G : Type u} [Group G] [Finite G]
    (p : ℕ) (hp : p.Prime) :
    Nat.card {x : G // orderOf x = p} =
      (p - 1) * Nat.card {H : Subgroup G // Nat.card H = p} := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fintype G := Fintype.ofFinite G
  let 𝒮 := {H : Subgroup G // Nat.card H = p}
  letI : Fintype (Subgroup G) :=
    Fintype.ofInjective (fun H : Subgroup G => Finset.univ.filter (fun x => x ∈ H))
      (by
        intro H K h
        apply Subgroup.ext
        intro x
        have := Finset.ext_iff.mp h x
        simpa using this)
  let F (H : 𝒮) := {g : G // g ∈ H.1 ∧ g ≠ 1}
  let T := {y : 𝒮 × G // y.2 ∈ y.1.1 ∧ y.2 ≠ 1}
  let e1 : {x : G // orderOf x = p} ≃ T :=
    { toFun := fun x =>
        ⟨(⟨Subgroup.zpowers x.1, by rw [Nat.card_zpowers, x.2]⟩, x.1),
          Subgroup.mem_zpowers x.1, by
            intro h
            have hx := x.2
            have h' : (x : G) = 1 := h
            rw [h', orderOf_one] at hx
            exact hp.ne_one hx.symm⟩
      invFun := fun y =>
        ⟨y.1.2, orderOf_eq_of_mem_subgroup_of_prime_card hp y.1.1.2 y.2.1 y.2.2⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun y => by
        apply Subtype.ext
        apply Prod.ext
        · apply Subtype.ext
          have hord : orderOf y.1.2 = p :=
            orderOf_eq_of_mem_subgroup_of_prime_card hp y.1.1.2 y.2.1 y.2.2
          apply Subgroup.eq_of_le_of_card_ge
          · exact Subgroup.zpowers_le.mpr y.2.1
          · rw [Nat.card_zpowers, hord, y.1.1.2]
        · rfl }
  let e2 : T ≃ Sigma F :=
    { toFun := fun y => ⟨y.1.1, ⟨y.1.2, y.2.1, y.2.2⟩⟩
      invFun := fun z => ⟨(z.1, z.2.1), z.2.2.1, z.2.2.2⟩
      left_inv := fun y => rfl
      right_inv := fun z => rfl }
  have hfiber : ∀ H : 𝒮, Nat.card (F H) = p - 1 := by
    intro H
    let eH : F H ≃ {x : H.1 // x ≠ 1} :=
      { toFun := fun y => ⟨⟨y.1, y.2.1⟩, by
          intro h
          exact y.2.2 (congrArg Subtype.val h)⟩
        invFun := fun x => ⟨x.1.1, x.1.2, by
          intro h
          exact x.2 (Subtype.ext h)⟩
        left_inv := fun y => Subtype.ext rfl
        right_inv := fun x => Subtype.ext rfl }
    have hcomp : Nat.card {x : H.1 // x ≠ 1} = Nat.card H.1 - 1 := by
      haveI : Fintype H.1 := Fintype.ofFinite H.1
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      rw [Fintype.card_subtype_compl (α := H.1) (fun x => x = 1)]
      simp
    rw [Nat.card_congr eH, hcomp, H.2]
  calc Nat.card {x : G // orderOf x = p}
      = Nat.card T := Nat.card_congr e1
    _ = Nat.card (Sigma F) := Nat.card_congr e2
    _ = ∑ H : 𝒮, Nat.card (F H) := Nat.card_sigma
    _ = ∑ _H : 𝒮, (p - 1) := by
        apply Finset.sum_congr rfl
        intro H _
        exact hfiber H
    _ = Fintype.card 𝒮 * (p - 1) := by simp
    _ = Nat.card 𝒮 * (p - 1) := by rw [Nat.card_eq_fintype_card]
    _ = (p - 1) * Nat.card 𝒮 := Nat.mul_comm _ _

private lemma orderOf_r_dihedral_four_eq_two_iff (i : ZMod 4) :
    orderOf (DihedralGroup.r i) = 2 ↔ i = 2 := by
  haveI : NeZero 4 := ⟨by norm_num⟩
  have hval2 : (2 : ZMod 4).val = 2 := by decide
  rw [DihedralGroup.orderOf_r]
  have hlt : i.val < 4 := ZMod.val_lt i
  constructor
  · intro h
    interval_cases h' : i.val
    · norm_num [h'] at h
    · norm_num [h'] at h
    · exact ZMod.val_injective 4 (h'.trans hval2.symm)
    · norm_num [h'] at h
  · intro hi
    rw [hi, hval2]
    norm_num

private lemma card_orderOf_eq_two_dihedralGroup_four :
    Nat.card {x : DihedralGroup 4 // orderOf x = 2} = 5 := by
  classical
  haveI : NeZero 4 := ⟨by norm_num⟩
  let e : {x : DihedralGroup 4 // orderOf x = 2} ≃ (PUnit ⊕ ZMod 4) :=
    { toFun := fun x =>
        match x.1 with
        | DihedralGroup.r i => Sum.inl ()
        | DihedralGroup.sr i => Sum.inr i
      invFun := fun y =>
        match y with
        | Sum.inl _ =>
            ⟨DihedralGroup.r 2, (orderOf_r_dihedral_four_eq_two_iff 2).mpr rfl⟩
        | Sum.inr i => ⟨DihedralGroup.sr i, DihedralGroup.orderOf_sr i⟩
      left_inv := by
        rintro ⟨x, hx⟩
        cases x with
        | r i =>
            have hi : i = 2 := (orderOf_r_dihedral_four_eq_two_iff i).mp hx
            subst hi
            apply Subtype.ext
            rfl
        | sr i =>
            apply Subtype.ext
            rfl
      right_inv := by
        rintro (⟨⟩ | i) <;> rfl }
  rw [Nat.card_congr e, Nat.card_sum, Nat.card_zmod]
  have hp : Nat.card PUnit = 1 := Nat.card_unique
  rw [hp]

private lemma orderOf_eq_two_dihedral_four_iff (x : DihedralGroup 4) :
    orderOf x = 2 ↔
      x = DihedralGroup.r 2 ∨ ∃ i : ZMod 4, x = DihedralGroup.sr i := by
  cases x with
  | r i =>
      constructor
      · intro h
        left
        have hi : i = 2 := (orderOf_r_dihedral_four_eq_two_iff i).mp h
        rw [hi]
      · intro h
        rcases h with h | ⟨j, hj⟩
        · rw [h]
          exact (orderOf_r_dihedral_four_eq_two_iff 2).mpr rfl
        · have hne : DihedralGroup.r i ≠ DihedralGroup.sr j := by simp
          exact absurd hj hne
  | sr i =>
      rw [DihedralGroup.orderOf_sr]
      simp

theorem main :
    -- (a) true: G has at least p - 1 elements of order p
    (∀ (G : Type u) [Group G] [Finite G] (p : ℕ), p.Prime → p ∣ Nat.card G →
      p - 1 ≤ Nat.card {x : G // orderOf x = p}) ∧
    -- (a) sharpness: C_p has exactly p - 1 elements of order p
    (∀ (p : ℕ), p.Prime →
      Nat.card {x : Multiplicative (ZMod p) // orderOf x = p} = p - 1) ∧
    -- (b) false: V4 with p = 2 has 3 elements of order 2, not 1
    (Nat.Prime 2 ∧ 2 ∣ Nat.card (Multiplicative (ZMod 2 × ZMod 2)) ∧
      Nat.card {x : Multiplicative (ZMod 2 × ZMod 2) // orderOf x = 2} = 3 ∧
      Nat.card {x : Multiplicative (ZMod 2 × ZMod 2) // orderOf x = 2} ≠ 2 - 1) ∧
    -- (b) false: C3 x C3 with p = 3 has 8 elements of order 3, not 2
    (Nat.Prime 3 ∧ 3 ∣ Nat.card (Multiplicative (ZMod 3 × ZMod 3)) ∧
      (∀ x : Multiplicative (ZMod 3 × ZMod 3), x ^ 3 = 1) ∧
      Nat.card {x : Multiplicative (ZMod 3 × ZMod 3) // orderOf x = 3} = 8 ∧
      Nat.card {x : Multiplicative (ZMod 3 × ZMod 3) // orderOf x = 3} ≠ 3 - 1) ∧
    -- (c) true: number of elements of order p is (p - 1) times the number of
    -- subgroups of order p, hence a multiple of p - 1
    (∀ (G : Type u) [Group G] [Finite G] (p : ℕ), p.Prime → p ∣ Nat.card G →
      Nat.card {x : G // orderOf x = p} =
          (p - 1) * Nat.card {H : Subgroup G // Nat.card H = p} ∧
        (p - 1) ∣ Nat.card {x : G // orderOf x = p}) ∧
    -- (d) false: D4 has order 8, its order-2 elements are r^2 and the four
    -- reflections, there are five subgroups of order 2, and 5 does not divide 8
    (Nat.Prime 2 ∧ 2 ∣ Nat.card (DihedralGroup 4) ∧
      Nat.card (DihedralGroup 4) = 8 ∧
      Nat.card {x : DihedralGroup 4 // orderOf x = 2} = 5 ∧
      (∀ x : DihedralGroup 4, orderOf x = 2 ↔
          x = DihedralGroup.r 2 ∨ ∃ i : ZMod 4, x = DihedralGroup.sr i) ∧
      Nat.card {H : Subgroup (DihedralGroup 4) // Nat.card H = 2} = 5 ∧
      ¬ (Nat.card {H : Subgroup (DihedralGroup 4) // Nat.card H = 2} ∣
          Nat.card (DihedralGroup 4)) ∧
      5 % 2 = 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G _ _ p hp hdvd
    haveI : Fact p.Prime := ⟨hp⟩
    obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := G) p hdvd
    let f : Fin (p - 1) → {x : G // orderOf x = p} := fun k =>
      ⟨a ^ (k.val + 1), by
        have hlt : k.val + 1 < p := by
          have := k.isLt
          have hp2 := hp.two_le
          omega
        have hnot : ¬ p ∣ (k.val + 1) := by
          intro hd
          have := Nat.le_of_dvd (Nat.succ_pos _) hd
          omega
        have hcop : (orderOf a).Coprime (k.val + 1) := by
          rw [ha]
          exact hp.coprime_iff_not_dvd.mpr hnot
        exact (hcop.orderOf_pow (y := a)).trans ha⟩
    have hf : Function.Injective f := by
      intro k l hkl
      have hpow : a ^ (k.val + 1) = a ^ (l.val + 1) := congrArg Subtype.val hkl
      have hk : k.val + 1 < orderOf a := by
        rw [ha]
        have := k.isLt
        have hp2 := hp.two_le
        omega
      have hl : l.val + 1 < orderOf a := by
        rw [ha]
        have := l.isLt
        have hp2 := hp.two_le
        omega
      have hexp : k.val + 1 = l.val + 1 :=
        pow_injOn_Iio_orderOf (x := a) hk hl hpow
      apply Fin.ext
      omega
    simpa using Nat.card_le_card_of_injective f hf
  · intro p hp
    exact card_orderOf_eq_prime_multiplicative_zmod p hp
  · have h2 := card_orderOf_eq_prime_multiplicative_zmod_prod 2 (by norm_num)
    have hcard : Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 := by
      rw [natCard_multiplicative, Nat.card_prod, Nat.card_zmod]
    refine ⟨by norm_num, ?_, ?_, ?_⟩
    · rw [hcard]; norm_num
    · rw [h2]; norm_num
    · rw [h2]; norm_num
  · have h3 := card_orderOf_eq_prime_multiplicative_zmod_prod 3 (by norm_num)
    have hcard : Nat.card (Multiplicative (ZMod 3 × ZMod 3)) = 9 := by
      rw [natCard_multiplicative, Nat.card_prod, Nat.card_zmod]
    have hpow : ∀ x : Multiplicative (ZMod 3 × ZMod 3), x ^ 3 = 1 :=
      pow_eq_one_multiplicative_zmod_prod 3
    refine ⟨by norm_num, ?_, hpow, ?_, ?_⟩
    · rw [hcard]; norm_num
    · rw [h3]; norm_num
    · rw [h3]; norm_num
  · intro G _ _ p hp hdvd
    constructor
    · exact card_orderOf_eq_mul_card_subgroups p hp
    · rw [card_orderOf_eq_mul_card_subgroups p hp]
      exact dvd_mul_right (p - 1) _
  · have h5 := card_orderOf_eq_two_dihedralGroup_four
    have hcard : Nat.card (DihedralGroup 4) = 8 := DihedralGroup.nat_card
    have hsub : Nat.card {H : Subgroup (DihedralGroup 4) // Nat.card H = 2} = 5 := by
      have heq := card_orderOf_eq_mul_card_subgroups (G := DihedralGroup 4) 2 (by norm_num)
      rw [h5] at heq
      have h1 : (2 : ℕ) - 1 = 1 := rfl
      rw [h1, one_mul] at heq
      exact heq.symm
    refine ⟨by norm_num, ?_, hcard, h5, ?_, hsub, ?_, by norm_num⟩
    · rw [hcard]; norm_num
    · exact orderOf_eq_two_dihedral_four_iff
    · rw [hsub, hcard]; norm_num

end Arche.Lessons.EasyPieces.ElementsOfOrderP
