import Mathlib

/-!
Certificates for witnesses of false claims in the technique atoms
(counting two ways, generators and relations, smallest objects, invariants).
-/

namespace Arche.Lessons.Sol.L8.B39

open DihedralGroup

/-! ### Sylow subgroups that share elements -/

/-- The three Sylow `2`-subgroups of `D_6`, as sets. -/
def syl6 (j : ZMod 6) : Finset (DihedralGroup 6) := {1, r 3, sr j, sr (j + 3)}

def sylSub (j : ZMod 6) : Subgroup (DihedralGroup 6) where
  carrier := {x | x ∈ syl6 j}
  one_mem' := by simp [syl6]
  mul_mem' := by
    intro a b ha hb
    have key : ∀ j : ZMod 6, ∀ a ∈ syl6 j, ∀ b ∈ syl6 j, a * b ∈ syl6 j := by decide
    exact key j a ha b hb
  inv_mem' := by
    intro a ha
    have key : ∀ j : ZMod 6, ∀ a ∈ syl6 j, a⁻¹ ∈ syl6 j := by decide
    exact key j a ha

instance (j : ZMod 6) : DecidablePred (· ∈ sylSub j) := fun x =>
  inferInstanceAs (Decidable (x ∈ syl6 j))

lemma card_sylSub (j : ZMod 6) : Nat.card (sylSub j) = 4 := by
  rw [Nat.card_eq_fintype_card]
  revert j
  decide

lemma card_order_two_sylSub (j : ZMod 6) :
    Nat.card {x : sylSub j // orderOf x = 2} = 3 := by
  have h : ∀ x : DihedralGroup 6, orderOf x = 2 ↔ (x ^ 2 = 1 ∧ x ≠ 1) := fun x => by
    rw [orderOf_eq_prime_iff]
  have e : {x : sylSub j // orderOf x = 2} ≃
      {x : DihedralGroup 6 // x ∈ syl6 j ∧ x ^ 2 = 1 ∧ x ≠ 1} :=
    { toFun := fun x => ⟨x.1.1, x.1.2, (h _).1 (by rw [Subgroup.orderOf_coe]; exact x.2)⟩
      invFun := fun y => ⟨⟨y.1, y.2.1⟩, by rw [← Subgroup.orderOf_coe]; exact (h _).2 y.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have key : ∀ j : ZMod 6, Fintype.card
      {x : DihedralGroup 6 // x ∈ syl6 j ∧ x ^ 2 = 1 ∧ x ≠ 1} = 3 := by decide
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  exact key j

lemma card_order_two_D6 : Nat.card {x : DihedralGroup 6 // orderOf x = 2} = 7 := by
  have h : ∀ x : DihedralGroup 6, orderOf x = 2 ↔ (x ^ 2 = 1 ∧ x ≠ 1) := fun x => by
    rw [orderOf_eq_prime_iff]
  rw [Nat.card_congr (Equiv.subtypeEquivRight h), Nat.card_eq_fintype_card]
  decide

lemma card_D6 : Nat.card (DihedralGroup 6) = 12 := by
  rw [DihedralGroup.nat_card]

lemma sylow_card_D6 (P : Sylow 2 (DihedralGroup 6)) : Nat.card P = 4 := by
  rw [P.card_eq_multiplicity, card_D6]
  have : Nat.factorization 12 2 = 2 := by
    rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
      Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 3)]
    simp
  rw [this]; norm_num

lemma sylow_D6_eq (P : Sylow 2 (DihedralGroup 6)) :
    ∃ j : ZMod 6, (j = 0 ∨ j = 1 ∨ j = 2) ∧ (P : Subgroup (DihedralGroup 6)) = sylSub j := by
  classical
  have hP : Nat.card (P : Subgroup (DihedralGroup 6)) = 4 := sylow_card_D6 P
  set S : Finset (DihedralGroup 6) := Finset.univ.filter (· ∈ (P : Subgroup (DihedralGroup 6))) with hS
  have hScard : S.card = 4 := by
    rw [← hP, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hpow : ∀ x ∈ S, x ^ 4 = 1 := by
    intro x hx
    have hx' : x ∈ (P : Subgroup (DihedralGroup 6)) := by simpa [hS] using hx
    have := pow_card_eq_one' (G := (P : Subgroup (DihedralGroup 6))) (x := ⟨x, hx'⟩)
    rw [hP] at this
    exact congrArg Subtype.val this
  have hrefl : ∃ i : ZMod 6, sr i ∈ S := by
    by_contra hc
    push_neg at hc
    have : S ⊆ {1, r 3} := by
      intro x hx
      cases x with
      | r k =>
        have key : ∀ k : ZMod 6, (r k : DihedralGroup 6) ^ 4 = 1 →
            (r k : DihedralGroup 6) ∈ ({1, r 3} : Finset (DihedralGroup 6)) := by decide
        exact key k (hpow _ hx)
      | sr k => exact absurd hx (hc k)
    have h1 := Finset.card_le_card this
    have h2 : ({1, r 3} : Finset (DihedralGroup 6)).card = 2 := by decide
    omega
  obtain ⟨i, hi⟩ := hrefl
  have hsecond : ∃ k : ZMod 6, sr k ∈ S ∧ k ≠ i := by
    by_contra hc
    push_neg at hc
    have : S ⊆ {1, r 3, sr i} := by
      intro x hx
      cases x with
      | r k =>
        have key : ∀ k : ZMod 6, (r k : DihedralGroup 6) ^ 4 = 1 →
            (r k : DihedralGroup 6) = 1 ∨ (r k : DihedralGroup 6) = r 3 := by decide
        rcases key k (hpow _ hx) with h | h <;> simp [h]
      | sr k => simp [hc k hx]
    have h1 := Finset.card_le_card this
    have h2 : ({1, r 3, sr i} : Finset (DihedralGroup 6)).card ≤ 3 := Finset.card_le_three
    omega
  obtain ⟨k, hk, hki⟩ := hsecond
  have hmem : ∀ x, x ∈ S ↔ x ∈ (P : Subgroup (DihedralGroup 6)) := by simp [hS]
  have hprod : sr i * sr k ∈ S :=
    (hmem _).2 (mul_mem ((hmem _).1 hi) ((hmem _).1 hk))
  have hk3 : k = i + 3 := by
    have h4 := hpow _ hprod
    have key : ∀ i k : ZMod 6, (sr i * sr k : DihedralGroup 6) ^ 4 = 1 → k ≠ i → k = i + 3 := by
      decide
    exact key i k h4 hki
  have hr3 : (r 3 : DihedralGroup 6) ∈ (P : Subgroup (DihedralGroup 6)) := by
    have key : ∀ i : ZMod 6, (sr i * sr (i + 3) : DihedralGroup 6) = r 3 := by decide
    have := (hmem _).1 hprod
    rwa [hk3, key] at this
  have hsub : syl6 i ⊆ S := by
    intro x hx
    simp only [syl6, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact (hmem _).2 (one_mem _)
    · exact (hmem _).2 hr3
    · exact hi
    · rwa [← hk3]
  have heq : syl6 i = S := by
    apply Finset.eq_of_subset_of_card_le hsub
    have key : ∀ i : ZMod 6, (syl6 i).card = 4 := by decide
    rw [hScard, key]
  have hPi : (P : Subgroup (DihedralGroup 6)) = sylSub i := by
    ext x
    rw [← hmem, ← heq]; rfl
  have key : ∀ i : ZMod 6, ∃ j : ZMod 6, (j = 0 ∨ j = 1 ∨ j = 2) ∧ syl6 i = syl6 j := by decide
  obtain ⟨j, hj, hij⟩ := key i
  refine ⟨j, hj, hPi.trans ?_⟩
  ext x
  change x ∈ syl6 i ↔ x ∈ syl6 j
  rw [hij]

lemma card_sylow_D6 : Nat.card (Sylow 2 (DihedralGroup 6)) = 3 := by
  have hf : ∀ j : ZMod 6, ∃ P : Sylow 2 (DihedralGroup 6), (P : Subgroup _) = sylSub j := by
    intro j
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    refine ⟨Sylow.ofCard (sylSub j) ?_, rfl⟩
    rw [card_sylSub, card_D6]
    have : Nat.factorization 12 2 = 2 := by
      rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
        Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two,
        Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 3)]
      simp
    rw [this]; norm_num
  choose f hf using hf
  let g : Fin 3 → Sylow 2 (DihedralGroup 6) := ![f 0, f 1, f 2]
  have hg : Function.Bijective g := by
    constructor
    · intro a b hab
      have h' : ∀ a : Fin 3, (g a : Subgroup _) = sylSub (![0, 1, 2] a) := by
        intro a; fin_cases a <;> exact hf _
      have h2 : sylSub (![0, 1, 2] a) = sylSub (![0, 1, 2] b) := by
        rw [← h', ← h', hab]
      have h3 : syl6 (![0, 1, 2] a) = syl6 (![0, 1, 2] b) := by
        ext x
        exact SetLike.ext_iff.1 h2 x
      have key : ∀ a b : Fin 3, syl6 (![0, 1, 2] a) = syl6 (![0, 1, 2] b) → a = b := by decide
      exact key a b h3
    · intro P
      obtain ⟨j, hj, h⟩ := sylow_D6_eq P
      rcases hj with rfl | rfl | rfl
      · exact ⟨0, Sylow.ext ((hf 0).trans h.symm)⟩
      · exact ⟨1, Sylow.ext ((hf 1).trans h.symm)⟩
      · exact ⟨2, Sylow.ext ((hf 2).trans h.symm)⟩
  rw [← Nat.card_congr (Equiv.ofBijective g hg), Nat.card_fin]

/-- The claimed formula, for one group, prime and Sylow subgroup. -/
def SylowCount (G : Type*) [Group G] (p : ℕ) : Prop :=
  ∀ P : Sylow p G, Nat.card {x : G // orderOf x = p} =
    Nat.card (Sylow p G) * Nat.card {x : P // orderOf x = p}

lemma sylowCount_pgroup {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact p.Prime]
    (hG : IsPGroup p G) : SylowCount G p := by
  intro P
  have htop : ∀ Q : Sylow p G, (Q : Subgroup G) = ⊤ := by
    intro Q
    have : IsPGroup p (⊤ : Subgroup G) := hG.of_equiv Subgroup.topEquiv.symm
    exact (Q.maximal_isPGroup.eq_of_ge this le_top).symm
  have h1 : Nat.card (Sylow p G) = 1 := by
    have : Subsingleton (Sylow p G) := ⟨fun a b => Sylow.ext (by rw [htop a, htop b])⟩
    exact Nat.card_of_subsingleton P
  rw [h1, one_mul]
  have hP : ∀ x : G, x ∈ (P : Subgroup G) := fun x => by rw [htop P]; trivial
  refine Nat.card_congr
    { toFun := fun x => ⟨⟨x.1, hP x.1⟩, ?_⟩
      invFun := fun y => ⟨y.1.1, ?_⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl }
  · rw [← Subgroup.orderOf_coe]; exact x.2
  · rw [Subgroup.orderOf_coe]; exact y.2

lemma sylowCount_once {G : Type*} [Group G] [Finite G] (p : ℕ) [hp : Fact p.Prime]
    (hd : p ∣ Nat.card G) (hd2 : ¬ p ^ 2 ∣ Nat.card G) : SylowCount G p := by
  classical
  intro P₀
  have hcard : ∀ Q : Sylow p G, Nat.card Q = p := by
    intro Q
    have h0 : Nat.card G ≠ 0 := Nat.card_pos.ne'
    have h1 : (Nat.card G).factorization p = 1 := by
      have a : 1 ≤ (Nat.card G).factorization p :=
        (hp.out.dvd_iff_one_le_factorization h0).1 hd
      have b : ¬ 2 ≤ (Nat.card G).factorization p := fun h =>
        hd2 ((hp.out.pow_dvd_iff_le_factorization h0).2 h)
      omega
    rw [Q.card_eq_multiplicity, h1, pow_one]
  have huniq : ∀ (x : G), orderOf x = p → ∀ Q : Sylow p G, x ∈ (Q : Subgroup G) →
      (Q : Subgroup G) = Subgroup.zpowers x := by
    intro x hx Q hQ
    symm
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 hQ)
    rw [Nat.card_zpowers, hx]
    exact (hcard Q).le
  have hex : ∀ (x : G), orderOf x = p → ∃ Q : Sylow p G, x ∈ (Q : Subgroup G) := by
    intro x hx
    have : IsPGroup p (Subgroup.zpowers x) :=
      IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hx, pow_one])
    obtain ⟨Q, hQ⟩ := this.exists_le_sylow
    exact ⟨Q, hQ (Subgroup.mem_zpowers x)⟩
  have hsame : ∀ Q : Sylow p G, Nat.card {x : Q // orderOf x = p} =
      Nat.card {x : P₀ // orderOf x = p} := by
    intro Q
    exact (Nat.card_congr ((Q.equiv P₀).toEquiv.subtypeEquiv
      (fun x => by rw [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulEquiv.orderOf_eq])))
  let f : (Σ Q : Sylow p G, {x : Q // orderOf x = p}) → {x : G // orderOf x = p} :=
    fun y => ⟨y.2.1.1, by rw [Subgroup.orderOf_coe]; exact y.2.2⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨Q, ⟨x, hxQ⟩, hx⟩ ⟨Q', ⟨y, hyQ⟩, hy⟩ h
      have hxy : x = y := congrArg Subtype.val h
      subst hxy
      have hx' : orderOf x = p :=
        (Subgroup.orderOf_coe (⟨x, hxQ⟩ : (Q : Subgroup G))).trans hx
      have hQQ : Q = Q' := Sylow.ext ((huniq x hx' Q hxQ).trans (huniq x hx' Q' hyQ).symm)
      subst hQQ
      rfl
    · rintro ⟨x, hx⟩
      obtain ⟨Q, hQ⟩ := hex x hx
      exact ⟨⟨Q, ⟨x, hQ⟩, by rw [Subgroup.orderOf_mk]; exact hx⟩, rfl⟩
  have := Fintype.ofFinite (Sylow p G)
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_sigma,
    Finset.sum_congr rfl (fun Q _ => hsame Q), Finset.sum_const, Finset.card_univ,
    Nat.card_eq_fintype_card (α := Sylow p G), smul_eq_mul]

/-- `tech.count-two-ways.false-sylows-share-no-elements.witness`: in `D_6` there are three
Sylow `2`-subgroups, each with three elements of order `2`, but seven elements of order `2`;
the claim is false; it holds for `p`-groups and when `p` divides the order once, so no group of
order below `12` is a witness. -/
theorem sylows_share_elements :
    (Nat.card (DihedralGroup 6) = 12 ∧ Nat.card (Sylow 2 (DihedralGroup 6)) = 3 ∧
      (∀ P : Sylow 2 (DihedralGroup 6), ∃ j : ZMod 6, (j = 0 ∨ j = 1 ∨ j = 2) ∧
        ((P : Subgroup (DihedralGroup 6)) : Set (DihedralGroup 6)) = {1, r 3, sr j, sr (j + 3)}) ∧
      (∀ P : Sylow 2 (DihedralGroup 6),
        Nat.card P = 4 ∧ Nat.card {x : P // orderOf x = 2} = 3 ∧ (r 3 : DihedralGroup 6) ∈ (P : Subgroup (DihedralGroup 6))) ∧
      (∀ i : ZMod 6, ∃! P : Sylow 2 (DihedralGroup 6), sr i ∈ (P : Subgroup _)) ∧
      Nat.card {x : DihedralGroup 6 // orderOf x = 2} = 7) ∧
    ¬ (∀ (G : Type) [Group G] [Finite G] (p : ℕ) [Fact p.Prime], p ∣ Nat.card G →
        SylowCount G p) ∧
    (∀ (G : Type*) [Group G] [Finite G] (p : ℕ) [Fact p.Prime], p ∣ Nat.card G →
      (¬ p ^ 2 ∣ Nat.card G ∨ IsPGroup p G) → SylowCount G p) ∧
    (∀ (G : Type*) [Group G] [Finite G] (p : ℕ) [Fact p.Prime], p ∣ Nat.card G →
      Nat.card G < 12 → SylowCount G p) := by
  have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hP : ∀ P : Sylow 2 (DihedralGroup 6),
      Nat.card P = 4 ∧ Nat.card {x : P // orderOf x = 2} = 3 ∧ (r 3 : DihedralGroup 6) ∈ (P : Subgroup (DihedralGroup 6)) := by
    intro P
    obtain ⟨j, -, h⟩ := sylow_D6_eq P
    refine ⟨sylow_card_D6 P, ?_, ?_⟩
    · change Nat.card {x : (P : Subgroup (DihedralGroup 6)) // orderOf x = 2} = 3
      rw [h]; exact card_order_two_sylSub j
    · rw [h]; change r 3 ∈ syl6 j; simp [syl6]
  refine ⟨⟨card_D6, card_sylow_D6, ?_, hP, ?_, card_order_two_D6⟩, ?_, ?_, ?_⟩
  · intro P
    obtain ⟨j, hj, h⟩ := sylow_D6_eq P
    refine ⟨j, hj, ?_⟩
    rw [h]
    ext x
    change x ∈ syl6 j ↔ _
    simp [syl6]
  · intro i
    have hf : ∀ j : ZMod 6, ∃ P : Sylow 2 (DihedralGroup 6), (P : Subgroup _) = sylSub j := by
      intro j
      have : IsPGroup 2 (sylSub j) := IsPGroup.of_card (n := 2) (by rw [card_sylSub]; norm_num)
      obtain ⟨Q, hQ⟩ := this.exists_le_sylow
      refine ⟨Q, (Subgroup.eq_of_le_of_card_ge hQ ?_).symm⟩
      rw [card_sylSub]; exact (sylow_card_D6 Q).le
    obtain ⟨P, hPi⟩ := hf i
    refine ⟨P, by change sr i ∈ (P : Subgroup (DihedralGroup 6)); rw [hPi]; change sr i ∈ syl6 i; simp [syl6], ?_⟩
    intro Q hQ
    obtain ⟨j, -, h⟩ := sylow_D6_eq Q
    rw [h] at hQ
    have key : ∀ i j : ZMod 6, sr i ∈ syl6 j → syl6 j = syl6 i := by decide
    apply Sylow.ext
    rw [h, hPi]
    ext x
    change x ∈ syl6 j ↔ x ∈ syl6 i
    rw [key i j hQ]
  · intro h
    obtain ⟨j, -, -⟩ := sylow_D6_eq default
    have := h (DihedralGroup 6) 2 (by rw [card_D6]; norm_num) default
    rw [card_order_two_D6, card_sylow_D6, (hP default).2.1] at this
    omega
  · intro G _ _ p _ hd h
    rcases h with h | h
    · exact sylowCount_once p hd h
    · exact sylowCount_pgroup p h
  · intro G _ _ p hp hd hlt
    by_cases h : p ^ 2 ∣ Nat.card G
    · apply sylowCount_pgroup p
      have h0 : 0 < Nat.card G := Nat.card_pos
      have hle := Nat.le_of_dvd h0 h
      have hp2 := hp.out.two_le
      have hp4 : p < 4 := by
        by_contra hc
        have : 4 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (by omega) 2
        omega
      have key : ∃ k, Nat.card G = p ^ k := by
        have : p = 2 ∨ p = 3 := by omega
        rcases this with rfl | rfl
        · have : Nat.card G = 2 ^ 2 ∨ Nat.card G = 2 ^ 3 := by
            norm_num at h ⊢; omega
          rcases this with e | e <;> exact ⟨_, e⟩
        · refine ⟨2, ?_⟩
          norm_num at h ⊢; omega
      obtain ⟨k, hk⟩ := key
      exact IsPGroup.of_card hk
    · exact sylowCount_once p hd h

/-! ### Two commuting involutions -/

abbrev V4 : Type := Multiplicative (ZMod 2 × ZMod 2)

def va : V4 := Multiplicative.ofAdd (1, 0)
def vb : V4 := Multiplicative.ofAdd (0, 1)

lemma va_order : orderOf va = 2 := orderOf_eq_prime (by decide) (by decide)
lemma vb_order : orderOf vb = 2 := orderOf_eq_prime (by decide) (by decide)
lemma vab_order : orderOf (va * vb) = 2 := orderOf_eq_prime (by decide) (by decide)
lemma va_ne_one : va ≠ 1 := by decide
lemma va_ne_vb : va ≠ vb := by decide
lemma va_ne_vab : va ≠ va * vb := by decide
lemma vb_ne_vab : vb ≠ va * vb := by decide
lemma V4_sq : ∀ x : V4, x * x = 1 := by decide

lemma two_gen {G : Type*} [Group G] (a b : G) (ha : a * a = 1) (hb : b * b = 1)
    (hab : a * b = b * a) (hgen : Subgroup.closure {a, b} = ⊤) (g : G) :
    g = 1 ∨ g = a ∨ g = b ∨ g = a * b := by
  have hg : g ∈ Subgroup.closure ({a, b} : Set G) := by rw [hgen]; trivial
  have ha' : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
  have hb' : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb
  have e1 : ∀ x : G, a * (a * x) = x := fun x => by rw [← mul_assoc, ha, one_mul]
  have e2 : ∀ x : G, b * (b * x) = x := fun x => by rw [← mul_assoc, hb, one_mul]
  have e3 : b * a = a * b := hab.symm
  have e4 : ∀ x : G, b * (a * x) = a * (b * x) := fun x => by
    rw [← mul_assoc, e3, mul_assoc]
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  | one => exact Or.inl rfl
  | mul x y _ _ hx hy =>
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      simp [mul_assoc, ha, hb, e1, e2, e3, e4]
  | inv x _ hx =>
    rcases hx with rfl | rfl | rfl | rfl
    · simp
    · simp [ha']
    · simp [hb']
    · simp [mul_inv_rev, ha', hb', e3]

lemma two_gen_iso {G : Type*} [Group G] (a b : G) (ha : a * a = 1) (hb : b * b = 1)
    (hab : a * b = b * a) (hgen : Subgroup.closure {a, b} = ⊤) (f : G →* V4)
    (hfa : f a = va) (hfb : f b = vb) : Function.Bijective f := by
  constructor
  · rw [injective_iff_map_eq_one]
    intro g hg
    rcases two_gen a b ha hb hab hgen g with rfl | rfl | rfl | rfl
    · rfl
    · rw [hfa] at hg; exact absurd hg (by decide)
    · rw [hfb] at hg; exact absurd hg (by decide)
    · rw [map_mul, hfa, hfb] at hg; exact absurd hg (by decide)
  · intro v
    have key : ∀ v : V4, v = 1 ∨ v = va ∨ v = vb ∨ v = va * vb := by decide
    rcases key v with rfl | rfl | rfl | rfl
    · exact ⟨1, map_one f⟩
    · exact ⟨a, hfa⟩
    · exact ⟨b, hfb⟩
    · exact ⟨a * b, by rw [map_mul, hfa, hfb]⟩

abbrev ga : FreeGroup (Fin 2) := FreeGroup.of 0
abbrev gb : FreeGroup (Fin 2) := FreeGroup.of 1

lemma closure_pres (R : Set (FreeGroup (Fin 2))) :
    Subgroup.closure {(PresentedGroup.of 0 : PresentedGroup R), PresentedGroup.of 1} = ⊤ := by
  rw [← PresentedGroup.closure_range_of R]
  congr 1
  ext x
  simp [Fin.exists_fin_two, eq_comm]

/-! ### Relations hold, map not injective -/

def R1 : Set (FreeGroup (Fin 2)) := {ga ^ 2, gb ^ 2, ga * gb * ga⁻¹ * gb⁻¹}

abbrev c2 : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1

def h1 : Fin 2 → Multiplicative (ZMod 2) := fun _ => c2

lemma h1_rel : ∀ x ∈ R1, FreeGroup.lift h1 x = 1 := by
  intro x hx
  simp only [R1, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl <;>
    simp only [map_pow, map_mul, map_inv, FreeGroup.lift_apply_of, h1] <;> decide

def v1 : Fin 2 → V4 := ![va, vb]

lemma v1_rel : ∀ x ∈ R1, FreeGroup.lift v1 x = 1 := by
  intro x hx
  simp only [R1, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl <;>
    simp only [map_pow, map_mul, map_inv, FreeGroup.lift_apply_of] <;> decide

lemma facts1 :
    let a : PresentedGroup R1 := PresentedGroup.of 0
    let b : PresentedGroup R1 := PresentedGroup.of 1
    a * a = 1 ∧ b * b = 1 ∧ a * b = b * a := by
  intro a b
  have r1 : PresentedGroup.mk R1 (ga ^ 2) = 1 := PresentedGroup.one_of_mem (by simp [R1])
  have r2 : PresentedGroup.mk R1 (gb ^ 2) = 1 := PresentedGroup.one_of_mem (by simp [R1])
  have r3 : PresentedGroup.mk R1 (ga * gb * ga⁻¹ * gb⁻¹) = 1 :=
    PresentedGroup.one_of_mem (by simp [R1])
  rw [map_pow, pow_two] at r1 r2
  simp only [map_mul, map_inv] at r3
  refine ⟨r1, r2, ?_⟩
  exact commutatorElement_eq_one_iff_mul_comm.1 r3

/-- `tech.define-on-generators-and-check-relations.false-relations-hold-so-the-map-is-injective.witness` -/
theorem relations_hold_not_injective :
    (∀ x ∈ R1, FreeGroup.lift h1 x = 1) ∧
    Nonempty (PresentedGroup R1 ≃* V4) ∧
    orderOf (PresentedGroup.of 0 : PresentedGroup R1) = 2 ∧
    orderOf (PresentedGroup.of 1 : PresentedGroup R1) = 2 ∧
    orderOf c2 = 2 ∧
    (∀ g : PresentedGroup R1, PresentedGroup.toGroup h1_rel g = 1 ↔
      g = 1 ∨ g = PresentedGroup.of 0 * PresentedGroup.of 1) ∧
    (PresentedGroup.of 0 * PresentedGroup.of 1 : PresentedGroup R1) ≠ 1 ∧
    ¬ (∀ (X : Type) (R : Set (FreeGroup X)) (H : Type) [Group H] (h : X → H)
        (hr : ∀ r ∈ R, FreeGroup.lift h r = 1),
        (∀ x, orderOf (h x) = orderOf (PresentedGroup.of (rels := R) x)) →
        Function.Injective (PresentedGroup.toGroup hr)) ∧
    (∀ (X : Type) (R : Set (FreeGroup X)) (H : Type) [Group H] (h : X → H)
        (hr : ∀ r ∈ R, FreeGroup.lift h r = 1),
        (∀ x, orderOf (h x) = orderOf (PresentedGroup.of (rels := R) x)) →
        Finite (PresentedGroup R) → Nat.card (PresentedGroup R) ≤ 3 →
        Function.Injective (PresentedGroup.toGroup hr)) := by
  obtain ⟨haa, hbb, hab⟩ := facts1
  have hbij : Function.Bijective (PresentedGroup.toGroup v1_rel) :=
    two_gen_iso _ _ haa hbb hab (closure_pres R1) _
      (PresentedGroup.toGroup.of v1_rel) (PresentedGroup.toGroup.of v1_rel)
  have hc : orderOf c2 = 2 := orderOf_eq_prime (by decide) (by decide)
  have hof : ∀ i : Fin 2, orderOf (PresentedGroup.of i : PresentedGroup R1) = 2 := by
    intro i
    rw [← orderOf_injective _ hbij.1, PresentedGroup.toGroup.of]
    apply orderOf_eq_prime <;> fin_cases i <;> decide
  have hne : (PresentedGroup.of 0 * PresentedGroup.of 1 : PresentedGroup R1) ≠ 1 := by
    intro h
    have := congrArg (PresentedGroup.toGroup v1_rel) h
    rw [map_mul, map_one, PresentedGroup.toGroup.of, PresentedGroup.toGroup.of] at this
    exact absurd this (by decide)
  have himg : PresentedGroup.toGroup h1_rel
      (PresentedGroup.of 0 * PresentedGroup.of 1 : PresentedGroup R1) = 1 := by
    rw [map_mul, PresentedGroup.toGroup.of, PresentedGroup.toGroup.of]
    unfold h1; decide
  refine ⟨h1_rel, ⟨MulEquiv.ofBijective _ hbij⟩, hof 0, hof 1, hc, ?_, hne, ?_, ?_⟩
  · intro g
    constructor
    · intro hg
      rcases two_gen _ _ haa hbb hab (closure_pres R1) g with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · rw [PresentedGroup.toGroup.of] at hg; unfold h1 at hg; exact absurd hg (by decide)
      · rw [PresentedGroup.toGroup.of] at hg; unfold h1 at hg; exact absurd hg (by decide)
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact map_one _
      · exact himg
  · intro h
    have := h (Fin 2) R1 (Multiplicative (ZMod 2)) h1 h1_rel
      (fun i => by rw [hof i]; exact hc)
    exact hne (this (by rw [himg, map_one]))
  · intro X R H _ h hr ho hfin hle
    rw [injective_iff_map_eq_one]
    intro g hg
    by_contra hg1
    have hpos : 0 < Nat.card (PresentedGroup R) := Nat.card_pos
    have hne1 : Nat.card (PresentedGroup R) ≠ 1 := by
      intro h1'
      have := (Nat.card_eq_one_iff_unique.1 h1').1
      exact hg1 (Subsingleton.elim _ _)
    have hprime : (Nat.card (PresentedGroup R)).Prime := by
      have : Nat.card (PresentedGroup R) = 2 ∨ Nat.card (PresentedGroup R) = 3 := by omega
      rcases this with h' | h' <;> rw [h'] <;> norm_num
    have : Fact (Nat.card (PresentedGroup R)).Prime := ⟨hprime⟩
    have hker : (PresentedGroup.toGroup hr).ker = ⊤ := by
      rcases (PresentedGroup.toGroup hr).ker.eq_bot_or_eq_top_of_prime_card with h' | h'
      · exact absurd ((Subgroup.eq_bot_iff_forall _).1 h' g hg) hg1
      · exact h'
    have hx1 : ∀ x : X, (PresentedGroup.of x : PresentedGroup R) = 1 := by
      intro x
      have hx : PresentedGroup.toGroup hr (PresentedGroup.of x) = 1 := by
        rw [← MonoidHom.mem_ker, hker]; trivial
      rw [PresentedGroup.toGroup.of] at hx
      have := ho x
      rw [hx, orderOf_one] at this
      exact orderOf_eq_one_iff.1 this.symm
    apply hg1
    have hg' : g ∈ Subgroup.closure (Set.range (PresentedGroup.of (rels := R))) := by
      rw [PresentedGroup.closure_range_of]; trivial
    have : Subgroup.closure (Set.range (PresentedGroup.of (rels := R))) = ⊥ := by
      rw [Subgroup.closure_eq_bot_iff]
      rintro y ⟨x, rfl⟩
      exact hx1 x
    rwa [this, Subgroup.mem_bot] at hg'

/-! ### Some relations are not enough -/

def s12 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
def c123 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
def dt : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
def t3 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2

def R2 : Set (FreeGroup (Fin 2)) := {ga ^ 2, gb ^ 3}

def toS3 : Fin 2 → Equiv.Perm (Fin 3) := ![s12, c123]
def toA4 : Fin 2 → alternatingGroup (Fin 4) :=
  ![⟨dt, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩,
    ⟨t3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩]

lemma toS3_rel : ∀ x ∈ R2, FreeGroup.lift toS3 x = 1 := by
  intro x hx
  simp only [R2, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl <;> simp only [map_pow, FreeGroup.lift_apply_of] <;> decide

lemma toA4_rel : ∀ x ∈ R2, FreeGroup.lift toA4 x = 1 := by
  intro x hx
  simp only [R2, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl <;> simp only [map_pow, FreeGroup.lift_apply_of] <;>
    apply Subtype.ext <;> decide

lemma z3_order : orderOf (Multiplicative.ofAdd (1 : ZMod 3)) = 3 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact orderOf_eq_prime (by decide) (by decide)

lemma S3_words (g : Equiv.Perm (Fin 3)) :
    g ∈ [1, s12, c123, c123 * c123, s12 * c123, s12 * c123 * c123] := by
  revert g; decide

lemma S3_gen : Subgroup.closure {s12, c123} = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have ha : s12 ∈ Subgroup.closure {s12, c123} := Subgroup.subset_closure (by simp)
  have hb : c123 ∈ Subgroup.closure {s12, c123} := Subgroup.subset_closure (by simp)
  have := S3_words g
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl
  · exact one_mem _
  · exact ha
  · exact hb
  · exact mul_mem hb hb
  · exact mul_mem ha hb
  · exact mul_mem (mul_mem ha hb) hb

/-- `tech.define-on-generators-and-check-relations.false-some-relations-are-enough.witness` -/
theorem some_relations_not_enough :
    (orderOf s12 = 2 ∧ orderOf c123 = 3 ∧ Subgroup.closure {s12, c123} = ⊤ ∧
      orderOf (s12 * c123) = 2 ∧
      (¬ ∃ f : Equiv.Perm (Fin 3) →* Multiplicative (ZMod 3),
        f s12 = Multiplicative.ofAdd 0 ∧ f c123 = Multiplicative.ofAdd 1) ∧
      (∀ f : Equiv.Perm (Fin 3) →* Multiplicative (ZMod 3), f = 1)) ∧
    (orderOf va = 2 ∧ orderOf vb = 2 ∧ Subgroup.closure {va, vb} = ⊤ ∧ va * vb = vb * va ∧
      orderOf (Equiv.swap (0 : Fin 3) 1) = 2 ∧ orderOf (Equiv.swap (0 : Fin 3) 2) = 2 ∧
      ¬ ∃ f : V4 →* Equiv.Perm (Fin 3), f va = Equiv.swap 0 1 ∧ f vb = Equiv.swap 0 2) ∧
    (∃ q : PresentedGroup R2 →* Equiv.Perm (Fin 3), Function.Surjective q ∧
      ¬ Function.Injective q ∧ q (PresentedGroup.of 0) = s12 ∧
      q (PresentedGroup.of 1) = c123) ∧
    (∃ p : PresentedGroup R2 →* alternatingGroup (Fin 4), Function.Surjective p ∧
      (p (PresentedGroup.of 0) : Equiv.Perm (Fin 4)) = dt ∧
      (p (PresentedGroup.of 1) : Equiv.Perm (Fin 4)) = t3 ∧
      orderOf (p (PresentedGroup.of 0) * p (PresentedGroup.of 1)) = 3) ∧
    ¬ (∀ (G : Type) [Group G] (a b : G), Subgroup.closure {a, b} = ⊤ →
        ∀ (H : Type) [Group H] (x y : H), orderOf x ∣ orderOf a → orderOf y ∣ orderOf b →
          ∃ f : G →* H, f a = x ∧ f b = y) := by
  have o1 : orderOf s12 = 2 := orderOf_eq_prime (by decide) (by decide)
  have o2 : orderOf c123 = 3 := by
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    exact orderOf_eq_prime (by decide) (by decide)
  have o3 : orderOf (s12 * c123) = 2 := orderOf_eq_prime (by decide) (by decide)
  have no : ¬ ∃ f : Equiv.Perm (Fin 3) →* Multiplicative (ZMod 3),
      f s12 = Multiplicative.ofAdd 0 ∧ f c123 = Multiplicative.ofAdd 1 := by
    rintro ⟨f, hx, hy⟩
    have h : f ((s12 * c123) ^ 2) = 1 := by
      rw [show (s12 * c123) ^ 2 = 1 by decide, map_one]
    rw [map_pow, map_mul, hx, hy] at h
    exact absurd h (by decide)
  have triv : ∀ f : Equiv.Perm (Fin 3) →* Multiplicative (ZMod 3), f = 1 := by
    intro f
    have key : ∀ z : Multiplicative (ZMod 3), z ^ 2 = 1 → z = 1 := by decide
    have key3 : ∀ z : Multiplicative (ZMod 3), z ^ 2 = 1 → z = 1 := key
    have ha : f s12 = 1 := key _ (by rw [← map_pow, show s12 ^ 2 = 1 by decide, map_one])
    have hab : f (s12 * c123) = 1 :=
      key _ (by rw [← map_pow, show (s12 * c123) ^ 2 = 1 by decide, map_one])
    have hb : f c123 = 1 := by rwa [map_mul, ha, one_mul] at hab
    apply MonoidHom.eq_of_eqOn_dense S3_gen
    rintro x (rfl | rfl)
    · simpa using ha
    · simpa using hb
  have hq : Function.Surjective (PresentedGroup.toGroup toS3_rel) := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← S3_gen, Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact ⟨PresentedGroup.of 0, PresentedGroup.toGroup.of _⟩
    · exact ⟨PresentedGroup.of 1, PresentedGroup.toGroup.of _⟩
  have hp : Function.Surjective (PresentedGroup.toGroup toA4_rel) := by
    intro g
    have words : ∀ g : alternatingGroup (Fin 4),
        g ∈ [1, toA4 0, toA4 1, toA4 1 * toA4 1, toA4 0 * toA4 1, toA4 1 * toA4 0,
          toA4 0 * toA4 1 * toA4 1, toA4 1 * toA4 1 * toA4 0, toA4 1 * toA4 0 * toA4 1,
          toA4 0 * toA4 1 * toA4 0, toA4 1 * toA4 0 * toA4 1 * toA4 1,
          toA4 1 * toA4 1 * toA4 0 * toA4 1] := by
      decide
    let x : PresentedGroup R2 := PresentedGroup.of 0
    let y : PresentedGroup R2 := PresentedGroup.of 1
    have : g ∈ [1, x, y, y * y, x * y, y * x, x * y * y, y * y * x, y * x * y,
        x * y * x, y * x * y * y, y * y * x * y].map (PresentedGroup.toGroup toA4_rel) := by
      simpa only [x, y, List.map_cons, List.map_nil, map_mul, map_one,
        PresentedGroup.toGroup.of] using words g
    obtain ⟨w, -, hw⟩ := List.mem_map.1 this
    exact ⟨w, hw⟩
  have o4 : orderOf (PresentedGroup.toGroup toA4_rel (PresentedGroup.of 0) *
      PresentedGroup.toGroup toA4_rel (PresentedGroup.of 1)) = 3 := by
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    rw [PresentedGroup.toGroup.of, PresentedGroup.toGroup.of]
    apply orderOf_eq_prime
    · apply Subtype.ext; decide
    · intro h
      have := congrArg Subtype.val h
      exact absurd this (by decide)
  have hni : ¬ Function.Injective (PresentedGroup.toGroup toS3_rel) := by
    intro hinj
    let e := MulEquiv.ofBijective _ (⟨hinj, hq⟩ : Function.Bijective (PresentedGroup.toGroup toS3_rel))
    have h : (PresentedGroup.of 0 * PresentedGroup.of 1 : PresentedGroup R2) ^ 2 = 1 := by
      apply hinj
      rw [map_pow, map_mul, map_one, PresentedGroup.toGroup.of, PresentedGroup.toGroup.of]
      decide
    have := congrArg (PresentedGroup.toGroup toA4_rel) h
    rw [map_pow, map_mul, map_one] at this
    have := orderOf_dvd_of_pow_eq_one this
    rw [o4] at this
    omega
  refine ⟨⟨o1, o2, S3_gen, o3, no, triv⟩, ?_, ⟨_, hq, hni, PresentedGroup.toGroup.of _,
    PresentedGroup.toGroup.of _⟩, ⟨_, hp, ?_, ?_, o4⟩, ?_⟩
  · refine ⟨orderOf_eq_prime (by decide) (by decide), orderOf_eq_prime (by decide) (by decide),
      ?_, by decide, orderOf_eq_prime (by decide) (by decide),
      orderOf_eq_prime (by decide) (by decide), ?_⟩
    · rw [eq_top_iff]
      intro v _
      have ha : va ∈ Subgroup.closure {va, vb} := Subgroup.subset_closure (by simp)
      have hb : vb ∈ Subgroup.closure {va, vb} := Subgroup.subset_closure (by simp)
      have key : ∀ v : V4, v = 1 ∨ v = va ∨ v = vb ∨ v = va * vb := by decide
      rcases key v with rfl | rfl | rfl | rfl
      exacts [one_mem _, ha, hb, mul_mem ha hb]
    · rintro ⟨f, hx, hy⟩
      have h : f (va * vb) = f (vb * va) := by rw [mul_comm]
      rw [map_mul, map_mul, hx, hy] at h
      exact absurd h (by decide)
  · rw [PresentedGroup.toGroup.of]; rfl
  · rw [PresentedGroup.toGroup.of]; rfl
  · intro h
    exact no (h _ s12 c123 S3_gen _ (Multiplicative.ofAdd 0) (Multiplicative.ofAdd 1)
      (by rw [show (Multiplicative.ofAdd (0 : ZMod 3)) = 1 from rfl, orderOf_one]; exact one_dvd _)
      (by
        rw [o2, z3_order]))

/-! ### No largest abelian normal subgroup -/

lemma order_six_largest {G : Type*} [Group G] [Finite G] (h6 : Nat.card G = 6)
    (hnc : ¬ ∀ a b : G, a * b = b * a) :
    ∃ A : Subgroup G, Nat.card A = 3 ∧ A.Normal ∧ IsMulCommutative A ∧
      ∀ N : Subgroup G, N.Normal → IsMulCommutative N → N ≤ A := by
  have h3 : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h2 : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := G) 3 (by rw [h6]; norm_num)
  set A := Subgroup.zpowers t with hA
  have hAc : Nat.card A = 3 := by rw [hA, Nat.card_zpowers, ht]
  have hAi : A.index = 2 := by
    have := A.card_mul_index
    rw [hAc, h6] at this; omega
  have hAn : A.Normal := Subgroup.normal_of_index_eq_two hAi
  refine ⟨A, hAc, hAn, inferInstance, ?_⟩
  intro N hN hNc
  by_contra hle
  have hdvd : Nat.card N ∣ 6 := h6 ▸ Subgroup.card_subgroup_dvd_card N
  have hN6 : Nat.card N ≠ 6 := by
    intro h
    have htop : N = ⊤ := Subgroup.eq_top_of_card_eq N (by rw [h, h6])
    apply hnc
    intro a b
    have ha : a ∈ N := by rw [htop]; trivial
    have hb : b ∈ N := by rw [htop]; trivial
    exact congrArg Subtype.val (mul_comm' (⟨a, ha⟩ : N) ⟨b, hb⟩)
  have hN3 : Nat.card N ≠ 3 := by
    intro h
    apply hle
    -- a subgroup of order 3 lies in a normal subgroup of index 2
    intro x hx
    have hx3 : x ^ 3 = 1 := by
      have := pow_card_eq_one' (G := N) (x := ⟨x, hx⟩)
      rw [h] at this
      exact congrArg Subtype.val this
    have hx2 : x ^ 2 ∈ A := Subgroup.sq_mem_of_index_two hAi x
    have : x = (x ^ 2)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ']; exact hx3
    rw [this]; exact inv_mem hx2
  have hN1 : Nat.card N ≠ 1 := by
    intro h
    apply hle
    rw [Subgroup.card_eq_one] at h
    rw [h]; exact bot_le
  have hN2 : Nat.card N = 2 := by
    have hle6 := Nat.le_of_dvd (by norm_num) hdvd
    have hpos : 0 < Nat.card N := Nat.card_pos
    interval_cases h : Nat.card N <;> omega
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := N) 2 (by rw [hN2])
  have hzo : orderOf (z : G) = 2 := by rw [Subgroup.orderOf_coe, hz]
  have hz1 : (z : G) ≠ 1 := by
    intro h; rw [h, orderOf_one] at hzo; omega
  have hcen : ∀ g : G, g * z = z * g := by
    intro g
    have hmem : g * z * g⁻¹ ∈ N := hN.conj_mem _ z.2 g
    have hne : g * z * g⁻¹ ≠ 1 := by
      rw [Ne, conj_eq_one_iff]; exact hz1
    have : (⟨g * z * g⁻¹, hmem⟩ : N) = z := by
      obtain ⟨y, -, huniq⟩ := (Nat.card_eq_two_iff' (1 : N)).1 hN2
      have a : (⟨g * z * g⁻¹, hmem⟩ : N) = y :=
        huniq _ (fun h => hne (congrArg Subtype.val h))
      have b : z = y := huniq _ (fun h => hz1 (congrArg Subtype.val h))
      rw [a, b]
    have := congrArg Subtype.val this
    simp only at this
    calc g * z = g * z * g⁻¹ * g := by group
      _ = z * g := by rw [this]
  have hcomm : Commute (z : G) t := (hcen t).symm
  have hzt : orderOf ((z : G) * t) = 6 := by
    rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hzo, ht]; decide), hzo, ht]
  have : IsCyclic G := isCyclic_of_orderOf_eq_card ((z : G) * t) (by rw [hzt, h6])
  exact hnc (fun a b => (IsCyclic.commGroup (α := G)).mul_comm a b)

lemma small_has_largest (G : Type*) [Group G] [Finite G] (hlt : Nat.card G < 8) :
    ∃ M : Subgroup G, M.Normal ∧ IsMulCommutative M ∧
      ∀ N : Subgroup G, N.Normal → IsMulCommutative N → N ≤ M := by
  by_cases hc : ∀ a b : G, a * b = b * a
  · exact ⟨⊤, inferInstance, ⟨⟨fun a b => Subtype.ext (hc a b)⟩⟩, fun N _ _ => le_top⟩
  have h6 : Nat.card G = 6 := by
    have hpos : 0 < Nat.card G := Nat.card_pos
    have cyc : ∀ p, p.Prime → Nat.card G ≠ p := by
      intro p hp h
      have : Fact p.Prime := ⟨hp⟩
      have := isCyclic_of_prime_card h
      exact hc (fun a b => (IsCyclic.commGroup (α := G)).mul_comm a b)
    have h1 : Nat.card G ≠ 1 := by
      intro h
      have := (Nat.card_eq_one_iff_unique.1 h).1
      exact hc (fun a b => Subsingleton.elim _ _)
    have h4 : Nat.card G ≠ 4 := by
      intro h
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact hc (fun a b => (IsPGroup.commGroupOfCardEqPrimeSq (p := 2)
        (by rw [h]; norm_num)).mul_comm a b)
    have h2 := cyc 2 Nat.prime_two
    have h3 := cyc 3 Nat.prime_three
    have h5 := cyc 5 Nat.prime_five
    have h7 := cyc 7 (by norm_num)
    omega
  obtain ⟨A, -, h1, h2, h3⟩ := order_six_largest h6 hc
  exact ⟨A, h1, h2, h3⟩

def rot4 : Subgroup (DihedralGroup 4) where
  carrier := {x | x = r 0 ∨ x = r 1 ∨ x = r 2 ∨ x = r 3}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro a b ha hb
    have key : ∀ a b : DihedralGroup 4, (a = r 0 ∨ a = r 1 ∨ a = r 2 ∨ a = r 3) →
        (b = r 0 ∨ b = r 1 ∨ b = r 2 ∨ b = r 3) →
        (a * b = r 0 ∨ a * b = r 1 ∨ a * b = r 2 ∨ a * b = r 3) := by decide
    exact key a b ha hb
  inv_mem' := by
    intro a ha
    have key : ∀ a : DihedralGroup 4, (a = r 0 ∨ a = r 1 ∨ a = r 2 ∨ a = r 3) →
        (a⁻¹ = r 0 ∨ a⁻¹ = r 1 ∨ a⁻¹ = r 2 ∨ a⁻¹ = r 3) := by decide
    exact key a ha

def kl (j : ZMod 4) : Finset (DihedralGroup 4) := {1, r 2, sr j, sr (j + 2)}

def klSub (j : ZMod 4) : Subgroup (DihedralGroup 4) where
  carrier := {x | x ∈ kl j}
  one_mem' := by simp [kl]
  mul_mem' := by
    intro a b ha hb
    have key : ∀ j : ZMod 4, ∀ a ∈ kl j, ∀ b ∈ kl j, a * b ∈ kl j := by decide
    exact key j a ha b hb
  inv_mem' := by
    intro a ha
    have key : ∀ j : ZMod 4, ∀ a ∈ kl j, a⁻¹ ∈ kl j := by decide
    exact key j a ha

instance : DecidablePred (· ∈ rot4) := fun x =>
  inferInstanceAs (Decidable (x = r 0 ∨ x = r 1 ∨ x = r 2 ∨ x = r 3))
instance (j : ZMod 4) : DecidablePred (· ∈ klSub j) := fun x =>
  inferInstanceAs (Decidable (x ∈ kl j))

lemma card4 (H : Subgroup (DihedralGroup 4)) [DecidablePred (· ∈ H)]
    (h : Fintype.card H = 4) : Nat.card H = 4 ∧ H.index = 2 ∧ H.Normal := by
  have hc : Nat.card H = 4 := by rw [Nat.card_eq_fintype_card, h]
  have hi : H.index = 2 := by
    have := H.card_mul_index
    rw [hc, DihedralGroup.nat_card] at this; omega
  exact ⟨hc, hi, Subgroup.normal_of_index_eq_two hi⟩

lemma comm_of (H : Subgroup (DihedralGroup 4))
    (h : ∀ a b : DihedralGroup 4, a ∈ H → b ∈ H → a * b = b * a) : IsMulCommutative H :=
  ⟨⟨fun a b => Subtype.ext (h a.1 b.1 a.2 b.2)⟩⟩

lemma D4_abelian_le (N : Subgroup (DihedralGroup 4)) (hN : N.Normal)
    (hc : IsMulCommutative N) : N ≤ rot4 ∨ N ≤ klSub 0 ∨ N ≤ klSub 1 := by
  have comm : ∀ x ∈ N, ∀ y ∈ N, x * y = y * x := fun x hx y hy =>
    congrArg Subtype.val (mul_comm' (⟨x, hx⟩ : N) ⟨y, hy⟩)
  by_cases h : ∀ k : ZMod 4, sr k ∉ N
  · left
    intro x hx
    cases x with
    | r k =>
      have key : ∀ k : ZMod 4, (r k : DihedralGroup 4) ∈ rot4 := by decide
      exact key k
    | sr k => exact absurd hx (h k)
  · push_neg at h
    obtain ⟨k, hk⟩ := h
    have hle : N ≤ klSub k := by
      intro x hx
      change x ∈ kl k
      have key : ∀ (k : ZMod 4) (x : DihedralGroup 4), sr k * x = x * sr k → x ∈ kl k := by decide
      exact key k x (comm _ hk _ hx)
    have key : ∀ k : ZMod 4, kl k = kl 0 ∨ kl k = kl 1 := by decide
    rcases key k with e | e
    · right; left; intro x hx
      change x ∈ kl 0; rw [← e]; exact hle hx
    · right; right; intro x hx
      change x ∈ kl 1; rw [← e]; exact hle hx

abbrev Q8 : Type := QuaternionGroup 2

open QuaternionGroup in
/-- `tech.define-the-smallest-such-object.false-largest-abelian-normal-subgroup.witness` -/
theorem no_largest_abelian_normal :
    ((∀ x : DihedralGroup 4, x ∈ rot4 ↔ x ∈ Subgroup.zpowers (r 1 : DihedralGroup 4)) ∧
      (∀ H ∈ [rot4, klSub 0, klSub 1],
        H.index = 2 ∧ H.Normal ∧ IsMulCommutative H ∧ Nat.card H = 4) ∧
      (∀ N : Subgroup (DihedralGroup 4), N.Normal → IsMulCommutative N →
        N ≤ rot4 ∨ N ≤ klSub 0 ∨ N ≤ klSub 1) ∧
      rot4 ⊔ klSub 0 = ⊤ ∧
      ¬ IsMulCommutative (⊤ : Subgroup (DihedralGroup 4))) ∧
    ((Subgroup.zpowers (a 1 : Q8)).Normal ∧ (Subgroup.zpowers (xa 0 : Q8)).Normal ∧
      IsMulCommutative (Subgroup.zpowers (a 1 : Q8)) ∧
      IsMulCommutative (Subgroup.zpowers (xa 0 : Q8)) ∧
      Nat.card Q8 = 8 ∧
      ¬ ∃ M : Subgroup Q8, IsMulCommutative M ∧ Subgroup.zpowers (a 1) ≤ M ∧
        Subgroup.zpowers (xa 0) ≤ M) ∧
    ¬ (∀ (G : Type) [Group G] [Finite G], ∃ M : Subgroup G, M.Normal ∧ IsMulCommutative M ∧
        ∀ N : Subgroup G, N.Normal → IsMulCommutative N → N ≤ M) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 8 →
      ∃ M : Subgroup G, M.Normal ∧ IsMulCommutative M ∧
        ∀ N : Subgroup G, N.Normal → IsMulCommutative N → N ≤ M) ∧
    (∀ N : Subgroup (Equiv.Perm (Fin 3)), (N.Normal ∧ IsMulCommutative N) ↔
      N = ⊥ ∨ N = alternatingGroup (Fin 3)) := by
  have c1 : Fintype.card rot4 = 4 := by decide
  have c2' : Fintype.card (klSub 0) = 4 := by decide
  have c3 : Fintype.card (klSub 1) = 4 := by decide
  have m1 : IsMulCommutative rot4 := comm_of _ (by
    intro a b ha hb
    have key : ∀ a ∈ rot4, ∀ b ∈ rot4, a * b = b * a := by decide
    exact key a ha b hb)
  have mk : ∀ j : ZMod 4, IsMulCommutative (klSub j) := fun j => comm_of _ (by
    intro a b ha hb
    have key : ∀ j : ZMod 4, ∀ a ∈ kl j, ∀ b ∈ kl j, a * b = b * a := by decide
    exact key j a ha b hb)
  have n1 := card4 rot4 c1
  have n2 := card4 (klSub 0) c2'
  have n3 := card4 (klSub 1) c3
  have hsup : rot4 ⊔ klSub 0 = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hs : (sr 0 : DihedralGroup 4) ∈ rot4 ⊔ klSub 0 :=
      Subgroup.mem_sup_right (show (sr 0 : DihedralGroup 4) ∈ kl 0 by decide)
    have hr : ∀ k : ZMod 4, (r k : DihedralGroup 4) ∈ rot4 ⊔ klSub 0 := fun k =>
      Subgroup.mem_sup_left (by revert k; decide)
    cases x with
    | r k => exact hr k
    | sr k =>
      have : (sr k : DihedralGroup 4) = sr 0 * r k := by rw [sr_mul_r, zero_add]
      rw [this]; exact mul_mem hs (hr k)
  have hnt : ¬ IsMulCommutative (⊤ : Subgroup (DihedralGroup 4)) := by
    intro h
    have := congrArg Subtype.val (mul_comm' (⟨r 1, trivial⟩ : (⊤ : Subgroup (DihedralGroup 4)))
      ⟨sr 0, trivial⟩)
    exact absurd this (by decide)
  have qn : ∀ g : Q8, (orderOf g = 4) → (Subgroup.zpowers g).Normal := by
    intro g hg
    apply Subgroup.normal_of_index_eq_two
    have := (Subgroup.zpowers g).card_mul_index
    rw [Nat.card_zpowers, hg, Nat.card_eq_fintype_card (α := Q8),
      QuaternionGroup.card] at this
    omega
  have q1 : orderOf (a 1 : Q8) = 4 := by
    rw [QuaternionGroup.orderOf_a_one]
  have q2 : orderOf (xa 0 : Q8) = 4 := QuaternionGroup.orderOf_xa 0
  refine ⟨⟨?_, ?_, D4_abelian_le, hsup, hnt⟩,
    ⟨qn _ q1, qn _ q2, inferInstance, inferInstance, ?_, ?_⟩, ?_, small_has_largest, ?_⟩
  · have hle : Subgroup.zpowers (r 1 : DihedralGroup 4) ≤ rot4 :=
      Subgroup.zpowers_le.2 (show (r 1 : DihedralGroup 4) ∈ rot4 by decide)
    have : Subgroup.zpowers (r 1 : DihedralGroup 4) = rot4 := by
      apply Subgroup.eq_of_le_of_card_ge hle
      rw [Nat.card_zpowers, DihedralGroup.orderOf_r_one, n1.1]
    intro x; rw [this]
  · intro H hH
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
    rcases hH with rfl | rfl | rfl
    · exact ⟨n1.2.1, n1.2.2, m1, n1.1⟩
    · exact ⟨n2.2.1, n2.2.2, mk 0, n2.1⟩
    · exact ⟨n3.2.1, n3.2.2, mk 1, n3.1⟩
  · rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  · rintro ⟨M, hM, h1, h2⟩
    have := congrArg Subtype.val (mul_comm' (⟨a 1, h1 (Subgroup.mem_zpowers _)⟩ : M)
      ⟨xa 0, h2 (Subgroup.mem_zpowers _)⟩)
    change (a 1 : Q8) * xa 0 = xa 0 * a 1 at this
    exact absurd this (by decide)
  · intro h
    obtain ⟨M, -, hM, hmax⟩ := h (DihedralGroup 4)
    have h1 := hmax rot4 n1.2.2 m1
    have h2 := hmax (klSub 0) n2.2.2 (mk 0)
    have : M = ⊤ := by
      rw [eq_top_iff, ← hsup]; exact sup_le h1 h2
    rw [this] at hM
    exact hnt hM
  · have h6 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
      rw [Nat.card_eq_fintype_card]; rfl
    have hnc : ¬ ∀ a b : Equiv.Perm (Fin 3), a * b = b * a := by
      intro h
      exact absurd (h (Equiv.swap 0 1) (Equiv.swap 0 2)) (by decide)
    obtain ⟨A, hAc, hAn, hAm, hA⟩ := order_six_largest h6 hnc
    have hAi : A.index = 2 := by
      have := A.card_mul_index
      rw [hAc, h6] at this; omega
    have hAalt : A = alternatingGroup (Fin 3) := Equiv.Perm.eq_alternatingGroup_of_index_eq_two hAi
    intro N
    constructor
    · rintro ⟨h1, h2⟩
      have hle := hA N h1 h2
      have hdvd := Subgroup.card_dvd_of_le hle
      rw [hAc] at hdvd
      rcases (Nat.dvd_prime Nat.prime_three).1 hdvd with h | h
      · exact Or.inl (Subgroup.card_eq_one.1 h)
      · refine Or.inr (hAalt ▸ Subgroup.eq_of_le_of_card_ge hle ?_)
        rw [hAc, h]
    · rintro (rfl | rfl)
      · exact ⟨inferInstance, inferInstance⟩
      · rw [← hAalt]; exact ⟨hAn, hAm⟩

/-! ### No smallest non-trivial normal subgroup -/

/-- `N` is a minimal non-trivial normal subgroup. -/
def MinNormal {G : Type*} [Group G] (N : Subgroup G) : Prop :=
  N.Normal ∧ N ≠ ⊥ ∧ ∀ K : Subgroup G, K.Normal → K ≠ ⊥ → K ≤ N → K = N

lemma minNormal_of_prime {G : Type*} [CommGroup G] (N : Subgroup G)
    (h : (Nat.card N).Prime) : MinNormal N := by
  have : Finite N := Nat.finite_of_card_ne_zero h.ne_zero
  refine ⟨inferInstance, ?_, ?_⟩
  · intro hb
    rw [hb, Subgroup.card_bot] at h
    exact Nat.not_prime_one h
  · intro K _ hK hle
    rcases (Nat.dvd_prime h).1 (Subgroup.card_dvd_of_le hle) with h1 | h1
    · exact absurd (Subgroup.card_eq_one.1 h1) hK
    · exact Subgroup.eq_of_le_of_card_ge hle h1.ge

lemma no_smallest_of_two {G : Type*} [Group G] (A B : Subgroup G) (hA : A.Normal)
    (hA0 : A ≠ ⊥) (hB : B.Normal) (hB0 : B ≠ ⊥) (hAB : A ⊓ B = ⊥) :
    ¬ ∃ M : Subgroup G, M.Normal ∧ M ≠ ⊥ ∧ ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → M ≤ N := by
  rintro ⟨M, -, hM, h⟩
  exact hM (le_bot_iff.1 (hAB ▸ le_inf (h A hA hA0) (h B hB hB0)))

/-- `tech.define-the-smallest-such-object.false-smallest-nontrivial-normal-subgroup.witness` -/
theorem no_smallest_nontrivial_normal :
    (Nat.card V4 = 4 ∧
      (∀ x ∈ [va, vb, va * vb],
        Nat.card (Subgroup.zpowers x) = 2 ∧ MinNormal (Subgroup.zpowers x)) ∧
      (Subgroup.zpowers va ⊓ Subgroup.zpowers vb = ⊥) ∧
      (Subgroup.zpowers va ⊓ Subgroup.zpowers (va * vb) = ⊥) ∧
      (Subgroup.zpowers vb ⊓ Subgroup.zpowers (va * vb) = ⊥)) ∧
    (∃ A B : Subgroup (Multiplicative (ZMod 6)), Nat.card A = 2 ∧ Nat.card B = 3 ∧
      MinNormal A ∧ MinNormal B ∧ A ⊓ B = ⊥) ∧
    ¬ (∀ (G : Type) [Group G], Nontrivial G →
        ∃ M : Subgroup G, M.Normal ∧ M ≠ ⊥ ∧ ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → M ≤ N) ∧
    (∀ (G : Type*) [Group G], (Nat.card G = 2 ∨ Nat.card G = 3) →
      (∀ N : Subgroup G, N.Normal → N ≠ ⊥ → N = ⊤) ∧
      ∃ M : Subgroup G, M.Normal ∧ M ≠ ⊥ ∧ ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → M ≤ N) := by
  have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have o : ∀ x ∈ [va, vb, va * vb], Nat.card (Subgroup.zpowers x) = 2 := by
    intro x hx
    rw [Nat.card_zpowers]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [va_order, vb_order, vab_order]
  have inter : ∀ x y : V4, Nat.card (Subgroup.zpowers x) = 2 → Nat.card (Subgroup.zpowers y) = 2 →
      x ≠ y → Subgroup.zpowers x ⊓ Subgroup.zpowers y = ⊥ := by
    intro x y hx hy hne
    have mx := minNormal_of_prime (Subgroup.zpowers x) (by rw [hx]; exact Nat.prime_two)
    have my := minNormal_of_prime (Subgroup.zpowers y) (by rw [hy]; exact Nat.prime_two)
    by_contra h
    have a := mx.2.2 _ inferInstance h inf_le_left
    have le : Subgroup.zpowers x ≤ Subgroup.zpowers y := a ▸ inf_le_right
    have e : Subgroup.zpowers x = Subgroup.zpowers y :=
      Subgroup.eq_of_le_of_card_ge le (by rw [hx, hy])
    have mem : x ∈ Subgroup.zpowers y := e ▸ Subgroup.mem_zpowers x
    have ox : orderOf x = 2 := by rwa [Nat.card_zpowers] at hx
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.1 mem
    have oy : orderOf y = 2 := by rwa [Nat.card_zpowers] at hy
    rw [← zpow_mod_orderOf, oy] at hz
    have : z % (2 : ℕ) = 0 ∨ z % (2 : ℕ) = 1 := by omega
    rcases this with h0 | h1
    · rw [h0, zpow_zero] at hz
      rw [← hz, orderOf_one] at ox; omega
    · rw [h1, zpow_one] at hz
      exact hne hz.symm
  have d1 := inter va vb (o _ (by simp)) (o _ (by simp)) va_ne_vb
  have d2 := inter va (va * vb) (o _ (by simp)) (o _ (by simp)) va_ne_vab
  have d3 := inter vb (va * vb) (o _ (by simp)) (o _ (by simp)) vb_ne_vab
  have mins : ∀ x ∈ [va, vb, va * vb],
      Nat.card (Subgroup.zpowers x) = 2 ∧ MinNormal (Subgroup.zpowers x) := fun x hx =>
    ⟨o x hx, minNormal_of_prime _ (by rw [o x hx]; exact Nat.prime_two)⟩
  refine ⟨⟨?_, mins, d1, d2, d3⟩, ?_, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card]; rfl
  · have a : Nat.card (Subgroup.zpowers (Multiplicative.ofAdd (3 : ZMod 6))) = 2 := by
      rw [Nat.card_zpowers]; exact orderOf_eq_prime (by decide) (by decide)
    have b : Nat.card (Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 6))) = 3 := by
      rw [Nat.card_zpowers]; exact orderOf_eq_prime (by decide) (by decide)
    refine ⟨_, _, a, b, minNormal_of_prime _ (by rw [a]; exact Nat.prime_two),
      minNormal_of_prime _ (by rw [b]; exact Nat.prime_three), ?_⟩
    apply Subgroup.card_eq_one.1
    have u := Subgroup.card_dvd_of_le (inf_le_left :
      Subgroup.zpowers (Multiplicative.ofAdd (3 : ZMod 6)) ⊓
        Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 6)) ≤ _)
    have v := Subgroup.card_dvd_of_le (inf_le_right :
      Subgroup.zpowers (Multiplicative.ofAdd (3 : ZMod 6)) ⊓
        Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 6)) ≤ _)
    rw [a] at u
    rw [b] at v
    exact Nat.dvd_one.1 (show _ ∣ Nat.gcd 2 3 from Nat.dvd_gcd u v)
  · intro h
    have nt : Nontrivial V4 := ⟨⟨va, 1, va_ne_one⟩⟩
    have A := (mins va (by simp)).2
    have B := (mins vb (by simp)).2
    exact no_smallest_of_two _ _ A.1 A.2.1 B.1 B.2.1 d1 (h V4 nt)
  · intro G _ hG
    have hp : (Nat.card G).Prime := by
      rcases hG with h | h <;> rw [h] <;> norm_num
    have : Fact (Nat.card G).Prime := ⟨hp⟩
    have all : ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → N = ⊤ := fun N _ hN =>
      (N.eq_bot_or_eq_top_of_prime_card).resolve_left hN
    refine ⟨all, ⊤, inferInstance, ?_, fun N h1 h2' => (all N h1 h2').symm.le⟩
    intro h
    have : Nat.card (⊤ : Subgroup G) = 1 := by rw [h, Subgroup.card_bot]
    rw [Subgroup.card_top] at this
    exact hp.one_lt.ne' this

/-! ### No smallest subgroup of finite index -/

/-- `tech.define-the-smallest-such-object.false-smallest-subgroup-of-finite-index.witness` -/
theorem no_smallest_finite_index :
    (∀ H : AddSubgroup ℤ, H.FiniteIndex ↔ ∃ m : ℕ, 1 ≤ m ∧ H = AddSubgroup.zmultiples (m : ℤ)) ∧
    (∀ m : ℕ, 1 ≤ m →
      (AddSubgroup.zmultiples ((2 * m : ℕ) : ℤ)).FiniteIndex ∧
      AddSubgroup.zmultiples ((2 * m : ℕ) : ℤ) ≤ AddSubgroup.zmultiples (m : ℤ) ∧
      (m : ℤ) ∈ AddSubgroup.zmultiples (m : ℤ) ∧
      (m : ℤ) ∉ AddSubgroup.zmultiples ((2 * m : ℕ) : ℤ)) ∧
    (sInf {H : AddSubgroup ℤ | H.FiniteIndex} = ⊥) ∧
    ¬ (⊥ : AddSubgroup ℤ).FiniteIndex ∧
    ¬ (∀ (G : Type) [Group G], ∃ M : Subgroup G, M.FiniteIndex ∧
        ∀ N : Subgroup G, N.FiniteIndex → M ≤ N) ∧
    (∀ (G : Type*) [Group G] [Finite G], ∃ M : Subgroup G, M.FiniteIndex ∧
        ∀ N : Subgroup G, N.FiniteIndex → M ≤ N) := by
  have fi : ∀ m : ℕ, 1 ≤ m → (AddSubgroup.zmultiples (m : ℤ)).FiniteIndex := by
    intro m hm
    constructor
    rw [Int.index_zmultiples, Int.natAbs_natCast]
    omega
  have classify : ∀ H : AddSubgroup ℤ,
      H.FiniteIndex ↔ ∃ m : ℕ, 1 ≤ m ∧ H = AddSubgroup.zmultiples (m : ℤ) := by
    intro H
    constructor
    · intro hH
      obtain ⟨g, hg⟩ := Int.subgroup_cyclic H
      have hg' : H = AddSubgroup.zmultiples (g : ℤ) := by
        apply le_antisymm
        · intro y hy
          obtain ⟨n, hn⟩ := hg ⟨y, hy⟩
          exact ⟨n, congrArg Subtype.val hn⟩
        · exact AddSubgroup.zmultiples_le.2 g.2
      have e : H = AddSubgroup.zmultiples ((g : ℤ).natAbs : ℤ) := by
        rw [Int.zmultiples_natAbs]; exact hg'
      refine ⟨(g : ℤ).natAbs, ?_, e⟩
      have := hH.index_ne_zero
      rw [e, Int.index_zmultiples, Int.natAbs_natCast] at this
      omega
    · rintro ⟨m, hm, rfl⟩
      exact fi m hm
  have notmem : ∀ z : ℤ, z ≠ 0 → ∀ k : ℤ, z.natAbs < k.natAbs →
      z ∉ AddSubgroup.zmultiples k := by
    intro z hz k hk h
    rw [Int.mem_zmultiples_iff] at h
    have := Int.natAbs_le_of_dvd_ne_zero h hz
    omega
  have inter : sInf {H : AddSubgroup ℤ | H.FiniteIndex} = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    rw [AddSubgroup.mem_bot]
    by_contra h0
    rw [AddSubgroup.mem_sInf] at hz
    have := hz _ (fi (z.natAbs + 1) (by omega))
    exact notmem z h0 _ (by rw [Int.natAbs_natCast]; omega) this
  have botinf : ¬ (⊥ : AddSubgroup ℤ).FiniteIndex := by
    intro h
    have := h.index_ne_zero
    rw [AddSubgroup.index_bot, Nat.card_eq_zero_of_infinite] at this
    exact this rfl
  refine ⟨classify, ?_, inter, botinf, ?_, ?_⟩
  · intro m hm
    refine ⟨fi _ (by omega), ?_, AddSubgroup.mem_zmultiples _, ?_⟩
    · rw [AddSubgroup.zmultiples_le, Int.mem_zmultiples_iff]
      exact ⟨2, by push_cast; ring⟩
    · exact notmem _ (by omega) _ (by rw [Int.natAbs_natCast, Int.natAbs_natCast]; omega)
  · intro h
    obtain ⟨M, hM, hmin⟩ := h (Multiplicative ℤ)
    have hM' : (Subgroup.toAddSubgroup' M).FiniteIndex := ⟨hM.index_ne_zero⟩
    apply botinf
    have : Subgroup.toAddSubgroup' M = ⊥ := by
      rw [eq_bot_iff, ← inter]
      apply le_sInf
      intro H hH
      have hH' : (AddSubgroup.toSubgroup H).FiniteIndex :=
        ⟨(show H.FiniteIndex from hH).index_ne_zero⟩
      intro x hx
      exact hmin (AddSubgroup.toSubgroup H) hH' (show Multiplicative.ofAdd x ∈ M from hx)
    rwa [this] at hM'
  · intro G _ _
    exact ⟨⊥, inferInstance, fun N _ => bot_le⟩

/-! ### A property of the description is not an invariant -/

open Equiv

def t12 : Perm (Fin 4) := swap 0 1
def t34 : Perm (Fin 4) := swap 2 3
def d1 : Perm (Fin 4) := swap 0 1 * swap 2 3
def d2 : Perm (Fin 4) := swap 0 2 * swap 1 3
def d3 : Perm (Fin 4) := swap 0 3 * swap 1 2

def VV : Subgroup (Perm (Fin 4)) where
  carrier := {x | x = 1 ∨ x = d1 ∨ x = d2 ∨ x = d3}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro a b ha hb
    have key : ∀ a ∈ [1, d1, d2, d3], ∀ b ∈ [1, d1, d2, d3], a * b ∈ [1, d1, d2, d3] := by
      decide
    simpa using key a (by simpa using ha) b (by simpa using hb)
  inv_mem' := by
    intro a ha
    have key : ∀ a ∈ [1, d1, d2, d3], a⁻¹ ∈ [1, d1, d2, d3] := by decide
    simpa using key a (by simpa using ha)

def WW : Subgroup (Perm (Fin 4)) where
  carrier := {x | x = 1 ∨ x = t12 ∨ x = t34 ∨ x = d1}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro a b ha hb
    have key : ∀ a ∈ [1, t12, t34, d1], ∀ b ∈ [1, t12, t34, d1], a * b ∈ [1, t12, t34, d1] := by
      decide
    simpa using key a (by simpa using ha) b (by simpa using hb)
  inv_mem' := by
    intro a ha
    have key : ∀ a ∈ [1, t12, t34, d1], a⁻¹ ∈ [1, t12, t34, d1] := by decide
    simpa using key a (by simpa using ha)

instance : DecidablePred (· ∈ VV) := fun x =>
  inferInstanceAs (Decidable (x = 1 ∨ x = d1 ∨ x = d2 ∨ x = d3))
instance : DecidablePred (· ∈ WW) := fun x =>
  inferInstanceAs (Decidable (x = 1 ∨ x = t12 ∨ x = t34 ∨ x = d1))

lemma klein_iso (H : Subgroup (Perm (Fin 4))) [DecidablePred (· ∈ H)]
    (hc : Fintype.card H = 4) (a b : Perm (Fin 4)) (ha : a ∈ H) (hb : b ∈ H)
    (haa : a * a = 1) (hbb : b * b = 1) (hab : a * b = b * a)
    (h1 : a ≠ 1) (h2 : b ≠ 1) (h3 : a ≠ b) : Nonempty (V4 ≃* H) := by
  let f : V4 → H := fun v =>
    ⟨a ^ (Multiplicative.toAdd v).1.val * b ^ (Multiplicative.toAdd v).2.val,
      mul_mem (pow_mem ha _) (pow_mem hb _)⟩
  have pa : ∀ i j : ZMod 2, a ^ (i + j).val = a ^ i.val * a ^ j.val := by
    intro i j
    rw [ZMod.val_add, ← pow_add]
    exact (pow_eq_pow_mod _ (by rw [pow_two, haa])).symm
  have pb : ∀ i j : ZMod 2, b ^ (i + j).val = b ^ i.val * b ^ j.val := by
    intro i j
    rw [ZMod.val_add, ← pow_add]
    exact (pow_eq_pow_mod _ (by rw [pow_two, hbb])).symm
  have hm : ∀ u v : V4, f (u * v) = f u * f v := by
    intro u v
    apply Subtype.ext
    change a ^ ((Multiplicative.toAdd u).1 + (Multiplicative.toAdd v).1).val *
        b ^ ((Multiplicative.toAdd u).2 + (Multiplicative.toAdd v).2).val =
      (a ^ (Multiplicative.toAdd u).1.val * b ^ (Multiplicative.toAdd u).2.val) *
        (a ^ (Multiplicative.toAdd v).1.val * b ^ (Multiplicative.toAdd v).2.val)
    rw [pa, pb]
    have c : Commute (a ^ (Multiplicative.toAdd v).1.val)
        (b ^ (Multiplicative.toAdd u).2.val) := Commute.pow_pow hab _ _
    exact c.mul_mul_mul_comm _ _
  let F : V4 →* H := MonoidHom.mk' f hm
  have inj : Function.Injective F := by
    rw [injective_iff_map_eq_one]
    intro v hv
    have key : ∀ v : V4, v = 1 ∨ v = va ∨ v = vb ∨ v = va * vb := by decide
    have fa : (F va).1 = a := by
      change a ^ 1 * b ^ 0 = a; simp
    have fb : (F vb).1 = b := by
      change a ^ 0 * b ^ 1 = b; simp
    rcases key v with rfl | rfl | rfl | rfl
    · rfl
    · exact absurd (fa.symm.trans (congrArg Subtype.val hv)) h1
    · exact absurd (fb.symm.trans (congrArg Subtype.val hv)) h2
    · have := congrArg Subtype.val hv
      rw [map_mul] at this
      change (F va).1 * (F vb).1 = 1 at this
      rw [fa, fb] at this
      exact absurd ((inv_eq_of_mul_eq_one_right haa).symm.trans
        (inv_eq_of_mul_eq_one_right this)) h3
  have hcard : Fintype.card V4 = Fintype.card H := by rw [hc]; rfl
  exact ⟨MulEquiv.ofBijective F ((Fintype.bijective_iff_injective_and_card F).2 ⟨inj, hcard⟩)⟩

lemma small_perm_conj (n : ℕ) (hn : n ≤ 3) (H K : Subgroup (Perm (Fin n)))
    (h : Nat.card H = Nat.card K) : ∃ g : Perm (Fin n), K = H.map (MulAut.conj g).toMonoidHom := by
  have refl : H = K → ∃ g : Perm (Fin n), K = H.map (MulAut.conj g).toMonoidHom := by
    intro e
    refine ⟨1, ?_⟩
    subst e
    ext x
    simp [Subgroup.mem_map]
  have bot : Nat.card H = 1 → H = K := by
    intro h1
    rw [Subgroup.card_eq_one.1 h1, Subgroup.card_eq_one.1 (h.symm.trans h1)]
  have top : Nat.card H = Nat.card (Perm (Fin n)) → H = K := by
    intro h1
    rw [Subgroup.eq_top_of_card_eq H h1, Subgroup.eq_top_of_card_eq K (h.symm.trans h1)]
  have hdvd := Subgroup.card_subgroup_dvd_card H
  have hG : Nat.card (Perm (Fin n)) = n.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  have hpos : 0 < Nat.card H := Nat.card_pos
  by_cases hn3 : n = 3
  swap
  · have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    apply refl
    have hf : Nat.card (Perm (Fin n)) = 1 ∨ Nat.card (Perm (Fin n)) = 2 := by
      rw [hG]; rcases this with rfl | rfl | rfl <;> simp [Nat.factorial]
    have : Nat.card H = 1 ∨ Nat.card H = Nat.card (Perm (Fin n)) := by
      rcases hf with hf | hf <;> rw [hf] at hdvd ⊢
      · exact Or.inl (Nat.dvd_one.1 hdvd)
      · exact (Nat.dvd_prime Nat.prime_two).1 hdvd
    rcases this with h1 | h1
    exacts [bot h1, top h1]
  subst hn3
  have h6 : Nat.card (Perm (Fin 3)) = 6 := by rw [hG]; rfl
  rw [h6] at hdvd
  have : Nat.card H = 1 ∨ Nat.card H = 2 ∨ Nat.card H = 3 ∨ Nat.card H = 6 := by
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    interval_cases hh : Nat.card H <;> omega
  rcases this with h1 | h2 | h3 | h6'
  · exact refl (bot h1)
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have gen : ∀ L : Subgroup (Perm (Fin 3)), Nat.card L = 2 →
        ∃ x : Perm (Fin 3), orderOf x = 2 ∧ L = Subgroup.zpowers x := by
      intro L hL
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := L) 2 (by rw [hL])
      have ox : orderOf (x : Perm (Fin 3)) = 2 := by rw [Subgroup.orderOf_coe, hx]
      refine ⟨x, ox, (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 x.2) ?_).symm⟩
      rw [hL, Nat.card_zpowers, ox]
    obtain ⟨x, ox, hx⟩ := gen H h2
    obtain ⟨y, oy, hy⟩ := gen K (h ▸ h2)
    have key : ∀ x y : Perm (Fin 3), x ^ 2 = 1 → x ≠ 1 → y ^ 2 = 1 → y ≠ 1 →
        ∃ g : Perm (Fin 3), g * x * g⁻¹ = y := by decide
    have o1 := (orderOf_eq_prime_iff.1 ox)
    have o2 := (orderOf_eq_prime_iff.1 oy)
    obtain ⟨g, hg⟩ := key x y o1.1 o1.2 o2.1 o2.2
    refine ⟨g, ?_⟩
    rw [hx, hy, MonoidHom.map_zpowers]
    congr 1
    exact hg.symm
  · have alt : ∀ L : Subgroup (Perm (Fin 3)), Nat.card L = 3 → L = alternatingGroup (Fin 3) := by
      intro L hL
      apply Equiv.Perm.eq_alternatingGroup_of_index_eq_two
      have := L.card_mul_index
      rw [hL, h6] at this; omega
    exact refl ((alt H h3).trans (alt K (h ▸ h3)).symm)
  · exact refl (top (h6'.trans h6.symm))

abbrev C42 : Type := Multiplicative (ZMod 4 × ZMod 2)
def n1 : C42 := Multiplicative.ofAdd (2, 0)
def n2 : C42 := Multiplicative.ofAdd (0, 1)

/-- reduction mod 2 in the first coordinate, keeping the second -/
def q1 : C42 →* V4 :=
  AddMonoidHom.toMultiplicative
    (AddMonoidHom.prodMap (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)).toAddMonoidHom
      (AddMonoidHom.id (ZMod 2)))

def q2 : C42 →* Multiplicative (ZMod 4) :=
  AddMonoidHom.toMultiplicative (AddMonoidHom.fst (ZMod 4) (ZMod 2))

lemma quot_iso {G Q : Type*} [Group G] [Group Q] (f : G →* Q) (hf : Function.Surjective f)
    (N : Subgroup G) [N.Normal] (h : f.ker = N) : Nonempty (G ⧸ N ≃* Q) := by
  subst h
  exact ⟨QuotientGroup.quotientKerEquivOfSurjective f hf⟩

lemma ker_q1 : q1.ker = Subgroup.zpowers n1 := by
  ext x
  rw [MonoidHom.mem_ker, Subgroup.mem_zpowers_iff]
  have key : ∀ x : C42, q1 x = 1 ↔ x = n1 ^ 0 ∨ x = n1 ^ 1 := by
    unfold q1 n1; decide
  rw [key]
  constructor
  · rintro (h | h)
    exacts [⟨0, by rw [h]; simp⟩, ⟨1, by rw [h]; simp⟩]
  · rintro ⟨k, rfl⟩
    have o : orderOf n1 = 2 := orderOf_eq_prime (by decide) (by decide)
    rw [← zpow_mod_orderOf, o]
    have : k % (2 : ℕ) = 0 ∨ k % (2 : ℕ) = 1 := by omega
    rcases this with h | h <;> rw [h]
    exacts [Or.inl (by simp), Or.inr (by simp)]

lemma ker_q2 : q2.ker = Subgroup.zpowers n2 := by
  ext x
  rw [MonoidHom.mem_ker, Subgroup.mem_zpowers_iff]
  have key : ∀ x : C42, q2 x = 1 ↔ x = n2 ^ 0 ∨ x = n2 ^ 1 := by
    unfold q2 n2; decide
  rw [key]
  constructor
  · rintro (h | h)
    exacts [⟨0, by rw [h]; simp⟩, ⟨1, by rw [h]; simp⟩]
  · rintro ⟨k, rfl⟩
    have o : orderOf n2 = 2 := orderOf_eq_prime (by decide) (by decide)
    rw [← zpow_mod_orderOf, o]
    have : k % (2 : ℕ) = 0 ∨ k % (2 : ℕ) = 1 := by omega
    rcases this with h | h <;> rw [h]
    exacts [Or.inl (by simp), Or.inr (by simp)]

lemma small_quotients (G : Type*) [Group G] [Finite G] (hlt : Nat.card G < 8)
    (M N : Subgroup G) [M.Normal] [N.Normal] (h : Nat.card M = Nat.card N) :
    Nonempty (G ⧸ M ≃* G ⧸ N) := by
  by_cases h1 : Nat.card M = 1
  · have a := Subgroup.card_eq_one.1 h1
    have b := Subgroup.card_eq_one.1 (h ▸ h1)
    exact ⟨QuotientGroup.quotientMulEquivOfEq (a.trans b.symm)⟩
  have eM := M.card_mul_index
  have eN := N.card_mul_index
  have hi : M.index = N.index := by
    rw [← h] at eN
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (eM.trans eN.symm)
  have hk : 2 ≤ Nat.card M := by
    have : 0 < Nat.card M := Nat.card_pos
    omega
  have hil : M.index < 4 := by
    have := Nat.mul_le_mul_right M.index hk
    omega
  have hip : 0 < M.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have cM : Nat.card (G ⧸ M) = M.index := rfl
  have cN : Nat.card (G ⧸ N) = M.index := hi.symm
  have : M.index = 1 ∨ M.index = 2 ∨ M.index = 3 := by omega
  rcases this with h1' | hp
  · have a := (Nat.card_eq_one_iff_unique.1 (cM.trans h1')).1
    have b := (Nat.card_eq_one_iff_unique.1 (cN.trans h1')).1
    exact ⟨{ toFun := fun _ => 1, invFun := fun _ => 1,
             left_inv := fun _ => Subsingleton.elim _ _,
             right_inv := fun _ => Subsingleton.elim _ _,
             map_mul' := fun _ _ => (mul_one _).symm }⟩
  · have pr : M.index.Prime := by
      rcases hp with h' | h' <;> rw [h'] <;> norm_num
    have : Fact M.index.Prime := ⟨pr⟩
    have := isCyclic_of_prime_card cM
    have := isCyclic_of_prime_card cN
    exact ⟨mulEquivOfCyclicCardEq (cM.trans cN.symm)⟩

/-- `tech.distinguish-by-an-invariant.false-a-property-of-the-description.witness` -/
theorem property_of_the_description :
    (Nat.card (Subgroup.zpowers t12) = 2 ∧ Nat.card (Subgroup.zpowers d1) = 2 ∧
      Nonempty (Subgroup.zpowers t12 ≃* Subgroup.zpowers d1) ∧
      t12.support.card = 2 ∧ d1.support.card = 4) ∧
    ((VV : Set (Perm (Fin 4))) = {1, d1, d2, d3} ∧ (WW : Set (Perm (Fin 4))) = {1, t12, t34, d1} ∧
      Nat.card VV = 4 ∧ Nat.card WW = 4 ∧
      (∀ x ∈ VV, x ≠ 1 → orderOf x = 2) ∧ (∀ x ∈ WW, x ≠ 1 → orderOf x = 2) ∧
      Nonempty (VV ≃* V4) ∧ Nonempty (WW ≃* V4) ∧
      (∀ i : Fin 4, ∃ g ∈ VV, g 0 = i) ∧ (∀ g ∈ WW, g 0 = 0 ∨ g 0 = 1) ∧
      VV.Normal ∧ ¬ WW.Normal) ∧
    ¬ (∀ (n : ℕ) (H K : Subgroup (Perm (Fin n))),
        (MulAction.IsPretransitive H (Fin n) ∧ ¬ MulAction.IsPretransitive K (Fin n)) →
        IsEmpty (H ≃* K)) ∧
    ¬ (∀ (n : ℕ) (H K : Subgroup (Perm (Fin n))),
        (∀ x ∈ H, ∀ y ∈ K, x ≠ 1 → y ≠ 1 → x.support.card ≠ y.support.card) →
        (∃ x ∈ H, x ≠ 1) → (∃ y ∈ K, y ≠ 1) → IsEmpty (H ≃* K)) ∧
    (∀ n ≤ 3, ∀ H K : Subgroup (Perm (Fin n)), Nat.card H = Nat.card K →
      ∃ g : Perm (Fin n), K = H.map (MulAut.conj g).toMonoidHom) ∧
    (Nat.card (Subgroup.zpowers n1) = 2 ∧ Nat.card (Subgroup.zpowers n2) = 2 ∧
      Nonempty (C42 ⧸ Subgroup.zpowers n1 ≃* V4) ∧
      Nonempty (C42 ⧸ Subgroup.zpowers n2 ≃* Multiplicative (ZMod 4)) ∧
      IsEmpty (V4 ≃* Multiplicative (ZMod 4))) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 8 →
      ∀ (M N : Subgroup G) [M.Normal] [N.Normal], Nat.card M = Nat.card N →
        Nonempty (G ⧸ M ≃* G ⧸ N)) := by
  have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have a : Nat.card (Subgroup.zpowers t12) = 2 := by
    rw [Nat.card_zpowers]; exact orderOf_eq_prime (by decide) (by decide)
  have b : Nat.card (Subgroup.zpowers d1) = 2 := by
    rw [Nat.card_zpowers]; exact orderOf_eq_prime (by decide) (by decide)
  have iso1 : Nonempty (Subgroup.zpowers t12 ≃* Subgroup.zpowers d1) :=
    ⟨mulEquivOfCyclicCardEq (a.trans b.symm)⟩
  have s1 : t12.support.card = 2 := by decide
  have s2 : d1.support.card = 4 := by decide
  have cV : Fintype.card VV = 4 := by decide
  have cW : Fintype.card WW = 4 := by decide
  have vV : Nonempty (V4 ≃* VV) := klein_iso VV cV d1 d2 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have vW : Nonempty (V4 ≃* WW) := klein_iso WW cW t12 t34 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have tV : ∀ i : Fin 4, ∃ g ∈ VV, g 0 = i := by decide
  have tW : ∀ g ∈ WW, g 0 = 0 ∨ g 0 = 1 := by decide
  have nV : VV.Normal := ⟨by
    intro x hx g
    have key : ∀ x ∈ VV, ∀ g : Perm (Fin 4), g * x * g⁻¹ ∈ VV := by decide
    exact key x hx g⟩
  have nW : ¬ WW.Normal := by
    intro h
    have := h.conj_mem t12 (by decide) (swap 1 2)
    exact absurd this (by decide)
  have VW : Nonempty (VV ≃* WW) := by
    obtain ⟨e⟩ := vV
    obtain ⟨f⟩ := vW
    exact ⟨e.symm.trans f⟩
  refine ⟨⟨a, b, iso1, s1, s2⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, tV, tW, nV, nW⟩, ?_, ?_,
    small_perm_conj, ?_, fun G _ _ h M N _ _ e => small_quotients G h M N e⟩
  · rfl
  · rfl
  · rw [Nat.card_eq_fintype_card, cV]
  · rw [Nat.card_eq_fintype_card, cW]
  · intro x hx h1
    have key : ∀ x ∈ VV, x ^ 2 = 1 := by decide
    exact orderOf_eq_prime (key x hx) h1
  · intro x hx h1
    have key : ∀ x ∈ WW, x ^ 2 = 1 := by decide
    exact orderOf_eq_prime (key x hx) h1
  · exact vV.map MulEquiv.symm
  · exact vW.map MulEquiv.symm
  · intro h
    have p : MulAction.IsPretransitive VV (Fin 4) := by
      constructor
      intro x y
      have key : ∀ x y : Fin 4, ∃ g ∈ VV, g x = y := by decide
      obtain ⟨g, hg, e⟩ := key x y
      exact ⟨⟨g, hg⟩, e⟩
    have np : ¬ MulAction.IsPretransitive WW (Fin 4) := by
      intro hp
      obtain ⟨g, hg⟩ := hp.exists_smul_eq (0 : Fin 4) 2
      have : g.1 0 = 2 := hg
      rcases tW g.1 g.2 with h' | h' <;> rw [h'] at this <;> exact absurd this (by decide)
    obtain ⟨e⟩ := VW
    exact (h 4 VV WW ⟨p, np⟩).false e
  · intro h
    have mem : ∀ (g x : Perm (Fin 4)), orderOf g = 2 → x ∈ Subgroup.zpowers g → x ≠ 1 → x = g := by
      intro g x og hx h1
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
      rw [← zpow_mod_orderOf, og] at h1 ⊢
      have : k % (2 : ℕ) = 0 ∨ k % (2 : ℕ) = 1 := by omega
      rcases this with h' | h' <;> rw [h'] at h1 ⊢
      · exact absurd (zpow_zero g) h1
      · exact zpow_one g
    obtain ⟨e⟩ := iso1
    refine (h 4 (Subgroup.zpowers t12) (Subgroup.zpowers d1) ?_
      ⟨t12, Subgroup.mem_zpowers _, by decide⟩ ⟨d1, Subgroup.mem_zpowers _, by decide⟩).false e
    intro x hx y hy h1 h1'
    rw [mem t12 x (by rwa [Nat.card_zpowers] at a) hx h1,
      mem d1 y (by rwa [Nat.card_zpowers] at b) hy h1', s1, s2]
    omega
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Nat.card_zpowers]; exact orderOf_eq_prime (by decide) (by decide)
    · rw [Nat.card_zpowers]; exact orderOf_eq_prime (by decide) (by decide)
    · have s : Function.Surjective q1 := by unfold Function.Surjective q1; decide
      exact quot_iso q1 s _ ker_q1
    · have s : Function.Surjective q2 := by unfold Function.Surjective q2; decide
      exact quot_iso q2 s _ ker_q2
    · constructor
      intro e
      have : Multiplicative.ofAdd (1 : ZMod 4) * Multiplicative.ofAdd 1 = 1 := by
        have h := congrArg e (V4_sq (e.symm (Multiplicative.ofAdd 1)))
        rwa [map_mul, map_one e, MulEquiv.apply_symm_apply] at h
      exact absurd this (by decide)

end Arche.Lessons.Sol.L8.B39
