import Mathlib

/-!
Certificates for worked solutions: coprime orders, cyclic groups by counting, exponents.
-/

namespace Arche.Lessons.Sol.L1.B48

open Equiv Subgroup

universe u

/-- x.grp.foundations.coprime-orders.15.solution -/
theorem disjoint_cycles_order :
    (∀ (α : Type*) [Fintype α] [DecidableEq α] (σ τ : Perm α) (k l : ℕ),
      σ.IsCycle → τ.IsCycle → σ.supportFinset.card = k → τ.supportFinset.card = l → σ.Disjoint τ →
        σ * τ = τ * σ ∧ zpowers σ ⊓ zpowers τ = ⊥ ∧ orderOf (σ * τ) = Nat.lcm k l) ∧
    (orderOf (c[0, 1, 2, 3] * c[4, 5] : Perm (Fin 6)) = 4) := by
  have main : ∀ (α : Type _) [Fintype α] [DecidableEq α] (σ τ : Perm α) (k l : ℕ),
      σ.IsCycle → τ.IsCycle → σ.supportFinset.card = k → τ.supportFinset.card = l → σ.Disjoint τ →
        σ * τ = τ * σ ∧ zpowers σ ⊓ zpowers τ = ⊥ ∧ orderOf (σ * τ) = Nat.lcm k l := by
    intro α _ _ σ τ k l hσ hτ hk hl hd
    refine ⟨hd.commute, ?_, ?_⟩
    · rw [eq_bot_iff]
      rintro z ⟨h1, h2⟩
      obtain ⟨i, rfl⟩ := mem_zpowers_iff.1 h1
      obtain ⟨j, hj⟩ := mem_zpowers_iff.1 h2
      rw [mem_bot]
      ext x
      rcases hd x with h | h
      · exact Perm.zpow_apply_eq_self_of_apply_eq_self h i
      · rw [← hj]; exact Perm.zpow_apply_eq_self_of_apply_eq_self h j
    · rw [hd.orderOf, hσ.orderOf, hτ.orderOf, hk, hl]
  refine ⟨main, ?_⟩
  have hd : (c[0, 1, 2, 3] : Perm (Fin 6)).Disjoint c[4, 5] := by
    unfold Perm.Disjoint; decide
  rw [hd.orderOf]
  have h1 : orderOf (c[0, 1, 2, 3] : Perm (Fin 6)) = 4 :=
    orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)
  have h2 : orderOf (c[4, 5] : Perm (Fin 6)) = 2 := orderOf_eq_prime (by decide) (by decide)
  rw [h1, h2]; rfl

/-- x.grp.foundations.coprime-orders.16.solution -/
theorem abelian_pq_cyclic :
    (∀ (G : Type*) [CommGroup G] (p q : ℕ), p.Prime → q.Prime → p ≠ q → Nat.card G = p * q →
      IsCyclic G ∧ ∃ a b : G, orderOf a = p ∧ orderOf b = q ∧ orderOf (a * b) = p * q) ∧
    (∀ (G : Type*) [CommGroup G] [Finite G] (r : ℕ), r.Prime → (∀ x : G, x ^ r = 1) →
      ∃ k, Nat.card G = r ^ k) ∧
    (Nat.card (Perm (Fin 3)) = 2 * 3 ∧ ¬ IsCyclic (Perm (Fin 3))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ p q hp hq hpq hG
    have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact (mul_pos hp.pos hq.pos).ne')
    have := Fact.mk hp
    have := Fact.mk hq
    obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := G) p (hG ▸ dvd_mul_right p q)
    obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' (G := G) q (hG ▸ dvd_mul_left q p)
    have hab : orderOf (a * b) = p * q := by
      rw [(Commute.all a b).orderOf_mul_eq_mul_orderOf_of_coprime, ha, hb]
      rw [ha, hb]; exact (Nat.coprime_primes hp hq).2 hpq
    exact ⟨isCyclic_of_orderOf_eq_card (a * b) (by rw [hab, hG]), a, b, ha, hb, hab⟩
  · intro G _ _ r hr h
    have := Fact.mk hr
    exact IsPGroup.iff_card.1 (fun x => ⟨1, by rw [pow_one]; exact h x⟩)
  · rw [Nat.card_eq_fintype_card]; rfl
  · intro h
    let := IsCyclic.commGroup (α := Perm (Fin 3))
    have : (swap 0 1 : Perm (Fin 3)) * swap 0 2 = swap 0 2 * swap 0 1 := mul_comm _ _
    exact absurd this (by decide)

/-- Property (P) of the exercise. -/
def PropP (G : Type*) [Group G] : Prop :=
  ∀ a b : G, IsOfFinOrder a → IsOfFinOrder b → (orderOf a).Coprime (orderOf b) → Commute a b

lemma propP_of_pow {G : Type*} [Group G] (p k : ℕ) (hp : p.Prime) (h : ∀ x : G, x ^ p ^ k = 1) :
    PropP G := by
  intro a b _ _ hco
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hp).1 (orderOf_dvd_of_pow_eq_one (h a))
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).1 (orderOf_dvd_of_pow_eq_one (h b))
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [pow_zero, orderOf_eq_one_iff] at hi; rw [hi]; exact Commute.one_left b
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [pow_zero, orderOf_eq_one_iff] at hj; rw [hj]; exact Commute.one_right a
  rw [hi, hj] at hco
  have h1 : p ∣ Nat.gcd (p ^ i) (p ^ j) :=
    Nat.dvd_gcd (dvd_pow_self p hi0.ne') (dvd_pow_self p hj0.ne')
  rw [hco] at h1
  exact absurd (Nat.dvd_one.1 h1) hp.ne_one

/-- The translation `x ↦ x + c`. -/
def rho (n : ℕ) (c : ZMod n) : Perm (ZMod n) := Equiv.addRight c
/-- The reflection `x ↦ -x + c`. -/
def sig (n : ℕ) (c : ZMod n) : Perm (ZMod n) where
  toFun x := -x + c
  invFun x := -x + c
  left_inv x := by ring
  right_inv x := by ring

lemma rho_apply (n : ℕ) (c x : ZMod n) : rho n c x = x + c := rfl
lemma sig_apply (n : ℕ) (c x : ZMod n) : sig n c x = -x + c := rfl

/-- The group `D_n` of the exercise. -/
def Dn (n : ℕ) : Subgroup (Perm (ZMod n)) where
  carrier := {f | (∃ c, f = rho n c) ∨ (∃ c, f = sig n c)}
  one_mem' := Or.inl ⟨0, by ext x; simp [rho_apply]⟩
  mul_mem' := by
    rintro f g (⟨c, rfl⟩ | ⟨c, rfl⟩) (⟨d, rfl⟩ | ⟨d, rfl⟩)
    · exact Or.inl ⟨d + c, by ext x; simp [rho_apply, add_assoc]⟩
    · exact Or.inr ⟨d + c, by ext x; simp [rho_apply, sig_apply, add_assoc]⟩
    · exact Or.inr ⟨c - d, by ext x; simp [rho_apply, sig_apply]; ring⟩
    · exact Or.inl ⟨c - d, by ext x; simp [rho_apply, sig_apply]; ring⟩
  inv_mem' := by
    rintro f (⟨c, rfl⟩ | ⟨c, rfl⟩)
    · refine Or.inl ⟨-c, ?_⟩
      rw [inv_eq_iff_mul_eq_one]; ext x; simp [rho_apply]
    · refine Or.inr ⟨c, ?_⟩
      rw [inv_eq_iff_mul_eq_one]; ext x; simp [sig_apply]

lemma rho_pow (n : ℕ) (c : ZMod n) (k : ℕ) : rho n c ^ k = rho n (k • c) := by
  induction k with
  | zero => ext x; simp [rho_apply]
  | succ k ih =>
    rw [pow_succ, ih]; ext x
    simp [rho_apply]; ring

lemma rho_eq_one (n : ℕ) (c : ZMod n) : rho n c = 1 ↔ c = 0 := by
  constructor
  · intro h
    have := Equiv.ext_iff.1 h 0
    simpa [rho_apply] using this
  · rintro rfl; ext x; simp [rho_apply]

lemma orderOf_rho_add (n : ℕ) (c : ZMod n) : orderOf (rho n c) = addOrderOf c := by
  rw [← orderOf_ofAdd_eq_addOrderOf]
  refine orderOf_eq_orderOf_iff.2 fun k => ?_
  rw [rho_pow, rho_eq_one, ← ofAdd_nsmul, ofAdd_eq_one]

lemma orderOf_rho (n : ℕ) [NeZero n] (c : ZMod n) : orderOf (rho n c) = n / n.gcd c.val := by
  rw [orderOf_rho_add]
  conv_lhs => rw [← ZMod.natCast_zmod_val c]
  rw [ZMod.addOrderOf_coe _ (NeZero.ne n)]

lemma two_ne_zero_zmod (n : ℕ) (hn : 3 ≤ n) : (2 : ZMod n) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod n) = 0 := by exact_mod_cast h
  have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 n).1 h')
  omega

lemma sig_sq (n : ℕ) (c : ZMod n) : sig n c ^ 2 = 1 := by
  ext x; simp [pow_two, sig_apply]

lemma sig_ne_one (n : ℕ) (hn : 3 ≤ n) (c : ZMod n) : sig n c ≠ 1 := by
  intro h
  have h0 := Equiv.ext_iff.1 h 0
  have h1 := Equiv.ext_iff.1 h 1
  simp [sig_apply] at h0 h1
  rw [h0, add_zero] at h1
  exact two_ne_zero_zmod n hn (by linear_combination -h1)

lemma orderOf_sig (n : ℕ) (hn : 3 ≤ n) (c : ZMod n) : orderOf (sig n c) = 2 :=
  orderOf_eq_prime (sig_sq n c) (sig_ne_one n hn c)

lemma sig_inv (n : ℕ) (c : ZMod n) : (sig n c)⁻¹ = sig n c := by
  rw [inv_eq_iff_mul_eq_one, ← pow_two, sig_sq]

lemma sig_conj (n : ℕ) (b c : ZMod n) : sig n c * rho n b * (sig n c)⁻¹ = rho n (-b) := by
  rw [sig_inv]; ext x; simp [sig_apply, rho_apply]; ring

lemma sig_comm (n : ℕ) (b c : ZMod n) : Commute (sig n c) (rho n b) ↔ 2 * b = 0 := by
  constructor
  · intro h
    have := Equiv.ext_iff.1 h.eq 0
    simp [sig_apply, rho_apply] at this
    linear_combination -this
  · intro h
    show _ * _ = _ * _
    ext x; simp [sig_apply, rho_apply]; linear_combination -h

lemma not_propP_Dn (n : ℕ) (hn : 3 ≤ n) (b : ZMod n) (hco : (addOrderOf b).Coprime 2)
    (hfin : 0 < addOrderOf b) (hb : 2 * b ≠ 0) : ¬ PropP (Dn n) := by
  intro h
  let r : Dn n := ⟨rho n b, Or.inl ⟨b, rfl⟩⟩
  let s : Dn n := ⟨sig n 0, Or.inr ⟨0, rfl⟩⟩
  have hr : orderOf r = addOrderOf b := by rw [← Subgroup.orderOf_coe, ← orderOf_rho_add]
  have hs : orderOf s = 2 := by rw [← Subgroup.orderOf_coe]; exact orderOf_sig n hn 0
  have hc := h s r (orderOf_pos_iff.1 (by rw [hs]; norm_num))
    (orderOf_pos_iff.1 (by rw [hr]; exact hfin)) (by rw [hs, hr]; exact hco.symm)
  exact hb ((sig_comm n b 0).1 (congrArg Subtype.val hc.eq))

lemma propP_Dn_two_pow (k : ℕ) (hn : 3 ≤ 2 ^ k) : PropP (Dn (2 ^ k)) := by
  have : NeZero (2 ^ k) := ⟨by positivity⟩
  refine propP_of_pow 2 k Nat.prime_two (fun x => ?_)
  apply orderOf_dvd_iff_pow_eq_one.1
  rw [← Subgroup.orderOf_coe]
  obtain ⟨f, hf⟩ := x
  rcases hf with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · show orderOf (rho _ c) ∣ _
    rw [orderOf_rho]; exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  · show orderOf (sig _ c) ∣ _
    rw [orderOf_sig _ hn]
    exact dvd_pow_self 2 (by rintro rfl; simp at hn)

lemma propP_Dn_iff (n : ℕ) (hn : 3 ≤ n) : PropP (Dn n) ↔ ∃ k, n = 2 ^ k := by
  have : NeZero n := ⟨by omega⟩
  constructor
  · intro h
    by_contra hk
    have : ∃ p, p.Prime ∧ p ∣ n ∧ p ≠ 2 := by
      by_contra h'
      push Not at h'
      exact hk ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (by omega) (fun {d} hd hdn => h' d hd hdn)⟩
    obtain ⟨p, hp, hpn, hp2⟩ := this
    have hdiv : n / p ∣ n := Nat.div_dvd_of_dvd hpn
    have hpos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hp.pos
    have hord : addOrderOf ((n / p : ℕ) : ZMod n) = p := by
      rw [ZMod.addOrderOf_coe _ (NeZero.ne n), Nat.gcd_eq_right hdiv,
        Nat.div_div_self hpn (by omega)]
    refine not_propP_Dn n hn ((n / p : ℕ) : ZMod n) ?_ ?_ ?_ h
    · rw [hord]; exact (Nat.coprime_primes hp Nat.prime_two).2 hp2
    · rw [hord]; exact hp.pos
    · intro h2
      have : p ∣ 2 := by
        rw [← hord]; apply addOrderOf_dvd_of_nsmul_eq_zero
        rw [two_nsmul, ← two_mul]; exact h2
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)
  · rintro ⟨k, rfl⟩; exact propP_Dn_two_pow k hn

lemma sylow_structure (G : Type*) [Group G] [Finite G] (h : PropP G) :
    Group.IsNilpotent G ∧
      Nonempty ((∀ p : (Nat.card G).primeFactors, ∀ P : Sylow p G, (P : Subgroup G)) ≃* G) := by
  have key : ∀ (p : ℕ) (_ : Fact p.Prime) (P : Sylow p G), (P : Subgroup G).Normal := by
    intro p _ P
    apply normalizer_eq_top_iff.1
    rw [← index_eq_one, Nat.eq_one_iff_not_exists_prime_dvd]
    intro q hq hdvd
    have := Fact.mk hq
    obtain ⟨Q⟩ : Nonempty (Sylow q G) := inferInstance
    have hQ : (Q : Subgroup G) ≤ normalizer ((P : Subgroup G) : Set G) := by
      by_cases hpq : p = q
      · subst hpq
        obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P Q
        have hidx : ¬ p ∣ (normalizer ((P : Subgroup G) : Set G)).index := fun h' =>
          P.not_dvd_index (h'.trans (index_dvd_of_le le_normalizer))
        exact absurd hdvd hidx
      · intro x hx
        refine centralizer_le_normalizer _ (mem_centralizer_iff.2 (fun y hy => ?_))
        obtain ⟨i, hi⟩ := IsPGroup.iff_orderOf.1 P.isPGroup ⟨y, hy⟩
        obtain ⟨j, hj⟩ := IsPGroup.iff_orderOf.1 Q.isPGroup ⟨x, hx⟩
        rw [orderOf_mk] at hi hj
        have hco : (orderOf y).Coprime (orderOf x) := by
          rw [hi, hj]
          exact Nat.Coprime.pow _ _ ((Nat.coprime_primes Fact.out hq).2 hpq)
        exact (h y x (isOfFinOrder_of_finite _) (isOfFinOrder_of_finite _) hco).eq
    exact Q.not_dvd_index (hdvd.trans (index_dvd_of_le hQ))
  have t := Group.isNilpotent_of_finite_tfae (G := G)
  exact ⟨(t.out 1 4).2 key, (t.out 4 5).1 key⟩

/-- x.grp.foundations.coprime-orders.19.solution -/
theorem coprime_orders_commute_survey :
    (∀ (G : Type*) [CommGroup G], PropP G) ∧
    ¬ PropP (Perm (Fin 3)) ∧ PropP (QuaternionGroup 2) ∧ ¬ PropP (alternatingGroup (Fin 4)) ∧
    (∀ (n : ℕ), 3 ≤ n → ∀ b c : ZMod n,
      orderOf (rho n c) = n / n.gcd c.val ∧ orderOf (sig n c) = 2 ∧
      sig n c * rho n b * (sig n c)⁻¹ = rho n (-b) ∧
      (Commute (sig n c) (rho n b) ↔ 2 * b = 0)) ∧
    (PropP (Dn 4) ∧ PropP (Dn 8) ∧ ¬ PropP (Dn 3) ∧ ¬ PropP (Dn 5) ∧ ¬ PropP (Dn 6) ∧
      ¬ PropP (Dn 7)) ∧
    (∀ n : ℕ, 3 ≤ n → (PropP (Dn n) ↔ ∃ k, n = 2 ^ k)) ∧
    (∀ (G : Type*) [Group G] (p k : ℕ), p.Prime → Nat.card G = p ^ k → PropP G) ∧
    (∀ (G H : Type*) [Group G] [Group H], PropP G → PropP H → PropP (G × H)) ∧
    (∀ (G : Type*) [Group G] [Finite G], PropP G → Group.IsNilpotent G ∧
      Nonempty ((∀ p : (Nat.card G).primeFactors, ∀ P : Sylow p G, (P : Subgroup G)) ≃* G)) ∧
    (∀ (G : Type*) [Group G], PropP G → ∀ a b : G, IsOfFinOrder a → IsOfFinOrder b →
      (orderOf a).Coprime (orderOf b) → orderOf (a * b) = orderOf a * orderOf b) := by
  refine ⟨fun G _ a b _ _ _ => Commute.all a b, ?_, ?_, ?_, ?_, ?_, propP_Dn_iff, ?_, ?_,
    fun G _ _ h => sylow_structure G h, ?_⟩
  · intro h
    have h1 : orderOf (swap 0 1 : Perm (Fin 3)) = 2 := orderOf_eq_prime (by decide) (by decide)
    have h2 : orderOf (c[0, 1, 2] : Perm (Fin 3)) = 3 := orderOf_eq_prime (by decide) (by decide)
    have := h (swap 0 1) c[0, 1, 2] (isOfFinOrder_of_finite _) (isOfFinOrder_of_finite _)
      (by rw [h1, h2]; decide)
    exact absurd this.eq (by decide)
  · exact propP_of_pow 2 2 Nat.prime_two (by decide)
  · intro h
    let t : alternatingGroup (Fin 4) := ⟨swap 0 1 * swap 2 3, by
      rw [Perm.mem_alternatingGroup]; decide⟩
    let c : alternatingGroup (Fin 4) := ⟨c[0, 1, 2], by rw [Perm.mem_alternatingGroup]; decide⟩
    have h1 : orderOf t = 2 := orderOf_eq_prime (by decide) (by decide)
    have h2 : orderOf c = 3 := orderOf_eq_prime (by decide) (by decide)
    have := h t c (isOfFinOrder_of_finite _) (isOfFinOrder_of_finite _) (by rw [h1, h2]; decide)
    exact absurd this.eq (by decide)
  · intro n hn b c
    have : NeZero n := ⟨by omega⟩
    exact ⟨orderOf_rho n c, orderOf_sig n hn c, sig_conj n b c, sig_comm n b c⟩
  · have no : ∀ n m : ℕ, 3 ≤ n → (¬ ∃ k, n = 2 ^ k) → ¬ PropP (Dn n) :=
      fun n _ hn h hp => h ((propP_Dn_iff n hn).1 hp)
    have np : ∀ n p : ℕ, p.Prime → p ∣ n → p ≠ 2 → ¬ ∃ k, n = 2 ^ k := by
      rintro n p hp hpn hp2 ⟨k, rfl⟩
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow hpn))
    exact ⟨propP_Dn_two_pow 2 (by norm_num), propP_Dn_two_pow 3 (by norm_num),
      no 3 0 (by norm_num) (np 3 3 Nat.prime_three dvd_rfl (by norm_num)),
      no 5 0 (by norm_num) (np 5 5 Nat.prime_five dvd_rfl (by norm_num)),
      no 6 0 (by norm_num) (np 6 3 Nat.prime_three (by norm_num) (by norm_num)),
      no 7 0 (by norm_num) (np 7 7 (by norm_num) dvd_rfl (by norm_num))⟩
  · intro G _ p k hp hG
    exact propP_of_pow p k hp (fun x => by rw [← hG]; exact pow_card_eq_one')
  · intro G H _ _ hG hH a b ha hb hco
    have o : ∀ x : G × H, orderOf x.1 ∣ orderOf x ∧ orderOf x.2 ∣ orderOf x := fun x => by
      rw [Prod.orderOf]; exact ⟨Nat.dvd_lcm_left _ _, Nat.dvd_lcm_right _ _⟩
    have h1 := hG a.1 b.1 ((MonoidHom.fst G H).isOfFinOrder ha) ((MonoidHom.fst G H).isOfFinOrder hb)
      (Nat.Coprime.of_dvd (o a).1 (o b).1 hco)
    have h2 := hH a.2 b.2 ((MonoidHom.snd G H).isOfFinOrder ha) ((MonoidHom.snd G H).isOfFinOrder hb)
      (Nat.Coprime.of_dvd (o a).2 (o b).2 hco)
    exact Prod.ext h1.eq h2.eq
  · intro G _ h a b ha hb hco
    exact (h a b ha hb hco).orderOf_mul_eq_mul_orderOf_of_coprime hco

lemma order_drop {G : Type*} [Group G] (a b : G) (h : Commute a b) (ha : IsOfFinOrder a)
    (hb : IsOfFinOrder b) (p : ℕ) (hp : p.Prime)
    (hlt : (orderOf b).factorization p < (orderOf a).factorization p) :
    (orderOf (a * b)).factorization p = ((orderOf a).lcm (orderOf b)).factorization p := by
  set m := orderOf a with hm
  set n := orderOf b with hn
  set L := m.lcm n with hL
  set k := orderOf (a * b) with hk
  have hm0 : m ≠ 0 := ha.orderOf_pos.ne'
  have hn0 : n ≠ 0 := hb.orderOf_pos.ne'
  have hL0 : L ≠ 0 := Nat.lcm_ne_zero hm0 hn0
  have hkL : k ∣ L := h.orderOf_mul_dvd_lcm
  have hk0 : k ≠ 0 := ne_zero_of_dvd_ne_zero hL0 hkL
  have hLs : L.factorization p = m.factorization p := by
    rw [hL, Nat.factorization_lcm hm0 hn0, Finsupp.sup_apply]
    exact max_eq_left hlt.le
  have hle : k.factorization p ≤ L.factorization p :=
    (Nat.factorization_le_iff_dvd hk0 hL0).2 hkL p
  refine le_antisymm hle ?_
  by_contra hc
  have hpL : p ∣ L := Nat.dvd_of_factorization_pos (by omega)
  have hLp0 : L / p ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hL0) hpL) hp.pos).ne'
  have down : ∀ x : ℕ, x ≠ 0 → x ∣ L → x.factorization p < L.factorization p → x ∣ L / p := by
    intro x hx0 hxL hx
    rw [← Nat.factorization_le_iff_dvd hx0 hLp0, Nat.factorization_div hpL]
    intro q
    have hq := (Nat.factorization_le_iff_dvd hx0 hL0).2 hxL q
    rw [Finsupp.tsub_apply, hp.factorization, Finsupp.single_apply]
    split_ifs with hpq
    · subst hpq; omega
    · simpa using hq
  have h1 : k ∣ L / p := down k hk0 hkL (by omega)
  have h2 : n ∣ L / p := down n hn0 (Nat.dvd_lcm_right _ _) (by omega)
  have h3 : (a * b) ^ (L / p) = 1 := orderOf_dvd_iff_pow_eq_one.1 h1
  have h4 : b ^ (L / p) = 1 := orderOf_dvd_iff_pow_eq_one.1 h2
  rw [h.mul_pow, h4, mul_one] at h3
  have h5 : m ∣ L / p := orderOf_dvd_of_pow_eq_one h3
  have h6 := (Nat.factorization_le_iff_dvd hm0 hLp0).2 h5 p
  rw [Nat.factorization_div hpL, Finsupp.tsub_apply, hp.factorization_self] at h6
  omega

lemma drop_ab {G : Type*} [Group G] (a b : G) (h : Commute a b) (ha : IsOfFinOrder a)
    (hb : IsOfFinOrder b) (p : ℕ) (hp : p.Prime)
    (hne : (orderOf a).factorization p ≠ (orderOf b).factorization p) :
    (orderOf (a * b)).factorization p = ((orderOf a).lcm (orderOf b)).factorization p := by
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · rw [h.eq, Nat.lcm_comm]; exact order_drop b a h.symm hb ha p hp hlt
  · exact order_drop a b h ha hb p hp hlt

lemma ratio_facts {G : Type*} [Group G] (a b : G) (h : Commute a b) (ha : IsOfFinOrder a)
    (hb : IsOfFinOrder b) :
    orderOf (a * b) ∣ (orderOf a).lcm (orderOf b) ∧
    (orderOf a).lcm (orderOf b) / orderOf (a * b) ∣ (orderOf a).gcd (orderOf b) ∧
    ∀ p : ℕ, p.Prime → p ∣ (orderOf a).lcm (orderOf b) / orderOf (a * b) →
      (orderOf a).factorization p = (orderOf b).factorization p ∧
      1 ≤ (orderOf a).factorization p := by
  have key := drop_ab a b h ha hb
  set m := orderOf a with hm
  set n := orderOf b with hn
  set L := m.lcm n with hL
  set k := orderOf (a * b) with hk
  have hm0 : m ≠ 0 := ha.orderOf_pos.ne'
  have hn0 : n ≠ 0 := hb.orderOf_pos.ne'
  have hL0 : L ≠ 0 := Nat.lcm_ne_zero hm0 hn0
  have hg0 : m.gcd n ≠ 0 := Nat.gcd_ne_zero_left hm0
  have hkL : k ∣ L := h.orderOf_mul_dvd_lcm
  have hk0 : k ≠ 0 := ne_zero_of_dvd_ne_zero hL0 hkL
  have hLkg : L ∣ k * m.gcd n := by
    rw [← Nat.factorization_le_iff_dvd hL0 (mul_ne_zero hk0 hg0), Nat.factorization_mul hk0 hg0]
    intro q
    by_cases hq : q.Prime
    · rw [Finsupp.coe_add, Pi.add_apply, Nat.factorization_gcd hm0 hn0, Finsupp.inf_apply]
      by_cases he : m.factorization q = n.factorization q
      · have : L.factorization q = m.factorization q := by
          rw [hL, Nat.factorization_lcm hm0 hn0, Finsupp.sup_apply, ← he]; exact max_self _
        rw [this, ← he, min_self]; omega
      · rw [key q hq he]; omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hq]
  have hratio : L / k ∣ m.gcd n := by
    refine Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero hk0) ?_
    rwa [Nat.mul_div_cancel' hkL]
  refine ⟨hkL, hratio, fun p hp hpr => ?_⟩
  have hr0 : L / k ≠ 0 := ne_zero_of_dvd_ne_zero hg0 hratio
  have h1 := (Nat.Prime.dvd_iff_one_le_factorization hp hr0).1 hpr
  rw [Nat.factorization_div hkL, Finsupp.tsub_apply] at h1
  have he : m.factorization p = n.factorization p := by
    by_contra he
    rw [key p hp he] at h1; omega
  have hpg := (Nat.dvd_gcd_iff.1 (hpr.trans hratio)).1
  exact ⟨he, (Nat.Prime.dvd_iff_one_le_factorization hp hm0).1 hpg⟩

/-- x.grp.foundations.coprime-orders.20.solution -/
theorem order_of_commuting_product_primewise :
    (∀ (G : Type*) [Group G] (a b : G), Commute a b → IsOfFinOrder a → IsOfFinOrder b →
      (∀ p : ℕ, p.Prime → (orderOf a).factorization p ≠ (orderOf b).factorization p →
        (orderOf (a * b)).factorization p = ((orderOf a).lcm (orderOf b)).factorization p) ∧
      orderOf (a * b) ∣ (orderOf a).lcm (orderOf b) ∧
      (orderOf a).lcm (orderOf b) / orderOf (a * b) ∣ (orderOf a).gcd (orderOf b) ∧
      (∀ p : ℕ, p.Prime → p ∣ (orderOf a).lcm (orderOf b) / orderOf (a * b) →
        (orderOf a).factorization p = (orderOf b).factorization p ∧
        1 ≤ (orderOf a).factorization p)) ∧
    (∀ (G : Type*) [Group G] (a b : G), Commute a b →
      (orderOf a = 4 → orderOf b = 6 → orderOf (a * b) = 12) ∧
      (orderOf a = 12 → orderOf b = 18 → orderOf (a * b) = 36)) ∧
    (addOrderOf (1 : ZMod 2) = 2 ∧ addOrderOf ((1 : ZMod 2) + 1) = 1) ∧
    (addOrderOf ((1, 0) : ZMod 2 × ZMod 2) = 2 ∧ addOrderOf ((0, 1) : ZMod 2 × ZMod 2) = 2 ∧
      addOrderOf (((1, 0) : ZMod 2 × ZMod 2) + (0, 1)) = 2) := by
  refine ⟨fun G _ a b h ha hb => ⟨drop_ab a b h ha hb, ratio_facts a b h ha hb⟩, ?_, ?_, ?_⟩
  · intro G _ a b h
    have key : ∀ m n : ℕ, m ≠ 0 → n ≠ 0 → orderOf a = m → orderOf b = n →
        (∀ p ∈ (m.gcd n).primeFactors, m.factorization p ≠ n.factorization p) →
        orderOf (a * b) = m.lcm n := by
      intro m n hm0 hn0 hm hn hdiff
      have ha : IsOfFinOrder a := orderOf_pos_iff.1 (by omega)
      have hb : IsOfFinOrder b := orderOf_pos_iff.1 (by omega)
      obtain ⟨h1, h2, h3⟩ := ratio_facts a b h ha hb
      rw [hm, hn] at h1 h2 h3
      have : m.lcm n / orderOf (a * b) = 1 := by
        rw [Nat.eq_one_iff_not_exists_prime_dvd]
        intro p hp hpd
        exact hdiff p (Nat.mem_primeFactors.2 ⟨hp, hpd.trans h2, Nat.gcd_ne_zero_left hm0⟩)
          (h3 p hp hpd).1
      exact Nat.eq_of_dvd_of_div_eq_one h1 this
    have f : ∀ x p e c : ℕ, p.Prime → c ≠ 0 → x = p ^ e * c → ¬ p ∣ c → x.factorization p = e := by
      intro x p e c hp hc hx hpc
      rw [hx, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hc, Finsupp.coe_add, Pi.add_apply,
        hp.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hpc,
        add_zero]
    constructor
    · intro hm hn
      refine key 4 6 (by norm_num) (by norm_num) hm hn (fun p hp => ?_)
      have hg : Nat.gcd 4 6 = 2 := by decide
      rw [hg, Nat.Prime.primeFactors Nat.prime_two, Finset.mem_singleton] at hp
      subst hp
      rw [f 4 2 2 1 Nat.prime_two (by norm_num) (by norm_num) (by norm_num),
        f 6 2 1 3 Nat.prime_two (by norm_num) (by norm_num) (by norm_num)]
      norm_num
    · intro hm hn
      refine key 12 18 (by norm_num) (by norm_num) hm hn (fun p hp => ?_)
      have hg : Nat.gcd 12 18 = 2 * 3 := by decide
      rw [hg, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors Nat.prime_two, Nat.Prime.primeFactors Nat.prime_three,
        Finset.mem_union, Finset.mem_singleton, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · rw [f 12 2 2 3 Nat.prime_two (by norm_num) (by norm_num) (by norm_num),
          f 18 2 1 9 Nat.prime_two (by norm_num) (by norm_num) (by norm_num)]
        norm_num
      · rw [f 12 3 1 4 Nat.prime_three (by norm_num) (by norm_num) (by norm_num),
          f 18 3 2 2 Nat.prime_three (by norm_num) (by norm_num) (by norm_num)]
        norm_num
  · refine ⟨ZMod.addOrderOf_one 2, ?_⟩
    rw [AddMonoid.addOrderOf_eq_one_iff]; decide
  · exact ⟨addOrderOf_eq_prime (by decide) (by decide), addOrderOf_eq_prime (by decide) (by decide),
      addOrderOf_eq_prime (by decide) (by decide)⟩

lemma half_pow (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (g : (ZMod p)ˣ) (hg : orderOf g = p - 1) :
    g ^ ((p - 1) / 2) = -1 := by
  have hpr : p.Prime := Fact.out
  have h3 : 3 ≤ p := by have := hpr.two_le; omega
  have hodd : p % 2 = 1 := Nat.odd_iff.1 (hpr.odd_of_ne_two hp)
  have h1 : (g ^ ((p - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, show (p - 1) / 2 * 2 = p - 1 by omega, ← hg, pow_orderOf_eq_one]
  have h2 : g ^ ((p - 1) / 2) ≠ 1 := by
    intro h
    have := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h)
    omega
  have h4 : ((g ^ ((p - 1) / 2) : (ZMod p)ˣ) : ZMod p) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, h1, Units.val_one]
  rcases sq_eq_one_iff.1 h4 with h | h
  · exact absurd (Units.ext (by rw [h, Units.val_one])) h2
  · exact Units.ext (by rw [h, Units.val_neg, Units.val_one])

/-- x.grp.foundations.cyclic-by-counting.10.solution -/
theorem wilson_with_primitive_root :
    ∀ p : ℕ, p.Prime → (((p - 1).factorial : ℕ) : ZMod p) = -1 ∧
      (p ≠ 2 → ∀ g : (ZMod p)ˣ, orderOf g = p - 1 → g ^ ((p - 1) / 2) = -1) := by
  intro p hp
  have := Fact.mk hp
  exact ⟨ZMod.wilsons_lemma p, fun h2 g hg => half_pow p h2 g hg⟩

/-- x.grp.foundations.cyclic-by-counting.11.solution -/
theorem squares_mod_p :
    (∀ p : ℕ, p.Prime → p ≠ 2 →
      Nat.card {a : (ZMod p)ˣ // IsSquare a} = (p - 1) / 2 ∧
      (∀ a : (ZMod p)ˣ, (IsSquare a → a ^ ((p - 1) / 2) = 1) ∧
        (¬ IsSquare a → a ^ ((p - 1) / 2) = -1)) ∧
      (IsSquare (-1 : ZMod p) ↔ p % 4 = 1) ∧
      (∀ x y : (ZMod p)ˣ, x ^ 2 = y ^ 2 ↔ x = y ∨ x = -y) ∧ (∀ y : (ZMod p)ˣ, y ≠ -y) ∧
      (∀ g : (ZMod p)ˣ, orderOf g = p - 1 →
        ∀ a : (ZMod p)ˣ, IsSquare a ↔ ∃ t < (p - 1) / 2, a = g ^ (2 * t))) ∧
    ((List.range 6).map (fun t => (2 : ZMod 13) ^ (2 * t)) = [1, 4, 3, 12, 9, 10]) ∧
    (∀ a : ZMod 13, a ≠ 0 → (IsSquare a ↔ a ∈ ({1, 3, 4, 9, 10, 12} : Finset (ZMod 13)))) ∧
    (∀ x : ZMod 13, x ^ 2 = -1 ↔ x = 5 ∨ x = 8) ∧
    (orderOf (2 : ZMod 13) = 12) := by
  refine ⟨?_, by decide, ?_, by decide, ?_⟩
  rotate_left
  · have : ∀ a : ZMod 13, a ≠ 0 →
        ((∃ r, a = r * r) ↔ a ∈ ({1, 3, 4, 9, 10, 12} : Finset (ZMod 13))) := by decide
    exact this
  · rw [orderOf_eq_iff (by norm_num)]
    refine ⟨by decide, fun m hm h0 => ?_⟩
    have : ∀ m : Fin 12, 0 < m.val → (2 : ZMod 13) ^ m.val ≠ 1 := by decide
    exact this ⟨m, hm⟩ h0
  intro p hp hp2
  have := Fact.mk hp
  have h3 : 3 ≤ p := by have := hp.two_le; omega
  have hodd : p % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two hp2)
  have hne : ∀ y : (ZMod p)ˣ, y ≠ -y := by
    intro y h
    have h' : (y : ZMod p) = -(y : ZMod p) := by
      conv_lhs => rw [h]
      rw [Units.val_neg]
    have h2 : (2 : ZMod p) * (y : ZMod p) = 0 := by linear_combination h'
    exact (mul_eq_zero.1 h2).elim (two_ne_zero_zmod p h3) y.ne_zero
  have hsq : ∀ x y : (ZMod p)ˣ, x ^ 2 = y ^ 2 ↔ x = y ∨ x = -y := by
    intro x y
    constructor
    · intro h
      have h' : (x : ZMod p) ^ 2 = (y : ZMod p) ^ 2 := by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, h]
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h' with h1 | h1
      · exact Or.inl (Units.ext h1)
      · exact Or.inr (Units.ext (by rw [h1, Units.val_neg]))
    · rintro (rfl | rfl)
      · rfl
      · rw [neg_sq]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hcard : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units]
  have hord : orderOf g = p - 1 := by rw [orderOf_eq_card_of_forall_mem_zpowers hg, hcard]
  have hhalf := half_pow p hp2 g hord
  have hpow : ∀ a : (ZMod p)ˣ, ∃ m : ℕ, a = g ^ m := by
    intro a
    obtain ⟨m, hm⟩ := mem_powers_iff_mem_zpowers.2 (hg a)
    exact ⟨m, hm.symm⟩
  have euler : ∀ a : (ZMod p)ˣ, (IsSquare a → a ^ ((p - 1) / 2) = 1) ∧
      (¬ IsSquare a → a ^ ((p - 1) / 2) = -1) := by
    intro a
    constructor
    · rintro ⟨x, rfl⟩
      rw [← pow_two, ← pow_mul, show 2 * ((p - 1) / 2) = p - 1 by omega]
      exact ZMod.units_pow_card_sub_one_eq_one p x
    · intro ha
      obtain ⟨m, rfl⟩ := hpow a
      rcases Nat.even_or_odd m with he | ho
      · exact absurd (he.isSquare_pow g) ha
      · rw [← pow_mul, mul_comm, pow_mul, hhalf, ho.neg_one_pow]
  have evens : ∀ g : (ZMod p)ˣ, orderOf g = p - 1 →
      ∀ a : (ZMod p)ˣ, IsSquare a ↔ ∃ t < (p - 1) / 2, a = g ^ (2 * t) := by
    intro g hg a
    constructor
    · rintro ⟨x, rfl⟩
      have gen : x ∈ Submonoid.powers g := by
        rw [mem_powers_iff_mem_zpowers]
        have : zpowers g = ⊤ := by
          apply Subgroup.eq_top_of_card_eq
          rw [Nat.card_zpowers, hg, hcard]
        rw [this]; exact mem_top _
      obtain ⟨m, rfl⟩ := gen
      have hh : 0 < (p - 1) / 2 := by omega
      refine ⟨m % ((p - 1) / 2), Nat.mod_lt _ hh, ?_⟩
      show g ^ m * g ^ m = _
      rw [← pow_add, pow_eq_pow_iff_modEq, hg, ← two_mul]
      have e : 2 * ((p - 1) / 2) = p - 1 := by omega
      have h := Nat.ModEq.mul_left' 2 (Nat.mod_modEq m ((p - 1) / 2))
      rw [e] at h
      exact h.symm
    · rintro ⟨t, _, rfl⟩
      exact (even_two_mul t).isSquare_pow g
  refine ⟨?_, euler, ?_, hsq, hne, evens⟩
  · have hk : Nat.card (powMonoidHom (α := (ZMod p)ˣ) 2).ker = 2 := by
      rw [IsCyclic.card_powMonoidHom_ker, hcard]
      exact Nat.gcd_eq_right (by omega)
    have hr : Nat.card (powMonoidHom (α := (ZMod p)ˣ) 2).range = (p - 1) / 2 := by
      have := (powMonoidHom (α := (ZMod p)ˣ) 2).ker.card_mul_index
      rw [index_ker, hk, hcard] at this
      omega
    rw [← hr]
    refine Nat.card_congr (Equiv.subtypeEquivRight (fun a => ?_))
    rw [isSquare_iff_exists_sq]
    exact ⟨fun ⟨x, hx⟩ => ⟨x, by simp [hx]⟩, fun ⟨x, hx⟩ => ⟨x, by simpa using hx.symm⟩⟩
  · rw [ZMod.exists_sq_eq_neg_one_iff]; omega

/-- A model of the field with four elements: `⟨a, b⟩` is `a + bω`. -/
@[ext] structure F4 where
  a : ZMod 2
  b : ZMod 2
deriving DecidableEq

instance : Fintype F4 :=
  Fintype.ofEquiv (ZMod 2 × ZMod 2) ⟨fun p => ⟨p.1, p.2⟩, fun x => (x.1, x.2), fun _ => rfl, fun _ => rfl⟩
instance : Add F4 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Neg F4 := ⟨fun x => x⟩
instance : Zero F4 := ⟨⟨0, 0⟩⟩
instance : One F4 := ⟨⟨1, 0⟩⟩
instance : Mul F4 := ⟨fun x y => ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩⟩
instance : CommRing F4 := CommRing.ofMinimalAxioms (by decide) (by decide) (by decide) (by decide)
  (by decide) (by decide) (by decide)

/-- A model of the field with eight elements: `⟨a, b, c⟩` is `a + bt + ct²`. -/
@[ext] structure F8 where
  a : ZMod 2
  b : ZMod 2
  c : ZMod 2
deriving DecidableEq

instance : Fintype F8 :=
  Fintype.ofEquiv (ZMod 2 × ZMod 2 × ZMod 2)
    ⟨fun p => ⟨p.1, p.2.1, p.2.2⟩, fun x => (x.a, x.b, x.c), fun _ => rfl, fun _ => rfl⟩
instance : Add F8 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩⟩
instance : Neg F8 := ⟨fun x => x⟩
instance : Zero F8 := ⟨⟨0, 0, 0⟩⟩
instance : One F8 := ⟨⟨1, 0, 0⟩⟩
instance : Mul F8 := ⟨fun x y =>
  ⟨x.a * y.a + (x.b * y.c + x.c * y.b),
   x.a * y.b + x.b * y.a + (x.b * y.c + x.c * y.b) + x.c * y.c,
   x.a * y.c + x.b * y.b + x.c * y.a + x.c * y.c⟩⟩
instance : CommRing F8 := CommRing.ofMinimalAxioms (by decide) (by decide) (by decide) (by decide)
  (by decide) (by decide) (by decide)

/-- x.grp.foundations.cyclic-by-counting.13.solution -/
theorem small_fields_units :
    (let w : F4 := ⟨0, 1⟩; let t : F8 := ⟨0, 1, 0⟩;
      w ^ 2 = w + 1 ∧ w ^ 3 = 1 ∧ w ≠ 1 ∧ w ^ 2 ≠ 1 ∧
      t ^ 3 = t + 1 ∧ t ^ 4 = t ^ 2 + t ∧ t ^ 5 = t ^ 2 + t + 1 ∧ t ^ 6 = t ^ 2 + 1 ∧ t ^ 7 = 1 ∧
      (∀ k : Fin 7, 0 < k.val → t ^ k.val ≠ 1)) ∧
    ((∀ x : F4, x ≠ 0 → ∃ y, x * y = 1) ∧ (∀ x : F8, x ≠ 0 → ∃ y, x * y = 1)) ∧
    ((∀ x : F4ˣ, x ≠ 1 → orderOf x = 3) ∧ (∀ x : F8ˣ, x ≠ 1 → orderOf x = 7) ∧
      IsCyclic F4ˣ ∧ IsCyclic F8ˣ ∧
      Nat.card {x : F4ˣ // zpowers x = ⊤} = 2 ∧ Nat.card {x : F8ˣ // zpowers x = ⊤} = 6) ∧
    (∀ (F : Type*) [Field F], Nat.card F = 32 → ∀ x : Fˣ, zpowers x = ⊤ ↔ x ≠ 1) ∧
    (∃ (G : Type) (_ : Group G), Nat.card G = 8 ∧ ¬ IsCyclic G) := by
  have h4 : ∀ x : F4ˣ, x ≠ 1 → orderOf x = 3 := by
    intro x hx
    have : ∀ y : F4, IsUnit y → y ^ 3 = 1 := by
      intro y hy
      have h0 : y ≠ 0 := fun h => by
        rw [h] at hy; exact absurd (isUnit_zero_iff.1 hy) (by decide)
      revert h0; revert y; decide
    exact orderOf_eq_prime (Units.ext (by simpa using this x x.isUnit)) hx
  have h8 : ∀ x : F8ˣ, x ≠ 1 → orderOf x = 7 := by
    intro x hx
    have key : ∀ y : F8, y ≠ 0 → y ^ 7 = 1 := by decide
    have h0 : (x : F8) ≠ 0 := fun h => by
      have hu := x.isUnit; rw [h] at hu; exact absurd (isUnit_zero_iff.1 hu) (by decide)
    have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    exact orderOf_eq_prime (Units.ext (by simpa using key x h0)) hx
  have inv4 : ∀ x : F4, x ≠ 0 → ∃ y, x * y = 1 := by decide
  have inv8 : ∀ x : F8, x ≠ 0 → ∃ y, x * y = 1 := by decide
  have c4 : Nat.card F4ˣ = 3 := by
    rw [Nat.card_eq_fintype_card]; decide
  have c8 : Nat.card F8ˣ = 7 := by
    rw [Nat.card_eq_fintype_card]; decide
  have gens : ∀ (G : Type) [Group G] [Finite G] (p : ℕ) [Fact p.Prime], Nat.card G = p →
      IsCyclic G ∧ Nat.card {x : G // zpowers x = ⊤} = p - 1 := by
    intro G _ _ p _ hG
    refine ⟨isCyclic_of_prime_card hG, ?_⟩
    have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1 (hG ▸ (Fact.out : p.Prime).one_lt)
    have e : ∀ x : G, zpowers x = ⊤ ↔ x ≠ 1 := by
      intro x
      refine ⟨fun h h1 => ?_, zpowers_eq_top_of_prime_card hG⟩
      rw [h1, zpowers_one_eq_bot] at h
      exact bot_ne_top h
    rw [Nat.card_congr (Equiv.subtypeEquivRight e), ← hG]
    classical
    have := Fintype.ofFinite G
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq]
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  obtain ⟨cy4, g4⟩ := gens F4ˣ 3 c4
  obtain ⟨cy8, g8⟩ := gens F8ˣ 7 c8
  refine ⟨by decide, ⟨inv4, inv8⟩, ⟨h4, h8, cy4, cy8, g4, g8⟩, ?_, ?_⟩
  · intro F _ hF x
    have : Finite F := Nat.finite_of_card_ne_zero (by omega)
    have hu : Nat.card Fˣ = 31 := by rw [Nat.card_units, hF]
    have : Fact (Nat.Prime 31) := ⟨by norm_num⟩
    have : Nontrivial Fˣ := Finite.one_lt_card_iff_nontrivial.1 (by omega)
    refine ⟨fun h h1 => ?_, zpowers_eq_top_of_prime_card hu⟩
    rw [h1, zpowers_one_eq_bot] at h
    exact bot_ne_top h
  · refine ⟨Multiplicative (ZMod 2 × ZMod 4), inferInstance, ?_, ?_⟩
    · rw [Nat.card_eq_fintype_card]; rfl
    · rw [isCyclic_multiplicative_iff]
      intro h
      obtain ⟨g, hg⟩ := h.exists_generator
      have h1 : addOrderOf g = 8 := by
        rw [addOrderOf_eq_card_of_forall_mem_zmultiples hg, Nat.card_eq_fintype_card]; rfl
      have h2 : addOrderOf g ∣ 4 := addOrderOf_dvd_of_nsmul_eq_zero
        ((by decide : ∀ y : ZMod 2 × ZMod 4, 4 • y = 0) g)
      rw [h1] at h2; exact absurd h2 (by norm_num)

lemma unique_of_prime_card {G : Type*} [Group G] (p : ℕ) [Fact p.Prime] (H : Subgroup G)
    (hH : Nat.card H = p) (x : G) (hx : x ∈ H) (h1 : x ≠ 1) : zpowers x = H := by
  have hp : p.Prime := Fact.out
  have : Finite H := Nat.finite_of_card_ne_zero (by rw [hH]; exact hp.ne_zero)
  have hdvd := H.orderOf_dvd_natCard hx
  rw [hH] at hdvd
  have ho : orderOf x = p := ((Nat.dvd_prime hp).1 hdvd).resolve_left (by rwa [orderOf_eq_one_iff])
  exact Subgroup.eq_of_le_of_card_ge (zpowers_le.2 hx) (by rw [Nat.card_zpowers, ho, hH])

lemma cyclic_pq (G : Type*) [Group G] (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hG : Nat.card G = p * q)
    (up : ∀ H K : Subgroup G, Nat.card H = p → Nat.card K = p → H = K)
    (uq : ∀ H K : Subgroup G, Nat.card H = q → Nat.card K = q → H = K) : IsCyclic G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact (mul_pos hp.pos hq.pos).ne')
  have := Fintype.ofFinite G
  classical
  by_contra hc
  have small : ∀ r : ℕ, r.Prime → (∀ H K : Subgroup G, Nat.card H = r → Nat.card K = r → H = K) →
      (Finset.univ.filter (fun x : G => orderOf x = r)).card ≤ r - 1 := by
    intro r hr ur
    rcases (Finset.univ.filter (fun x : G => orderOf x = r)).eq_empty_or_nonempty with h | ⟨a, ha⟩
    · rw [h]; simp
    rw [Finset.mem_filter] at ha
    have sub : Finset.univ.filter (fun x : G => orderOf x = r) ⊆
        ((zpowers a : Set G).toFinset).erase 1 := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_erase, Set.mem_toFinset]
      refine ⟨fun h => ?_, ?_⟩
      · rw [h, orderOf_one] at hx; exact hr.ne_one hx.2.symm
      · rw [ur (zpowers a) (zpowers x) (by rw [Nat.card_zpowers, ha.2])
          (by rw [Nat.card_zpowers, hx.2])]
        exact mem_zpowers x
    refine (Finset.card_le_card sub).trans ?_
    rw [Finset.card_erase_of_mem (by simp), Set.toFinset_card]
    have : Fintype.card (zpowers a) = r := by rw [Fintype.card_zpowers, ha.2]
    exact le_of_eq (congrArg (· - 1) this)
  have cover : (Finset.univ : Finset G) ⊆ insert 1
      (Finset.univ.filter (fun x : G => orderOf x = p) ∪
        Finset.univ.filter (fun x : G => orderOf x = q)) := by
    intro x _
    have hd : orderOf x ∣ p * q := hG ▸ orderOf_dvd_natCard x
    obtain ⟨d1, d2, h1, h2, h⟩ := Nat.dvd_mul.1 hd
    rw [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases (Nat.dvd_prime hp).1 h1 with rfl | e1 <;> rcases (Nat.dvd_prime hq).1 h2 with rfl | e2
    · exact Or.inl (orderOf_eq_one_iff.1 (by omega))
    · exact Or.inr (Or.inr ⟨Finset.mem_univ _, by rw [← h, e2, one_mul]⟩)
    · exact Or.inr (Or.inl ⟨Finset.mem_univ _, by rw [← h, e1, mul_one]⟩)
    · exact absurd (isCyclic_of_orderOf_eq_card x (by rw [← h, e1, e2, hG])) hc
  have h := Finset.card_le_card cover
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hG] at h
  have h' := h.trans (Finset.card_insert_le _ _)
  have h'' := h'.trans (Nat.add_le_add_right (Finset.card_union_le _ _) 1)
  have a := small p hp up
  have b := small q hq uq
  have h2p := hp.two_le
  have : 2 * q ≤ p * q := Nat.mul_le_mul_right q h2p
  omega

lemma unique_sylow_order {G : Type*} [Group G] [Finite G] (p m : ℕ) [Fact p.Prime]
    (hG : Nat.card G = p * m) (hm : ¬ p ∣ m) (hn : ∀ n, n ∣ m → n % p = 1 → n = 1) :
    ∀ H K : Subgroup G, Nat.card H = p → Nat.card K = p → H = K := by
  have hp : p.Prime := Fact.out
  have hm0 : m ≠ 0 := fun h => hm (h ▸ dvd_zero p)
  have hf : (Nat.card G).factorization p = 1 := by
    rw [hG, Nat.factorization_mul hp.ne_zero hm0, Finsupp.coe_add, Pi.add_apply,
      hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd hm]
  have mk : ∀ H : Subgroup G, Nat.card H = p → ∃ P : Sylow p G, (P : Subgroup G) = H :=
    fun H hH => ⟨Sylow.ofCard H (by rw [hH, hf, pow_one]), Sylow.coe_ofCard _ _⟩
  intro H K hH hK
  obtain ⟨P, hP⟩ := mk H hH
  obtain ⟨Q, hQ⟩ := mk K hK
  have hPc : Nat.card (P : Subgroup G) = p := by rw [hP, hH]
  have hidx : (P : Subgroup G).index = m := by
    have := (P : Subgroup G).card_mul_index
    rw [hPc, hG] at this
    exact Nat.eq_of_mul_eq_mul_left hp.pos this
  have h1 : Nat.card (Sylow p G) = 1 := by
    refine hn _ (hidx ▸ P.card_dvd_index) ?_
    have := card_sylow_modEq_one p G
    unfold Nat.ModEq at this
    rwa [Nat.mod_eq_of_lt hp.one_lt] at this
  have : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.1 h1).1
  rw [← hP, ← hQ, Subsingleton.elim P Q]

/-- The `21` maps `x ↦ 2^i x + t` of the residues modulo `7`. -/
def Aff : Subgroup (Perm (ZMod 7)) where
  carrier := {f | ∃ i : Fin 3, ∃ t : ZMod 7, ∀ x, f x = 2 ^ i.val * x + t}
  one_mem' := ⟨0, 0, fun x => by simp⟩
  mul_mem' := by
    rintro f g ⟨i, t, hf⟩ ⟨j, s, hg⟩
    refine ⟨i + j, 2 ^ i.val * s + t, fun x => ?_⟩
    have key : ∀ i j : Fin 3, (2 : ZMod 7) ^ (i + j).val = 2 ^ i.val * 2 ^ j.val := by decide
    have h := key i j
    rw [Perm.mul_apply, hf, hg, h]; ring
  inv_mem' := by
    rintro f ⟨i, t, hf⟩
    refine ⟨-i, -(2 ^ (-i).val * t), fun x => ?_⟩
    have key : ∀ i : Fin 3, (2 : ZMod 7) ^ (-i).val * 2 ^ i.val = 1 := by decide
    have h := key i
    apply f.injective
    rw [show f (f⁻¹ x) = x from f.apply_symm_apply x, hf]
    linear_combination (t - x) * h

/-- `x ↦ x + 1`. -/
def aa : Perm (ZMod 7) := Equiv.addRight 1
/-- `x ↦ 2x`. -/
def bb : Perm (ZMod 7) where
  toFun x := 2 * x
  invFun x := 4 * x
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

lemma aa_mem : aa ∈ Aff := ⟨0, 1, fun x => by simp [aa]⟩
lemma bb_mem : bb ∈ Aff := ⟨1, 0, fun x => by simp [bb]⟩

lemma card_Aff : Nat.card Aff = 21 := by
  let f : Fin 3 × ZMod 7 → Aff := fun p => ⟨aa ^ p.2.val * bb ^ p.1.val,
    mul_mem (pow_mem aa_mem _) (pow_mem bb_mem _)⟩
  have hf : ∀ (p : Fin 3 × ZMod 7) (x : ZMod 7), (f p).1 x = 2 ^ p.1.val * x + p.2 := by
    unfold f aa bb; decide
  have bij : Function.Bijective f := by
    constructor
    · intro p q h
      have h0 := congrArg (fun g : Aff => g.1 0) h
      have h1 := congrArg (fun g : Aff => g.1 1) h
      simp only [hf, mul_zero, zero_add, mul_one] at h0 h1
      rw [h0] at h1
      have h2 : ∀ i j : Fin 3, (2 : ZMod 7) ^ i.val = 2 ^ j.val → i = j := by decide
      exact Prod.ext (h2 _ _ (add_right_cancel h1)) h0
    · rintro ⟨g, i, t, hg⟩
      refine ⟨(i, t), Subtype.ext (Equiv.ext fun x => ?_)⟩
      rw [hf, hg]
  rw [← Nat.card_congr (Equiv.ofBijective f bij)]
  simp

lemma orderOf_aa : orderOf aa = 7 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact orderOf_eq_prime (by unfold aa; decide) (by unfold aa; decide)
lemma orderOf_bb : orderOf bb = 3 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact orderOf_eq_prime (by unfold bb; decide) (by unfold bb; decide)

lemma Aff_seven : Nat.card {H : Subgroup Aff // Nat.card H = 3} = 7 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hf : (Nat.card Aff).factorization 3 = 1 := by
    rw [card_Aff, show 21 = 3 * 7 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
      Finsupp.coe_add, Pi.add_apply, Nat.Prime.factorization_self (by norm_num),
      Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
  have hc : ∀ P : Sylow 3 Aff, Nat.card (P : Subgroup Aff) = 3 := fun P => by
    rw [P.card_eq_multiplicity, hf, pow_one]
  have e : {H : Subgroup Aff // Nat.card H = 3} ≃ Sylow 3 Aff :=
    { toFun := fun H => Sylow.ofCard H.1 (by rw [H.2, hf, pow_one])
      invFun := fun P => ⟨P, hc P⟩
      left_inv := fun H => by ext1; simp
      right_inv := fun P => by ext1; simp }
  rw [Nat.card_congr e]
  obtain ⟨P⟩ : Nonempty (Sylow 3 Aff) := inferInstance
  have hidx : (P : Subgroup Aff).index = 7 := by
    have := (P : Subgroup Aff).card_mul_index
    rw [hc P, card_Aff] at this; omega
  have hd := hidx ▸ P.card_dvd_index
  rcases (Nat.dvd_prime (by norm_num)).1 hd with h | h
  swap
  · exact h
  exfalso
  have : Subsingleton (Sylow 3 Aff) := (Nat.card_eq_one_iff_unique.1 h).1
  have : Subsingleton {H : Subgroup Aff // Nat.card H = 3} := e.subsingleton
  let b : Aff := ⟨bb, bb_mem⟩
  let a : Aff := ⟨aa, aa_mem⟩
  have ob : orderOf b = 3 := by rw [← Subgroup.orderOf_coe]; exact orderOf_bb
  have ob' : orderOf (a * b * a⁻¹) = 3 := by
    rw [← ob]; exact (MulAut.conj a).orderOf_eq b
  have := Subsingleton.elim (α := {H : Subgroup Aff // Nat.card H = 3})
    ⟨zpowers b, by rw [Nat.card_zpowers, ob]⟩ ⟨zpowers (a * b * a⁻¹), by rw [Nat.card_zpowers, ob']⟩
  have hm : a * b * a⁻¹ ∈ zpowers b := by
    rw [show zpowers b = zpowers (a * b * a⁻¹) from congrArg Subtype.val this]
    exact mem_zpowers _
  obtain ⟨k, hk⟩ := mem_zpowers_iff.1 hm
  have h0 : (bb ^ k) 0 = 0 := Perm.zpow_apply_eq_self_of_apply_eq_self (by unfold bb; decide) k
  have h1 := Equiv.ext_iff.1 (congrArg Subtype.val hk) 0
  have h2 : (bb ^ k) 0 = (aa * bb * aa⁻¹) 0 := by simpa [a, b] using h1
  rw [h0] at h2
  exact absurd h2 (by unfold aa bb; decide)

/-- x.grp.foundations.cyclic-by-counting.17.solution -/
theorem order_pq_cyclic_by_counting :
    (∀ (G : Type*) [Group G], Nat.card G = 15 → (∃! H : Subgroup G, Nat.card H = 3) →
      (∃! H : Subgroup G, Nat.card H = 5) → IsCyclic G) ∧
    (∀ (G : Type*) [Group G] (p q : ℕ), p.Prime → q.Prime → p < q → Nat.card G = p * q →
      (∀ H K : Subgroup G, Nat.card H = p → Nat.card K = p → H = K) →
      (∀ H K : Subgroup G, Nat.card H = q → Nat.card K = q → H = K) → IsCyclic G) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 15 → IsCyclic G) ∧
    (∃ (G : Type) (_ : Group G), Nat.card G = 21 ∧
      Nat.card {H : Subgroup G // Nat.card H = 3} = 7) := by
  refine ⟨?_, fun G _ p q => cyclic_pq G p q, ?_, Aff, inferInstance, card_Aff, Aff_seven⟩
  · intro G _ hG h3 h5
    exact cyclic_pq G 3 5 (by norm_num) (by norm_num) (by norm_num) hG
      (fun H K hH hK => h3.unique hH hK) (fun H K hH hK => h5.unique hH hK)
  · intro G _ hG
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    refine cyclic_pq G 3 5 (by norm_num) (by norm_num) (by norm_num) hG
      (unique_sylow_order 3 5 hG (by norm_num) ?_) (unique_sylow_order 5 3 hG (by norm_num) ?_)
    · intro n hn h
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).1 hn with rfl | rfl
      · rfl
      · omega
    · intro n hn h
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).1 hn with rfl | rfl
      · rfl
      · omega

/-- x.grp.foundations.exponents.04.solution -/
theorem powers_equal_true_false :
    (∃ (G : Type) (_ : Group G) (a b : G), Nat.card G = 2 ∧ a ^ 2 = b ^ 2 ∧ a ≠ b) ∧
    (let a : Perm (Fin 3) := swap 0 1; let b : Perm (Fin 3) := swap 0 2;
      a ^ 2 = 1 ∧ b ^ 2 = 1 ∧ a ^ 2 * b ^ 2 = b ^ 2 * a ^ 2 ∧ a * b ≠ b * a) ∧
    (∀ (G : Type*) [Group G] (a b : G) (m n : ℤ), Int.gcd m n = 1 → a ^ m = b ^ m →
      a ^ n = b ^ n → a = b) := by
  refine ⟨⟨Multiplicative (ZMod 2), inferInstance, 1, Multiplicative.ofAdd 1, ?_, by decide,
    by decide⟩, by decide, ?_⟩
  · rw [Nat.card_eq_fintype_card]; rfl
  · intro G _ a b m n h hm hn
    have hb := Int.gcd_eq_gcd_ab m n
    rw [h, Nat.cast_one] at hb
    have key : ∀ x : G, x = (x ^ m) ^ Int.gcdA m n * (x ^ n) ^ Int.gcdB m n := by
      intro x
      rw [← zpow_mul, ← zpow_mul, ← zpow_add, ← hb, zpow_one]
    rw [key a, hm, hn, ← key b]

/-- x.grp.foundations.exponents.06.solution -/
theorem matrix_powers :
    (∃ B P D : (Matrix (Fin 2) (Fin 2) ℝ)ˣ, (B : Matrix (Fin 2) (Fin 2) ℝ) = !![0, 1; -2, 3] ∧
      (P : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 1; 1, 2] ∧
      (D : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; 0, 2]) ∧
    (∀ B P D : (Matrix (Fin 2) (Fin 2) ℝ)ˣ, (B : Matrix (Fin 2) (Fin 2) ℝ) = !![0, 1; -2, 3] →
      (P : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 1; 1, 2] →
      (D : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; 0, 2] →
      B = P * D * P⁻¹ ∧
      (∀ n : ℤ, ((B ^ n : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) : Matrix (Fin 2) (Fin 2) ℝ) =
        !![2 - 2 ^ n, 2 ^ n - 1; 2 - 2 ^ (n + 1), 2 ^ (n + 1) - 1]) ∧
      ((B ^ (10 : ℤ) : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) : Matrix (Fin 2) (Fin 2) ℝ) =
        !![-1022, 1023; -2046, 2047] ∧
      ((B⁻¹ : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) : Matrix (Fin 2) (Fin 2) ℝ) =
        !![3 / 2, -(1 / 2); 1, 0]) := by
  constructor
  · refine ⟨⟨!![0, 1; -2, 3], !![3/2, -(1/2); 1, 0], ?_, ?_⟩,
      ⟨!![1, 1; 1, 2], !![2, -1; -1, 1], ?_, ?_⟩,
      ⟨!![1, 0; 0, 2], !![1, 0; 0, 1/2], ?_, ?_⟩, rfl, rfl, rfl⟩ <;>
      (rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num)
  intro B P D hB hP hD
  have hPi : ((P⁻¹ : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![2, -1; -1, 1] := by
    apply Units.inv_eq_of_mul_eq_one_right
    rw [hP, Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num
  have hBi : ((B⁻¹ : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![3 / 2, -(1 / 2); 1, 0] := by
    apply Units.inv_eq_of_mul_eq_one_right
    rw [hB, Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num
  have hform : ∀ n : ℤ, ((B ^ n : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![2 - 2 ^ n, 2 ^ n - 1; 2 - 2 ^ (n + 1), 2 ^ (n + 1) - 1] := by
    have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
    intro n
    induction n with
    | zero => rw [zpow_zero, Units.val_one, Matrix.one_fin_two]; norm_num
    | succ k ih =>
      rw [zpow_add_one, Units.val_mul, ih, hB, Matrix.mul_fin_two]
      simp only [zpow_add_one₀ h2]
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
    | pred k ih =>
      rw [zpow_sub_one, Units.val_mul, ih, hBi, Matrix.mul_fin_two]
      simp only [zpow_add_one₀ h2, zpow_sub_one₀ h2]
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  refine ⟨?_, hform, ?_, hBi⟩
  · ext1
    rw [Units.val_mul, Units.val_mul, hPi, hB, hP, hD, Matrix.mul_fin_two, Matrix.mul_fin_two]
    norm_num
  · rw [hform]
    norm_num

/-- x.grp.foundations.exponents.08.solution -/
theorem flawed_line_five :
    (let a : Perm (Fin 3) := swap 0 1; let b : Perm (Fin 3) := swap 0 2;
      (a * b) ^ 1 = a ^ 1 * b ^ 1 ∧ a ^ 1 * b ^ 1 * a * b ≠ a ^ 1 * a * b ^ 1 * b ∧
      b * a ≠ a * b ∧ a ^ 2 * b ^ 2 = 1 ∧ (a * b) ^ 2 ≠ 1) ∧
    (∀ (G : Type*) [Group G] (a b : G),
      (a * b) ^ 0 = 1 ∧ a ^ 0 * b ^ 0 = 1 ∧
      (∀ n : ℕ, (a * b) ^ (n + 1) = (a * b) ^ n * (a * b)) ∧
      (∀ n : ℕ, (a * b) ^ n = a ^ n * b ^ n → (a * b) ^ n * (a * b) = a ^ n * b ^ n * a * b) ∧
      (∀ n : ℕ, a ^ n * a * b ^ n * b = a ^ (n + 1) * b ^ (n + 1)) ∧
      (a ^ 1 * b ^ 1 * a * b = a ^ 1 * a * b ^ 1 * b ↔ b * a = a * b) ∧
      (Commute a b → ∀ n : ℕ, b ^ n * a = a * b ^ n)) ∧
    (∀ P : ℕ → Prop, P 0 → (∀ n, P n → P (n + 1)) → ∀ n, P n) := by
  refine ⟨by decide, fun G _ a b => ⟨pow_zero _, by simp, fun n => pow_succ _ _,
    fun n h => by rw [h, ← mul_assoc], fun n => ?_, ?_, fun h n => ((h.symm).pow_left n).eq⟩,
    fun P h0 hs n => Nat.rec h0 hs n⟩
  · rw [pow_succ, pow_succ, ← mul_assoc]
  · rw [pow_one, pow_one]
    constructor
    · intro h
      exact mul_left_cancel (mul_right_cancel (by simpa only [mul_assoc] using h :
        a * (b * a) * b = a * (a * b) * b))
    · intro h
      rw [mul_assoc a b a, h, ← mul_assoc]

/-- x.grp.foundations.exponents.13.solution -/
theorem power_map_bijective :
    (∀ (G : Type u) [Group G] [Finite G] (n : ℤ),
      (Int.gcd n (Nat.card G) = 1 →
        (∃ u v : ℤ, u * n + v * Nat.card G = 1) ∧
        (∀ u v : ℤ, u * n + v * Nat.card G = 1 →
          (∀ x : G, (x ^ n) ^ u = x) ∧ (∀ y : G, (y ^ u) ^ n = y)) ∧
        Function.Bijective (fun x : G => x ^ n) ∧ (∀ y : G, ∃! x : G, x ^ n = y)) ∧
      (1 < Int.gcd n (Nat.card G) → ¬ Function.Injective (fun x : G => x ^ n))) ∧
    (∀ (G : Type u) [Group G] [Finite G], Odd (Nat.card G) → ∀ y : G,
      (∃! x : G, x ^ 2 = y) ∧ ∀ u v : ℤ, u * 2 + v * Nat.card G = 1 → (y ^ u) ^ 2 = y) := by
  have main : ∀ (G : Type u) [Group G] [Finite G] (n : ℤ),
      (Int.gcd n (Nat.card G) = 1 →
        (∃ u v : ℤ, u * n + v * Nat.card G = 1) ∧
        (∀ u v : ℤ, u * n + v * Nat.card G = 1 →
          (∀ x : G, (x ^ n) ^ u = x) ∧ (∀ y : G, (y ^ u) ^ n = y)) ∧
        Function.Bijective (fun x : G => x ^ n) ∧ (∀ y : G, ∃! x : G, x ^ n = y)) ∧
      (1 < Int.gcd n (Nat.card G) → ¬ Function.Injective (fun x : G => x ^ n)) := by
    intro G _ _ n
    constructor
    · intro h
      have bez : ∃ u v : ℤ, u * n + v * Nat.card G = 1 := by
        refine ⟨Int.gcdA n (Nat.card G), Int.gcdB n (Nat.card G), ?_⟩
        have hb := Int.gcd_eq_gcd_ab n (Nat.card G)
        rw [h, Nat.cast_one] at hb
        linear_combination -hb
      have inv : ∀ u v : ℤ, u * n + v * Nat.card G = 1 →
          (∀ x : G, (x ^ n) ^ u = x) ∧ (∀ y : G, (y ^ u) ^ n = y) := by
        intro u v huv
        have key : ∀ x : G, x ^ (u * n) = x := by
          intro x
          rw [show u * n = 1 + (Nat.card G : ℤ) * (-v) by linear_combination huv, zpow_add,
            zpow_one, zpow_mul, zpow_natCast, pow_card_eq_one', one_zpow, mul_one]
        exact ⟨fun x => by rw [← zpow_mul, mul_comm]; exact key x,
          fun y => by rw [← zpow_mul]; exact key y⟩
      obtain ⟨u, v, huv⟩ := bez
      obtain ⟨l, r⟩ := inv u v huv
      have bij : Function.Bijective (fun x : G => x ^ n) :=
        ⟨Function.LeftInverse.injective (g := fun y => y ^ u) l,
          Function.RightInverse.surjective (g := fun y => y ^ u) r⟩
      exact ⟨⟨u, v, huv⟩, inv, bij, fun y => bij.existsUnique y⟩
    · intro h hinj
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt h)
      have := Fact.mk hp
      have hN : p ∣ Nat.card G := by
        have := hpd.trans (Int.gcd_dvd_natAbs_right n (Nat.card G))
        simpa using this
      have hn : (p : ℤ) ∣ n :=
        (Int.natCast_dvd_natCast.2 hpd).trans (Int.gcd_dvd_left _ _)
      obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := G) p hN
      have : y ^ n = 1 := orderOf_dvd_iff_zpow_eq_one.1 (hy ▸ hn)
      have h1 : y = 1 := hinj (by simp [this])
      rw [h1, orderOf_one] at hy
      exact hp.ne_one hy.symm
  refine ⟨main, ?_⟩
  intro G _ _ hodd y
  have hg : Int.gcd 2 (Nat.card G) = 1 := by
    have : Nat.Coprime 2 (Nat.card G) := Nat.coprime_two_left.2 hodd
    simpa [Int.gcd] using this
  obtain ⟨_, inv, _, ex⟩ := (main G 2).1 hg
  refine ⟨by simpa only [zpow_ofNat] using ex y, fun u v h => ?_⟩
  simpa only [zpow_ofNat] using (inv u v h).2 y

/-- x.grp.foundations.exponents.14.solution -/
theorem seven_three_relations :
    (∀ (G : Type*) [Group G] (a b : G), a ^ 7 = 1 → b ^ 3 = 1 → b * a = a ^ 2 * b →
      (∀ j : ℕ, b * a ^ j = a ^ (2 * j) * b) ∧
      (∀ i j : ℕ, b ^ i * a ^ j = a ^ (2 ^ i * j) * b ^ i) ∧
      (∀ n : ℕ, 1 ≤ n → (a * b) ^ n = a ^ (2 ^ n - 1) * b ^ n) ∧
      (a * b) ^ 2 = a ^ 3 * b ^ 2 ∧ (a * b) ^ 3 = 1 ∧ (a * b ^ 2) ^ 3 = 1 ∧
      (a ≠ 1 → orderOf (a * b) = 3)) ∧
    (bb * aa = aa ^ 2 * bb ∧ (∀ x : ZMod 7, (bb * aa * bb⁻¹) x = x + 2) ∧
      orderOf aa = 7 ∧ orderOf bb = 3 ∧ closure {aa, bb} = Aff ∧ Nat.card Aff = 21 ∧
      (∀ f : Perm (ZMod 7), f ∈ Aff ↔ ∃ i : Fin 3, ∃ t : ZMod 7, ∀ x, f x = 2 ^ i.val * x + t)) := by
  constructor
  · intro G _ a b ha hb hr
    have h1 : ∀ j : ℕ, b * a ^ j = a ^ (2 * j) * b := by
      intro j
      have : SemiconjBy b a (a ^ 2) := hr
      rw [pow_mul]; exact this.pow_right j
    have h2 : ∀ i j : ℕ, b ^ i * a ^ j = a ^ (2 ^ i * j) * b ^ i := by
      intro i
      induction i with
      | zero => intro j; simp
      | succ i ih =>
        intro j
        rw [pow_succ' b i, mul_assoc, ih, ← mul_assoc, h1, mul_assoc]
        congr 2
        rw [pow_succ]; ring
    have h3 : ∀ n : ℕ, 1 ≤ n → (a * b) ^ n = a ^ (2 ^ n - 1) * b ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ n _ ih =>
        have e : 2 ^ (n + 1) - 1 = (2 ^ n - 1) + 2 ^ n := by
          have := Nat.one_le_two_pow (n := n); rw [pow_succ]; omega
        have h := h2 n 1
        rw [pow_one, mul_one] at h
        rw [pow_succ, ih, e, pow_add a, pow_succ b, mul_assoc, ← mul_assoc (b ^ n), h]
        simp only [mul_assoc]
    have s2 : (a * b) ^ 2 = a ^ 3 * b ^ 2 := h3 2 (by norm_num)
    have s3 : (a * b) ^ 3 = 1 := by
      rw [h3 3 (by norm_num), hb, mul_one]; exact ha
    have s4 : (a * b ^ 2) ^ 3 = 1 := by
      have q : ∀ j : ℕ, b ^ 2 * a ^ j = a ^ (4 * j) * b ^ 2 := fun j => h2 2 j
      have e2 : (a * b ^ 2) ^ 2 = a ^ 5 * b ^ 4 := by
        have h := q 1
        rw [pow_one] at h
        rw [pow_two, mul_assoc, ← mul_assoc (b ^ 2), h, mul_assoc, ← pow_add, ← mul_assoc,
          ← pow_succ']
      have e3 : (a * b ^ 2) ^ 3 = a ^ 21 * b ^ 6 := by
        have h : b ^ 4 * a = a ^ 16 * b ^ 4 := by simpa using h2 4 1
        rw [pow_succ, e2, mul_assoc, ← mul_assoc (b ^ 4), h, mul_assoc, ← pow_add, ← mul_assoc,
          ← pow_add]
      rw [e3, show 21 = 7 * 3 by norm_num, show 6 = 3 * 2 by norm_num, pow_mul, pow_mul, ha, hb,
        one_pow, one_pow, mul_one]
    refine ⟨h1, h2, h3, s2, s3, s4, fun hne => ?_⟩
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    refine orderOf_eq_prime s3 (fun h => hne ?_)
    have hb' : b = a⁻¹ := eq_inv_of_mul_eq_one_right h
    rw [hb', inv_mul_cancel, pow_two, mul_assoc, mul_inv_cancel, mul_one] at hr
    exact hr.symm
  · refine ⟨by unfold aa bb; decide, by unfold aa bb; decide, orderOf_aa, orderOf_bb, ?_, card_Aff,
      fun f => Iff.rfl⟩
    refine le_antisymm ((closure_le _).2 ?_) ?_
    · rintro x (rfl | rfl)
      exacts [aa_mem, bb_mem]
    · rintro f ⟨i, t, hf⟩
      have : f = aa ^ t.val * bb ^ i.val := by
        have key : ∀ (i : Fin 3) (t x : ZMod 7), (aa ^ t.val * bb ^ i.val) x = 2 ^ i.val * x + t := by
          unfold aa bb; decide
        ext1 x; rw [hf, key]
      rw [this]
      exact mul_mem (pow_mem (subset_closure (by simp)) _) (pow_mem (subset_closure (by simp)) _)

/-- x.grp.foundations.exponents.15.solution -/
theorem commuting_squares_in_S4 :
    (let a : Perm (Fin 4) := c[0, 1, 2, 3]; let b : Perm (Fin 4) := c[0, 1, 3, 2];
      a ^ 2 = c[0, 2] * c[1, 3] ∧ b ^ 2 = c[0, 3] * c[1, 2] ∧ a ^ 2 ≠ 1 ∧ b ^ 2 ≠ 1 ∧
      a ^ 2 * b ^ 2 = c[0, 1] * c[2, 3] ∧ b ^ 2 * a ^ 2 = c[0, 1] * c[2, 3] ∧
      a * b = c[0, 2, 1] ∧ b * a = c[0, 3, 1] ∧ a * b ≠ b * a) ∧
    (let V : Finset (Perm (Fin 4)) := {1, c[0, 1] * c[2, 3], c[0, 2] * c[1, 3], c[0, 3] * c[1, 2]};
      V.card = 4 ∧ (∀ x ∈ V, ∀ y ∈ V, x * y = y * x ∧ x * y ∈ V) ∧
      (Finset.univ.filter (fun x : Perm (Fin 4) => x ^ 4 = 1 ∧ x ^ 2 ≠ 1)).card = 6 ∧
      (∀ x : Perm (Fin 4), x ^ 4 = 1 → x ^ 2 ≠ 1 → x ^ 2 ∈ V)) ∧
    (∀ x y : Perm (Fin 4), orderOf x = 4 → orderOf y = 4 → x * y ≠ y * x →
      x ^ 2 ≠ 1 ∧ y ^ 2 ≠ 1 ∧ x ^ 2 * y ^ 2 = y ^ 2 * x ^ 2) := by
  have sq : ∀ x : Perm (Fin 4), x ^ 4 = 1 → x ^ 2 ≠ 1 → x ^ 2 ∈ ({1, c[0, 1] * c[2, 3],
      c[0, 2] * c[1, 3], c[0, 3] * c[1, 2]} : Finset (Perm (Fin 4))) := by decide
  have com : ∀ x ∈ ({1, c[0, 1] * c[2, 3], c[0, 2] * c[1, 3], c[0, 3] * c[1, 2]} :
      Finset (Perm (Fin 4))), ∀ y ∈ ({1, c[0, 1] * c[2, 3], c[0, 2] * c[1, 3], c[0, 3] * c[1, 2]} :
      Finset (Perm (Fin 4))), x * y = y * x ∧ x * y ∈ ({1, c[0, 1] * c[2, 3], c[0, 2] * c[1, 3],
      c[0, 3] * c[1, 2]} : Finset (Perm (Fin 4))) := by decide
  refine ⟨by decide, ⟨by decide, com, by decide, sq⟩, fun x y hx hy _ => ?_⟩
  have f : ∀ z : Perm (Fin 4), orderOf z = 4 → z ^ 4 = 1 ∧ z ^ 2 ≠ 1 := fun z hz =>
    ⟨by have h := pow_orderOf_eq_one z; rwa [hz] at h, pow_ne_one_of_lt_orderOf two_ne_zero (by omega)⟩
  obtain ⟨x4, x2⟩ := f x hx
  obtain ⟨y4, y2⟩ := f y hy
  exact ⟨x2, y2, (com _ (sq x x4 x2) _ (sq y y4 y2)).1⟩

/-- `n` belongs to `L(G)`. -/
def InL (G : Type*) [Group G] (n : ℤ) : Prop := ∀ a b : G, (a * b) ^ n = a ^ n * b ^ n

/-- The group of `27` triples. -/
@[ext] structure H27 where
  a : ZMod 3
  b : ZMod 3
  c : ZMod 3
deriving DecidableEq

instance : Fintype H27 :=
  Fintype.ofEquiv (ZMod 3 × ZMod 3 × ZMod 3)
    ⟨fun p => ⟨p.1, p.2.1, p.2.2⟩, fun x => (x.a, x.b, x.c), fun _ => rfl, fun _ => rfl⟩
instance : Mul H27 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩⟩
instance : One H27 := ⟨⟨0, 0, 0⟩⟩
instance : Inv H27 := ⟨fun x => ⟨-x.a, -x.b, -x.c + x.a * x.b⟩⟩
instance : Group H27 := Group.ofLeftAxioms
  (fun x y z => by
    show H27.mk _ _ _ = H27.mk _ _ _
    ext
    · exact add_assoc _ _ _
    · exact add_assoc _ _ _
    · show x.c + y.c + x.a * y.b + z.c + (x.a + y.a) * z.b =
        x.c + (y.c + z.c + y.a * z.b) + x.a * (y.b + z.b)
      ring)
  (by decide) (by decide)

lemma H27_cube : ∀ x : H27, x ^ 3 = 1 := by decide

lemma H27_ne : (⟨1, 0, 0⟩ : H27) ≠ 1 := by decide

lemma L_closed (G : Type*) [Group G] :
    InL G 0 ∧ InL G 1 ∧ (∀ m n, InL G m → InL G n → InL G (m * n)) ∧
      (∀ n, InL G n → InL G (1 - n)) := by
  refine ⟨fun a b => by simp, fun a b => by simp, fun m n hm hn a b => ?_, fun n hn => ?_⟩
  · rw [zpow_mul, hm, hn, ← zpow_mul, ← zpow_mul]
  · have shift : ∀ a b : G, (b * a) ^ (n - 1) = a ^ (n - 1) * b ^ (n - 1) := by
      intro a b
      have h : (a * b) ^ n = a * (b * a) ^ (n - 1) * b := by
        have e := conj_zpow (a := a) (b := b * a) (i := n)
        rw [show a * (b * a) * a⁻¹ = a * b by group] at e
        rw [e, show (b * a) ^ n = (b * a) ^ (n - 1) * (b * a) by
          rw [← zpow_add_one, sub_add_cancel]]
        group
      rw [hn] at h
      have h2 : a ^ n * b ^ n = a * (a ^ (n - 1) * b ^ (n - 1)) * b := by
        rw [show a ^ n = a * a ^ (n - 1) by rw [← zpow_one_add, add_sub_cancel],
          show b ^ n = b ^ (n - 1) * b by rw [← zpow_add_one, sub_add_cancel]]
        simp only [mul_assoc]
      rw [h2] at h
      exact (mul_left_cancel (mul_right_cancel h)).symm
    intro x y
    have := congrArg (·⁻¹) (shift y x)
    simpa only [mul_inv_rev, ← zpow_neg, neg_sub] using this

lemma L_two {G : Type*} [Group G] (h : InL G 2) (a b : G) : a * b = b * a := by
  have := h b a
  simp only [zpow_two, mul_assoc] at this
  have := mul_left_cancel this
  rw [← mul_assoc, ← mul_assoc] at this
  exact mul_right_cancel this

lemma L_three {G : Type*} [Group G] (n : ℤ) (h0 : InL G n) (h1 : InL G (n + 1))
    (h2 : InL G (n + 2)) (a b : G) : a * b = b * a := by
  have key : ∀ m : ℤ, InL G m → InL G (m + 1) → b ^ m * a = a * b ^ m := by
    intro m hm hm1
    have e := hm1 a b
    rw [zpow_add_one, hm, zpow_add_one, zpow_add_one] at e
    have e' : a ^ m * (b ^ m * a) * b = a ^ m * (a * b ^ m) * b := by
      simpa only [mul_assoc] using e
    exact mul_left_cancel (mul_right_cancel e')
  have k0 := key n h0 h1
  have k1 := key (n + 1) h1 (by rwa [add_assoc])
  rw [add_comm, zpow_one_add, mul_assoc, k0, ← mul_assoc, ← mul_assoc] at k1
  exact (mul_right_cancel k1).symm

lemma L_mod {G : Type*} [Group G] (m : ℕ) (hm : ∀ x : G, x ^ m = 1) (n n' : ℤ)
    (h : n % m = n' % m) : InL G n ↔ InL G n' := by
  have red : ∀ (x : G) (k : ℤ), x ^ k = x ^ (k % (m : ℤ)) := by
    intro x k
    conv_lhs => rw [← Int.emod_add_mul_ediv k m]
    rw [zpow_add, zpow_mul, zpow_natCast, hm, one_zpow, mul_one]
  unfold InL
  refine forall₂_congr (fun a b => ?_)
  rw [red (a * b) n, red a n, red b n, red (a * b) n', red a n', red b n', h]

lemma L_one_side {G : Type*} [Group G] (m : ℕ) (hm : ∀ x : G, x ^ m = 1) (n : ℤ)
    (h : n % m = 0 % m ∨ n % m = 1 % m) : InL G n := by
  rcases h with h | h
  · exact (L_mod m hm n 0 h).2 (L_closed G).1
  · exact (L_mod m hm n 1 h).2 (L_closed G).2.1

lemma L_four (G : Type*) [Group G] (h4 : ∀ x : G, x ^ 4 = 1) (hne : ∃ a b : G, a * b ≠ b * a)
    (n : ℤ) : InL G n ↔ n % 4 = 0 ∨ n % 4 = 1 := by
  obtain ⟨a, b, hab⟩ := hne
  have h2 : ¬ InL G 2 := fun h => hab (L_two h a b)
  have h3 : ¬ InL G 3 := by
    intro h
    have hm : InL G (-1) := (L_mod 4 h4 3 (-1) (by decide)).1 h
    exact h2 ((L_closed G).2.2.2 _ hm)
  constructor
  · intro h
    have key : ∀ r : ℤ, n % 4 = r % 4 → InL G r := fun r hr => (L_mod 4 h4 n r hr).1 h
    have : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases this with h' | h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr h'
    · exact absurd (key 2 (by omega)) h2
    · exact absurd (key 3 (by omega)) h3
  · intro h
    refine L_one_side 4 h4 n ?_
    push_cast; omega

/-- x.grp.foundations.exponents.16.solution -/
theorem power_laws_survey :
    (∀ (G : Type*) [Group G], InL G 0 ∧ InL G 1 ∧ (∀ m n, InL G m → InL G n → InL G (m * n)) ∧
      (∀ n, InL G n → InL G (1 - n))) ∧
    (∀ (G : Type*) [Group G], (∃ a b : G, a * b ≠ b * a) → ¬ InL G 2 ∧ ¬ InL G (-1) ∧
      ∀ n : ℤ, ¬ (InL G n ∧ InL G (n + 1) ∧ InL G (n + 2))) ∧
    (∀ n : ℤ, InL (Perm (Fin 3)) n ↔ n % 6 = 0 ∨ n % 6 = 1) ∧
    (∀ n : ℤ, InL (DihedralGroup 4) n ↔ n % 4 = 0 ∨ n % 4 = 1) ∧
    (∀ n : ℤ, InL (QuaternionGroup 2) n ↔ n % 4 = 0 ∨ n % 4 = 1) ∧
    (IsLeast {m : ℕ | 1 ≤ m ∧ ∀ x : Perm (Fin 3), x ^ m = 1} 6 ∧
      IsLeast {m : ℕ | 1 ≤ m ∧ ∀ x : DihedralGroup 4, x ^ m = 1} 4 ∧
      IsLeast {m : ℕ | 1 ≤ m ∧ ∀ x : QuaternionGroup 2, x ^ m = 1} 4) ∧
    (∀ (G : Type*) [Group G] (m : ℕ), (∀ x : G, x ^ m = 1) → ∀ n : ℤ,
      n % m = 0 % m ∨ n % m = 1 % m → InL G n) ∧
    ((∃ a b : QuaternionGroup 2 × Multiplicative (ZMod 3), a * b ≠ b * a) ∧
      IsLeast {m : ℕ | 1 ≤ m ∧ ∀ x : QuaternionGroup 2 × Multiplicative (ZMod 3), x ^ m = 1} 12 ∧
      (∀ n : ℤ, InL (QuaternionGroup 2 × Multiplicative (ZMod 3)) n ↔ n % 4 = 0 ∨ n % 4 = 1) ∧
      InL (QuaternionGroup 2 × Multiplicative (ZMod 3)) 4 ∧ ¬ ((4 : ℤ) % 12 = 0 ∨ (4 : ℤ) % 12 = 1)) ∧
    (Nat.card H27 = 27 ∧ (∃ a b : H27 × Multiplicative (ZMod 2), a * b ≠ b * a) ∧
      IsLeast {m : ℕ | 1 ≤ m ∧ ∀ x : H27 × Multiplicative (ZMod 2), x ^ m = 1} 6 ∧
      InL (H27 × Multiplicative (ZMod 2)) 3 ∧ ¬ ((3 : ℤ) % 6 = 0 ∨ (3 : ℤ) % 6 = 1)) := by
  have nab : ∀ (G : Type _) [Group G], (∃ a b : G, a * b ≠ b * a) → ¬ InL G 2 ∧ ¬ InL G (-1) ∧
      ∀ n : ℤ, ¬ (InL G n ∧ InL G (n + 1) ∧ InL G (n + 2)) := by
    rintro G _ ⟨a, b, hab⟩
    refine ⟨fun h => hab (L_two h a b), fun h => hab (L_two ?_ a b),
      fun n ⟨h0, h1, h2⟩ => hab (L_three n h0 h1 h2 a b)⟩
    exact (L_closed G).2.2.2 _ h
  have s3 : ∀ n : ℤ, InL (Perm (Fin 3)) n ↔ n % 6 = 0 ∨ n % 6 = 1 := by
    intro n
    have h6 : ∀ x : Perm (Fin 3), x ^ 6 = 1 := by decide
    have r : InL (Perm (Fin 3)) n ↔ InL (Perm (Fin 3)) ((n % 6).toNat : ℤ) :=
      L_mod 6 h6 _ _ (by push_cast; omega)
    have nat : ∀ k : Fin 6, (∀ a b : Perm (Fin 3), (a * b) ^ k.val = a ^ k.val * b ^ k.val) ↔
        k.val = 0 ∨ k.val = 1 := by decide
    have hk : (n % 6).toNat < 6 := by omega
    rw [r]
    unfold InL
    simp only [zpow_natCast]
    rw [nat ⟨_, hk⟩]
    show (n % 6).toNat = 0 ∨ (n % 6).toNat = 1 ↔ _
    omega
  have q8 : ∀ x : QuaternionGroup 2, x ^ 4 = 1 := by decide
  have q8n : ∃ a b : QuaternionGroup 2, a * b ≠ b * a := by decide
  have le3 : IsLeast {m : ℕ | 1 ≤ m ∧ ∀ x : Perm (Fin 3), x ^ m = 1} 6 := by
    refine ⟨⟨by norm_num, by decide⟩, fun m ⟨h0, hm⟩ => ?_⟩
    by_contra h
    have : ∀ k : Fin 6, 1 ≤ k.val → ¬ ∀ x : Perm (Fin 3), x ^ k.val = 1 := by decide
    exact this ⟨m, by omega⟩ h0 hm
  have le4 : IsLeast {m : ℕ | 1 ≤ m ∧ ∀ x : DihedralGroup 4, x ^ m = 1} 4 := by
    refine ⟨⟨by norm_num, by decide⟩, fun m ⟨h0, hm⟩ => ?_⟩
    by_contra h
    have : ∀ k : Fin 4, 1 ≤ k.val → ¬ ∀ x : DihedralGroup 4, x ^ k.val = 1 := by decide
    exact this ⟨m, by omega⟩ h0 hm
  have leq : IsLeast {m : ℕ | 1 ≤ m ∧ ∀ x : QuaternionGroup 2, x ^ m = 1} 4 := by
    refine ⟨⟨by norm_num, q8⟩, fun m ⟨h0, hm⟩ => ?_⟩
    by_contra h
    have : ∀ k : Fin 4, 1 ≤ k.val → ¬ ∀ x : QuaternionGroup 2, x ^ k.val = 1 := by decide
    exact this ⟨m, by omega⟩ h0 hm
  refine ⟨L_closed, nab, s3, ?_, ?_, ⟨le3, le4, leq⟩,
    fun G _ m hm n h => L_one_side m hm n h, ?_, ?_⟩
  · exact L_four _ (by decide) (by decide)
  · exact L_four _ q8 q8n
  · have l4 : ∀ n : ℤ, InL (QuaternionGroup 2 × Multiplicative (ZMod 3)) n ↔
        n % 4 = 0 ∨ n % 4 = 1 := by
      intro n
      constructor
      · intro h
        refine (L_four _ q8 q8n n).1 (fun a b => ?_)
        exact congrArg Prod.fst (h (a, 1) (b, 1))
      · intro h a b
        refine Prod.ext ((L_four _ q8 q8n n).2 h a.1 b.1) ?_
        exact mul_zpow a.2 b.2 n
    refine ⟨?_, ⟨⟨by norm_num, by decide⟩, ?_⟩, l4, (l4 4).2 (by decide), by decide⟩
    · obtain ⟨a, b, h⟩ := q8n
      exact ⟨(a, 1), (b, 1), fun e => h (congrArg Prod.fst e)⟩
    · rintro m ⟨_, hm⟩
      have h1 : orderOf ((QuaternionGroup.a 1, Multiplicative.ofAdd 1) :
          QuaternionGroup 2 × Multiplicative (ZMod 3)) = 12 := by
        rw [Prod.orderOf, QuaternionGroup.orderOf_a_one, orderOf_ofAdd_eq_addOrderOf,
          ZMod.addOrderOf_one]
        rfl
      have := orderOf_dvd_of_pow_eq_one (hm (QuaternionGroup.a 1, Multiplicative.ofAdd 1))
      rw [h1] at this
      exact Nat.le_of_dvd (by omega) this
  · have hn : ∃ a b : H27, a * b ≠ b * a := by decide
    have c2 : ∀ x : Multiplicative (ZMod 2), x ^ 2 = 1 := by decide
    have h6 : ∀ x : H27 × Multiplicative (ZMod 2), x ^ 6 = 1 := by
      intro x
      refine Prod.ext ?_ ?_
      · show x.1 ^ (3 * 2) = 1
        rw [pow_mul, H27_cube, one_pow]
      · show x.2 ^ (2 * 3) = 1
        rw [pow_mul, c2, one_pow]
    refine ⟨?_, ?_, ⟨⟨by norm_num, h6⟩, ?_⟩, ?_, by decide⟩
    · rw [Nat.card_eq_fintype_card]; rfl
    · obtain ⟨a, b, h⟩ := hn
      exact ⟨(a, 1), (b, 1), fun e => h (congrArg Prod.fst e)⟩
    · rintro m ⟨h0, hm⟩
      have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
      have o1 : orderOf (⟨1, 0, 0⟩ : H27) = 3 := orderOf_eq_prime (H27_cube _) H27_ne
      have o2 : orderOf (Multiplicative.ofAdd (1 : ZMod 2)) = 2 := by
        rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
      have h3 := orderOf_dvd_of_pow_eq_one (congrArg Prod.fst (hm (⟨1, 0, 0⟩, 1)))
      have h2 := orderOf_dvd_of_pow_eq_one
        (congrArg Prod.snd (hm (1, Multiplicative.ofAdd (1 : ZMod 2))))
      rw [o1] at h3
      rw [o2] at h2
      omega
    · intro a b
      refine Prod.ext ?_ ?_
      · show (a.1 * b.1) ^ (3 : ℤ) = a.1 ^ (3 : ℤ) * b.1 ^ (3 : ℤ)
        simp only [zpow_ofNat, H27_cube, mul_one]
      · exact mul_zpow a.2 b.2 3

end Arche.Lessons.Sol.L1.B48
