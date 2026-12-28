import Arche.Lessons.Catalogue.Sylow.OrderTwelve
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Perm.Closure
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-! Witnesses of false claims about Sylow subgroups. -/

namespace Arche.Lessons.Sol.L5.B28

open Equiv Subgroup

abbrev S3 := Perm (Fin 3)
abbrev S4 := Perm (Fin 4)

lemma cardS3 : Nat.card S3 = 6 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl

lemma cardS4 : Nat.card S4 = 24 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl

/-- Groups of order less than `6` are commutative. -/
lemma comm_of_lt_six {G : Type*} [Group G] [Finite G] (h : Nat.card G < 6) (a b : G) :
    a * b = b * a := by
  have hpos : 0 < Nat.card G := Nat.card_pos
  have cyc : ∀ p : ℕ, p.Prime → Nat.card G = p → a * b = b * a := by
    intro p hp hc
    have : Fact p.Prime := ⟨hp⟩
    have := isCyclic_of_prime_card hc
    exact (IsCyclic.commGroup (α := G)).mul_comm a b
  interval_cases hc : Nat.card G
  · have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp hc).1
    exact Subsingleton.elim _ _
  · exact cyc 2 Nat.prime_two rfl
  · exact cyc 3 Nat.prime_three rfl
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have := IsPGroup.isMulCommutative_of_card_eq_prime_sq (G := G) (p := 2) (by rw [hc]; rfl)
    exact this.is_comm.comm a b
  · exact cyc 5 Nat.prime_five rfl

/-! ### A normal subgroup of each prime power order -/

lemma order_two_S3 (H : Subgroup S3) (hH : Nat.card H = 2) :
    H = zpowers (swap 0 1) ∨ H = zpowers (swap 0 2) ∨ H = zpowers (swap 1 2) := by
  obtain ⟨x, y, hxy, hu⟩ := Nat.card_eq_two_iff.mp hH
  obtain ⟨g, hg⟩ : ∃ g : H, g ≠ 1 := by
    by_cases hx : x = 1
    · exact ⟨y, fun h => hxy (hx.trans h.symm)⟩
    · exact ⟨x, hx⟩
  have hg1 : (g : S3) ≠ 1 := fun h => hg (Subtype.ext h)
  have hg2 : (g : S3) ^ 2 = 1 := by
    have : g ^ 2 = 1 := by rw [← hH]; exact pow_card_eq_one'
    simpa using congrArg Subtype.val this
  have key : ∀ g : S3, g ≠ 1 → g ^ 2 = 1 → g = swap 0 1 ∨ g = swap 0 2 ∨ g = swap 1 2 := by
    decide
  have gen : H = zpowers (g : S3) := by
    refine (eq_of_le_of_card_ge (zpowers_le.mpr g.2) ?_).symm
    have : orderOf (g : S3) = 2 := orderOf_eq_prime hg2 hg1
    rw [Nat.card_zpowers, this, hH]
  rcases key g hg1 hg2 with h | h | h <;> rw [h] at gen <;> simp [gen]

lemma card_zpowers_swap {n : ℕ} (i j : Fin n) (h : i ≠ j) :
    Nat.card (zpowers (swap i j)) = 2 := by
  rw [Nat.card_zpowers]
  refine orderOf_eq_prime ?_ ?_
  · rw [pow_two]; exact swap_mul_self i j
  · exact fun e => h (swap_eq_refl_iff.mp e)

/-- `grp.sylow.false-normal-subgroup-of-each-p-power-order.witness` -/
theorem normalSubgroupOfEachPPowerOrder :
    -- the three subgroups of order 2 of `S₃`, one carried to another, none normal
    (∀ H : Subgroup S3, Nat.card H = 2 ↔
        H = zpowers (swap 0 1) ∨ H = zpowers (swap 0 2) ∨ H = zpowers (swap 1 2)) ∧
    (zpowers (swap 0 1 : S3)).map (MulAut.conj (swap 0 2 : S3)).toMonoidHom
        = zpowers (swap 1 2) ∧
    zpowers (swap 0 1 : S3) ≠ zpowers (swap 1 2) ∧
    (∀ H : Subgroup S3, Nat.card H = 2 → ¬ H.Normal) ∧
    -- `k = n`: `2` is the full power of `2` dividing `6`
    (Nat.card S3 = 6 ∧ 2 ^ 1 ∣ 6 ∧ ¬ 2 ^ 2 ∣ 6) ∧
    -- no group of order less than 6 is a witness
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 6 →
      (∀ a b : G, a * b = b * a) ∧ (∀ H : Subgroup G, H.Normal) ∧
      ∀ p k : ℕ, p.Prime → p ^ k ∣ Nat.card G →
        ∃ H : Subgroup G, H.Normal ∧ Nat.card H = p ^ k) ∧
    -- the claim is false
    ¬ (∀ (G : Type) [Group G] [Finite G] (p k : ℕ), p.Prime → p ^ k ∣ Nat.card G →
        ∃ H : Subgroup G, H.Normal ∧ Nat.card H = p ^ k) := by
  have conj : (zpowers (swap 0 1 : S3)).map (MulAut.conj (swap 0 2 : S3)).toMonoidHom
      = zpowers (swap 1 2) := by
    rw [MonoidHom.map_zpowers]
    congr 1
    show (swap 0 2 : S3) * swap 0 1 * (swap 0 2)⁻¹ = swap 1 2
    decide
  have ne : zpowers (swap 0 1 : S3) ≠ zpowers (swap 1 2) := by
    intro h
    have m : (swap 0 1 : S3) ∈ zpowers (swap 1 2 : S3) := h ▸ mem_zpowers _
    rw [← mem_powers_iff_mem_zpowers, mem_powers_iff_mem_range_orderOf,
      orderOf_eq_prime (p := 2) (x := (swap 1 2 : S3)) (by decide) (by decide)] at m
    revert m; decide
  have nn : ∀ H : Subgroup S3, Nat.card H = 2 → ¬ H.Normal := by
    intro H hH hn
    have no : ∀ s t g : S3, H = zpowers s → g * s * g⁻¹ = t → t ≠ 1 → t ≠ s →
        orderOf s = 2 → False := by
      intro s t g hs hgt ht1 hts ho
      have : t ∈ H := hgt ▸ hn.conj_mem s (hs ▸ mem_zpowers s) g
      rw [hs, ← mem_powers_iff_mem_zpowers, mem_powers_iff_mem_range_orderOf, ho] at this
      obtain ⟨k, hk, e⟩ := Finset.mem_image.mp this
      have : k < 2 := Finset.mem_range.mp hk
      interval_cases k
      · exact ht1 (by simpa using e.symm)
      · exact hts (by simpa using e.symm)
    rcases order_two_S3 H hH with h | h | h
    · exact no _ (swap 1 2) (swap 0 2) h (by decide) (by decide) (by decide)
        (orderOf_eq_prime (by decide) (by decide))
    · exact no _ (swap 1 2) (swap 0 1) h (by decide) (by decide) (by decide)
        (orderOf_eq_prime (by decide) (by decide))
    · exact no _ (swap 0 2) (swap 0 1) h (by decide) (by decide) (by decide)
        (orderOf_eq_prime (by decide) (by decide))
  refine ⟨fun H => ⟨order_two_S3 H, ?_⟩, conj, ne, nn, ⟨cardS3, by decide, by decide⟩, ?_, ?_⟩
  · rintro (rfl | rfl | rfl) <;> exact card_zpowers_swap _ _ (by decide)
  · intro G _ _ h
    have comm := comm_of_lt_six h
    have nor : ∀ H : Subgroup G, H.Normal := fun H =>
      ⟨fun x hx g => by rw [comm g x, mul_inv_cancel_right]; exact hx⟩
    refine ⟨comm, nor, fun p k hp hd => ?_⟩
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime p hd
    exact ⟨H, nor H, hH⟩
  · intro claim
    obtain ⟨H, hn, hc⟩ := claim S3 2 1 Nat.prime_two (by rw [cardS3]; decide)
    exact nn H (by simpa using hc) hn

/-! ### A `p`-subgroup normalising a `p`-subgroup -/

abbrev C2 := Multiplicative (ZMod 2)
abbrev V4 := Multiplicative (ZMod 2 × ZMod 2)

lemma cardC2 : Nat.card C2 = 2 := by
  rw [Nat.card_eq_fintype_card]; rfl

lemma cardV4 : Nat.card V4 = 4 := by
  rw [Nat.card_eq_fintype_card]; rfl

lemma sqV4 : ∀ x : V4, x ^ 2 = 1 := by decide

lemma orderV4 (x : V4) (hx : x ≠ 1) : orderOf x = 2 := orderOf_eq_prime (sqV4 x) hx

lemma mem_zpowersV4 (x y : V4) : y ∈ zpowers x ↔ y = 1 ∨ y = x := by
  constructor
  · intro h
    by_cases hx : x = 1
    · subst hx; rw [zpowers_one_eq_bot, mem_bot] at h; exact Or.inl h
    rw [← mem_powers_iff_mem_zpowers, mem_powers_iff_mem_range_orderOf, orderV4 x hx] at h
    obtain ⟨k, hk, e⟩ := Finset.mem_image.mp h
    have : k < 2 := Finset.mem_range.mp hk
    interval_cases k
    · exact Or.inl (by simpa using e.symm)
    · exact Or.inr (by simpa using e.symm)
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact mem_zpowers _

/-- `grp.sylow.false-normalising-p-subgroup-lies-inside.witness` -/
theorem normalisingPSubgroupLiesInside :
    -- `C₂`, `R` trivial, `T` the whole group
    (Nat.card C2 = 2 ∧ IsPGroup 2 (⊥ : Subgroup C2) ∧ IsPGroup 2 (⊤ : Subgroup C2) ∧
      (⊤ : Subgroup C2) ≤ normalizer ((⊥ : Subgroup C2) : Set C2) ∧
      ¬ (⊤ : Subgroup C2) ≤ ⊥ ∧
      (⊥ : Subgroup C2).relIndex (normalizer ((⊥ : Subgroup C2) : Set C2)) = 2) ∧
    -- `V₄`, `R = ⟨a⟩` non-trivial, `T = ⟨b⟩`, `RT = V₄`
    (∃ a b : V4, a ≠ 1 ∧ b ≠ 1 ∧ b ≠ a ∧
      (∀ x y : V4, x * y = y * x) ∧
      IsPGroup 2 (zpowers a) ∧ IsPGroup 2 (zpowers b) ∧ zpowers a ≠ ⊥ ∧
      zpowers b ≤ normalizer ((zpowers a : Subgroup V4) : Set V4) ∧
      ¬ zpowers b ≤ zpowers a ∧
      (zpowers a).relIndex (normalizer ((zpowers a : Subgroup V4) : Set V4)) = 2 ∧
      (zpowers a).index = 2 ∧
      zpowers a ⊔ zpowers b = ⊤ ∧ IsPGroup 2 (⊤ : Subgroup V4) ∧
      zpowers a < zpowers a ⊔ zpowers b) ∧
    -- no group of order 1 is a witness
    (∀ (G : Type*) [Group G] [Subsingleton G] (p : ℕ), p.Prime → ∀ R T : Subgroup G,
      T ≤ R ∧ ¬ p ∣ R.relIndex (normalizer (R : Set G))) ∧
    -- in a finite group, `p` divides `[N(R) : R]` for every `p`-subgroup `R` that is not Sylow
    (∀ (G : Type*) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (R : Subgroup G), IsPGroup p R →
      (¬ ∃ P : Sylow p G, P.toSubgroup = R) → p ∣ R.relIndex (normalizer (R : Set G))) ∧
    -- the claim is false
    ¬ (∀ (G : Type) [Group G] [Finite G] (p : ℕ), p.Prime → ∀ R T : Subgroup G,
        IsPGroup p R → IsPGroup p T → T ≤ normalizer (R : Set G) →
          T ≤ R ∧ ¬ p ∣ R.relIndex (normalizer (R : Set G))) := by
  have normTop : ∀ (G : Type) [CommGroup G] (H : Subgroup G), normalizer (H : Set G) = ⊤ :=
    fun G _ H => normalizer_eq_top_iff.mpr inferInstance
  have c2 : IsPGroup 2 (⊥ : Subgroup C2) ∧ IsPGroup 2 (⊤ : Subgroup C2) ∧
      (⊤ : Subgroup C2) ≤ normalizer ((⊥ : Subgroup C2) : Set C2) ∧
      ¬ (⊤ : Subgroup C2) ≤ ⊥ ∧
      (⊥ : Subgroup C2).relIndex (normalizer ((⊥ : Subgroup C2) : Set C2)) = 2 := by
    refine ⟨IsPGroup.of_bot, ?_, ?_, ?_, ?_⟩
    · exact IsPGroup.of_card (n := 1) (by rw [card_top, cardC2]; rfl)
    · rw [normTop C2]
    · intro h
      have : (Multiplicative.ofAdd (1 : ZMod 2)) = 1 := h (mem_top _)
      revert this; decide
    · rw [normTop C2, relIndex_top_right, index_bot, cardC2]
  refine ⟨⟨cardC2, c2⟩, ?_, ?_, ?_, ?_⟩
  · set a : V4 := Multiplicative.ofAdd (1, 0) with ha
    set b : V4 := Multiplicative.ofAdd (0, 1) with hb
    have a1 : a ≠ 1 := by rw [ha]; decide
    have b1 : b ≠ 1 := by rw [hb]; decide
    have ba : b ≠ a := by rw [ha, hb]; decide
    have cz : ∀ x : V4, x ≠ 1 → Nat.card (zpowers x) = 2 := fun x hx => by
      rw [Nat.card_zpowers, orderV4 x hx]
    have nb : ¬ zpowers b ≤ zpowers a := by
      intro h
      rcases (mem_zpowersV4 a b).mp (h (mem_zpowers b)) with h | h
      exacts [b1 h, ba h]
    have idx : (zpowers a).index = 2 := by
      have := (zpowers a).card_mul_index
      rw [cz a a1, cardV4] at this; omega
    have sup : zpowers a ⊔ zpowers b = ⊤ := by
      have gen : ∀ x : V4, x = 1 ∨ x = a ∨ x = b ∨ x = a * b := by rw [ha, hb]; decide
      refine eq_top_iff.mpr fun x _ => ?_
      have ma : a ∈ zpowers a ⊔ zpowers b := mem_sup_left (mem_zpowers a)
      have mb : b ∈ zpowers a ⊔ zpowers b := mem_sup_right (mem_zpowers b)
      rcases gen x with h | h | h | h <;> rw [h]
      exacts [one_mem _, ma, mb, mul_mem ma mb]
    refine ⟨a, b, a1, b1, ba, mul_comm, ?_, ?_, ?_, ?_, nb, ?_, idx, sup, ?_, ?_⟩
    · exact IsPGroup.of_card (n := 1) (by rw [cz a a1]; rfl)
    · exact IsPGroup.of_card (n := 1) (by rw [cz b b1]; rfl)
    · exact fun h => a1 (zpowers_eq_bot.mp h)
    · rw [normTop V4]; exact le_top
    · rw [normTop V4, relIndex_top_right, idx]
    · exact IsPGroup.of_card (n := 2) (by rw [card_top, cardV4]; rfl)
    · exact lt_of_le_not_ge le_sup_left fun h => nb (le_sup_right.trans h)
  · intro G _ _ p hp R T
    have : R = ⊤ := Subsingleton.elim _ _
    refine ⟨this ▸ le_top, ?_⟩
    have n : normalizer (R : Set G) = R := Subsingleton.elim _ _
    rw [n, relIndex_self]
    exact hp.not_dvd_one
  · intro G _ _ p _ R hR hS
    obtain ⟨P, hP⟩ := hR.exists_le_sylow
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hR
    have lt : Nat.card R < Nat.card P.toSubgroup := by
      refine lt_of_le_of_ne (card_le_of_le hP) fun h => hS ⟨P, ?_⟩
      exact (eq_of_le_of_card_ge hP h.ge).symm
    have dv : p ^ (n + 1) ∣ Nat.card G := by
      obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp P.isPGroup
      rw [hn, hm] at lt
      have : n < m := (Nat.pow_lt_pow_iff_right (Fact.out : p.Prime).one_lt).mp lt
      exact (pow_dvd_pow p this).trans (hm ▸ card_subgroup_dvd_card P.toSubgroup)
    exact Sylow.prime_dvd_card_quotient_normalizer dv hn
  · intro claim
    obtain ⟨h1, h2, h3, h4, -⟩ := c2
    exact h4 (claim C2 2 Nat.prime_two ⊥ ⊤ h1 h2 h3).1

/-! ### Not simple, yet no normal Sylow subgroup -/

lemma mem_of_normal_sylow {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) (hP : P.Normal) (x : G) (k : ℕ) (hx : orderOf x = p ^ k) : x ∈ P := by
  have : IsPGroup p (zpowers x) := IsPGroup.of_card (n := k) (by rw [Nat.card_zpowers, hx])
  obtain ⟨Q, hQ⟩ := this.exists_le_sylow
  have := Sylow.unique_of_normal P hP
  have e : Q = P := Subsingleton.elim _ _
  exact e ▸ hQ (mem_zpowers x)

lemma card_sylow {G : Type*} [Group G] [Finite G] {p a m : ℕ} [Fact p.Prime]
    (h : Nat.card G = p ^ a * m) (hm : ¬ p ∣ m) (P : Sylow p G) :
    Nat.card P = p ^ a ∧ P.toSubgroup.index = m := by
  have hp : p.Prime := Fact.out
  have m0 : m ≠ 0 := fun e => hm (e ▸ dvd_zero p)
  have c : Nat.card P = p ^ a := by
    rw [P.card_eq_multiplicity, h, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) m0,
      add_apply, hp.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hm, add_zero]
  refine ⟨c, ?_⟩
  have := P.toSubgroup.card_mul_index
  rw [show Nat.card P.toSubgroup = p ^ a from c, h] at this
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) this

/-- If the index of a Sylow `p`-subgroup is below `p`, it is normal. -/
lemma normal_of_lt {G : Type*} [Group G] [Finite G] {p a m : ℕ} [Fact p.Prime]
    (h : Nat.card G = p ^ a * m) (hm0 : 0 < m) (hm : m < p) (P : Sylow p G) : P.Normal := by
  have hp : p.Prime := Fact.out
  have ndvd : ¬ p ∣ m := fun d => absurd (Nat.le_of_dvd hm0 d) (by omega)
  have d := P.card_dvd_index
  rw [(card_sylow h ndvd P).2] at d
  have le : Nat.card (Sylow p G) ≤ m := Nat.le_of_dvd hm0 d
  have md : Nat.card (Sylow p G) % p = 1 % p := card_sylow_modEq_one p G
  have one : Nat.card (Sylow p G) = 1 := by
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hp.one_lt] at md
  have : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.mp one).1
  exact Sylow.normal_of_subsingleton P

lemma not_normal3 {G : Type*} [Group G] [Finite G] (P : Sylow 3 G) (c : Nat.card P = 3)
    (x y : G) (hx : orderOf x = 3) (hy : orderOf y = 3) (h : y ∉ zpowers x) : ¬ P.Normal := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  intro n
  have mx : x ∈ P.toSubgroup := mem_of_normal_sylow P n x 1 (by simpa using hx)
  have my : y ∈ P.toSubgroup := mem_of_normal_sylow P n y 1 (by simpa using hy)
  have : zpowers x = P.toSubgroup := eq_of_le_of_card_ge (zpowers_le.mpr mx)
    (by rw [Nat.card_zpowers, hx]; exact c.le)
  exact h (this ▸ my)

lemma not_mem_zpowers3 {G : Type*} [Group G] [Finite G] (x y : G) (hx : orderOf x = 3)
    (h1 : y ≠ 1) (h2 : y ≠ x) (h3 : y ≠ x ^ 2) : y ∉ zpowers x := by
  intro m
  classical
  rw [← mem_powers_iff_mem_zpowers, mem_powers_iff_mem_range_orderOf, hx] at m
  obtain ⟨k, hk, e⟩ := Finset.mem_image.mp m
  have : k < 3 := Finset.mem_range.mp hk
  interval_cases k
  · exact h1 (by simpa using e.symm)
  · exact h2 (by simpa using e.symm)
  · exact h3 e.symm

/-- A group of order less than `24`, other than the trivial one, has a normal Sylow subgroup. -/
lemma normal_sylow_lt_24 (G : Type*) [Group G] [Finite G] (h1 : 1 < Nat.card G)
    (h2 : Nat.card G < 24) :
    ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card G ∧ ∃ P : Sylow p G, P.Normal := by
  -- prime power order
  have pp : ∀ p a : ℕ, p.Prime → 0 < a → Nat.card G = p ^ a →
      ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card G ∧ ∃ P : Sylow p G, P.Normal := by
    intro p a hp ha hc
    have : Fact p.Prime := ⟨hp⟩
    refine ⟨p, hp, hc ▸ dvd_pow_self p ha.ne', ?_⟩
    obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := G)
    exact ⟨P, normal_of_lt (a := a) (m := 1) (by rw [hc, mul_one]) one_pos hp.one_lt P⟩
  -- index below p
  have lt : ∀ p a m : ℕ, p.Prime → 0 < a → 0 < m → m < p → Nat.card G = p ^ a * m →
      ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card G ∧ ∃ P : Sylow p G, P.Normal := by
    intro p a m hp ha hm0 hm hc
    have : Fact p.Prime := ⟨hp⟩
    refine ⟨p, hp, hc ▸ (dvd_pow_self p ha.ne').mul_right _, ?_⟩
    obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := G)
    exact ⟨P, normal_of_lt hc hm0 hm P⟩
  have twelve : Nat.card G = 12 →
      ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card G ∧ ∃ P : Sylow p G, P.Normal := by
    intro hc
    have one : ∀ p : ℕ, p.Prime → p ∣ 12 → Nat.card (Sylow p G) = 1 →
        ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card G ∧ ∃ P : Sylow p G, P.Normal := by
      intro p hp hd o
      have : Fact p.Prime := ⟨hp⟩
      have : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.mp o).1
      obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := G)
      exact ⟨p, hp, hc ▸ hd, P, Sylow.normal_of_subsingleton P⟩
    rcases (Arche.Lessons.Catalogue.Sylow.OrderTwelve.byCosets G hc).1 with h | h
    · exact one 2 Nat.prime_two (by decide) h
    · exact one 3 Nat.prime_three (by decide) h
  have p2 := Nat.prime_two
  have p3 := Nat.prime_three
  have p5 := Nat.prime_five
  have p7 : Nat.Prime 7 := by norm_num
  have p11 : Nat.Prime 11 := by norm_num
  have p13 : Nat.Prime 13 := by norm_num
  have p17 : Nat.Prime 17 := by norm_num
  have p19 : Nat.Prime 19 := by norm_num
  have p23 : Nat.Prime 23 := by norm_num
  have cases : Nat.card G = 2 ∨ Nat.card G = 3 ∨ Nat.card G = 4 ∨ Nat.card G = 5 ∨
      Nat.card G = 6 ∨ Nat.card G = 7 ∨ Nat.card G = 8 ∨ Nat.card G = 9 ∨ Nat.card G = 10 ∨
      Nat.card G = 11 ∨ Nat.card G = 12 ∨ Nat.card G = 13 ∨ Nat.card G = 14 ∨
      Nat.card G = 15 ∨ Nat.card G = 16 ∨ Nat.card G = 17 ∨ Nat.card G = 18 ∨
      Nat.card G = 19 ∨ Nat.card G = 20 ∨ Nat.card G = 21 ∨ Nat.card G = 22 ∨
      Nat.card G = 23 := by omega
  rcases cases with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  exacts [pp 2 1 p2 one_pos h, pp 3 1 p3 one_pos h, pp 2 2 p2 two_pos h,
    pp 5 1 p5 one_pos h, lt 3 1 2 p3 one_pos two_pos (by norm_num) h, pp 7 1 p7 one_pos h,
    pp 2 3 p2 (by norm_num) h, pp 3 2 p3 two_pos h, lt 5 1 2 p5 one_pos two_pos (by norm_num) h,
    pp 11 1 p11 one_pos h, twelve h, pp 13 1 p13 one_pos h,
    lt 7 1 2 p7 one_pos two_pos (by norm_num) h, lt 5 1 3 p5 one_pos (by norm_num) (by norm_num) h,
    pp 2 4 p2 (by norm_num) h, pp 17 1 p17 one_pos h,
    lt 3 2 2 p3 two_pos two_pos (by norm_num) h, pp 19 1 p19 one_pos h,
    lt 5 1 4 p5 one_pos (by norm_num) (by norm_num) h,
    lt 7 1 3 p7 one_pos (by norm_num) (by norm_num) h,
    lt 11 1 2 p11 one_pos two_pos (by norm_num) h, pp 23 1 p23 one_pos h]

def V : Subgroup S4 where
  carrier := {g | g = 1 ∨ g = swap 0 1 * swap 2 3 ∨ g = swap 0 2 * swap 1 3 ∨
    g = swap 0 3 * swap 1 2}
  one_mem' := Or.inl rfl
  mul_mem' := by
    have h : ∀ a b : S4,
        (a = 1 ∨ a = swap 0 1 * swap 2 3 ∨ a = swap 0 2 * swap 1 3 ∨ a = swap 0 3 * swap 1 2) →
        (b = 1 ∨ b = swap 0 1 * swap 2 3 ∨ b = swap 0 2 * swap 1 3 ∨ b = swap 0 3 * swap 1 2) →
        (a * b = 1 ∨ a * b = swap 0 1 * swap 2 3 ∨ a * b = swap 0 2 * swap 1 3 ∨
          a * b = swap 0 3 * swap 1 2) := by decide
    intro a b ha hb
    exact h a b ha hb
  inv_mem' := by
    have h : ∀ a : S4,
        (a = 1 ∨ a = swap 0 1 * swap 2 3 ∨ a = swap 0 2 * swap 1 3 ∨ a = swap 0 3 * swap 1 2) →
        (a⁻¹ = 1 ∨ a⁻¹ = swap 0 1 * swap 2 3 ∨ a⁻¹ = swap 0 2 * swap 1 3 ∨
          a⁻¹ = swap 0 3 * swap 1 2) := by decide
    intro a ha
    exact h a ha

instance : DecidablePred (· ∈ V) := fun g =>
  inferInstanceAs (Decidable (g = 1 ∨ g = swap 0 1 * swap 2 3 ∨ g = swap 0 2 * swap 1 3 ∨
    g = swap 0 3 * swap 1 2))

set_option maxRecDepth 20000 in
lemma V_normal : V.Normal := by
  have h : ∀ a g : S4, a ∈ V → g * a * g⁻¹ ∈ V := by decide +kernel
  exact ⟨fun a ha g => h a g ha⟩

lemma V_card : Nat.card V = 4 := by
  rw [Nat.card_eq_fintype_card]; decide

/-- `grp.sylow.false-not-simple-means-normal-sylow.witness` -/
theorem notSimpleMeansNormalSylow :
    -- `S₄`: `V` and `A₄` are normal, so it is not simple
    (Nat.card S4 = 24 ∧ V.Normal ∧ Nat.card V = 4 ∧ (alternatingGroup (Fin 4)).Normal ∧
      Nat.card (alternatingGroup (Fin 4)) = 12 ∧ ¬ IsSimpleGroup S4) ∧
    (Nat.card (Sylow 2 S4) = 3 ∧ Nat.card (Sylow 3 S4) = 4) ∧
    (∀ P : Sylow 2 S4, Nat.card P = 8 ∧ ¬ P.Normal) ∧
    (∀ P : Sylow 3 S4, Nat.card P = 3 ∧ ¬ P.Normal) ∧
    (∀ p : ℕ, p.Prime → p ∣ Nat.card S4 → ∀ P : Sylow p S4, ¬ P.Normal) ∧
    -- the trivial group
    (¬ IsSimpleGroup PUnit ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ Nat.card PUnit) ∧
    -- among non-trivial groups no smaller one is a witness
    (∀ (G : Type*) [Group G] [Finite G], 1 < Nat.card G → Nat.card G < 24 →
      ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card G ∧ ∃ P : Sylow p G, P.Normal) ∧
    -- the claim is false
    ¬ (∀ (G : Type) [Group G] [Finite G], ¬ IsSimpleGroup G →
      ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card G ∧ ∃ P : Sylow p G, P.Normal) := by
  have two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have three : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h8 : Nat.card S4 = 2 ^ 3 * 3 := by rw [cardS4]; norm_num
  have h3 : Nat.card S4 = 3 ^ 1 * 8 := by rw [cardS4]; norm_num
  have s2 : ∀ P : Sylow 2 S4, Nat.card P = 8 ∧ ¬ P.Normal := by
    intro P
    have c := (card_sylow h8 (by norm_num) P).1
    refine ⟨c, fun n => ?_⟩
    have all : ∀ σ : S4, σ.IsSwap → σ ∈ P.toSubgroup := by
      intro σ hσ
      refine mem_of_normal_sylow P n σ 1 ?_
      obtain ⟨x, y, hxy, rfl⟩ := hσ
      rw [← Nat.card_zpowers, card_zpowers_swap x y hxy, pow_one]
    have top : P.toSubgroup = ⊤ := by
      rw [eq_top_iff, ← Perm.closure_isSwap, closure_le]
      exact all
    have : Nat.card P.toSubgroup = 24 := by rw [top, card_top, cardS4]
    have : Nat.card P.toSubgroup = 8 := c
    omega
  have o3 : ∀ g : S4, g ^ 3 = 1 → g ≠ 1 → orderOf g = 3 := fun g a b => orderOf_eq_prime a b
  set x : S4 := swap 0 1 * swap 1 2 with hx
  set y : S4 := swap 0 1 * swap 1 3 with hy
  have ox : orderOf x = 3 := o3 x (by rw [hx]; decide) (by rw [hx]; decide)
  have oy : orderOf y = 3 := o3 y (by rw [hy]; decide) (by rw [hy]; decide)
  have nm : y ∉ zpowers x := not_mem_zpowers3 x y ox (by rw [hy]; decide)
    (by rw [hx, hy]; decide) (by rw [hx, hy]; decide)
  have s3 : ∀ P : Sylow 3 S4, Nat.card P = 3 ∧ ¬ P.Normal := by
    intro P
    have c : Nat.card P = 3 := (card_sylow h3 (by norm_num) P).1
    exact ⟨c, not_normal3 P c x y ox oy nm⟩
  have n2 : Nat.card (Sylow 2 S4) = 3 := by
    obtain ⟨P⟩ := Sylow.nonempty (p := 2) (G := S4)
    have d := P.card_dvd_index
    rw [(card_sylow h8 (by norm_num) P).2] at d
    rcases (Nat.dvd_prime Nat.prime_three).mp d with h | h
    · have : Subsingleton (Sylow 2 S4) := (Nat.card_eq_one_iff_unique.mp h).1
      exact absurd (Sylow.normal_of_subsingleton P) (s2 P).2
    · exact h
  have n3 : Nat.card (Sylow 3 S4) = 4 := by
    obtain ⟨P⟩ := Sylow.nonempty (p := 3) (G := S4)
    have d := P.card_dvd_index
    rw [(card_sylow h3 (by norm_num) P).2] at d
    have md : Nat.card (Sylow 3 S4) % 3 = 1 := card_sylow_modEq_one 3 S4
    have le := Nat.le_of_dvd (by norm_num) d
    have : Nat.card (Sylow 3 S4) ≠ 1 := fun h => by
      have : Subsingleton (Sylow 3 S4) := (Nat.card_eq_one_iff_unique.mp h).1
      exact (s3 P).2 (Sylow.normal_of_subsingleton P)
    generalize Nat.card (Sylow 3 S4) = n at d md le this
    interval_cases n <;> omega
  have none : ∀ p : ℕ, p.Prime → p ∣ Nat.card S4 → ∀ P : Sylow p S4, ¬ P.Normal := by
    intro p hp hd
    rw [h8] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h)
      exact fun P => (s2 P).2
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h
      exact fun P => (s3 P).2
  have ns : ¬ IsSimpleGroup S4 := by
    intro h
    have := V_normal
    rcases h.eq_bot_or_eq_top_of_normal V with e | e
    · have := V_card; rw [e, card_bot] at this; omega
    · have := V_card; rw [e, card_top, cardS4] at this; omega
  have a4 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]; rfl
  refine ⟨⟨cardS4, V_normal, V_card, inferInstance, a4, ns⟩, ⟨n2, n3⟩, s2, s3, none, ⟨?_, ?_⟩,
    fun G _ _ => normal_sylow_lt_24 G, ?_⟩
  · intro h
    obtain ⟨a, b, hab⟩ := h.toNontrivial.exists_pair_ne
    exact hab (Subsingleton.elim _ _)
  · intro p hp h
    rw [Nat.card_unique] at h
    exact hp.not_dvd_one h
  · intro claim
    obtain ⟨p, hp, hd, P, hP⟩ := claim S4 ns
    exact none p hp hd P hP

lemma prime_dvd_lt_six (n p : ℕ) (h : n < 6) (pos : 0 < n) (hp : p.Prime) (hd : p ∣ n) :
    n = p ∨ (n = 4 ∧ p = 2) := by
  have le := Nat.le_of_dvd pos hd
  have p2 := hp.two_le
  have p5 : p ≤ 5 := by omega
  interval_cases n <;> interval_cases p <;> omega

/-! ### Several orbits of size prime to `p` -/

section Orbits
open scoped Pointwise

/-- The orbits, under left translation, of the subsets of size `k` that have size prime to `p`. -/
def goodOrbits (G : Type*) [Group G] [DecidableEq G] (p k : ℕ) : Set (Set (Finset G)) :=
  {O | (∃ S : Finset G, S.card = k ∧ O = MulAction.orbit G S) ∧ ¬ p ∣ O.ncard}

def orb (S : Finset S3) : Finset (Finset S3) := Finset.univ.image fun g : S3 => g • S

lemma orbit_eq (S : Finset S3) : MulAction.orbit S3 S = (orb S : Set (Finset S3)) := by
  ext T; simp [orb, MulAction.mem_orbit_iff]

lemma small_unique (G : Type*) [Group G] [Finite G] [DecidableEq G] (h : Nat.card G < 6)
    (p : ℕ) (hp : p.Prime) :
    ∃! O, O ∈ goodOrbits G p (p ^ (Nat.card G).factorization p) := by
  have : Fintype G := Fintype.ofFinite G
  have pos : 0 < Nat.card G := Nat.card_pos
  by_cases hd : p ∣ Nat.card G
  · have full : p ^ (Nat.card G).factorization p = Nat.card G := by
      rcases prime_dvd_lt_six _ p h pos hp hd with e | ⟨e, rfl⟩
      · rw [e, hp.factorization_self, pow_one]
      · rw [e, show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.prime_two.factorization_pow,
          Finsupp.single_eq_same]
    have orbit_univ : MulAction.orbit G (Finset.univ : Finset G) = {Finset.univ} := by
      ext T
      simp [MulAction.mem_orbit_iff, eq_comm]
    have only : ∀ S : Finset G, S.card = p ^ (Nat.card G).factorization p → S = Finset.univ := by
      intro S hS
      exact Finset.card_eq_iff_eq_univ S |>.mp (by rw [hS, full, Nat.card_eq_fintype_card])
    refine ⟨{Finset.univ}, ⟨⟨Finset.univ, ?_, orbit_univ.symm⟩, ?_⟩, ?_⟩
    · rw [full, Nat.card_eq_fintype_card, Finset.card_univ]
    · rw [Set.ncard_singleton]; exact hp.not_dvd_one
    · rintro O ⟨⟨S, hS, rfl⟩, -⟩
      rw [only S hS, orbit_univ]
  · have zero : p ^ (Nat.card G).factorization p = 1 := by
      rw [Nat.factorization_eq_zero_of_not_dvd hd, pow_zero]
    have single : ∀ a : G, MulAction.orbit G ({a} : Finset G)
        = Set.range fun g : G => ({g} : Finset G) := by
      intro a
      ext T
      simp only [MulAction.mem_orbit_iff, Set.mem_range, Finset.smul_finset_singleton,
        smul_eq_mul]
      constructor
      · rintro ⟨g, hg⟩; exact ⟨g * a, hg⟩
      · rintro ⟨g, hg⟩; exact ⟨g * a⁻¹, by rw [inv_mul_cancel_right]; exact hg⟩
    have size : (Set.range fun g : G => ({g} : Finset G)).ncard = Nat.card G := by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ Finset.singleton_injective,
        Set.ncard_univ]
    rw [zero]
    refine ⟨_, ⟨⟨{1}, Finset.card_singleton _, (single 1).symm⟩, by rwa [size]⟩, ?_⟩
    rintro O ⟨⟨S, hS, rfl⟩, -⟩
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hS
    exact single a

set_option maxRecDepth 20000 in
/-- `grp.sylow.false-one-orbit-of-size-prime-to-p.witness` -/
theorem oneOrbitOfSizePrimeToP :
    -- the subsets of size 2 of `S₃`: three orbits of size 3 and one of size 6
    (∀ s ∈ ({swap 0 1, swap 0 2, swap 1 2} : Finset S3),
      (MulAction.orbit S3 ({1, s} : Finset S3)).ncard = 3 ∧
      -- it is the set of left cosets of the subgroup `{1, s}` of order 2
      (∀ T : Finset S3, T ∈ MulAction.orbit S3 ({1, s} : Finset S3) ↔
        ∃ g : S3, (T : Set S3) = (fun h => g * h) '' (zpowers s : Set S3)) ∧
      Nat.card (zpowers s) = 2) ∧
    (MulAction.orbit S3 ({1, swap 0 1} : Finset S3) ≠ MulAction.orbit S3 {1, swap 0 2} ∧
      MulAction.orbit S3 ({1, swap 0 1} : Finset S3) ≠ MulAction.orbit S3 {1, swap 1 2} ∧
      MulAction.orbit S3 ({1, swap 0 2} : Finset S3) ≠ MulAction.orbit S3 {1, swap 1 2}) ∧
    (∃ S : Finset S3, S.card = 2 ∧ (MulAction.orbit S3 S).ncard = 6 ∧
      ∀ T : Finset S3, T.card = 2 → T ∈ MulAction.orbit S3 S ∨
        ∃ s ∈ ({swap 0 1, swap 0 2, swap 1 2} : Finset S3),
          T ∈ MulAction.orbit S3 ({1, s} : Finset S3)) ∧
    (goodOrbits S3 2 2 = {MulAction.orbit S3 ({1, swap 0 1} : Finset S3),
        MulAction.orbit S3 {1, swap 0 2}, MulAction.orbit S3 {1, swap 1 2}} ∧
      (goodOrbits S3 2 2).ncard = 3 ∧ 2 ^ (Nat.card S3).factorization 2 = 2) ∧
    -- no group of order less than 6 is a witness
    (∀ (G : Type*) [Group G] [Finite G] [DecidableEq G], Nat.card G < 6 → ∀ p : ℕ, p.Prime →
      ∃! O, O ∈ goodOrbits G p (p ^ (Nat.card G).factorization p)) ∧
    -- the claim is false
    ¬ (∀ (G : Type) [Group G] [Finite G] [DecidableEq G] (p : ℕ), p.Prime →
      ∃! O, O ∈ goodOrbits G p (p ^ (Nat.card G).factorization p)) := by
  have sizes : ∀ s ∈ ({swap 0 1, swap 0 2, swap 1 2} : Finset S3), (orb {1, s}).card = 3 := by
    decide +kernel
  have ncards : ∀ s ∈ ({swap 0 1, swap 0 2, swap 1 2} : Finset S3),
      (MulAction.orbit S3 ({1, s} : Finset S3)).ncard = 3 := fun s hs => by
    rw [orbit_eq, Set.ncard_coe_finset, sizes s hs]
  have sw : ∀ s ∈ ({swap 0 1, swap 0 2, swap 1 2} : Finset S3), s * s = 1 ∧ s ≠ 1 := by decide
  have carrier : ∀ s ∈ ({swap 0 1, swap 0 2, swap 1 2} : Finset S3),
      (zpowers s : Set S3) = (({1, s} : Finset S3) : Set S3) ∧ Nat.card (zpowers s) = 2 := by
    intro s hs
    obtain ⟨h1, h2⟩ := sw s hs
    have o : orderOf s = 2 := orderOf_eq_prime (by rw [pow_two, h1]) h2
    have c : Nat.card (zpowers s) = 2 := by rw [Nat.card_zpowers, o]
    refine ⟨?_, c⟩
    symm
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · intro z hz
      rcases (by simpa using hz : z = 1 ∨ z = s) with rfl | rfl
      exacts [one_mem _, mem_zpowers _]
    · rw [Set.ncard_coe_finset, Finset.card_pair h2.symm, ← Nat.card_coe_set_eq]
      exact c.le
  have dist : ∀ s ∈ ({swap 0 1, swap 0 2, swap 1 2} : Finset S3),
      ∀ t ∈ ({swap 0 1, swap 0 2, swap 1 2} : Finset S3), s ≠ t → orb {1, s} ≠ orb {1, t} := by
    decide +kernel
  have ne : ∀ s ∈ ({swap 0 1, swap 0 2, swap 1 2} : Finset S3),
      ∀ t ∈ ({swap 0 1, swap 0 2, swap 1 2} : Finset S3), s ≠ t →
      MulAction.orbit S3 ({1, s} : Finset S3) ≠ MulAction.orbit S3 {1, t} := by
    intro s hs t ht hst e
    rw [orbit_eq, orbit_eq, Finset.coe_inj] at e
    exact dist s hs t ht hst e
  set S0 : Finset S3 := {1, swap 0 1 * swap 1 2} with hS0
  have c0 : S0.card = 2 := by rw [hS0]; decide
  have n6 : (MulAction.orbit S3 S0).ncard = 6 := by
    rw [orbit_eq, Set.ncard_coe_finset, hS0]; decide +kernel
  have cover : ∀ T ∈ (Finset.univ : Finset S3).powersetCard 2, T ∈ orb S0 ∨
      ∃ s ∈ ({swap 0 1, swap 0 2, swap 1 2} : Finset S3), T ∈ orb {1, s} := by
    rw [hS0]; decide +kernel
  have cover' : ∀ T : Finset S3, T.card = 2 → T ∈ MulAction.orbit S3 S0 ∨
      ∃ s ∈ ({swap 0 1, swap 0 2, swap 1 2} : Finset S3),
        T ∈ MulAction.orbit S3 ({1, s} : Finset S3) := by
    intro T hT
    simp only [orbit_eq, Finset.mem_coe]
    exact cover T (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT⟩)
  have m1 : (swap 0 1 : S3) ∈ ({swap 0 1, swap 0 2, swap 1 2} : Finset S3) := by simp
  have m2 : (swap 0 2 : S3) ∈ ({swap 0 1, swap 0 2, swap 1 2} : Finset S3) := by simp
  have m3 : (swap 1 2 : S3) ∈ ({swap 0 1, swap 0 2, swap 1 2} : Finset S3) := by simp
  have ne12 := ne _ m1 _ m2 (by decide)
  have ne13 := ne _ m1 _ m3 (by decide)
  have ne23 := ne _ m2 _ m3 (by decide)
  have good : ∀ s ∈ ({swap 0 1, swap 0 2, swap 1 2} : Finset S3),
      MulAction.orbit S3 ({1, s} : Finset S3) ∈ goodOrbits S3 2 2 := by
    intro s hs
    refine ⟨⟨{1, s}, Finset.card_pair (sw s hs).2.symm, rfl⟩, ?_⟩
    rw [ncards s hs]; decide
  have eqset : goodOrbits S3 2 2 = {MulAction.orbit S3 ({1, swap 0 1} : Finset S3),
      MulAction.orbit S3 {1, swap 0 2}, MulAction.orbit S3 {1, swap 1 2}} := by
    ext O
    constructor
    · rintro ⟨⟨T, hT, rfl⟩, hodd⟩
      rcases cover' T hT with h | ⟨s, hs, h⟩
      · rw [MulAction.orbit_eq_iff.mpr h, n6] at hodd
        exact absurd (by decide : 2 ∣ 6) hodd
      · rw [MulAction.orbit_eq_iff.mpr h]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl)
      exacts [good _ m1, good _ m2, good _ m3]
  have three : (goodOrbits S3 2 2).ncard = 3 := by
    rw [eqset, Set.ncard_insert_of_notMem (by simp [ne12, ne13]), Set.ncard_pair ne23]
  have full : 2 ^ (Nat.card S3).factorization 2 = 2 := by
    rw [cardS3, show (6 : ℕ) = 2 * 3 by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
      Nat.prime_two.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 3)]
    rfl
  refine ⟨?_, ⟨ne12, ne13, ne23⟩, ⟨S0, c0, n6, cover'⟩, ⟨eqset, three, full⟩,
    fun G _ _ _ h p hp => small_unique G h p hp, ?_⟩
  · intro s hs
    refine ⟨ncards s hs, fun T => ?_, (carrier s hs).2⟩
    rw [MulAction.mem_orbit_iff]
    refine exists_congr fun g => ?_
    rw [(carrier s hs).1, ← Finset.coe_inj, Finset.coe_smul_finset, eq_comm]
    rfl
  · intro claim
    obtain ⟨O, -, u⟩ := claim S3 2 Nat.prime_two
    rw [full] at u
    exact ne12 ((u _ (good _ m1)).trans (u _ (good _ m2)).symm)

end Orbits

/-! ### Order `p²` -/

lemma S3_not_comm : (swap 0 1 : S3) * swap 0 2 ≠ swap 0 2 * swap 0 1 := by decide

/-- `grp.sylow.false-order-p-squared-is-cyclic.witness` -/
theorem orderPSquaredIsCyclic :
    -- `V₄`, with `p = q = 2`
    ((2 : ℕ).Prime ∧ (2 : ℕ) ≤ 2 ∧ ¬ (2 : ℕ) ∣ 2 - 1 ∧ Nat.card V4 = 2 * 2 ∧
      (∀ x : V4, x ≠ 1 → orderOf x = 2) ∧ (¬ ∃ x : V4, orderOf x = 4) ∧ ¬ IsCyclic V4) ∧
    -- two different normal subgroups of order 2 whose product is the whole group
    (∃ A B : Subgroup V4, A ≠ B ∧ Nat.card A = 2 ∧ Nat.card B = 2 ∧ A.Normal ∧ B.Normal ∧
      A ⊔ B = ⊤) ∧
    -- no smaller witness
    (∀ p q : ℕ, p.Prime → q.Prime → 4 ≤ p * q) ∧
    -- without `p ≤ q` the statement would fail for `p = 3`, `q = 2`
    ((3 : ℕ).Prime ∧ (2 : ℕ).Prime ∧ ¬ (3 : ℕ) ∣ 2 - 1 ∧ Nat.card S3 = 3 * 2 ∧
      ¬ IsCyclic S3) ∧
    -- the claim is false
    ¬ (∀ p q : ℕ, p.Prime → q.Prime → p ≤ q → ¬ p ∣ q - 1 →
      ∀ (G : Type) [Group G], Nat.card G = p * q → IsCyclic G) := by
  have nc : ¬ IsCyclic V4 := by
    intro h
    obtain ⟨g, hg⟩ := h.exists_generator
    have top : zpowers g = ⊤ := eq_top_iff.mpr fun x _ => hg x
    have c : orderOf g = 4 := by rw [← Nat.card_zpowers, top, card_top, cardV4]
    have := orderOf_dvd_of_pow_eq_one (sqV4 g)
    rw [c] at this
    exact absurd this (by decide)
  have n4 : ¬ ∃ x : V4, orderOf x = 4 := by
    rintro ⟨x, hx⟩
    have := orderOf_dvd_of_pow_eq_one (sqV4 x)
    rw [hx] at this
    exact absurd this (by decide)
  refine ⟨⟨Nat.prime_two, le_rfl, by decide, cardV4, orderV4, n4, nc⟩, ?_, ?_,
    ⟨Nat.prime_three, Nat.prime_two, by decide, cardS3, ?_⟩, ?_⟩
  · set a : V4 := Multiplicative.ofAdd (1, 0) with ha
    set b : V4 := Multiplicative.ofAdd (0, 1) with hb
    have a1 : a ≠ 1 := by rw [ha]; decide
    have b1 : b ≠ 1 := by rw [hb]; decide
    have ba : b ≠ a := by rw [ha, hb]; decide
    have gen : ∀ x : V4, x = 1 ∨ x = a ∨ x = b ∨ x = a * b := by rw [ha, hb]; decide
    refine ⟨zpowers a, zpowers b, ?_, by rw [Nat.card_zpowers, orderV4 a a1],
      by rw [Nat.card_zpowers, orderV4 b b1], inferInstance, inferInstance, ?_⟩
    · intro h
      rcases (mem_zpowersV4 a b).mp (h ▸ mem_zpowers b) with h | h
      exacts [b1 h, ba h]
    · refine eq_top_iff.mpr fun x _ => ?_
      have ma : a ∈ zpowers a ⊔ zpowers b := mem_sup_left (mem_zpowers a)
      have mb : b ∈ zpowers a ⊔ zpowers b := mem_sup_right (mem_zpowers b)
      rcases gen x with h | h | h | h <;> rw [h]
      exacts [one_mem _, ma, mb, mul_mem ma mb]
  · intro p q hp hq
    exact Nat.mul_le_mul hp.two_le hq.two_le
  · intro h
    exact S3_not_comm ((IsCyclic.commGroup (α := S3)).mul_comm (swap 0 1) (swap 0 2))
  · intro claim
    exact nc (claim 2 2 Nat.prime_two Nat.prime_two le_rfl (by decide) V4 cardV4)

/-! ### `p`-elements and `p`-subgroups -/

lemma comm_closure {G : Type*} [CommGroup G] [Finite G] (p : ℕ) [Fact p.Prime]
    (H : Subgroup G) (hH : IsPGroup p H) (a : G) (k : ℕ) (ha : orderOf a = p ^ k) :
    IsPGroup p (closure ((H : Set G) ∪ {a})) := by
  have hz : IsPGroup p (zpowers a) := IsPGroup.of_card (n := k) (by rw [Nat.card_zpowers, ha])
  have e : closure ((H : Set G) ∪ {a}) = H ⊔ zpowers a := by
    rw [Subgroup.closure_union, Subgroup.closure_eq, zpowers_eq_closure]
  rw [e]
  exact hH.to_sup_of_normal_right hz

lemma small_closure {G : Type*} [Group G] [Finite G] (h : Nat.card G < 6) (p : ℕ) [Fact p.Prime]
    (H : Subgroup G) (hH : IsPGroup p H) (a : G) (k : ℕ) (ha : orderOf a = p ^ k) :
    IsPGroup p (closure ((H : Set G) ∪ {a})) := by
  have hp : p.Prime := Fact.out
  have pos : 0 < Nat.card G := Nat.card_pos
  by_cases hd : p ∣ Nat.card G
  · have : ∃ n, Nat.card G = p ^ n := by
      rcases prime_dvd_lt_six _ p h pos hp hd with e | ⟨e, rfl⟩
      · exact ⟨1, by rw [pow_one, e]⟩
      · exact ⟨2, by rw [e]; rfl⟩
    obtain ⟨n, hn⟩ := this
    exact (IsPGroup.of_card hn).to_subgroup _
  · have triv : ∀ n m : ℕ, n = p ^ m → n ∣ Nat.card G → n = 1 := by
      intro n m e d
      rcases m with _ | m
      · simpa using e
      · exact absurd ((dvd_pow_self p m.succ_ne_zero).trans (e ▸ d)) hd
    obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hH
    have hb : H = ⊥ := card_eq_one.mp (triv _ m hm (card_subgroup_dvd_card H))
    have a1 : a = 1 := orderOf_eq_one_iff.mp (triv _ k ha (orderOf_dvd_natCard a))
    have : closure ((H : Set G) ∪ {a}) = ⊥ := by
      rw [eq_bot_iff, closure_le]
      rintro x (hx | hx)
      · rw [hb] at hx; exact hx
      · rw [Set.mem_singleton_iff] at hx; rw [hx, a1]; exact one_mem _
    rw [this]
    exact IsPGroup.of_bot

/-- `grp.sylow.false-p-elements-generate-a-p-group.witness` -/
theorem pElementsGenerateAPGroup :
    -- `S₃`, `p = 2`, `H = ⟨(1 2)⟩`, `a = (1 3)`
    (IsPGroup 2 (zpowers (swap 0 1 : S3)) ∧ orderOf (swap 0 2 : S3) = 2 ^ 1 ∧
      (swap 0 1 * swap 0 2 : S3) ∈
        closure ((zpowers (swap 0 1 : S3) : Set S3) ∪ {swap 0 2}) ∧
      orderOf (swap 0 1 * swap 0 2 : S3) = 3 ∧ orderOf (swap 0 1 : S3) = 2 ∧
      closure ((zpowers (swap 0 1 : S3) : Set S3) ∪ {swap 0 2}) = ⊤ ∧ Nat.card S3 = 6 ∧
      ¬ IsPGroup 2 (closure ((zpowers (swap 0 1 : S3) : Set S3) ∪ {swap 0 2}))) ∧
    -- the set `H⟨a⟩` has 4 elements and is not a subgroup; `a` does not normalise `H`
    (Set.image2 (· * ·) (zpowers (swap 0 1 : S3) : Set S3) (zpowers (swap 0 2 : S3))
        = {1, swap 0 1, swap 0 2, swap 0 1 * swap 0 2} ∧
      (Set.image2 (· * ·) (zpowers (swap 0 1 : S3) : Set S3) (zpowers (swap 0 2 : S3))).ncard = 4 ∧
      ¬ (4 : ℕ) ∣ 6 ∧
      (¬ ∃ K : Subgroup S3, (K : Set S3)
        = Set.image2 (· * ·) (zpowers (swap 0 1 : S3) : Set S3) (zpowers (swap 0 2 : S3))) ∧
      (swap 0 2 * swap 0 1 * (swap 0 2)⁻¹ : S3) ∉ zpowers (swap 0 1 : S3) ∧
      ∃ x y : S3, x * y ≠ y * x) ∧
    -- no group of order less than 6 is a witness
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 6 → ∀ (p : ℕ) [Fact p.Prime]
      (H : Subgroup G), IsPGroup p H → ∀ (a : G) (k : ℕ), orderOf a = p ^ k →
        IsPGroup p (closure ((H : Set G) ∪ {a}))) ∧
    -- nor is any finite abelian group
    (∀ (G : Type*) [CommGroup G] [Finite G] (p : ℕ) [Fact p.Prime] (H : Subgroup G),
      IsPGroup p H → ∀ (a : G) (k : ℕ), orderOf a = p ^ k →
        IsPGroup p (closure ((H : Set G) ∪ {a}))) ∧
    -- the claim is false
    ¬ (∀ (G : Type) [Group G] [Finite G] (p : ℕ), p.Prime → ∀ H : Subgroup G, IsPGroup p H →
      ∀ (a : G) (k : ℕ), orderOf a = p ^ k → IsPGroup p (closure ((H : Set G) ∪ {a}))) := by
  have two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set h : S3 := swap 0 1 with hh
  set a : S3 := swap 0 2 with ha
  have oh : orderOf h = 2 := orderOf_eq_prime (by rw [hh]; decide) (by rw [hh]; decide)
  have oa : orderOf a = 2 := orderOf_eq_prime (by rw [ha]; decide) (by rw [ha]; decide)
  have oc : orderOf (h * a) = 3 :=
    orderOf_eq_prime (by rw [hh, ha]; decide) (by rw [hh, ha]; decide)
  have pH : IsPGroup 2 (zpowers h) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, oh, pow_one])
  set K := closure ((zpowers h : Set S3) ∪ {a}) with hK
  have mh : h ∈ K := subset_closure (Or.inl (mem_zpowers h))
  have ma : a ∈ K := subset_closure (Or.inr rfl)
  have mc : h * a ∈ K := mul_mem mh ma
  have dv : ∀ x ∈ K, orderOf x ∣ Nat.card K := fun x hx => by
    have e := Subgroup.orderOf_coe (⟨x, hx⟩ : K)
    rw [show orderOf x = orderOf (⟨x, hx⟩ : K) from e]; exact orderOf_dvd_natCard _
  have six : 6 ∣ Nat.card K := by
    have d2 := dv h mh
    have d3 := dv _ mc
    rw [oh] at d2; rw [oc] at d3; omega
  have top : K = ⊤ := by
    refine eq_top_of_le_card K ?_
    rw [cardS3]; exact Nat.le_of_dvd Nat.card_pos six
  have npg : ¬ IsPGroup 2 K := by
    intro q
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp q
    have : 3 ∣ 2 ^ n := hn ▸ (dvd_trans (by decide) six)
    exact absurd (Nat.prime_three.dvd_of_dvd_pow this) (by decide)
  have zp : ∀ s : S3, orderOf s = 2 → (zpowers s : Set S3) = {1, s} := by
    intro s os
    ext x
    rw [SetLike.mem_coe, ← mem_powers_iff_mem_zpowers, mem_powers_iff_mem_range_orderOf, os]
    simp [Finset.range_add_one, or_comm, eq_comm]
  have img : Set.image2 (· * ·) (zpowers h : Set S3) (zpowers a) = {1, h, a, h * a} := by
    rw [zp h oh, zp a oa]
    ext x
    simp
    tauto
  have four : (Set.image2 (· * ·) (zpowers h : Set S3) (zpowers a)).ncard = 4 := by
    rw [img, show ({1, h, a, h * a} : Set S3) = (({1, h, a, h * a} : Finset S3) : Set S3) by simp,
      Set.ncard_coe_finset, hh, ha]
    decide
  refine ⟨⟨pH, by rw [oa, pow_one], mc, oc, oh, top, cardS3, npg⟩,
    ⟨img, four, by decide, ?_, ?_, ⟨h, a, by rw [hh, ha]; decide⟩⟩,
    fun G _ _ hG p _ H hH x k hx => small_closure hG p H hH x k hx,
    fun G _ _ p _ H hH x k hx => comm_closure p H hH x k hx, ?_⟩
  · rintro ⟨L, hL⟩
    have c : Nat.card L = 4 := by
      rw [← four, ← hL]; rfl
    have d := card_subgroup_dvd_card L
    rw [c, cardS3] at d
    exact absurd d (by decide)
  · rw [← SetLike.mem_coe, zp h oh, hh, ha]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    decide
  · intro claim
    exact npg (claim S3 2 Nat.prime_two _ pH a 1 (by rw [oa, pow_one]))

/-! ### Every prime factor of `m` below `p` -/

abbrev A4 := alternatingGroup (Fin 4)

/-- `grp.sylow.false-prime-factors-below-p.witness` -/
theorem primeFactorsBelowP :
    -- `A₄`, order `12 = 3 · 4`
    (Nat.card A4 = 3 ^ 1 * 4 ∧ ¬ 3 ∣ 4 ∧ (∀ r : ℕ, r.Prime → r ∣ 4 → r < 3) ∧
      Nat.card (Sylow 3 A4) = 4 ∧ (∀ P : Sylow 3 A4, ¬ P.Normal) ∧
      (4 : ℕ) = 3 + 1) ∧
    -- no smaller group is a witness
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 12 → ∀ p a m : ℕ, p.Prime →
      Nat.card G = p ^ a * m → ¬ p ∣ m → (∀ r : ℕ, r.Prime → r ∣ m → r < p) →
      ∀ P : Sylow p G, P.Normal) ∧
    -- below 12, with `a ≥ 1` and `m > 1`, the hypothesis forces `m < p`: orders 6 at 3 and 10 at 5
    (∀ p a m : ℕ, p.Prime → 0 < a → 1 < m → p ^ a * m < 12 →
      (∀ r : ℕ, r.Prime → r ∣ m → r < p) →
      m < p ∧ (p ^ a * m = 6 ∧ p = 3 ∨ p ^ a * m = 10 ∧ p = 5)) ∧
    -- with the hypothesis dropped altogether, `S₃` is a witness
    (Nat.card S3 = 2 ^ 1 * 3 ∧ 2 < 3 ∧ Nat.card (Sylow 2 S3) = 3) ∧
    -- the claim is false
    ¬ (∀ (G : Type) [Group G] [Finite G] (p a m : ℕ), p.Prime → Nat.card G = p ^ a * m →
      ¬ p ∣ m → (∀ r : ℕ, r.Prime → r ∣ m → r < p) → ∀ P : Sylow p G, P.Normal) := by
  have two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have three : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have cA : Nat.card A4 = 3 ^ 1 * 4 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]; rfl
  have primes : ∀ r : ℕ, r.Prime → r ∣ 4 → r < 3 := by
    intro r hr hd
    have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp
      (hr.dvd_of_dvd_pow (show r ∣ 2 ^ 2 by simpa using hd))
    omega
  set x : A4 := ⟨swap 0 1 * swap 1 2, by rw [Perm.mem_alternatingGroup]; decide⟩ with hx
  set y : A4 := ⟨swap 0 1 * swap 1 3, by rw [Perm.mem_alternatingGroup]; decide⟩ with hy
  have ox : orderOf x = 3 := orderOf_eq_prime (by rw [hx]; decide) (by rw [hx]; decide)
  have oy : orderOf y = 3 := orderOf_eq_prime (by rw [hy]; decide) (by rw [hy]; decide)
  have nm : y ∉ zpowers x := not_mem_zpowers3 x y ox (by rw [hy]; decide)
    (by rw [hx, hy]; decide) (by rw [hx, hy]; decide)
  have s3 : ∀ P : Sylow 3 A4, ¬ P.Normal := fun P =>
    not_normal3 P (card_sylow cA (by norm_num) P).1 x y ox oy nm
  have n3 : Nat.card (Sylow 3 A4) = 4 := by
    obtain ⟨P⟩ := Sylow.nonempty (p := 3) (G := A4)
    have d := P.card_dvd_index
    rw [(card_sylow cA (by norm_num) P).2] at d
    have md : Nat.card (Sylow 3 A4) % 3 = 1 := card_sylow_modEq_one 3 A4
    have le := Nat.le_of_dvd (by norm_num) d
    have : Nat.card (Sylow 3 A4) ≠ 1 := fun h => by
      have : Subsingleton (Sylow 3 A4) := (Nat.card_eq_one_iff_unique.mp h).1
      exact s3 P (Sylow.normal_of_subsingleton P)
    generalize Nat.card (Sylow 3 A4) = n at d md le this
    interval_cases n <;> omega
  have small : ∀ (G : Type _) [Group G] [Finite G], Nat.card G < 12 → ∀ p a m : ℕ, p.Prime →
      Nat.card G = p ^ a * m → ¬ p ∣ m → (∀ r : ℕ, r.Prime → r ∣ m → r < p) →
      ∀ P : Sylow p G, P.Normal := by
    intro G _ _ hG p a m hp hc hm hr P
    have : Fact p.Prime := ⟨hp⟩
    have m0 : 0 < m := Nat.pos_of_ne_zero fun e => hm (e ▸ dvd_zero p)
    rcases a with _ | a
    · have c := (card_sylow hc hm P).1
      rw [pow_zero] at c
      have e : P.toSubgroup = ⊥ := card_eq_one.mp c
      show P.toSubgroup.Normal
      rw [e]; infer_instance
    refine normal_of_lt hc m0 ?_ P
    by_contra hmp
    have pm : p * m < 12 := by
      refine lt_of_le_of_lt (Nat.mul_le_mul_right m ?_) (hc ▸ hG)
      exact Nat.le_self_pow a.succ_ne_zero p
    have p2 := hp.two_le
    have p3 : p ≤ 3 := by
      by_contra h
      have : 4 * 4 ≤ p * m := Nat.mul_le_mul (by omega) (by omega)
      omega
    interval_cases p
    · have m1 : m ≠ 1 := by omega
      obtain ⟨r, rp, rd⟩ := Nat.exists_prime_and_dvd m1
      have := hr r rp rd
      have := rp.two_le
      omega
    · have : m = 3 := by omega
      exact hm (this ▸ dvd_rfl)
  have c3 : Nat.card S3 = 2 ^ 1 * 3 := by rw [cardS3]; rfl
  have m2 : Nat.card (Sylow 2 S3) = 3 := by
    obtain ⟨P⟩ := Sylow.nonempty (p := 2) (G := S3)
    have d := P.card_dvd_index
    rw [(card_sylow c3 (by norm_num) P).2] at d
    rcases (Nat.dvd_prime Nat.prime_three).mp d with h | h
    · have : Subsingleton (Sylow 2 S3) := (Nat.card_eq_one_iff_unique.mp h).1
      have n := Sylow.normal_of_subsingleton P
      have all : ∀ σ : S3, σ.IsSwap → σ ∈ P.toSubgroup := by
        intro σ hσ
        refine mem_of_normal_sylow P n σ 1 ?_
        obtain ⟨u, v, huv, rfl⟩ := hσ
        rw [← Nat.card_zpowers, card_zpowers_swap u v huv, pow_one]
      have top : P.toSubgroup = ⊤ := by
        rw [eq_top_iff, ← Perm.closure_isSwap, closure_le]
        exact all
      have c : Nat.card P.toSubgroup = 2 ^ 1 := (card_sylow c3 (by norm_num) P).1
      rw [top, card_top, cardS3] at c
      exact absurd c (by decide)
    · exact h
  have orders : ∀ p a m : ℕ, p.Prime → 0 < a → 1 < m → p ^ a * m < 12 →
      (∀ r : ℕ, r.Prime → r ∣ m → r < p) →
      m < p ∧ (p ^ a * m = 6 ∧ p = 3 ∨ p ^ a * m = 10 ∧ p = 5) := by
    intro p a m hp ha hm hlt hr
    have p2 := hp.two_le
    obtain ⟨r, rp, rd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    have rlt := hr r rp rd
    have r2 := rp.two_le
    have rm := Nat.le_of_dvd (by omega) rd
    have pa : p ≤ p ^ a := Nat.le_self_pow (by omega) p
    have pm : p * m < 12 := lt_of_le_of_lt (Nat.mul_le_mul_right m pa) hlt
    have p5 : p ≤ 5 := by
      by_contra h
      have : 6 * 2 ≤ p * m := Nat.mul_le_mul (by omega) (by omega)
      omega
    have m5 : m ≤ 3 := by
      by_contra h
      have : 3 * 4 ≤ p * m := Nat.mul_le_mul (by omega) (by omega)
      omega
    have a3 : a ≤ 3 := by
      by_contra h
      have : 3 ^ 4 ≤ p ^ a := le_trans (Nat.pow_le_pow_left (by omega) 4)
        (Nat.pow_le_pow_right (by omega) (by omega))
      have := Nat.mul_le_mul this (show 2 ≤ m by omega)
      omega
    have mp : m.Prime := by interval_cases m <;> norm_num
    have mlt := hr m mp dvd_rfl
    refine ⟨mlt, ?_⟩
    interval_cases m <;> interval_cases p <;> interval_cases a <;>
      first | (norm_num at hp; done) | (norm_num at hlt; done) | norm_num
  refine ⟨⟨cA, by decide, primes, n3, s3, rfl⟩, small, orders, ⟨c3, by decide, m2⟩, ?_⟩
  intro claim
  obtain ⟨P⟩ := Sylow.nonempty (p := 3) (G := A4)
  exact s3 P (claim A4 3 1 4 Nat.prime_three cA (by decide) primes P)

end Arche.Lessons.Sol.L5.B28
