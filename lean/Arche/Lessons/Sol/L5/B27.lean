import Mathlib

/-!
Certificates for witnesses of false claims about Sylow subgroups (batch B27).
-/

namespace Arche.Lessons.Sol.L5.B27

open Equiv Equiv.Perm
open scoped Nat

/-! ### Prime index -/

/-- The subgroup `{e, (1 2)}` of `S_3` (letters `0, 1, 2`). -/
def T12 : Subgroup (Perm (Fin 3)) where
  carrier := {x | x = 1 ∨ x = swap 0 1}
  one_mem' := Or.inl rfl
  mul_mem' := by
    have h : ∀ a b : Perm (Fin 3), (a = 1 ∨ a = swap 0 1) → (b = 1 ∨ b = swap 0 1) →
        (a * b = 1 ∨ a * b = swap 0 1) := by decide
    exact fun {a b} ha hb => h a b ha hb
  inv_mem' := by
    have h : ∀ a : Perm (Fin 3), (a = 1 ∨ a = swap 0 1) → (a⁻¹ = 1 ∨ a⁻¹ = swap 0 1) := by decide
    exact fun {a} ha => h a ha

instance : DecidablePred (· ∈ T12) := fun x =>
  inferInstanceAs (Decidable (x = 1 ∨ x = swap 0 1))

lemma card_T12 : Nat.card T12 = 2 := by
  rw [Nat.card_eq_fintype_card]; decide

lemma card_S3 : Nat.card (Perm (Fin 3)) = 6 := by
  rw [Nat.card_eq_fintype_card]; decide

lemma index_T12 : T12.index = 3 := by
  have := T12.card_mul_index
  rw [card_T12, card_S3] at this
  omega

lemma T12_not_normal : ¬ T12.Normal := by
  intro h
  have h1 : swap (0 : Fin 3) 1 ∈ T12 := Or.inr rfl
  have h2 := h.conj_mem _ h1 (swap 0 2)
  revert h2
  decide

lemma core_T12 : T12.normalCore = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have h1 : x ∈ T12 := T12.normalCore_le hx
  have h2 : swap 0 2 * x * (swap (0 : Fin 3) 2)⁻¹ ∈ T12 := hx (swap 0 2)
  have h : ∀ a : Perm (Fin 3), a ∈ T12 → swap 0 2 * a * (swap (0 : Fin 3) 2)⁻¹ ∈ T12 → a = 1 := by
    decide
  exact Subgroup.mem_bot.2 (h x h1 h2)

/-- grp.sylow.false-index-a-prime-not-smallest.witness -/
theorem index_three_not_normal :
    Nat.card (Perm (Fin 3)) = 6 ∧ Nat.card T12 = 2 ∧ T12.index = 3 ∧ (T12.index).Prime ∧
    ¬ T12.Normal ∧
    swap (0 : Fin 3) 2 * swap 0 1 * swap 0 2 = swap 1 2 ∧ swap (1 : Fin 3) 2 ∉ T12 ∧
    T12.normalCore = ⊥ ∧ Nat.minFac 6 = 2 ∧ Nat.gcd 6 (3 !) = 6 ∧ ¬ Nat.gcd 6 (3 !) ∣ 3 ∧
    Nat.card (Perm (Fin 3) ⧸ T12.normalCore) = 6 ∧
    ¬ (∀ (G : Type) [Group G] (H : Subgroup G), H.index.Prime → H.Normal) := by
  have hp : (T12.index).Prime := by rw [index_T12]; exact Nat.prime_three
  refine ⟨card_S3, card_T12, index_T12, hp, T12_not_normal, by decide, by decide, core_T12,
    by norm_num, by decide, by decide, ?_, fun h => T12_not_normal (h _ T12 hp)⟩
  have := T12.normalCore.card_eq_card_quotient_mul_card_subgroup
  rw [core_T12, Subgroup.card_bot, mul_one, card_S3] at this
  rw [core_T12]; exact this.symm

/-! ### The larger prime to a power -/

lemma sylow_three_not_normal_A4 (Q : Sylow 3 (alternatingGroup (Fin 4))) :
    ¬ (Q : Subgroup (alternatingGroup (Fin 4))).Normal := by
  intro hn
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have huniq : Subsingleton (Sylow 3 (alternatingGroup (Fin 4))) := by
    haveI := Sylow.unique_of_normal Q hn
    infer_instance
  have hmem : ∀ g : alternatingGroup (Fin 4), g ^ 3 = 1 → g ∈ (Q : Subgroup _) := by
    intro g hg
    have : IsPGroup 3 (Subgroup.zpowers g) := by
      intro x
      refine ⟨1, ?_⟩
      obtain ⟨n, hn'⟩ := Subgroup.mem_zpowers_iff.1 x.2
      apply Subtype.ext
      rw [SubmonoidClass.coe_pow, ← hn', pow_one, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
        zpow_natCast, hg, one_zpow, OneMemClass.coe_one]
    obtain ⟨R, hR⟩ := this.exists_le_sylow
    rw [Subsingleton.elim Q R]
    exact hR (Subgroup.mem_zpowers g)
  have hcard : Nat.card (Q : Subgroup (alternatingGroup (Fin 4))) = 3 := by
    have h12 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
      rw [Nat.card_eq_fintype_card]; decide
    rw [Q.card_eq_multiplicity, h12]
    have : (12 : ℕ).factorization 3 = 1 := by
      rw [show (12 : ℕ) = 3 * 4 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num)]
      simp [Nat.Prime.factorization_self Nat.prime_three,
        Nat.factorization_eq_zero_of_not_dvd (show ¬ 3 ∣ 4 by norm_num)]
    rw [this, pow_one]
  classical
  let S : Finset (alternatingGroup (Fin 4)) := Finset.univ.filter (fun g => g ^ 3 = 1)
  have hS : S.card = 9 := by decide
  have : S.card ≤ Nat.card (Q : Subgroup (alternatingGroup (Fin 4))) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    apply Finset.card_le_card
    intro g hg
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    exact hmem g hg
  omega

lemma card_A4 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
  rw [Nat.card_eq_fintype_card]; decide

lemma n3_A4 : Nat.card (Sylow 3 (alternatingGroup (Fin 4))) = 4 := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hmod := card_sylow_modEq_one 3 (alternatingGroup (Fin 4))
  obtain ⟨P⟩ : Nonempty (Sylow 3 (alternatingGroup (Fin 4))) := inferInstance
  have hdvd := P.card_dvd_index
  have h3 : Nat.card (P : Subgroup (alternatingGroup (Fin 4))) = 3 := by
    rw [P.card_eq_multiplicity, card_A4]
    have : (12 : ℕ).factorization 3 = 1 := by
      rw [show (12 : ℕ) = 3 * 4 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num)]
      simp [Nat.Prime.factorization_self Nat.prime_three,
        Nat.factorization_eq_zero_of_not_dvd (show ¬ 3 ∣ 4 by norm_num)]
    rw [this, pow_one]
  have hi : (P : Subgroup (alternatingGroup (Fin 4))).index = 4 := by
    have := (P : Subgroup (alternatingGroup (Fin 4))).card_mul_index
    rw [h3, card_A4] at this
    omega
  rw [hi] at hdvd
  have hle : Nat.card (Sylow 3 (alternatingGroup (Fin 4))) ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
  have hne1 : Nat.card (Sylow 3 (alternatingGroup (Fin 4))) ≠ 1 := by
    intro h1
    have : Subsingleton (Sylow 3 (alternatingGroup (Fin 4))) :=
      (Nat.card_eq_one_iff_unique.1 h1).1
    exact sylow_three_not_normal_A4 P (Sylow.normal_of_subsingleton P)
  have hpos : 0 < Nat.card (Sylow 3 (alternatingGroup (Fin 4))) := Nat.card_pos
  unfold Nat.ModEq at hmod
  interval_cases h : Nat.card (Sylow 3 (alternatingGroup (Fin 4))) <;> omega

lemma sylow_two_S3 : Nat.card (Sylow 2 (Perm (Fin 3))) = 3 ∧
    ∀ P : Sylow 2 (Perm (Fin 3)), ¬ (P : Subgroup (Perm (Fin 3))).Normal := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard : ∀ P : Sylow 2 (Perm (Fin 3)), Nat.card (P : Subgroup (Perm (Fin 3))) = 2 := by
    intro P
    rw [P.card_eq_multiplicity, card_S3]
    have : (6 : ℕ).factorization 2 = 1 := by
      rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num)]
      simp [Nat.Prime.factorization_self Nat.prime_two,
        Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ 3 by norm_num)]
    rw [this, pow_one]
  have hnn : ∀ P : Sylow 2 (Perm (Fin 3)), ¬ (P : Subgroup (Perm (Fin 3))).Normal := by
    intro P hn
    have hT : IsPGroup 2 T12 := IsPGroup.of_card (n := 1) (by rw [card_T12, pow_one])
    obtain ⟨R, hR⟩ := hT.exists_le_sylow
    have hTR : T12 = (R : Subgroup (Perm (Fin 3))) :=
      Subgroup.eq_of_le_of_card_ge hR (by rw [hcard R, card_T12])
    haveI := Sylow.unique_of_normal P hn
    have hRP : R = P := Subsingleton.elim _ _
    apply T12_not_normal
    rw [hTR, hRP]; exact hn
  refine ⟨?_, hnn⟩
  obtain ⟨P⟩ : Nonempty (Sylow 2 (Perm (Fin 3))) := inferInstance
  have hdvd := P.card_dvd_index
  have hi : (P : Subgroup (Perm (Fin 3))).index = 3 := by
    have := (P : Subgroup (Perm (Fin 3))).card_mul_index
    rw [hcard P, card_S3] at this
    omega
  rw [hi] at hdvd
  rcases (Nat.dvd_prime Nat.prime_three).1 hdvd with h | h
  · have : Subsingleton (Sylow 2 (Perm (Fin 3))) := (Nat.card_eq_one_iff_unique.1 h).1
    exact absurd (Sylow.normal_of_subsingleton P) (hnn P)
  · exact h

lemma small_orders (n p q j k : ℕ) (hn : n < 12) (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (h : n = p ^ j * q ^ k) (hj : 0 < j) (hk : 0 < k) : p = 2 ∧ j = 1 ∧ k = 1 ∧ (q = 3 ∨ q = 5) := by
  have hp2 := hp.two_le
  have hq3 : 3 ≤ q := by omega
  have h1 : p ^ 1 ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj
  have h2 : q ^ 1 ≤ q ^ k := Nat.pow_le_pow_right hq.pos hk
  rw [pow_one] at h1 h2
  have h3 : p * q ≤ n := h ▸ Nat.mul_le_mul h1 h2
  have hp' : p = 2 := by
    by_contra hne
    have : 3 ≤ p := by omega
    have : 3 * 4 ≤ p * q := Nat.mul_le_mul this (by omega)
    omega
  subst hp'
  have hq5 : q ≤ 5 := by omega
  have hq' : q = 3 ∨ q = 5 := by
    interval_cases q
    · exact Or.inl rfl
    · exact absurd hq (by norm_num)
    · exact Or.inr rfl
  have hj1 : j = 1 := by
    by_contra hne
    have : 2 ^ 2 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 2 ^ 2 * 3 ≤ 2 ^ j * q ^ k := Nat.mul_le_mul this (le_trans hq3 h2)
    omega
  have hk1 : k = 1 := by
    by_contra hne
    have : q ^ 2 ≤ q ^ k := Nat.pow_le_pow_right hq.pos (by omega)
    have : 3 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hq3 2
    have : 2 * 3 ^ 2 ≤ 2 ^ j * q ^ k := Nat.mul_le_mul (by simpa using h1) (by omega)
    omega
  exact ⟨rfl, hj1, hk1, hq'⟩

lemma small_groups_normal (G : Type*) [Group G] [Finite G] (p q j k : ℕ) (hp : p.Prime)
    (hq : q.Prime) (hpq : p < q) (h : Nat.card G = p ^ j * q ^ k) (hG : Nat.card G < 12)
    (Q : Sylow q G) : (Q : Subgroup G).Normal := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hcop : Nat.Coprime q p := (Nat.coprime_primes hq hp).2 (by omega)
  have hQ : Nat.card (Q : Subgroup G) = q ^ k := by
    rw [Q.card_eq_multiplicity, h,
      Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)]
    simp [Nat.Prime.factorization_pow hp, Nat.Prime.factorization_pow hq,
      show p ≠ q by omega]
  have hi : (Q : Subgroup G).index = p ^ j := by
    have := (Q : Subgroup G).card_mul_index
    rw [hQ, h, mul_comm (p ^ j)] at this
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos k) this
  rcases Nat.eq_zero_or_pos k with hk | hk
  · have : (Q : Subgroup G) = ⊥ := Subgroup.eq_bot_of_card_eq _ (by rw [hQ, hk, pow_zero])
    rw [this]; infer_instance
  rcases Nat.eq_zero_or_pos j with hj | hj
  · have : (Q : Subgroup G) = ⊤ := Subgroup.index_eq_one.1 (by rw [hi, hj, pow_zero])
    rw [this]; infer_instance
  obtain ⟨h2, hj1, -, -⟩ := small_orders _ p q j k hG hp hq hpq h hj hk
  exact Subgroup.normal_of_index_eq_two (by rw [hi, h2, hj1, pow_one])

/-- grp.sylow.false-larger-prime-to-a-power.witness -/
theorem larger_prime_to_a_power :
    Nat.card (alternatingGroup (Fin 4)) = 2 ^ 2 * 3 ∧
    Nat.card (Sylow 3 (alternatingGroup (Fin 4))) = 4 ∧
    (∀ Q : Sylow 3 (alternatingGroup (Fin 4)), ¬ (Q : Subgroup (alternatingGroup (Fin 4))).Normal ∧
      (Q : Subgroup (alternatingGroup (Fin 4))).index = 2 ^ 2 ∧
      ¬ ((Q : Subgroup (alternatingGroup (Fin 4))).index).Prime) ∧
    4 % 3 = 1 ∧
    (∀ (n p q j k : ℕ), n < 12 → p.Prime → q.Prime → p < q → n = p ^ j * q ^ k → 0 < j → 0 < k →
      j = 1) ∧
    (∀ (G : Type) [Group G] [Finite G] (p q j k : ℕ), p.Prime → q.Prime → p < q →
      Nat.card G = p ^ j * q ^ k → Nat.card G < 12 → ∀ Q : Sylow q G, (Q : Subgroup G).Normal) ∧
    Nat.card (Perm (Fin 3)) = 2 * 3 ∧ Nat.card (Sylow 2 (Perm (Fin 3))) = 3 ∧
    (∀ P : Sylow 2 (Perm (Fin 3)), ¬ (P : Subgroup (Perm (Fin 3))).Normal) ∧
    ¬ (∀ (G : Type) [Group G] [Finite G] (p q j k : ℕ), p.Prime → q.Prime → p < q →
      Nat.card G = p ^ j * q ^ k → ∀ Q : Sylow q G, (Q : Subgroup G).Normal) := by
  have h12 : Nat.card (alternatingGroup (Fin 4)) = 2 ^ 2 * 3 := card_A4
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨h12, n3_A4, ?_, rfl, ?_, ?_, card_S3, sylow_two_S3.1, sylow_two_S3.2, ?_⟩
  · intro Q
    have hi : (Q : Subgroup (alternatingGroup (Fin 4))).index = 2 ^ 2 := by
      have h3 : Nat.card (Q : Subgroup (alternatingGroup (Fin 4))) = 3 := by
        rw [Q.card_eq_multiplicity, card_A4]
        have : (12 : ℕ).factorization 3 = 1 := by
          rw [show (12 : ℕ) = 3 * 4 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num)]
          simp [Nat.Prime.factorization_self Nat.prime_three,
            Nat.factorization_eq_zero_of_not_dvd (show ¬ 3 ∣ 4 by norm_num)]
        rw [this, pow_one]
      have := (Q : Subgroup (alternatingGroup (Fin 4))).card_mul_index
      rw [h3, card_A4] at this
      omega
    refine ⟨sylow_three_not_normal_A4 Q, hi, ?_⟩
    rw [hi]; norm_num
  · intro n p q j k hn hp hq hpq h hj hk
    exact (small_orders n p q j k hn hp hq hpq h hj hk).2.1
  · intro G _ _ p q j k hp hq hpq h hG Q
    exact small_groups_normal G p q j k hp hq hpq h hG Q
  · intro H
    obtain ⟨Q⟩ : Nonempty (Sylow 3 (alternatingGroup (Fin 4))) := inferInstance
    exact sylow_three_not_normal_A4 Q (H _ 2 3 2 1 Nat.prime_two Nat.prime_three (by norm_num)
      (by rw [h12, pow_one]) Q)

/-! ### Maximal is not largest -/

/-- The property "abelian" of a subgroup. -/
def Ab {G : Type*} [Group G] (H : Subgroup G) : Prop := ∀ a ∈ H, ∀ b ∈ H, a * b = b * a

lemma S3_not_ab : ¬ Ab (⊤ : Subgroup (Perm (Fin 3))) := by
  intro h
  have := h (swap 0 1) trivial (swap 0 2) trivial
  revert this; decide

lemma over_prime_index (H K : Subgroup (Perm (Fin 3))) (hH : Nat.card H = 2 ∨ Nat.card H = 3)
    (hle : H ≤ K) : K = H ∨ K = ⊤ := by
  have h1 := Subgroup.card_dvd_of_le hle
  have h2 := K.card_subgroup_dvd_card
  rw [card_S3] at h2
  have h3 : Nat.card K ≤ 6 := Nat.le_of_dvd (by norm_num) h2
  have h4 : Nat.card K = Nat.card H ∨ Nat.card K = 6 := by
    have h0 : 0 < Nat.card K := Nat.card_pos
    rcases hH with hH | hH <;> rw [hH] at h1 ⊢ <;> interval_cases h : Nat.card K <;> omega
  rcases h4 with h4 | h4
  · exact Or.inl (Subgroup.eq_of_le_of_card_ge hle h4.le).symm
  · exact Or.inr (Subgroup.eq_top_of_card_eq K (by rw [h4, card_S3]))

lemma maximal_ab (H : Subgroup (Perm (Fin 3))) (hH : Nat.card H = 2 ∨ Nat.card H = 3)
    (hab : Ab H) : Maximal Ab H := by
  refine ⟨hab, fun K hK hle => ?_⟩
  rcases over_prime_index H K hH hle with h | h
  · exact h.le
  · exact absurd (h ▸ hK) S3_not_ab

/-- grp.sylow.false-maximal-means-largest.witness -/
theorem maximal_not_largest :
    Subgroup.zpowers (swap (0 : Fin 3) 1) = T12 ∧ Ab T12 ∧ Nat.card T12 = 2 ∧
    (∀ K : Subgroup (Perm (Fin 3)), T12 ≤ K → (Nat.card K = 2 ∨ Nat.card K = 6) ∧
      (K = T12 ∨ K = ⊤)) ∧
    ¬ Ab (⊤ : Subgroup (Perm (Fin 3))) ∧ Maximal Ab T12 ∧
    Nat.card (alternatingGroup (Fin 3)) = 3 ∧ Maximal Ab (alternatingGroup (Fin 3)) ∧
    ¬ (∀ (G : Type) [Group G] [Finite G] (P : Subgroup G → Prop) (H : Subgroup G), Maximal P H →
      ∀ K, P K → Nat.card K ≤ Nat.card H) := by
  have hz : Subgroup.zpowers (swap (0 : Fin 3) 1) = T12 := by
    refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 (Or.inr rfl)) ?_
    rw [card_T12, Nat.card_zpowers, orderOf_eq_prime (p := 2) (by decide) (by decide)]
  have habT : Ab T12 := by
    have h : ∀ a b : Perm (Fin 3), a ∈ T12 → b ∈ T12 → a * b = b * a := by decide
    exact fun a ha b hb => h a b ha hb
  have hA : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    rw [Nat.card_eq_fintype_card]; decide
  have habA : Ab (alternatingGroup (Fin 3)) := by
    have h : ∀ a b : Perm (Fin 3), Perm.sign a = 1 → Perm.sign b = 1 → a * b = b * a := by decide
    exact fun a ha b hb => h a b (Perm.mem_alternatingGroup.1 ha) (Perm.mem_alternatingGroup.1 hb)
  have hmT := maximal_ab T12 (Or.inl card_T12) habT
  have hmA := maximal_ab _ (Or.inr hA) habA
  refine ⟨hz, habT, card_T12, ?_, S3_not_ab, hmT, hA, hmA, ?_⟩
  · intro K hK
    rcases over_prime_index T12 K (Or.inl card_T12) hK with h | h
    · exact ⟨Or.inl (by rw [h, card_T12]), Or.inl h⟩
    · exact ⟨Or.inr (by rw [h, Subgroup.card_top, card_S3]), Or.inr h⟩
  · intro H
    have := H (Perm (Fin 3)) Ab T12 hmT _ habA
    rw [hA, card_T12] at this
    omega

/-! ### Maximal p-subgroups of infinite groups -/

/-- The complex numbers `z` with `z ^ (2 ^ k) = 1` for some `k`. -/
def Mu2 : Subgroup ℂˣ where
  carrier := {z | ∃ k : ℕ, z ^ (2 ^ k) = 1}
  one_mem' := ⟨0, one_pow _⟩
  mul_mem' := by
    rintro a b ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨k + l, ?_⟩
    rw [mul_pow]
    nth_rewrite 1 [pow_add]
    rw [pow_add, pow_mul, hk, mul_comm (2 ^ k), pow_mul, hl, one_pow, one_pow, one_mul]
  inv_mem' := by
    rintro a ⟨k, hk⟩
    exact ⟨k, by rw [inv_pow, hk, inv_one]⟩

/-- `μ_r` inside `Mu2`. -/
def muSub (r : ℕ) : Subgroup Mu2 := (rootsOfUnity r ℂ).subgroupOf Mu2

lemma mu_le (m : ℕ) : rootsOfUnity (2 ^ m) ℂ ≤ Mu2 := fun _ hz => ⟨m, (mem_rootsOfUnity _ _).1 hz⟩

lemma card_muSub (m : ℕ) : Nat.card (muSub (2 ^ m)) = 2 ^ m := by
  haveI : NeZero (2 ^ m) := ⟨pow_ne_zero _ two_ne_zero⟩
  rw [muSub, Nat.card_congr (Subgroup.subgroupOfEquivOfLe (mu_le m)).toEquiv,
    Complex.card_rootsOfUnity]

lemma finite_eq_mu (F : Subgroup Mu2) [Finite F] :
    ∃ m : ℕ, Nat.card F = 2 ^ m ∧ F = muSub (2 ^ m) := by
  set r := Nat.card F with hr
  have hr0 : r ≠ 0 := Nat.card_pos.ne'
  haveI : NeZero r := ⟨hr0⟩
  have hle : F.map Mu2.subtype ≤ rootsOfUnity r ℂ := by
    rintro z ⟨w, hw, rfl⟩
    rw [mem_rootsOfUnity]
    have : (⟨w, hw⟩ : F) ^ r = 1 := pow_card_eq_one'
    have := congrArg (fun x : F => Mu2.subtype (x : Mu2)) this
    simpa using this
  have hcardmap : Nat.card (F.map Mu2.subtype) = r :=
    Subgroup.card_map_of_injective Mu2.subtype_injective
  haveI : Finite (rootsOfUnity r ℂ) := inferInstance
  have heq : F.map Mu2.subtype = rootsOfUnity r ℂ := by
    refine Subgroup.eq_of_le_of_card_ge hle ?_
    rw [hcardmap, Complex.card_rootsOfUnity]
  have hprim := Complex.isPrimitiveRoot_exp r hr0
  set u : ℂˣ := (hprim.isUnit hr0).unit with hu
  have hprimu : IsPrimitiveRoot u r := hprim.isUnit_unit hr0
  have humem : u ∈ Mu2 := by
    have : u ∈ rootsOfUnity r ℂ := (mem_rootsOfUnity _ _).2 hprimu.pow_eq_one
    rw [← heq] at this
    obtain ⟨w, -, hw⟩ := this
    rw [← hw]; exact w.2
  obtain ⟨k, hk⟩ := humem
  have hdvd : r ∣ 2 ^ k := hprimu.dvd_of_pow_eq_one _ hk
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
  refine ⟨m, hm, ?_⟩
  ext x
  rw [muSub, Subgroup.mem_subgroupOf, ← hm, ← heq]
  constructor
  · exact fun hx => ⟨x, hx, rfl⟩
  · rintro ⟨w, hw, hwx⟩
    exact Mu2.subtype_injective hwx ▸ hw

lemma muSub_lt (m : ℕ) : muSub (2 ^ m) < muSub (2 ^ (m + 1)) := by
  have hle : muSub (2 ^ m) ≤ muSub (2 ^ (m + 1)) := by
    intro x hx
    rw [muSub, Subgroup.mem_subgroupOf, mem_rootsOfUnity] at hx ⊢
    rw [pow_succ, pow_mul, hx, one_pow]
  refine lt_of_le_of_ne hle (fun h => ?_)
  have := congrArg (fun H : Subgroup Mu2 => Nat.card H) h
  simp only [card_muSub] at this
  exact absurd (Nat.pow_right_injective le_rfl this) (by omega)

lemma finite_muSub (m : ℕ) : Finite (muSub (2 ^ m)) :=
  Nat.finite_of_card_ne_zero (by rw [card_muSub]; exact pow_ne_zero _ two_ne_zero)

lemma no_maximal (M : Subgroup Mu2) :
    ¬ Maximal (fun S : Subgroup Mu2 => Finite S ∧ ∃ k : ℕ, Nat.card S = 2 ^ k) M := by
  rintro ⟨⟨hfin, -⟩, hmax⟩
  obtain ⟨m, -, hm⟩ := finite_eq_mu M
  have hlt := muSub_lt m
  rw [← hm] at hlt
  exact hlt.not_ge (hmax ⟨finite_muSub _, m + 1, card_muSub _⟩ hlt.le)

/-- grp.sylow.false-maximal-p-subgroups-in-infinite-groups.witness -/
theorem no_maximal_two_subgroup :
    (∀ z : ℂ, (∃ k : ℕ, z ^ (2 ^ k) = 1) ↔ ∃ w : Mu2, ((w : ℂˣ) : ℂ) = z) ∧
    (∀ F : Subgroup Mu2, Finite F → ∃ m : ℕ, Nat.card F = 2 ^ m ∧ F = muSub (2 ^ m)) ∧
    (∀ m : ℕ, Finite (muSub (2 ^ m)) ∧ Nat.card (muSub (2 ^ m)) = 2 ^ m ∧
      muSub (2 ^ m) < muSub (2 ^ (m + 1))) ∧
    (∀ M : Subgroup Mu2,
      ¬ Maximal (fun S : Subgroup Mu2 => Finite S ∧ ∃ k : ℕ, Nat.card S = 2 ^ k) M) ∧
    Infinite Mu2 ∧ (∀ x : Mu2, ∃ k : ℕ, orderOf x = 2 ^ k) ∧
    ¬ (∀ (G : Type) [Group G] (p : ℕ), p.Prime → ∀ T : Subgroup G,
      (Finite T ∧ ∃ k : ℕ, Nat.card T = p ^ k) →
      ∃ M, T ≤ M ∧ Maximal (fun S : Subgroup G => Finite S ∧ ∃ k : ℕ, Nat.card S = p ^ k) M) := by
  refine ⟨?_, fun F _ => finite_eq_mu F, fun m => ⟨finite_muSub m, card_muSub m, muSub_lt m⟩,
    no_maximal, ?_, ?_, ?_⟩
  · intro z
    constructor
    · rintro ⟨k, hk⟩
      have hu : IsUnit z := IsUnit.of_pow_eq_one hk (pow_ne_zero _ two_ne_zero)
      refine ⟨⟨hu.unit, k, ?_⟩, rfl⟩
      apply Units.ext
      simpa using hk
    · rintro ⟨⟨w, k, hk⟩, rfl⟩
      exact ⟨k, by simpa using congrArg Units.val hk⟩
  · refine not_finite_iff_infinite.1 (fun hfin => ?_)
    have h1 : ∀ m : ℕ, 2 ^ m ≤ Nat.card Mu2 := fun m => by
      rw [← card_muSub m]; exact Subgroup.card_le_card_group _
    have := h1 (Nat.card Mu2)
    exact absurd (Nat.lt_two_pow_self (n := Nat.card Mu2)) (not_lt.2 this)
  · rintro ⟨x, k, hk⟩
    have : (⟨x, k, hk⟩ : Mu2) ^ (2 ^ k) = 1 := Subtype.ext (by simpa using hk)
    obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (orderOf_dvd_of_pow_eq_one this)
    exact ⟨m, hm⟩
  · intro H
    have hbot : Finite (⊥ : Subgroup Mu2) ∧ ∃ k : ℕ, Nat.card (⊥ : Subgroup Mu2) = 2 ^ k :=
      ⟨inferInstance, 0, by rw [Subgroup.card_bot, pow_zero]⟩
    obtain ⟨M, -, hM⟩ := H Mu2 2 Nat.prime_two ⊥ hbot
    exact no_maximal M hM

/-! ### Cyclic subgroups generated by n-cycles -/

/-- `σ` is an `n`-cycle in `S_n`. -/
def NCyc (n : ℕ) (σ : Perm (Fin n)) : Prop := σ.IsCycle ∧ σ.supportFinset.card = n

/-- The subgroups of `S_n` generated by an `n`-cycle. -/
def CycSubs (n : ℕ) : Set (Subgroup (Perm (Fin n))) :=
  {H | ∃ σ, NCyc n σ ∧ Subgroup.zpowers σ = H}

lemma card_ncyc (n : ℕ) (hn : 2 ≤ n) : Nat.card {σ : Perm (Fin n) // NCyc n σ} = (n - 1)! := by
  classical
  have h := Equiv.Perm.card_of_cycleType_mul_eq (Fin n) {n}
  have hcond : ({n} : Multiset ℕ).sum ≤ Fintype.card (Fin n) ∧ ∀ a ∈ ({n} : Multiset ℕ), 2 ≤ a := by
    simp [hn]
  rw [if_pos hcond] at h
  simp only [Multiset.sum_singleton, Fintype.card_fin, Nat.sub_self, Nat.factorial_zero,
    Multiset.prod_singleton, one_mul, Multiset.toFinset_singleton, Finset.prod_singleton,
    Multiset.count_singleton_self, Nat.factorial_one, mul_one] at h
  have hset : (Finset.univ.filter (fun g : Perm (Fin n) => g.cycleType = {n})) =
      Finset.univ.filter (NCyc n) := by
    apply Finset.filter_congr
    intro σ _
    constructor
    · intro hs
      have hc : σ.IsCycle := by
        rw [← Equiv.Perm.card_cycleType_eq_one, hs, Multiset.card_singleton]
      refine ⟨hc, ?_⟩
      rw [← Equiv.Perm.sum_cycleType, hs, Multiset.sum_singleton]
    · rintro ⟨hc, hs⟩
      rw [hc.cycleType, hs]
  rw [hset] at h
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have : n ! = (n - 1)! * n := by
    rw [mul_comm]; exact (Nat.mul_factorial_pred (by omega)).symm
  rw [this] at h
  exact Nat.eq_of_mul_eq_mul_right (by omega) h

lemma orderOf_ncyc {n : ℕ} {σ : Perm (Fin n)} (h : NCyc n σ) : orderOf σ = n := by
  rw [h.1.orderOf, h.2]

lemma ncyc_in_zpowers {n : ℕ} (hn : 2 ≤ n) {σ τ : Perm (Fin n)} (h : NCyc n σ) :
    (NCyc n τ ∧ Subgroup.zpowers τ = Subgroup.zpowers σ) ↔
      τ ∈ Subgroup.zpowers σ ∧ orderOf τ = n := by
  constructor
  · rintro ⟨hτ, he⟩
    exact ⟨he ▸ Subgroup.mem_zpowers τ, orderOf_ncyc hτ⟩
  · rintro ⟨hm, ho⟩
    have he : Subgroup.zpowers τ = Subgroup.zpowers σ := by
      refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 hm) ?_
      rw [Nat.card_zpowers, Nat.card_zpowers, ho, orderOf_ncyc h]
    refine ⟨?_, he⟩
    obtain ⟨k, hk⟩ := (mem_powers_iff_mem_zpowers.2 hm : τ ∈ Submonoid.powers σ)
    simp only at hk
    have hcop : k.Coprime (orderOf σ) := by
      have h1 : orderOf (σ ^ k) = orderOf σ := by rw [hk, ho, orderOf_ncyc h]
      rw [orderOf_pow] at h1
      have h0 : 0 < orderOf σ := orderOf_pos σ
      have h2 : Nat.gcd (orderOf σ) k = 1 := by
        rcases (Nat.div_eq_self.1 h1) with h3 | h3
        · omega
        · exact h3
      exact Nat.Coprime.symm h2
    refine ⟨hk ▸ (h.1.pow_iff).2 hcop, ?_⟩
    rw [← hk, Equiv.Perm.supportFinset_pow_coprime hcop, h.2]

lemma card_fiber {n : ℕ} (hn : 2 ≤ n) {σ : Perm (Fin n)} (h : NCyc n σ) :
    Nat.card {τ : Perm (Fin n) // NCyc n τ ∧ Subgroup.zpowers τ = Subgroup.zpowers σ} =
      Nat.totient n := by
  classical
  have hc : Fintype.card (Subgroup.zpowers σ) = n := by
    rw [Fintype.card_zpowers, orderOf_ncyc h]
  have := IsCyclic.card_orderOf_eq_totient (α := Subgroup.zpowers σ) (d := n) (by rw [hc])
  rw [← this, Nat.card_congr (Equiv.subtypeEquivRight (fun τ => ncyc_in_zpowers hn h)),
    ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter _ (fun τ => orderOf τ = n)).symm.trans
    (Equiv.subtypeEquivRight (fun x => ?_)))
  exact Subgroup.orderOf_coe x ▸ Iff.rfl

lemma count_cycsubs (n : ℕ) (hn : 2 ≤ n) :
    Nat.card (CycSubs n) * Nat.totient n = (n - 1)! := by
  classical
  let f : {σ : Perm (Fin n) // NCyc n σ} → CycSubs n :=
    fun σ => ⟨Subgroup.zpowers σ.1, σ.1, σ.2, rfl⟩
  have hfib : ∀ H : CycSubs n, Nat.card {σ // f σ = H} = Nat.totient n := by
    rintro ⟨H, σ, hσ, rfl⟩
    rw [← card_fiber hn hσ]
    refine Nat.card_congr ((Equiv.subtypeEquivRight (fun τ => ?_)).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter (NCyc n)
        (fun τ => Subgroup.zpowers τ = Subgroup.zpowers σ)))
    simp [f, Subtype.ext_iff]
  have : Fintype (CycSubs n) := Fintype.ofFinite _
  rw [← card_ncyc n hn, ← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma,
    Finset.sum_congr rfl (fun H _ => hfib H), Finset.sum_const, Finset.card_univ,
    smul_eq_mul, Nat.card_eq_fintype_card]

/-- grp.sylow.false-n-cycle-count-for-composite-n.witness -/
theorem ncycle_count :
    Nat.card {σ : Perm (Fin 4) // NCyc 4 σ} = 6 ∧ Nat.card (CycSubs 4) = 3 ∧
    (∀ H ∈ CycSubs 4, Nat.card H = 4 ∧ Nat.card {σ : Perm (Fin 4) // NCyc 4 σ ∧ σ ∈ H} = 2 ∧
      (∀ σ, NCyc 4 σ → σ ∈ H → NCyc 4 σ⁻¹ ∧ σ⁻¹ ∈ H ∧ σ⁻¹ ≠ σ) ∧
      ¬ ∃ P : Sylow 2 (Perm (Fin 4)), (P : Subgroup (Perm (Fin 4))) = H) ∧
    3 % 4 ≠ 1 % 4 ∧
    (∀ n, 2 ≤ n → ∀ σ : Perm (Fin n), NCyc n σ →
      Nat.card {τ : Perm (Fin n) // NCyc n τ ∧ τ ∈ Subgroup.zpowers σ} = Nat.totient n) ∧
    (∀ n, 2 ≤ n → Nat.card (CycSubs n) = (n - 1)! / Nat.totient n) ∧
    (∀ n, 2 ≤ n → Nat.card {σ : Perm (Fin n) // NCyc n σ} = (n - 1)! ∧
      Nat.card (CycSubs n) * Nat.totient n = (n - 1)!) ∧
    Nat.card (CycSubs 6) = 60 ∧ 60 % 6 = 0 ∧
    Nat.card (CycSubs 2) % 2 = 1 ∧ Nat.card (CycSubs 3) % 3 = 1 ∧
    (2 : ℕ).Prime ∧ (3 : ℕ).Prime ∧ ¬ (4 : ℕ).Prime ∧
    (∀ P : Sylow 2 (Perm (Fin 4)), Nat.card (P : Subgroup (Perm (Fin 4))) = 8) ∧
    ¬ (∀ n, 2 ≤ n → Nat.card (CycSubs n) % n = 1) := by
  have hcount : ∀ n, 2 ≤ n → Nat.card (CycSubs n) = (n - 1)! / Nat.totient n := by
    intro n hn
    rw [← count_cycsubs n hn, Nat.mul_div_cancel _ (Nat.totient_pos.2 (by omega))]
  have t4 : Nat.totient 4 = 2 := by decide
  have h4 : Nat.card (CycSubs 4) = 3 := by rw [hcount 4 (by norm_num), t4]; rfl
  have h6 : Nat.card (CycSubs 6) = 60 := by
    rw [hcount 6 (by norm_num), show Nat.totient 6 = 2 by decide]; rfl
  have h2 : Nat.card (CycSubs 2) = 1 := by
    rw [hcount 2 (by norm_num), show Nat.totient 2 = 1 by decide]; rfl
  have h3 : Nat.card (CycSubs 3) = 1 := by
    rw [hcount 3 (by norm_num), show Nat.totient 3 = 2 by decide]; rfl
  have hfib : ∀ n, 2 ≤ n → ∀ σ : Perm (Fin n), NCyc n σ →
      Nat.card {τ : Perm (Fin n) // NCyc n τ ∧ τ ∈ Subgroup.zpowers σ} = Nat.totient n := by
    intro n hn σ hσ
    rw [← card_fiber hn hσ]
    refine Nat.card_congr (Equiv.subtypeEquivRight (fun τ => and_congr_right (fun hτ => ?_)))
    constructor
    · intro hm
      exact ((ncyc_in_zpowers hn hσ).2 ⟨hm, orderOf_ncyc hτ⟩).2
    · intro he
      exact he ▸ Subgroup.mem_zpowers τ
  have h8 : ∀ P : Sylow 2 (Perm (Fin 4)), Nat.card (P : Subgroup (Perm (Fin 4))) = 8 := by
    intro P
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h24 : Nat.card (Perm (Fin 4)) = 2 ^ 3 * 3 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl
    have h2 : (2 ^ 3 * 3 : ℕ).factorization 2 = 3 := by
      rw [Nat.factorization_mul (pow_ne_zero 3 two_ne_zero) three_ne_zero, Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, Nat.Prime.factorization_self Nat.prime_two,
        Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ 3 by norm_num)]
      rfl
    rw [P.card_eq_multiplicity, h24, h2]
    rfl
  refine ⟨?_, h4, ?_, by norm_num, hfib, hcount,
    fun n hn => ⟨card_ncyc n hn, count_cycsubs n hn⟩, h6, rfl, by rw [h2], by rw [h3], Nat.prime_two,
    Nat.prime_three, by norm_num, h8, ?_⟩
  · rw [card_ncyc 4 (by norm_num)]; rfl
  · rintro H ⟨σ, hσ, rfl⟩
    have hc : Nat.card (Subgroup.zpowers σ) = 4 := by rw [Nat.card_zpowers, orderOf_ncyc hσ]
    refine ⟨hc, by rw [hfib 4 (by norm_num) σ hσ, t4], ?_, ?_⟩
    · intro τ hτ hm
      refine ⟨⟨hτ.1.inv, by rw [Equiv.Perm.supportFinset_inv, hτ.2]⟩, inv_mem hm, fun he => ?_⟩
      have h1 : τ ^ 2 = 1 := by
        rw [sq]; nth_rewrite 1 [← he]; exact inv_mul_cancel τ
      have := orderOf_dvd_of_pow_eq_one h1
      rw [orderOf_ncyc hτ] at this
      exact absurd (Nat.le_of_dvd (by norm_num) this) (by norm_num)
    · rintro ⟨P, hP⟩
      have := h8 P
      rw [hP, hc] at this
      omega
  · intro H
    have := H 4 (by norm_num)
    rw [h4] at this
    omega

/-! ### Normal in normal -/

/-- The symmetries of a square inside `S_4`, corners `0, 1, 2, 3`. -/
def sq_r : Perm (Fin 4) := finRotate 4

/-- The reflection `(2 4)`, written on `0, 1, 2, 3`. -/
def sq_s : Perm (Fin 4) := swap 1 3

def D4set : Finset (Perm (Fin 4)) :=
  {1, sq_r, sq_r * sq_r, sq_r * sq_r * sq_r, sq_s, sq_r * sq_s, sq_r * sq_r * sq_s,
    sq_r * sq_r * sq_r * sq_s}

def Nset : Finset (Perm (Fin 4)) :=
  {1, swap 0 2 * swap 1 3, swap 0 2, swap 1 3}

def subOf (S : Finset (Perm (Fin 4))) (h1 : (1 : Perm (Fin 4)) ∈ S)
    (hm : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) (hi : ∀ a ∈ S, a⁻¹ ∈ S) : Subgroup (Perm (Fin 4)) where
  carrier := S
  one_mem' := h1
  mul_mem' := fun ha hb => hm _ ha _ hb
  inv_mem' := fun ha => hi _ ha

def D4 : Subgroup (Perm (Fin 4)) := subOf D4set (by decide) (by decide) (by decide)
def Vn : Subgroup (Perm (Fin 4)) := subOf Nset (by decide) (by decide) (by decide)

def rD : D4 := ⟨sq_r, show sq_r ∈ D4set by decide⟩
def sD : D4 := ⟨sq_s, show sq_s ∈ D4set by decide⟩
def NN : Subgroup D4 := Vn.subgroupOf D4
def sN : NN := ⟨sD, show sq_s ∈ Nset by decide⟩
def KK : Subgroup NN := Subgroup.zpowers sN

lemma D4_closure : Subgroup.closure {sq_r, sq_s} = D4 := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro x (rfl | rfl)
    · show sq_r ∈ D4set; decide
    · show sq_s ∈ D4set; decide
  · intro x hx
    have hr : sq_r ∈ Subgroup.closure {sq_r, sq_s} := Subgroup.subset_closure (Or.inl rfl)
    have hs : sq_s ∈ Subgroup.closure {sq_r, sq_s} := Subgroup.subset_closure (Or.inr rfl)
    change x ∈ D4set at hx
    simp only [D4set, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals repeat' first | exact one_mem _ | exact hr | exact hs | apply mul_mem

lemma card_D4 : Nat.card D4 = 8 := by
  have : Nat.card D4 = D4set.card := by
    show Nat.card (D4set : Set (Perm (Fin 4))) = _
    simp
  rw [this]; decide

lemma card_Vn : Nat.card Vn = 4 := by
  have : Nat.card Vn = Nset.card := by
    show Nat.card (Nset : Set (Perm (Fin 4))) = _
    simp
  rw [this]; decide

lemma Vn_le : Vn ≤ D4 := by
  intro x hx
  have h : ∀ y ∈ Nset, y ∈ D4set := by decide
  exact h x hx

lemma card_NN : Nat.card NN = 4 := by
  rw [NN, Nat.card_congr (Subgroup.subgroupOfEquivOfLe Vn_le).toEquiv, card_Vn]

lemma NN_index : NN.index = 2 := by
  have := NN.card_mul_index
  rw [card_NN, card_D4] at this
  omega

lemma NN_comm (a b : NN) : a * b = b * a := by
  have h : ∀ x ∈ Nset, ∀ y ∈ Nset, x * y = y * x := by decide
  apply Subtype.ext; apply Subtype.ext
  exact h _ a.2 _ b.2

lemma orderOf_sN : orderOf sN = 2 := by
  refine orderOf_eq_prime ?_ ?_
  · apply Subtype.ext; apply Subtype.ext
    show sq_s ^ 2 = 1
    decide
  · intro h
    have : sq_s = 1 := congrArg (fun x : NN => ((x : D4) : Perm (Fin 4))) h
    exact absurd this (by decide)

lemma card_KK : Nat.card KK = 2 := by rw [KK, Nat.card_zpowers, orderOf_sN]

lemma conj_not_mem : rD * sD * rD⁻¹ ∉ KK.map NN.subtype := by
  rintro ⟨y, hy, he⟩
  obtain ⟨n, hn⟩ := (mem_powers_iff_mem_zpowers.2 hy : y ∈ Submonoid.powers sN)
  have h2 : sN ^ 2 = 1 := by rw [← orderOf_sN]; exact pow_orderOf_eq_one _
  simp only at hn
  rw [← Nat.div_add_mod n 2, pow_add, pow_mul, h2, one_pow, one_mul] at hn
  have hc : (((y : D4)) : Perm (Fin 4)) = sq_r * sq_s * sq_r⁻¹ :=
    congrArg (fun x : D4 => (x : Perm (Fin 4))) he
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] at hn <;> subst hn
  · change (1 : Perm (Fin 4)) = sq_r * sq_s * sq_r⁻¹ at hc
    exact absurd hc (by decide)
  · rw [pow_one] at hc
    change sq_s = sq_r * sq_s * sq_r⁻¹ at hc
    exact absurd hc (by decide)

/-- grp.sylow.false-normal-in-normal-is-normal.witness -/
theorem normal_in_normal :
    Subgroup.closure {sq_r, sq_s} = D4 ∧ Nat.card D4 = 8 ∧ Nat.card NN = 4 ∧ NN.index = 2 ∧
    NN.Normal ∧ (∀ a b : NN, a * b = b * a) ∧ Nat.card KK = 2 ∧ KK.Normal ∧
    rD * sD * rD⁻¹ = (⟨swap 2 0, show swap 2 0 ∈ D4set by decide⟩ : D4) ∧
    rD * sD * rD⁻¹ ∉ KK.map NN.subtype ∧ ¬ (KK.map NN.subtype).Normal ∧
    IsPGroup 2 KK ∧ IsPGroup 2 NN ∧ (¬ ∃ P : Sylow 2 NN, (P : Subgroup NN) = KK) ∧
    (∀ P : Sylow 2 NN, (P : Subgroup NN) = ⊤) ∧
    ¬ (∀ (G : Type) [Group G] (N : Subgroup G) (K : Subgroup N), N.Normal → K.Normal →
      (K.map N.subtype).Normal) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hN : NN.Normal := Subgroup.normal_of_index_eq_two NN_index
  have hK : KK.Normal := ⟨fun x hx g => by
    rw [NN_comm g x, mul_inv_cancel_right]; exact hx⟩
  have hnot : ¬ (KK.map NN.subtype).Normal := by
    intro h
    exact conj_not_mem (h.conj_mem sD ⟨sN, Subgroup.mem_zpowers _, rfl⟩ rD)
  have hNp : IsPGroup 2 NN := IsPGroup.of_card (n := 2) (by rw [card_NN]; rfl)
  have htop : ∀ P : Sylow 2 NN, (P : Subgroup NN) = ⊤ := by
    intro P
    have hp : IsPGroup 2 (⊤ : Subgroup NN) := hNp.to_subgroup ⊤
    exact P.maximal_isPGroup.eq_of_le hp le_top
  refine ⟨D4_closure, card_D4, card_NN, NN_index, hN, NN_comm, card_KK, hK, ?_, conj_not_mem, hnot,
    IsPGroup.of_card (n := 1) (by rw [card_KK, pow_one]), hNp, ?_, htop,
    fun H => hnot (H D4 NN KK hN hK)⟩
  · apply Subtype.ext
    show sq_r * sq_s * sq_r⁻¹ = swap 2 0
    decide
  · rintro ⟨P, hP⟩
    have h := card_KK
    rw [← hP, htop P, Subgroup.card_top, card_NN] at h
    omega

/-! ### A normal p-subgroup that is not maximal -/

/-- grp.sylow.false-normal-p-subgroup-holds-every-p-element.witness -/
theorem normal_p_subgroup_not_maximal :
    -- C₂ and the trivial subgroup
    (IsPGroup 2 (⊥ : Subgroup (Multiplicative (ZMod 2))) ∧
      (⊥ : Subgroup (Multiplicative (ZMod 2))).Normal ∧
      Multiplicative.ofAdd (1 : ZMod 2) ∉ (⊥ : Subgroup (Multiplicative (ZMod 2))) ∧
      orderOf (Multiplicative.ofAdd (1 : ZMod 2)) = 2 ∧
      (⊥ : Subgroup (Multiplicative (ZMod 2))).index = 2) ∧
    -- nothing smaller
    (∀ (G : Type) [Group G] [Subsingleton G] (N : Subgroup G),
      (∀ x : G, x ∈ N) ∧ N.index = 1) ∧
    -- C₄ and ⟨g²⟩
    (∀ g : Multiplicative (ZMod 4), g = Multiplicative.ofAdd 1 →
      Subgroup.zpowers g = ⊤ ∧ (Subgroup.zpowers (g ^ 2)).Normal ∧
      IsPGroup 2 (Subgroup.zpowers (g ^ 2)) ∧ orderOf g = 2 ^ 2 ∧
      g ∉ Subgroup.zpowers (g ^ 2) ∧ (Subgroup.zpowers (g ^ 2)).index = 2 ∧
      IsPGroup 2 (⊤ : Subgroup (Multiplicative (ZMod 4))) ∧
      Subgroup.zpowers (g ^ 2) ⊔ ⊤ = ⊤ ∧ Subgroup.zpowers (g ^ 2) ≠ ⊤) ∧
    ¬ (∀ (G : Type) [Group G] [Finite G] (p : ℕ), p.Prime → ∀ N : Subgroup G, N.Normal →
      IsPGroup p N → ∀ x : G, (∃ k : ℕ, orderOf x = p ^ k) → x ∈ N) ∧
    ¬ (∀ (G : Type) [Group G] [Finite G] (p : ℕ), p.Prime → ∀ N : Subgroup G, N.Normal →
      IsPGroup p N → ¬ p ∣ N.index) := by
  have c2 : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_eq_fintype_card]; rfl
  have c4 : Nat.card (Multiplicative (ZMod 4)) = 4 := by
    rw [Nat.card_eq_fintype_card]; rfl
  have o2 : orderOf (Multiplicative.ofAdd (1 : ZMod 2)) = 2 := by
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  have o4 : orderOf (Multiplicative.ofAdd (1 : ZMod 4)) = 4 := by
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  have hbot : IsPGroup 2 (⊥ : Subgroup (Multiplicative (ZMod 2))) := IsPGroup.of_bot
  have o42 : orderOf (Multiplicative.ofAdd (1 : ZMod 4) ^ 2) = 2 := by
    rw [orderOf_pow, o4]; rfl
  have c42 : Nat.card (Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod 4) ^ 2)) = 2 := by
    rw [Nat.card_zpowers, o42]
  have p42 : IsPGroup 2 (Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod 4) ^ 2)) :=
    IsPGroup.of_card (n := 1) (by rw [c42, pow_one])
  have i42 : (Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod 4) ^ 2)).index = 2 := by
    have := (Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod 4) ^ 2)).card_mul_index
    rw [c42, c4] at this
    omega
  have n4 : Multiplicative.ofAdd (1 : ZMod 4) ∉
      Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod 4) ^ 2) := by
    intro h
    have := Subgroup.orderOf_dvd_natCard _ h
    rw [o4, c42] at this
    exact absurd (Nat.le_of_dvd (by norm_num) this) (by norm_num)
  have i2 : (⊥ : Subgroup (Multiplicative (ZMod 2))).index = 2 := by
    rw [Subgroup.index_bot, c2]
  have n2 : Multiplicative.ofAdd (1 : ZMod 2) ∉ (⊥ : Subgroup (Multiplicative (ZMod 2))) := by
    rw [Subgroup.mem_bot, ← orderOf_eq_one_iff, o2]; norm_num
  refine ⟨⟨hbot, inferInstance, n2, o2, i2⟩, ?_, ?_, ?_, ?_⟩
  · intro G _ _ N
    refine ⟨fun x => Subsingleton.elim 1 x ▸ one_mem N, ?_⟩
    rw [Subgroup.index_eq_one, eq_top_iff]
    exact fun x _ => Subsingleton.elim 1 x ▸ one_mem N
  · rintro g rfl
    refine ⟨?_, inferInstance, p42, by rw [o4]; rfl, n4, i42,
      IsPGroup.of_card (n := 2) (by rw [Subgroup.card_top, c4]; rfl), sup_top_eq _, ?_⟩
    · refine Subgroup.eq_top_of_card_eq _ ?_
      rw [Nat.card_zpowers, o4, c4]
    · intro h
      exact n4 (h ▸ trivial)
  · intro H
    exact n2 (H (Multiplicative (ZMod 2)) 2 Nat.prime_two ⊥ inferInstance hbot _
      ⟨1, by rw [o2, pow_one]⟩)
  · intro H
    exact H (Multiplicative (ZMod 2)) 2 Nat.prime_two ⊥ inferInstance hbot (by rw [i2])

/-! ### Order pqr -/

lemma normal_two_trivial {Q : Type*} [Group Q] (hcen : ∀ x : Q, x ≠ 1 → ∃ g : Q, g * x * g⁻¹ ≠ x)
    (H : Subgroup Q) (hH : H.Normal) (hc : Nat.card H = 2) : False := by
  obtain ⟨a, b, hab, huniv⟩ := Nat.card_eq_two_iff.1 hc
  have key : ∀ y z : H, y ≠ 1 → z ≠ 1 → y = z := by
    intro y z hy hz
    have h1 : (1 : H) ∈ ({a, b} : Set H) := huniv ▸ trivial
    have h2 : y ∈ ({a, b} : Set H) := huniv ▸ trivial
    have h3 : z ∈ ({a, b} : Set H) := huniv ▸ trivial
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2 h3
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
      first
      | exact absurd (h2.trans h1.symm) hy
      | exact absurd (h3.trans h1.symm) hz
      | exact h2.trans h3.symm
  obtain ⟨y, hy⟩ : ∃ y : H, y ≠ 1 := by
    rcases eq_or_ne a 1 with h | h
    · exact ⟨b, fun hb => hab (h.trans hb.symm)⟩
    · exact ⟨a, h⟩
  have hy' : (y : Q) ≠ 1 := fun h => hy (Subtype.ext h)
  obtain ⟨g, hg⟩ := hcen y hy'
  have hz : (⟨g * y * g⁻¹, hH.conj_mem _ y.2 g⟩ : H) ≠ 1 := by
    intro h
    exact hy' (conj_eq_one_iff.1 (congrArg Subtype.val h))
  exact hg (congrArg Subtype.val (key _ y hz hy))

lemma cen_S3 (x : Perm (Fin 3)) (hx : x ≠ 1) : ∃ g : Perm (Fin 3), g * x * g⁻¹ ≠ x := by
  revert x; decide

lemma cen_D5 (x : DihedralGroup 5) (hx : x ≠ 1) : ∃ g : DihedralGroup 5, g * x * g⁻¹ ≠ x := by
  revert x; decide

lemma no_normal_prod {Q C : Type*} [Group Q] [Group C] [Finite Q] [Finite C]
    (hcen : ∀ x : Q, x ≠ 1 → ∃ g : Q, g * x * g⁻¹ ≠ x) (c d m : ℕ)
    (hQ : Nat.card Q = m) (hC : Nat.card C = c)
    (hd : ∀ a b : ℕ, a ∣ m → b ∣ c → a * b = d → a = 2)
    (H : Subgroup (Q × C)) (hH : H.Normal) (hc : Nat.card H = d) : False := by
  let f := MonoidHom.fst Q C
  have hf : Function.Surjective f := fun q => ⟨(q, 1), rfl⟩
  have h1 : Nat.card (H.map f) ∣ m := hQ ▸ Subgroup.card_subgroup_dvd_card _
  have h2 : Nat.card (f.ker.subgroupOf H) ∣ c := by
    let g : f.ker.subgroupOf H →* C :=
      (MonoidHom.snd Q C).comp (H.subtype.comp (f.ker.subgroupOf H).subtype)
    have hg : Function.Injective g := by
      rintro ⟨⟨x, hx⟩, hx1⟩ ⟨⟨y, hy⟩, hy1⟩ h
      have e1 : x.1 = 1 := hx1
      have e2 : y.1 = 1 := hy1
      have e : x = y := Prod.ext (e1.trans e2.symm) h
      subst e; rfl
    exact hC ▸ Subgroup.card_dvd_of_injective g hg
  have h3 : Nat.card (H.map f) * Nat.card (f.ker.subgroupOf H) = d := by
    rw [← Subgroup.relIndex_ker, Subgroup.relIndex, mul_comm, Subgroup.card_mul_index, hc]
  exact normal_two_trivial hcen _ (hH.map f hf) (hd _ _ h1 h2 h3)

lemma d_two (m c d : ℕ) (hm : 0 < m) (hc : 0 < c)
    (h : ∀ a ∈ m.divisors, ∀ b ∈ c.divisors, a * b = d → a = 2) :
    ∀ a b : ℕ, a ∣ m → b ∣ c → a * b = d → a = 2 := fun a b ha hb =>
  h a (Nat.mem_divisors.2 ⟨ha, hm.ne'⟩) b (Nat.mem_divisors.2 ⟨hb, hc.ne'⟩)

open DihedralGroup

lemma r_mem_zpowers (i : ZMod 15) : r i ∈ Subgroup.zpowers (r (1 : ZMod 15)) :=
  ⟨(i.val : ℤ), by simp only [r_one_zpow, Int.cast_natCast, ZMod.natCast_zmod_val]⟩

lemma D15_normal (H : Subgroup (DihedralGroup 15)) (hH : H.Normal) :
    Nat.card H = 1 ∨ Nat.card H = 3 ∨ Nat.card H = 5 ∨ Nat.card H = 15 ∨ Nat.card H = 30 := by
  have h30 : Nat.card (DihedralGroup 15) = 30 := by rw [DihedralGroup.nat_card]
  by_cases hs : ∃ i : ZMod 15, sr i ∈ H
  · obtain ⟨i, hi⟩ := hs
    have h2 := hH.conj_mem _ hi (r 1)
    have h3 := mul_mem hi h2
    have e : ∀ j : ZMod 15, sr j * (r 1 * sr j * (r (1 : ZMod 15))⁻¹) = r (-2) := by decide
    rw [e i] at h3
    have h4 : r (1 : ZMod 15) ∈ H := by
      have := pow_mem h3 7
      have e' : (r (-2 : ZMod 15)) ^ 7 = r 1 := by decide
      rwa [e'] at this
    have hrot : ∀ j : ZMod 15, r j ∈ H := fun j =>
      (Subgroup.zpowers_le.2 h4) (r_mem_zpowers j)
    have : H = ⊤ := by
      rw [eq_top_iff]
      rintro (j | j) -
      · exact hrot j
      · have e2 : sr j = sr i * r (j - i) := by rw [sr_mul_r]; congr 1; ring
        rw [e2]; exact mul_mem hi (hrot _)
    right; right; right; right
    rw [this, Subgroup.card_top, h30]
  · have hle : H ≤ Subgroup.zpowers (r (1 : ZMod 15)) := by
      rintro (j | j) hx
      · exact r_mem_zpowers j
      · exact absurd ⟨j, hx⟩ hs
    have h1 := Subgroup.card_dvd_of_le hle
    rw [Nat.card_zpowers, orderOf_r_one] at h1
    have h2 : Nat.card H ∈ (15 : ℕ).divisors := Nat.mem_divisors.2 ⟨h1, by norm_num⟩
    have e : (15 : ℕ).divisors = {1, 3, 5, 15} := by decide
    rw [e] at h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h2
    tauto

lemma rot_normal (a : ZMod 15) : (Subgroup.zpowers (r a)).Normal := by
  refine ⟨fun x hx g => ?_⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
  rw [r_zpow] at hx ⊢
  rcases g with j | j
  · have : r j * r (a * (k : ZMod 15)) * (r j)⁻¹ = r (a * (k : ZMod 15)) := by
      rw [inv_r, r_mul_r, r_mul_r]; congr 1; ring
    rw [this]; exact hx
  · have : sr j * r (a * (k : ZMod 15)) * (sr j)⁻¹ = (r (a * (k : ZMod 15)))⁻¹ := by
      rw [inv_sr, sr_mul_r, sr_mul_sr, inv_r]; congr 1; ring
    rw [this]; exact inv_mem hx

/-- The copy of `D_m` in `D_15` with rotations multiples of `t`. -/
def emb (m t : ℕ) : DihedralGroup m → DihedralGroup 15
  | r i => r ((i.cast : ZMod 15) * t)
  | sr i => sr ((i.cast : ZMod 15) * t)

def emb3 : DihedralGroup 3 →* DihedralGroup 15 := MonoidHom.mk' (emb 3 5) (by decide)
def emb5 : DihedralGroup 5 →* DihedralGroup 15 := MonoidHom.mk' (emb 5 3) (by decide)

def psi : DihedralGroup 15 → Perm (Fin 3)
  | r i => finRotate 3 ^ i.val
  | sr i => swap 0 1 * finRotate 3 ^ i.val

def psiHom : DihedralGroup 15 →* Perm (Fin 3) := MonoidHom.mk' psi (by decide +kernel)

lemma psi_surj : Function.Surjective psiHom := by
  show Function.Surjective psi
  unfold Function.Surjective
  decide +kernel

lemma card_r3 : Nat.card (Subgroup.zpowers (r (3 : ZMod 15))) = 5 := by
  rw [Nat.card_zpowers]
  exact orderOf_eq_prime (hp := ⟨by norm_num⟩) (by decide) (by decide)

lemma ker_psi : psiHom.ker = Subgroup.zpowers (r (3 : ZMod 15)) := by
  symm
  refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 ?_) ?_
  · show psi (r 3) = 1
    decide
  · have h := Subgroup.card_mul_index psiHom.ker
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 psi_surj, Subgroup.card_top, card_S3,
      DihedralGroup.nat_card] at h
    rw [card_r3]; omega

lemma larger_normal (G : Type*) [Group G] [Finite G] (s t : ℕ) (hs : s.Prime) (ht : t.Prime)
    (hst : s < t) (hG : Nat.card G = s * t) (Q : Sylow t G) : (Q : Subgroup G).Normal := by
  have hn : Nat.card G = s ^ 1 * t ^ 1 := by rw [hG, pow_one, pow_one]
  haveI : Fact t.Prime := ⟨ht⟩
  have hQ : Nat.card (Q : Subgroup G) = t := by
    rw [Q.card_eq_multiplicity, hn,
      Nat.factorization_mul (pow_ne_zero _ hs.ne_zero) (pow_ne_zero _ ht.ne_zero)]
    simp [ht.factorization, hs.factorization, show s ≠ t by omega]
  have hi : (Q : Subgroup G).index = s := by
    have := (Q : Subgroup G).card_mul_index
    rw [hQ, hG, mul_comm s] at this
    exact Nat.eq_of_mul_eq_mul_left ht.pos this
  refine Subgroup.normal_of_index_eq_minFac_card ?_
  rw [hi, hG]
  have h1 : (s * t).minFac ≤ s := Nat.minFac_le_of_dvd hs.two_le (dvd_mul_right _ _)
  have h2 : (s * t).minFac.Prime := by
    refine Nat.minFac_prime (fun h => ?_)
    have := Nat.eq_one_of_mul_eq_one_right h
    exact hs.ne_one this
  rcases (Nat.Prime.dvd_mul h2).1 (Nat.minFac_dvd (s * t)) with h | h
  · exact ((Nat.prime_dvd_prime_iff_eq h2 hs).1 h).symm
  · have := (Nat.prime_dvd_prime_iff_eq h2 ht).1 h
    omega

/-- grp.sylow.false-normal-subgroup-for-any-two-primes.witness -/
theorem pqr_no_normal :
    -- D₁₅
    Nat.card (DihedralGroup 15) = 2 * 3 * 5 ∧
    (∀ d : ℕ, (∃ H : Subgroup (DihedralGroup 15), H.Normal ∧ Nat.card H = d) ↔
      d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 15 ∨ d = 30) ∧
    (∃ f : DihedralGroup 3 →* DihedralGroup 15, Function.Injective f ∧ Nat.card f.range = 6 ∧
      ¬ f.range.Normal ∧ f.range.index = 5) ∧
    (∃ f : DihedralGroup 5 →* DihedralGroup 15, Function.Injective f ∧ Nat.card f.range = 10 ∧
      ¬ f.range.Normal ∧ f.range.index = 3) ∧
    -- S₃ × C₅ and D₅ × C₃
    ((∃ H : Subgroup (Perm (Fin 3) × Multiplicative (ZMod 5)), H.Normal ∧ Nat.card H = 6) ∧
      ∀ H : Subgroup (Perm (Fin 3) × Multiplicative (ZMod 5)), H.Normal → Nat.card H ≠ 10) ∧
    ((∃ H : Subgroup (DihedralGroup 5 × Multiplicative (ZMod 3)), H.Normal ∧ Nat.card H = 10) ∧
      ∀ H : Subgroup (DihedralGroup 5 × Multiplicative (ZMod 3)), H.Normal → Nat.card H ≠ 6) ∧
    -- the quotient argument
    ((Subgroup.zpowers (r (3 : ZMod 15))).Normal ∧
      Nat.card (Subgroup.zpowers (r (3 : ZMod 15))) = 5 ∧
      Nonempty (DihedralGroup 15 ⧸ psiHom.ker ≃* Perm (Fin 3)) ∧
      psiHom.ker = Subgroup.zpowers (r (3 : ZMod 15)) ∧
      ∀ H : Subgroup (Perm (Fin 3)), Nat.card H = 2 → ¬ H.Normal) ∧
    (∀ (G : Type) [Group G] [Finite G] (s t : ℕ), s.Prime → t.Prime → s < t →
      Nat.card G = s * t → ∀ Q : Sylow t G, (Q : Subgroup G).Normal) ∧
    ¬ (∀ (G : Type) [Group G] (p q r' : ℕ), p.Prime → q.Prime → r'.Prime → p ≠ q → p ≠ r' →
      q ≠ r' → Nat.card G = p * q * r' → ∀ s ∈ [p, q, r'], ∀ t ∈ [p, q, r'], s ≠ t →
      ∃ H : Subgroup G, H.Normal ∧ Nat.card H = s * t) := by
  have h30 : Nat.card (DihedralGroup 15) = 30 := by rw [DihedralGroup.nat_card]
  have c3 : Nat.card (Multiplicative (ZMod 3)) = 3 := by rw [Nat.card_eq_fintype_card]; rfl
  have c5 : Nat.card (Multiplicative (ZMod 5)) = 5 := by rw [Nat.card_eq_fintype_card]; rfl
  have no6 : ∀ H : Subgroup (DihedralGroup 15), H.Normal → Nat.card H ≠ 6 := by
    intro H hH h; rcases D15_normal H hH with e | e | e | e | e <;> omega
  have no10 : ∀ H : Subgroup (DihedralGroup 15), H.Normal → Nat.card H ≠ 10 := by
    intro H hH h; rcases D15_normal H hH with e | e | e | e | e <;> omega
  have rotc : ∀ (a : ZMod 15) (k : ℕ) [Fact k.Prime], r a ^ k = 1 → r a ≠ 1 →
      Nat.card (Subgroup.zpowers (r a)) = k := by
    intro a k _ h1 h2
    rw [Nat.card_zpowers]; exact orderOf_eq_prime h1 h2
  refine ⟨by rw [h30], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d
    constructor
    · rintro ⟨H, hH, rfl⟩; exact D15_normal H hH
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨⊥, inferInstance, Subgroup.card_bot⟩
      · haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
        exact ⟨_, rot_normal 5, rotc 5 3 (by decide) (by decide)⟩
      · exact ⟨_, rot_normal 3, card_r3⟩
      · exact ⟨_, rot_normal 1, by rw [Nat.card_zpowers, orderOf_r_one]⟩
      · exact ⟨⊤, inferInstance, by rw [Subgroup.card_top, h30]⟩
  · have hi : Function.Injective emb3 := by
      show Function.Injective (emb 3 5)
      unfold Function.Injective; decide
    have hc : Nat.card emb3.range = 6 := by
      rw [← Nat.card_congr (MonoidHom.ofInjective hi).toEquiv, DihedralGroup.nat_card]
    refine ⟨emb3, hi, hc, fun h => no6 _ h hc, ?_⟩
    have := emb3.range.card_mul_index
    rw [hc, h30] at this; omega
  · have hi : Function.Injective emb5 := by
      show Function.Injective (emb 5 3)
      unfold Function.Injective; decide
    have hc : Nat.card emb5.range = 10 := by
      rw [← Nat.card_congr (MonoidHom.ofInjective hi).toEquiv, DihedralGroup.nat_card]
    refine ⟨emb5, hi, hc, fun h => no10 _ h hc, ?_⟩
    have := emb5.range.card_mul_index
    rw [hc, h30] at this; omega
  · refine ⟨⟨(⊤ : Subgroup (Perm (Fin 3))).prod ⊥, inferInstance, ?_⟩, fun H hH h => ?_⟩
    · rw [Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod, Subgroup.card_top,
        Subgroup.card_bot, card_S3]
    · exact no_normal_prod cen_S3 5 10 6 card_S3 c5
        (d_two 6 5 10 (by norm_num) (by norm_num) (by decide)) H hH h
  · refine ⟨⟨(⊤ : Subgroup (DihedralGroup 5)).prod ⊥, inferInstance, ?_⟩, fun H hH h => ?_⟩
    · rw [Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod, Subgroup.card_top,
        Subgroup.card_bot, DihedralGroup.nat_card]
    · exact no_normal_prod cen_D5 3 6 10 (by rw [DihedralGroup.nat_card]) c3
        (d_two 10 3 6 (by norm_num) (by norm_num) (by decide)) H hH h
  · exact ⟨rot_normal 3, card_r3,
      ⟨QuotientGroup.quotientKerEquivOfSurjective psiHom psi_surj⟩, ker_psi,
      fun H hc hH => normal_two_trivial cen_S3 H hH hc⟩
  · intro G _ _ s t hs ht hst hG Q
    exact larger_normal G s t hs ht hst hG Q
  · intro h
    obtain ⟨H, hH, hc⟩ := h (DihedralGroup 15) 2 3 5 Nat.prime_two Nat.prime_three
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) h30 2 (by simp) 3 (by simp)
      (by norm_num)
    exact no6 H hH hc

end Arche.Lessons.Sol.L5.B27
