import Mathlib

/-! Certificate of `grp.order.eg-divisors-as-exponent-vectors`. Written by DeepSeek V4.1 Flash, read against the text by two Opus 5.6 readers. -/

namespace Arche.Lessons.EasyPieces.ExponentVectors

/-- The set of natural divisors of `n`, ordered by divisibility. -/
structure NatDivisor (n : ℕ) where
  val : ℕ
  dvd_val : val ∣ n

namespace NatDivisor

variable {n : ℕ}

@[ext]
lemma ext {a b : NatDivisor n} (h : a.val = b.val) : a = b := by
  cases a
  cases b
  simp_all

instance : PartialOrder (NatDivisor n) where
  le a b := a.val ∣ b.val
  le_refl a := dvd_refl a.val
  le_trans a b c hab hbc := dvd_trans hab hbc
  le_antisymm a b hab hba := by
    apply NatDivisor.ext
    exact (Nat.dvd_antisymm_iff).mpr ⟨hab, hba⟩

@[simp]
lemma le_iff {a b : NatDivisor n} : a ≤ b ↔ a.val ∣ b.val := Iff.rfl

end NatDivisor

/-- `n` written as a product of prime powers. -/
def primePowProd {k : ℕ} (p a : Fin k → ℕ) : ℕ :=
  ∏ i, p i ^ a i

lemma factorization_primePowProd_apply {k : ℕ} (p a : Fin k → ℕ)
    (hp : ∀ i, (p i).Prime) (q : ℕ) :
    (primePowProd p a).factorization q = ∑ i : Fin k, if q = p i then a i else 0 := by
  rw [primePowProd, Nat.factorization_prod_apply]
  · refine Finset.sum_congr rfl ?_
    intro i _
    rw [Nat.Prime.factorization_pow (hp i)]
    simp [Finsupp.single_apply]
  · intro i _
    exact pow_ne_zero _ (hp i).ne_zero

lemma factorization_primePowProd_at {k : ℕ} (p a : Fin k → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (j : Fin k) :
    (primePowProd p a).factorization (p j) = a j := by
  rw [factorization_primePowProd_apply p a hp]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    have hneq : p j ≠ p i := by
      intro hji
      exact hi (hinj hji).symm
    simp [hneq]
  · simp

lemma primePowProd_ne_zero {k : ℕ} (p a : Fin k → ℕ)
    (hp : ∀ i, (p i).Prime) : primePowProd p a ≠ 0 := by
  rw [primePowProd]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hp i).ne_zero

lemma factorization_primePowProd_eq_zero_of_not_mem_range {k : ℕ}
    (p a : Fin k → ℕ) (hp : ∀ i, (p i).Prime) {q : ℕ}
    (hq : ¬ ∃ i : Fin k, q = p i) :
    (primePowProd p a).factorization q = 0 := by
  rw [factorization_primePowProd_apply p a hp]
  refine Finset.sum_eq_zero ?_
  intro i _
  have hneq : q ≠ p i := fun h => hq ⟨i, h⟩
  simp [hneq]

lemma factorization_le_at_index_iff_dvd {k : ℕ} (p a : Fin k → ℕ)
    (hp : ∀ i, (p i).Prime)
    (d₁ d₂ : ℕ) (hd₁ : d₁ ∣ primePowProd p a) (hd₂ : d₂ ∣ primePowProd p a) :
    (∀ i, d₁.factorization (p i) ≤ d₂.factorization (p i)) ↔ d₁ ∣ d₂ := by
  have hN := primePowProd_ne_zero p a hp
  have hd₁ne : d₁ ≠ 0 := ne_zero_of_dvd_ne_zero hN hd₁
  have hd₂ne : d₂ ≠ 0 := ne_zero_of_dvd_ne_zero hN hd₂
  constructor
  · intro h
    rw [← Nat.factorization_le_iff_dvd hd₁ne hd₂ne]
    intro q
    by_cases hq : ∃ i : Fin k, q = p i
    · rcases hq with ⟨i, rfl⟩
      exact h i
    · have hle₁ : d₁.factorization ≤ (primePowProd p a).factorization :=
        (Nat.factorization_le_iff_dvd hd₁ne hN).mpr hd₁
      have hzero : (primePowProd p a).factorization q = 0 :=
        factorization_primePowProd_eq_zero_of_not_mem_range p a hp hq
      have hd₁zero : d₁.factorization q = 0 := by
        have := hle₁ q
        rw [hzero] at this
        exact Nat.eq_zero_of_le_zero this
      rw [hd₁zero]
      exact Nat.zero_le _
  · intro hdvd i
    exact (Nat.factorization_le_iff_dvd hd₁ne hd₂ne).mpr hdvd (p i)

lemma exists_divisor_orderIso {k : ℕ} (p a : Fin k → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    ∃ φ : NatDivisor (primePowProd p a) ≃o ((i : Fin k) → Fin (a i + 1)),
      (∀ (d : NatDivisor (primePowProd p a)) (i : Fin k),
        (φ d i : ℕ) = d.val.factorization (p i)) ∧
      (∀ e : (i : Fin k) → Fin (a i + 1),
        (φ.symm e).val = ∏ i, p i ^ (e i : ℕ)) := by
  have hN := primePowProd_ne_zero p a hp
  let F : NatDivisor (primePowProd p a) → ((i : Fin k) → Fin (a i + 1)) :=
    fun d i =>
      ⟨d.val.factorization (p i), by
        have hle : d.val.factorization ≤ (primePowProd p a).factorization :=
          (Nat.factorization_le_iff_dvd (ne_zero_of_dvd_ne_zero hN d.dvd_val) hN).mpr d.dvd_val
        have hi := hle (p i)
        rw [factorization_primePowProd_at p a hp hinj i] at hi
        exact Nat.lt_succ_of_le hi⟩
  let G : ((i : Fin k) → Fin (a i + 1)) → NatDivisor (primePowProd p a) :=
    fun e =>
      ⟨∏ i, p i ^ (e i : ℕ), by
        rw [primePowProd]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ =>
          pow_dvd_pow (p i) (Nat.le_of_lt_succ (e i).2)⟩
  have hFG : ∀ e, F (G e) = e := by
    intro e
    funext j
    apply Fin.ext
    change (∏ i, p i ^ (e i : ℕ)).factorization (p j) = (e j : ℕ)
    rw [← primePowProd, factorization_primePowProd_at p (fun i => (e i : ℕ)) hp hinj j]
  have hGF : ∀ d, G (F d) = d := by
    intro d
    apply NatDivisor.ext
    have hdne : d.val ≠ 0 := ne_zero_of_dvd_ne_zero hN d.dvd_val
    have hmne : (∏ i, p i ^ (d.val.factorization (p i))) ≠ 0 := by
      rw [← primePowProd]
      exact primePowProd_ne_zero p _ hp
    have heq : (∏ i, p i ^ (d.val.factorization (p i))) = d.val := by
      apply Nat.eq_of_factorization_eq hmne hdne
      intro q
      by_cases hq : ∃ i : Fin k, q = p i
      · rcases hq with ⟨i, rfl⟩
        rw [← primePowProd,
          factorization_primePowProd_at p (fun j => d.val.factorization (p j)) hp hinj i]
      · have hdzero : d.val.factorization q = 0 := by
          have hle : d.val.factorization ≤ (primePowProd p a).factorization :=
            (Nat.factorization_le_iff_dvd hdne hN).mpr d.dvd_val
          have hle' := hle q
          rw [factorization_primePowProd_eq_zero_of_not_mem_range p a hp hq] at hle'
          exact Nat.eq_zero_of_le_zero hle'
        have hmzero : (∏ i, p i ^ (d.val.factorization (p i))).factorization q = 0 := by
          rw [← primePowProd]
          exact factorization_primePowProd_eq_zero_of_not_mem_range p
            (fun j => d.val.factorization (p j)) hp hq
        rw [hmzero, hdzero]
    exact heq
  let equiv : NatDivisor (primePowProd p a) ≃ ((i : Fin k) → Fin (a i + 1)) :=
    { toFun := F, invFun := G, left_inv := hGF, right_inv := hFG }
  have hmap : ∀ d₁ d₂ : NatDivisor (primePowProd p a), F d₁ ≤ F d₂ ↔ d₁ ≤ d₂ := by
    intro d₁ d₂
    change (∀ i : Fin k,
      d₁.val.factorization (p i) ≤ d₂.val.factorization (p i)) ↔ d₁ ≤ d₂
    rw [NatDivisor.le_iff]
    exact factorization_le_at_index_iff_dvd p a hp d₁.val d₂.val d₁.dvd_val d₂.dvd_val
  let φ : NatDivisor (primePowProd p a) ≃o ((i : Fin k) → Fin (a i + 1)) :=
    { toEquiv := equiv, map_rel_iff' := fun {d₁ d₂} => hmap d₁ d₂ }
  refine ⟨φ, ?_, ?_⟩
  · intro d i
    change (F d i : ℕ) = d.val.factorization (p i)
    rfl
  · intro e
    change (G e).val = ∏ i, p i ^ (e i : ℕ)
    rfl

/-- The pair of `2`- and `3`-exponents in the factorization of a natural number. -/
def expPair23 (m : ℕ) : ℕ × ℕ := (m.factorization 2, m.factorization 3)

lemma twelve_vectors :
    expPair23 1 = (0, 0) ∧
    expPair23 2 = (1, 0) ∧
    expPair23 4 = (2, 0) ∧
    expPair23 3 = (0, 1) ∧
    expPair23 6 = (1, 1) ∧
    expPair23 12 = (2, 1) := by
  have h2_2 : (2 : ℕ).factorization 2 = 1 := by
    rw [show (2 : ℕ) = 2 ^ 1 by norm_num, Nat.Prime.factorization_pow Nat.prime_two]
    simp
  have h2_3 : (2 : ℕ).factorization 3 = 0 := by
    rw [show (2 : ℕ) = 2 ^ 1 by norm_num, Nat.Prime.factorization_pow Nat.prime_two]
    simp
  have h4_2 : (4 : ℕ).factorization 2 = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.Prime.factorization_pow Nat.prime_two]
    simp
  have h4_3 : (4 : ℕ).factorization 3 = 0 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.Prime.factorization_pow Nat.prime_two]
    simp
  have h3_2 : (3 : ℕ).factorization 2 = 0 := by
    rw [show (3 : ℕ) = 3 ^ 1 by norm_num,
      Nat.Prime.factorization_pow (show (3 : ℕ).Prime by norm_num)]
    simp
  have h3_3 : (3 : ℕ).factorization 3 = 1 := by
    rw [show (3 : ℕ) = 3 ^ 1 by norm_num,
      Nat.Prime.factorization_pow (show (3 : ℕ).Prime by norm_num)]
    simp
  have h6_2 : (6 : ℕ).factorization 2 = 1 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num)]
    simp [h2_2, h3_2]
  have h6_3 : (6 : ℕ).factorization 3 = 1 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num)]
    simp [h2_3, h3_3]
  have h12_2 : (12 : ℕ).factorization 2 = 2 := by
    rw [show (12 : ℕ) = 4 * 3 by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num)]
    simp [h4_2, h3_2]
  have h12_3 : (12 : ℕ).factorization 3 = 1 := by
    rw [show (12 : ℕ) = 4 * 3 by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num)]
    simp [h4_3, h3_3]
  simp [expPair23, h2_2, h2_3, h4_2, h4_3, h3_2, h3_3, h6_2, h6_3, h12_2, h12_3]

theorem main :
    (∀ {k : ℕ} (p a : Fin k → ℕ),
      (∀ i, (p i).Prime) → Function.Injective p → (∀ i, 1 ≤ a i) →
      ∃ φ : NatDivisor (primePowProd p a) ≃o ((i : Fin k) → Fin (a i + 1)),
        (∀ (d : NatDivisor (primePowProd p a)) (i : Fin k),
          (φ d i : ℕ) = d.val.factorization (p i)) ∧
        (∀ e : (i : Fin k) → Fin (a i + 1),
          (φ.symm e).val = ∏ i, p i ^ (e i : ℕ)) ∧
        (∀ d₁ d₂ : NatDivisor (primePowProd p a),
          d₁ ≤ d₂ ↔ ∀ i : Fin k,
            d₁.val.factorization (p i) ≤ d₂.val.factorization (p i)) ∧
        (∀ d : NatDivisor (primePowProd p a),
          ∃! e : (i : Fin k) → Fin (a i + 1),
            d.val = ∏ i, p i ^ (e i : ℕ))) ∧
    (∀ {k : ℕ} (p q a : Fin k → ℕ),
      (∀ i, (p i).Prime) → (∀ i, (q i).Prime) →
      Function.Injective p → Function.Injective q → (∀ i, 1 ≤ a i) →
      Nonempty (NatDivisor (primePowProd p a) ≃o NatDivisor (primePowProd q a))) ∧
    ((2 : ℕ).Prime ∧ (3 : ℕ).Prime ∧
      12 = 2 ^ 2 * 3 ∧
      1 ∣ 12 ∧ 2 ∣ 12 ∧ 4 ∣ 12 ∧ 3 ∣ 12 ∧ 6 ∣ 12 ∧ 12 ∣ 12 ∧
      expPair23 1 = (0, 0) ∧
      expPair23 2 = (1, 0) ∧
      expPair23 4 = (2, 0) ∧
      expPair23 3 = (0, 1) ∧
      expPair23 6 = (1, 1) ∧
      expPair23 12 = (2, 1)) := by
  constructor
  · intro k p a hp hinj ha
    obtain ⟨φ, hφval, hφsymm⟩ := exists_divisor_orderIso p a hp hinj
    refine ⟨φ, hφval, hφsymm, ?_, ?_⟩
    · intro d₁ d₂
      rw [NatDivisor.le_iff]
      exact (factorization_le_at_index_iff_dvd p a hp d₁.val d₂.val d₁.dvd_val d₂.dvd_val).symm
    · intro d
      refine ⟨φ d, ?_, ?_⟩
      · have h := hφsymm (φ d)
        rw [φ.symm_apply_apply] at h
        exact h
      · intro e he
        have hsub : φ.symm e = d := by
          apply NatDivisor.ext
          rw [hφsymm e, he]
        have hφeq := congrArg φ hsub
        rw [φ.apply_symm_apply] at hφeq
        exact hφeq
  · constructor
    · intro k p q a hp hq hinj_p hinj_q ha
      obtain ⟨φp, -, -⟩ := exists_divisor_orderIso p a hp hinj_p
      obtain ⟨φq, -, -⟩ := exists_divisor_orderIso q a hq hinj_q
      exact ⟨φp.trans φq.symm⟩
    · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
        by norm_num, by norm_num, by norm_num, by norm_num, twelve_vectors⟩

end Arche.Lessons.EasyPieces.ExponentVectors
