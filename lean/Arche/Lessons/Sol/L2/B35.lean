import Mathlib

/-!
Worked solutions of exercises on well-defined maps and on well-orderings.
-/

namespace Arche.Lessons.Sol.L2.B35

open Equiv Equiv.Perm

universe u v

/-! ### Power maps on cosets -/

/-- The rule `gH ↦ g ^ k H` is well defined. -/
def PowWD {G : Type u} [Group G] (H : Subgroup G) (k : ℤ) : Prop :=
  ∀ x y : G, (x : G ⧸ H) = y → ((x ^ k : G) : G ⧸ H) = (y ^ k : G)

/-- The subgroup `{e, (1 2)}` of `S₃`, on the points `0, 1, 2`. -/
def H12 : Subgroup (Perm (Fin 3)) := Subgroup.zpowers (swap 0 1)

lemma mem_H12 (g : Perm (Fin 3)) : g ∈ H12 ↔ g = 1 ∨ g = swap 0 1 := by
  constructor
  · rintro ⟨n, rfl⟩
    have h2 : (swap 0 1 : Perm (Fin 3)) ^ (2 : ℤ) = 1 := by decide
    have : (swap 0 1 : Perm (Fin 3)) ^ n = (swap 0 1) ^ (n % 2) := by
      conv_lhs => rw [← Int.emod_add_mul_ediv n 2]
      rw [zpow_add, zpow_mul, h2, one_zpow, mul_one]
    rcases Int.emod_two_eq_zero_or_one n with h | h <;> simp [this, h]
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact Subgroup.mem_zpowers _

lemma pow_reduce {G : Type u} [Group G] (g : G) (n : ℕ) (hg : g ^ n = 1) (k : ℤ) :
    g ^ k = g ^ (k % n) := by
  conv_lhs => rw [← Int.emod_add_mul_ediv k n]
  rw [zpow_add, zpow_mul, zpow_natCast, hg, one_zpow, mul_one]

lemma S3_pow_six (g : Perm (Fin 3)) : g ^ 6 = 1 := by
  revert g; decide

lemma S3_reduce (g : Perm (Fin 3)) (k : ℤ) : g ^ k = g ^ (k % 6).toNat := by
  rw [pow_reduce g 6 (S3_pow_six g) k, ← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  norm_num

lemma coset_eq_iff (x y : Perm (Fin 3)) :
    (x : Perm (Fin 3) ⧸ H12) = y ↔ x⁻¹ * y = 1 ∨ x⁻¹ * y = swap 0 1 := by
  rw [QuotientGroup.eq, mem_H12]

lemma S3_rows :
    ((swap 0 2 : Perm (Fin 3)) ^ 2 = 1 ∧ (finRotate 3) ^ 2 = (finRotate 3)⁻¹) ∧
    ((swap 0 2 : Perm (Fin 3)) ^ 3 = swap 0 2 ∧ (finRotate 3) ^ 3 = 1) ∧
    ((swap 0 2 : Perm (Fin 3)) ^ 4 = 1 ∧ (finRotate 3) ^ 4 = finRotate 3) ∧
    ((swap 0 2 : Perm (Fin 3)) ^ 5 = swap 0 2 ∧ (finRotate 3) ^ 5 = (finRotate 3)⁻¹) := by
  decide

lemma same_coset : ((swap 0 2 : Perm (Fin 3)) : Perm (Fin 3) ⧸ H12) = (finRotate 3 : Perm (Fin 3)) := by
  rw [coset_eq_iff]; decide

lemma rows_differ :
    ((1 : Perm (Fin 3)) : Perm (Fin 3) ⧸ H12) ≠ (swap 1 2 : Perm (Fin 3)) ∧
    ((swap 0 2 : Perm (Fin 3)) : Perm (Fin 3) ⧸ H12) ≠ (1 : Perm (Fin 3)) ∧
    ((1 : Perm (Fin 3)) : Perm (Fin 3) ⧸ H12) ≠ (swap 0 2 : Perm (Fin 3)) ∧
    ((swap 0 2 : Perm (Fin 3)) : Perm (Fin 3) ⧸ H12) ≠ (swap 1 2 : Perm (Fin 3)) := by
  simp only [ne_eq, coset_eq_iff]; decide

lemma inv_rot_coset :
    (((finRotate 3)⁻¹ : Perm (Fin 3)) : Perm (Fin 3) ⧸ H12) = (swap 1 2 : Perm (Fin 3)) := by
  rw [coset_eq_iff]; decide

lemma PowWD_S3 (k : ℤ) : PowWD H12 k ↔ k % 6 = 0 ∨ k % 6 = 1 := by
  constructor
  · intro h
    have h' := h _ _ same_coset
    rw [S3_reduce _ k, S3_reduce (finRotate 3) k] at h'
    obtain ⟨⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, a5, b5⟩ := S3_rows
    obtain ⟨d2, d3, d4, d5⟩ := rows_differ
    have h6 : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by omega
    rcases h6 with e | e | e | e | e | e
    · exact Or.inl e
    · exact Or.inr e
    all_goals rw [e] at h'
    all_goals simp only [Int.reduceToNat] at h'
    · rw [a2, b2, inv_rot_coset] at h'; exact absurd h' d2
    · rw [a3, b3] at h'; exact absurd h' d3
    · rw [a4, b4, ← same_coset] at h'; exact absurd h' d4
    · rw [a5, b5, inv_rot_coset] at h'; exact absurd h' d5
  · rintro (e | e) x y hxy
    · simp [S3_reduce _ k, e]
    · simpa [S3_reduce _ k, e] using hxy

/-- The map `x ↦ x ^ k` is multiplicative. -/
def PowHom (Q : Type u) [Group Q] (k : ℤ) : Prop := ∀ x y : Q, (x * y) ^ k = x ^ k * y ^ k

lemma powHom_neg_one (Q : Type u) [Group Q] : PowHom Q (-1) ↔ ∀ x y : Q, x * y = y * x := by
  constructor
  · intro h x y
    have := h x⁻¹ y⁻¹
    simp only [zpow_neg_one, mul_inv_rev, inv_inv] at this
    exact this.symm
  · intro h x y
    simp only [zpow_neg_one, mul_inv_rev]
    exact h _ _

lemma powHom_two (Q : Type u) [Group Q] : PowHom Q 2 ↔ ∀ x y : Q, x * y = y * x := by
  have two : ∀ a : Q, a ^ (2 : ℤ) = a * a := fun a => by rw [zpow_two]
  constructor
  · intro h x y
    have := h x y
    simp only [two, mul_assoc] at this
    have := mul_left_cancel this
    simp only [← mul_assoc] at this
    exact (mul_right_cancel this).symm
  · intro h x y
    simp only [two, mul_assoc]
    rw [← mul_assoc y x y, ← h x y, mul_assoc]

lemma powHom_S3 (k : ℤ) : PowHom (Perm (Fin 3)) k ↔ k % 6 = 0 ∨ k % 6 = 1 := by
  constructor
  · intro h
    have h' := h (swap 0 1) (swap 0 2)
    rw [S3_reduce _ k, S3_reduce (swap 0 1) k, S3_reduce (swap 0 2) k] at h'
    have h6 : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by omega
    rcases h6 with e | e | e | e | e | e
    · exact Or.inl e
    · exact Or.inr e
    all_goals rw [e] at h'
    all_goals simp only [Int.reduceToNat] at h'
    all_goals exact absurd h' (by decide)
  · rintro (e | e) x y
    · simp [S3_reduce _ k, e]
    · simp [S3_reduce _ k, e]

set_option maxRecDepth 20000 in
lemma exponent_S3C5 : Monoid.exponent (Perm (Fin 3) × Multiplicative (ZMod 5)) = 30 := by
  have h30 : ∀ g : Perm (Fin 3) × Multiplicative (ZMod 5), g ^ 30 = 1 := by decide
  have hd : Monoid.exponent (Perm (Fin 3) × Multiplicative (ZMod 5)) ∣ 30 :=
    Monoid.exponent_dvd_of_forall_pow_eq_one h30
  have he := Monoid.pow_exponent_eq_one (G := Perm (Fin 3) × Multiplicative (ZMod 5))
  generalize Monoid.exponent (Perm (Fin 3) × Multiplicative (ZMod 5)) = e at hd he ⊢
  have h1 := he (swap 0 1, Multiplicative.ofAdd 1)
  have h2 := he (finRotate 3, 1)
  have hmem : e ∈ Nat.divisors 30 := Nat.mem_divisors.mpr ⟨hd, by norm_num⟩
  have hdiv : Nat.divisors 30 = {1, 2, 3, 5, 6, 10, 15, 30} := by decide
  rw [hdiv] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | rfl
    | exact absurd h1 (by decide)
    | exact absurd h2 (by decide)

lemma prod_coset_iff (x y : Perm (Fin 3) × Multiplicative (ZMod 5)) :
    (x : (Perm (Fin 3) × Multiplicative (ZMod 5)) ⧸ H12.prod ⊥) = y ↔
      (x.1 : Perm (Fin 3) ⧸ H12) = y.1 ∧ x.2 = y.2 := by
  rw [QuotientGroup.eq, QuotientGroup.eq, Subgroup.mem_prod, Subgroup.mem_bot]
  simp only [Prod.fst_mul, Prod.fst_inv, Prod.snd_mul, Prod.snd_inv, inv_mul_eq_one]

lemma PowWD_S3C5 (k : ℤ) :
    PowWD (H12.prod (⊥ : Subgroup (Multiplicative (ZMod 5)))) k ↔ k % 6 = 0 ∨ k % 6 = 1 := by
  rw [← PowWD_S3]
  constructor
  · intro h x y hxy
    have := h (x, 1) (y, 1) ((prod_coset_iff _ _).2 ⟨hxy, rfl⟩)
    exact ((prod_coset_iff _ _).1 this).1
  · intro h x y hxy
    rw [prod_coset_iff] at hxy ⊢
    exact ⟨h _ _ hxy.1, by simp [hxy.2]⟩

/-- x.grp.order.well-defined-map.17.solution -/
theorem wdm17 :
    -- (a)
    (∀ (G : Type u) [Group G] (N : Subgroup G) [N.Normal] (k : ℤ),
      PowWD N k ∧ ∀ g : G, ((g ^ k : G) : G ⧸ N) = (g : G ⧸ N) ^ k) ∧
    -- (b)
    (∀ k : ℤ, PowWD H12 k ↔ k % 6 = 0 ∨ k % 6 = 1) ∧
    (∀ (g : Perm (Fin 3)) (k : ℤ), g ^ 6 = 1 ∧ g ^ k = g ^ (k % 6)) ∧
    (((swap 0 2 : Perm (Fin 3)) : Perm (Fin 3) ⧸ H12) = (finRotate 3 : Perm (Fin 3))) ∧
    (((swap 0 2 : Perm (Fin 3)) ^ 2 = 1 ∧ (finRotate 3) ^ 2 = (finRotate 3)⁻¹) ∧
      ((swap 0 2 : Perm (Fin 3)) ^ 3 = swap 0 2 ∧ (finRotate 3) ^ 3 = 1) ∧
      ((swap 0 2 : Perm (Fin 3)) ^ 4 = 1 ∧ (finRotate 3) ^ 4 = finRotate 3) ∧
      ((swap 0 2 : Perm (Fin 3)) ^ 5 = swap 0 2 ∧ (finRotate 3) ^ 5 = (finRotate 3)⁻¹)) ∧
    ((((finRotate 3)⁻¹ : Perm (Fin 3)) : Perm (Fin 3) ⧸ H12) = (swap 1 2 : Perm (Fin 3))) ∧
    (((1 : Perm (Fin 3)) : Perm (Fin 3) ⧸ H12) ≠ (swap 1 2 : Perm (Fin 3)) ∧
      ((swap 0 2 : Perm (Fin 3)) : Perm (Fin 3) ⧸ H12) ≠ (1 : Perm (Fin 3)) ∧
      ((1 : Perm (Fin 3)) : Perm (Fin 3) ⧸ H12) ≠ (swap 0 2 : Perm (Fin 3)) ∧
      ((swap 0 2 : Perm (Fin 3)) : Perm (Fin 3) ⧸ H12) ≠ (swap 1 2 : Perm (Fin 3))) ∧
    -- (c): the "if" half of the guess
    (∀ (G : Type u) [Group G] (H : Subgroup G) (k : ℤ),
      k ≡ 0 [ZMOD Monoid.exponent G] ∨ k ≡ 1 [ZMOD Monoid.exponent G] → PowWD H k) ∧
    -- (c): the test group
    Monoid.exponent (Perm (Fin 3) × Multiplicative (ZMod 5)) = 30 ∧
    PowWD (H12.prod (⊥ : Subgroup (Multiplicative (ZMod 5)))) 6 ∧
    (∀ (g : Perm (Fin 3)) (c : Multiplicative (ZMod 5)), (g, c) ^ 6 = (1, c)) ∧
    (∀ (g h : Perm (Fin 3)) (c : Multiplicative (ZMod 5)), h ∈ H12 →
      ((g, c) * (h, 1)) ^ 6 = (1, c)) ∧
    (¬ ((6 : ℤ) ≡ 0 [ZMOD 30]) ∧ ¬ ((6 : ℤ) ≡ 1 [ZMOD 30])) ∧
    (∀ (g : Perm (Fin 3)) (c : Multiplicative (ZMod 5)) (k : ℤ),
      (fun z => (g, c) ^ k * z) '' (H12.prod (⊥ : Subgroup (Multiplicative (ZMod 5))) : Set _)
        = ((fun h => g ^ k * h) '' (H12 : Set (Perm (Fin 3)))) ×ˢ {c ^ k}) ∧
    (∀ k : ℤ, PowWD (H12.prod (⊥ : Subgroup (Multiplicative (ZMod 5)))) k ↔
      k % 6 = 0 ∨ k % 6 = 1) ∧
    -- (c): the restatement
    (∀ (G : Type u) [Group G] (H : Subgroup G) (k : ℤ),
      PowWD H k ↔ ∀ g h : G, h ∈ H → ∃ h' ∈ H, (g * h) ^ k = g ^ k * h') ∧
    -- (d)
    (∀ (G : Type u) [Group G] (N : Subgroup G) [N.Normal] (k : ℤ),
      (∀ a b : G ⧸ N, (a * b) ^ k = a ^ k * b ^ k) ↔
        ∀ x y : G, (((x * y) ^ k : G) : G ⧸ N) = ((x ^ k * y ^ k : G) : G ⧸ N)) ∧
    (∀ (Q : Type u) [Group Q],
      ((∀ x y : Q, x * y = y * x) → ∀ k, PowHom Q k) ∧
      (PowHom Q (-1) ↔ ∀ x y : Q, x * y = y * x) ∧
      (PowHom Q 2 ↔ ∀ x y : Q, x * y = y * x)) ∧
    (∀ k : ℤ, PowHom (Perm (Fin 3)) k ↔ k % 6 = 0 ∨ k % 6 = 1) ∧
    -- (d): the computations in `S₃` for `k ≡ 3, 4`
    (orderOf (swap 0 1 * swap 0 2 : Perm (Fin 3)) = 3 ∧
      (swap 0 1 * swap 0 2 : Perm (Fin 3)) ^ 3 = 1 ∧
      (swap 0 1 : Perm (Fin 3)) ^ 3 * (swap 0 2) ^ 3 = swap 0 1 * swap 0 2 ∧
      (swap 0 1 * swap 0 2 : Perm (Fin 3)) ≠ 1 ∧
      (swap 0 1 * swap 0 2 : Perm (Fin 3)) ^ 4 = swap 0 1 * swap 0 2 ∧
      (swap 0 1 : Perm (Fin 3)) ^ 4 * (swap 0 2) ^ 4 = 1) := by
  have comp : (swap 0 1 * swap 0 2 : Perm (Fin 3)) ^ 3 = 1 ∧
      (swap 0 1 : Perm (Fin 3)) ^ 3 * (swap 0 2) ^ 3 = swap 0 1 * swap 0 2 ∧
      (swap 0 1 * swap 0 2 : Perm (Fin 3)) ≠ 1 ∧
      (swap 0 1 * swap 0 2 : Perm (Fin 3)) ^ 4 = swap 0 1 * swap 0 2 ∧
      (swap 0 1 : Perm (Fin 3)) ^ 4 * (swap 0 2) ^ 4 = 1 := by decide
  have ord : orderOf (swap 0 1 * swap 0 2 : Perm (Fin 3)) = 3 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact orderOf_eq_prime comp.1 comp.2.2.1
  refine ⟨?_, PowWD_S3, ?_, same_coset, S3_rows, inv_rot_coset, rows_differ, ?_, exponent_S3C5,
    (PowWD_S3C5 6).2 (Or.inl (by norm_num)), ?_, ?_, ?_, ?_, PowWD_S3C5, ?_, ?_, ?_, powHom_S3, ord, comp⟩
  · intro G _ N _ k
    refine ⟨fun x y h => ?_, fun g => rfl⟩
    change (x : G ⧸ N) ^ k = (y : G ⧸ N) ^ k
    rw [h]
  · intro g k
    refine ⟨S3_pow_six g, ?_⟩
    simpa using pow_reduce g 6 (S3_pow_six g) k
  · intro G _ H k hk x y hxy
    have red : ∀ g : G, g ^ k = g ^ (k % (Monoid.exponent G : ℤ)) := fun g =>
      pow_reduce g _ (Monoid.pow_exponent_eq_one g) k
    rcases hk with hk | hk
    · have : ∀ g : G, g ^ k = 1 := fun g => by
        rw [red, hk, Int.zero_emod, zpow_zero]
      rw [this, this]
    · have : ∀ g : G, g ^ k = g := fun g => by
        have h1 := pow_reduce g _ (Monoid.pow_exponent_eq_one g) 1
        rw [red, hk, ← h1, zpow_one]
      rw [this, this]; exact hxy
  · decide
  · intro g h c hh
    rw [mem_H12] at hh
    revert c
    rcases hh with rfl | rfl <;> revert g <;> decide
  · exact ⟨by decide, by decide⟩
  · intro g c k
    ext ⟨a, b⟩
    simp only [Set.mem_image, Set.mem_prod, Set.mem_singleton_iff, SetLike.mem_coe, Subgroup.mem_prod,
      Subgroup.mem_bot, Prod.exists, Prod.pow_mk, Prod.mk_mul_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨x, y, ⟨hx, rfl⟩, rfl, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, mul_one _⟩
    · rintro ⟨⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, 1, ⟨hx, rfl⟩, rfl, mul_one _⟩
  · intro G _ H k
    constructor
    · intro hw g h hh
      have e : (g : G ⧸ H) = (g * h : G) := by
        rw [QuotientGroup.eq]; simpa using hh
      have := hw _ _ e
      rw [QuotientGroup.eq] at this
      exact ⟨_, this, by rw [mul_inv_cancel_left]⟩
    · intro hr x y hxy
      rw [QuotientGroup.eq] at hxy ⊢
      obtain ⟨h', hh', e⟩ := hr x _ hxy
      rw [mul_inv_cancel_left] at e
      rw [e, inv_mul_cancel_left]
      exact hh'
  · intro G _ N _ k
    constructor
    · intro h x y
      exact h x y
    · intro h a b
      induction a using QuotientGroup.induction_on with
      | _ x =>
        induction b using QuotientGroup.induction_on with
        | _ y => exact h x y
  · intro Q _
    refine ⟨fun hc k x y => ?_, powHom_neg_one Q, powHom_two Q⟩
    exact (show Commute x y from hc x y).mul_zpow k

/-! ### Operations on residues mod 4 -/

/-- x.grp.order.well-defined-map.18.solution -/
theorem wdm18 :
    (∃ f : ZMod 4 → ZMod 4 → ZMod 4, ∀ x y : ℕ, f x y = ((x * y : ℕ) : ZMod 4)) ∧
    (¬ ∃ f : ZMod 4 → ZMod 4 → ZMod 4, ∀ x y : ℕ, f x y = ((max x y : ℕ) : ZMod 4)) ∧
    (¬ ∃ f : ZMod 4 → ZMod 4 → ZMod 4, ∀ x y : ℕ, f x y = ((Nat.gcd x y : ℕ) : ZMod 4)) ∧
    (∀ y : ℕ, ∃ f : ZMod 4 → ZMod 4, ∀ x : ℕ, f x = ((x ^ y : ℕ) : ZMod 4)) ∧
    (¬ ∃ f : ZMod 4 → ZMod 4 → ZMod 4, ∀ x y : ℕ, f x y = ((x ^ y : ℕ) : ZMod 4)) ∧
    (((0 : ℕ) : ZMod 4) = ((4 : ℕ) : ZMod 4) ∧ max 0 1 = 1 ∧ max 4 1 = 4 ∧
      ((max 4 1 : ℕ) : ZMod 4) = 0 ∧ ((max 0 1 : ℕ) : ZMod 4) ≠ ((max 4 1 : ℕ) : ZMod 4)) ∧
    (((2 : ℕ) : ZMod 4) = ((6 : ℕ) : ZMod 4) ∧ Nat.gcd 3 2 = 1 ∧ Nat.gcd 3 6 = 3 ∧
      ((Nat.gcd 3 2 : ℕ) : ZMod 4) ≠ ((Nat.gcd 3 6 : ℕ) : ZMod 4)) ∧
    (2 ^ 0 = 1 ∧ 2 ^ 4 = 16 ∧ ((16 : ℕ) : ZMod 4) = 0 ∧
      ((2 ^ 0 : ℕ) : ZMod 4) ≠ ((2 ^ 4 : ℕ) : ZMod 4)) ∧
    ((∀ x x' y : ℕ, (x : ZMod 4) = (x' : ZMod 4) →
        ((x ^ y : ℕ) : ZMod 4) = ((x' ^ y : ℕ) : ZMod 4)) ∧
      ¬ ∀ x y y' : ℕ, (y : ZMod 4) = (y' : ZMod 4) →
        ((x ^ y : ℕ) : ZMod 4) = ((x ^ y' : ℕ) : ZMod 4)) := by
  refine ⟨⟨fun a b => a * b, fun x y => by simp⟩, ?_, ?_,
    fun y => ⟨fun a => a ^ y, fun x => by simp⟩, ?_,
    by decide, by decide, by decide, fun x x' y h => by simp [h], fun h => ?_⟩
  · rintro ⟨f, hf⟩
    have h0 := hf 0 1
    have h4 := hf 4 1
    rw [show ((4 : ℕ) : ZMod 4) = ((0 : ℕ) : ZMod 4) by decide, h0] at h4
    exact absurd h4 (by decide)
  · rintro ⟨f, hf⟩
    have h2 := hf 3 2
    have h6 := hf 3 6
    rw [show ((6 : ℕ) : ZMod 4) = ((2 : ℕ) : ZMod 4) by decide, h2] at h6
    exact absurd h6 (by decide)
  · rintro ⟨f, hf⟩
    have h0 := hf 2 0
    have h4 := hf 2 4
    rw [show ((4 : ℕ) : ZMod 4) = ((0 : ℕ) : ZMod 4) by decide, h0] at h4
    exact absurd h4 (by decide)
  · exact absurd (h 2 0 4 (by decide)) (by decide)

/-! ### Congruences on the natural numbers -/

/-- The relation `~_{i,p}`. -/
def Rip (i p x y : ℕ) : Prop := x = y ∨ (i ≤ x ∧ i ≤ y ∧ x % p = y % p)

/-- A congruence on `ℕ` under addition. -/
def IsCong (R : ℕ → ℕ → Prop) : Prop := Equivalence R ∧ ∀ x y a, R x y → R (x + a) (y + a)

lemma mod_add_congr {x y p : ℕ} (a : ℕ) (h : x % p = y % p) : (x + a) % p = (y + a) % p :=
  Nat.ModEq.add_right a h

lemma Rip_cong (i p : ℕ) : IsCong (Rip i p) := by
  refine ⟨⟨fun _ => Or.inl rfl, ?_, ?_⟩, ?_⟩
  · rintro x y (h | ⟨h1, h2, h3⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨h2, h1, h3.symm⟩
  · rintro x y z (h | ⟨h1, h2, h3⟩) (h' | ⟨h1', h2', h3'⟩)
    · exact Or.inl (h.trans h')
    · subst h; exact Or.inr ⟨h1', h2', h3'⟩
    · subst h'; exact Or.inr ⟨h1, h2, h3⟩
    · exact Or.inr ⟨h1, h2', h3.trans h3'⟩
  · rintro x y a (h | ⟨h1, h2, h3⟩)
    · exact Or.inl (by rw [h])
    · exact Or.inr ⟨by omega, by omega, mod_add_congr a h3⟩

lemma Rip_classes (i p : ℕ) (hp : 1 ≤ p) :
    ∃ f : ℕ → Fin i ⊕ Fin p, Function.Surjective f ∧ ∀ x y, f x = f y ↔ Rip i p x y := by
  refine ⟨fun x => if h : x < i then .inl ⟨x, h⟩ else .inr ⟨x % p, Nat.mod_lt _ hp⟩, ?_, ?_⟩
  · rintro (⟨k, hk⟩ | ⟨t, ht⟩)
    · exact ⟨k, by simp [hk]⟩
    · refine ⟨t + p * i, ?_⟩
      have : ¬ t + p * i < i := by
        have : i ≤ p * i := Nat.le_mul_of_pos_left i hp
        omega
      simp [this, Nat.mod_eq_of_lt ht]
  · intro x y
    unfold Rip
    by_cases hx : x < i <;> by_cases hy : y < i
    · simp only [dite_eq_left hx, dite_eq_left hy, Sum.inl.injEq, Fin.mk.injEq]
      exact ⟨Or.inl, fun h => by rcases h with h | ⟨h, _⟩ <;> omega⟩
    · simp only [dite_eq_left hx, dite_eq_right hy, reduceCtorEq, false_iff]
      rintro (h | ⟨h, _⟩) <;> omega
    · simp only [dite_eq_right hx, dite_eq_left hy, reduceCtorEq, false_iff]
      rintro (h | ⟨_, h, _⟩) <;> omega
    · simp only [dite_eq_right hx, dite_eq_right hy, Sum.inr.injEq, Fin.mk.injEq]
      constructor
      · intro h; exact Or.inr ⟨by omega, by omega, h⟩
      · rintro (h | ⟨_, _, h⟩)
        · rw [h]
        · exact h

lemma card_of_classes {R : ℕ → ℕ → Prop} {β : Type} (f : ℕ → β) (hs : Function.Surjective f)
    (h : ∀ x y, f x = f y ↔ R x y) : Nat.card (Quot R) = Nat.card β := by
  refine Nat.card_eq_of_bijective (Quot.lift f fun x y r => (h x y).2 r) ⟨?_, ?_⟩
  · intro a b hab
    induction a using Quot.ind with
    | _ x =>
      induction b using Quot.ind with
      | _ y => exact Quot.sound ((h x y).1 hab)
  · intro b
    obtain ⟨x, hx⟩ := hs b
    exact ⟨Quot.mk _ x, hx⟩

lemma Rip_card (i p : ℕ) (hp : 1 ≤ p) : Nat.card (Quot (Rip i p)) = i + p := by
  obtain ⟨f, hs, h⟩ := Rip_classes i p hp
  rw [card_of_classes f hs h]
  simp

lemma cong_classify (R : ℕ → ℕ → Prop) (hR : IsCong R) (hne : ¬ ∀ x y, R x y ↔ x = y) :
    ∃ i p, 1 ≤ p ∧ ∀ x y, R x y ↔ Rip i p x y := by
  classical
  obtain ⟨⟨refl, symm, trans⟩, add⟩ := hR
  have hex : ∃ x, ∃ y, y ≠ x ∧ R x y := by
    by_contra h
    apply hne
    intro x y
    constructor
    · intro r
      by_contra hxy
      exact h ⟨x, y, fun e => hxy e.symm, r⟩
    · rintro rfl; exact refl _
  set i := Nat.find hex with hi
  obtain ⟨j, hj, hij⟩ := Nat.find_spec hex
  rw [← hi] at hj hij
  have hji : i < j := by
    rcases lt_trichotomy i j with h | h | h
    · exact h
    · exact absurd h.symm hj
    · exact absurd ⟨i, by omega, symm hij⟩ (Nat.find_min hex (hi ▸ h))
  have hex2 : ∃ p, 1 ≤ p ∧ R i (i + p) :=
    ⟨j - i, by omega, by rwa [Nat.add_sub_cancel' hji.le]⟩
  set p := Nat.find hex2 with hp
  obtain ⟨hp1, hip⟩ := Nat.find_spec hex2
  rw [← hp] at hp1 hip
  have step1 : ∀ x m, i ≤ x → R x (x + m * p) := by
    intro x m hx
    induction m with
    | zero => simpa using refl x
    | succ m ih =>
      have h := add _ _ (x + m * p - i) hip
      have e1 : i + (x + m * p - i) = x + m * p := by omega
      have e2 : i + p + (x + m * p - i) = x + (m + 1) * p := by
        rw [add_mul, one_mul]; omega
      rw [e1, e2] at h
      exact trans ih h
  have step2 : ∀ x y, x < i → R x y → x = y := by
    intro x y hx r
    by_contra h
    exact Nat.find_min hex (hi ▸ hx) ⟨y, fun e => h e.symm, r⟩
  have dvd_of : ∀ x d, i ≤ x → R x (x + d) → p ∣ d := by
    intro x d hx r
    have hpx : x ≤ p * x := Nat.le_mul_of_pos_left x hp1
    have h := add _ _ (p * x + i - x) r
    have e1 : x + (p * x + i - x) = i + x * p := by rw [Nat.mul_comm x p]; omega
    have e2 : x + d + (p * x + i - x) = (i + d) + x * p := by rw [Nat.mul_comm x p]; omega
    rw [e1, e2] at h
    have hid : R i (i + d) :=
      trans (step1 i x le_rfl) (trans h (symm (step1 (i + d) x (by omega))))
    have hdm := Nat.mod_add_div d p
    have h2 := step1 (i + d % p) (d / p) (by omega)
    have e3 : i + d % p + d / p * p = i + d := by rw [Nat.mul_comm (d / p) p]; omega
    rw [e3] at h2
    have hit : R i (i + d % p) := trans hid (symm h2)
    apply Nat.dvd_of_mod_eq_zero
    by_contra ht
    exact Nat.find_min hex2 (hp ▸ Nat.mod_lt d hp1) ⟨by omega, hit⟩
  have key : ∀ x y, x < y → (R x y ↔ Rip i p x y) := by
    intro x y hxy
    have hmod : x % p = y % p ↔ p ∣ y - x := Nat.modEq_iff_dvd' hxy.le
    constructor
    · intro r
      by_cases hx : x < i
      · exact Or.inl (step2 x y hx r)
      · refine Or.inr ⟨by omega, by omega, hmod.2 (dvd_of x (y - x) (by omega) ?_)⟩
        rwa [Nat.add_sub_cancel' hxy.le]
    · rintro (h | ⟨h1, _, h3⟩)
      · exact absurd h hxy.ne
      · obtain ⟨m, hm⟩ := hmod.1 h3
        have h := step1 x m h1
        have : x + m * p = y := by rw [Nat.mul_comm m p]; omega
        rwa [this] at h
  refine ⟨i, p, hp1, fun x y => ?_⟩
  rcases lt_trichotomy x y with h | rfl | h
  · exact key x y h
  · exact ⟨fun _ => Or.inl rfl, fun _ => refl _⟩
  · constructor
    · intro r; exact (Rip_cong i p).1.symm ((key y x h).1 (symm r))
    · intro r; exact symm ((key y x h).2 ((Rip_cong i p).1.symm r))

lemma Rip_self_add (i p : ℕ) : Rip i p i (i + p) :=
  Or.inr ⟨le_rfl, by omega, by rw [Nat.add_mod_right]⟩

lemma Rip_dvd (i p q : ℕ) (hq : 1 ≤ q) : Rip i p i (i + q) ↔ p ∣ q := by
  unfold Rip
  have h : i % p = (i + q) % p ↔ p ∣ i + q - i := Nat.modEq_iff_dvd' (Nat.le_add_right i q)
  rw [Nat.add_sub_cancel_left] at h
  constructor
  · rintro (h1 | ⟨_, _, h2⟩)
    · omega
    · exact h.1 h2
  · intro hd
    exact Or.inr ⟨le_rfl, by omega, h.2 hd⟩

lemma Rip_inj (i p i' p' : ℕ) (hp : 1 ≤ p) (hp' : 1 ≤ p')
    (h : ∀ x y, Rip i p x y ↔ Rip i' p' x y) : i = i' ∧ p = p' := by
  have h1 : i' ≤ i := by
    rcases (h _ _).1 (Rip_self_add i p) with e | ⟨a, _⟩
    · omega
    · exact a
  have h2 : i ≤ i' := by
    rcases (h _ _).2 (Rip_self_add i' p') with e | ⟨a, _⟩
    · omega
    · exact a
  have hi : i = i' := by omega
  subst hi
  refine ⟨rfl, Nat.dvd_antisymm ?_ ?_⟩
  · exact (Rip_dvd i p p' hp').1 ((h _ _).2 (Rip_self_add i p'))
  · exact (Rip_dvd i p' p hp).1 ((h _ _).1 (Rip_self_add i p))

lemma infinite_eq_classes : Infinite (Quot (@Eq ℕ)) :=
  Infinite.of_injective (Quot.mk _) fun _ _ h =>
    congrArg (Quot.lift id fun _ _ e => e) h

lemma finite_classify (R : ℕ → ℕ → Prop) (hR : IsCong R) (n : ℕ) (hn : n ≠ 0)
    (hc : Nat.card (Quot R) = n) :
    ∃ i p, 1 ≤ p ∧ i + p = n ∧ R = Rip i p := by
  by_cases h : ∀ x y, R x y ↔ x = y
  · have e : R = @Eq ℕ := by funext x y; exact propext (h x y)
    have := infinite_eq_classes
    rw [e, Nat.card_eq_zero_of_infinite] at hc
    exact absurd hc.symm hn
  · obtain ⟨i, p, hp, hr⟩ := cong_classify R hR h
    have e : R = Rip i p := by funext x y; exact propext (hr x y)
    exact ⟨i, p, hp, by rw [← hc, e, Rip_card i p hp], e⟩

lemma two_classes (R : ℕ → ℕ → Prop) (hR : IsCong R) :
    Nat.card (Quot R) = 2 ↔ R = Rip 0 2 ∨ R = Rip 1 1 := by
  constructor
  · intro h
    obtain ⟨i, p, hp, hs, e⟩ := finite_classify R hR 2 (by norm_num) h
    have : (i = 0 ∧ p = 2) ∨ (i = 1 ∧ p = 1) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl e
    · exact Or.inr e
  · rintro (rfl | rfl) <;> rw [Rip_card _ _ (by norm_num)]

lemma three_classes (R : ℕ → ℕ → Prop) (hR : IsCong R) :
    Nat.card (Quot R) = 3 ↔ R = Rip 0 3 ∨ R = Rip 1 2 ∨ R = Rip 2 1 := by
  constructor
  · intro h
    obtain ⟨i, p, hp, hs, e⟩ := finite_classify R hR 3 (by norm_num) h
    have : (i = 0 ∧ p = 3) ∨ (i = 1 ∧ p = 2) ∨ (i = 2 ∧ p = 1) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr e)
  · rintro (rfl | rfl | rfl) <;> rw [Rip_card _ _ (by norm_num)]

lemma Rip_class_zero (i p x : ℕ) (hi : 1 ≤ i) : Rip i p 0 x ↔ x = 0 := by
  unfold Rip
  constructor
  · rintro (h | ⟨h, _⟩) <;> omega
  · rintro rfl; exact Or.inl rfl

/-- x.grp.order.well-defined-map.19.solution -/
theorem wdm19 :
    -- (a)
    (∀ i p : ℕ, 1 ≤ p → IsCong (Rip i p) ∧ Nat.card (Quot (Rip i p)) = i + p ∧
      ∃ f : ℕ → Fin i ⊕ Fin p, Function.Surjective f ∧ ∀ x y, f x = f y ↔ Rip i p x y) ∧
    -- (b)
    (∀ R : ℕ → ℕ → Prop, IsCong R → (¬ ∀ x y, R x y ↔ x = y) →
      ∃ i p, 1 ≤ p ∧ ∀ x y, R x y ↔ Rip i p x y) ∧
    (∀ i p i' p' : ℕ, 1 ≤ p → 1 ≤ p' → (∀ x y, Rip i p x y ↔ Rip i' p' x y) → i = i' ∧ p = p') ∧
    (∀ i p : ℕ, 1 ≤ p → ¬ ∀ x y, Rip i p x y ↔ x = y) ∧
    Infinite (Quot (@Eq ℕ)) ∧
    -- (c)
    (∀ R : ℕ → ℕ → Prop, IsCong R → (Nat.card (Quot R) = 2 ↔ R = Rip 0 2 ∨ R = Rip 1 1)) ∧
    (∀ R : ℕ → ℕ → Prop, IsCong R →
      (Nat.card (Quot R) = 3 ↔ R = Rip 0 3 ∨ R = Rip 1 2 ∨ R = Rip 2 1)) ∧
    (∀ x y : ℕ, (Rip 0 2 x y ↔ x % 2 = y % 2) ∧
      (Rip 1 1 x y ↔ (x = 0 ∧ y = 0) ∨ (0 < x ∧ 0 < y)) ∧
      (Rip 0 3 x y ↔ x % 3 = y % 3) ∧
      (Rip 1 2 x y ↔ (x = 0 ∧ y = 0) ∨ (0 < x ∧ 0 < y ∧ x % 2 = y % 2)) ∧
      (Rip 2 1 x y ↔ x = y ∨ (2 ≤ x ∧ 2 ≤ y))) ∧
    -- (d): groups
    (∀ (G : Type u) [Group G] (c d : Con G), (∀ x, c 1 x ↔ d 1 x) → c = d) ∧
    (∀ (G : Type u) [Group G] (c : Con G) (x : G), Nonempty ({y // c x y} ≃ {y // c 1 y})) ∧
    -- (d): the natural numbers
    ((∀ x, Rip 1 1 0 x ↔ x = 0) ∧ (∀ x, Rip 1 2 0 x ↔ x = 0) ∧
      (¬ ∀ x y, Rip 1 1 x y ↔ Rip 1 2 x y) ∧
      (¬ ∀ x y, Rip 1 1 x y ↔ x = y) ∧ (¬ ∀ x y, Rip 1 2 x y ↔ x = y) ∧
      {x | Rip 1 1 0 x} = {0} ∧ {x | Rip 1 1 1 x}.Infinite) ∧
    -- the closing remark: monoids generated by one element
    (∀ (M : Type u) [AddMonoid M] (g : M), (∀ m : M, ∃ n : ℕ, n • g = m) →
      Function.Injective (fun n : ℕ => n • g) ∨
        ∃ i p, 1 ≤ p ∧ ∀ x y : ℕ, x • g = y • g ↔ Rip i p x y) ∧
    (∀ p x y : ℕ, Rip 0 p x y ↔ (x : ZMod p) = y) := by
  have notEq : ∀ i p : ℕ, 1 ≤ p → ¬ ∀ x y, Rip i p x y ↔ x = y := by
    intro i p hp h
    have := (h _ _).1 (Rip_self_add i p)
    omega
  refine ⟨fun i p hp => ⟨Rip_cong i p, Rip_card i p hp, Rip_classes i p hp⟩, cong_classify,
    Rip_inj, notEq, infinite_eq_classes, two_classes, three_classes, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    unfold Rip
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · intro G _ c d h
    have key : ∀ (e : Con G) x y, e x y ↔ e 1 (x⁻¹ * y) := by
      intro e x y
      constructor
      · intro r
        have := e.mul (e.refl x⁻¹) r
        simpa using this
      · intro r
        have := e.mul (e.refl x) r
        simpa using this
    exact Con.ext fun x y => by rw [key c, key d]; exact h _
  · intro G _ c x
    refine ⟨Equiv.subtypeEquiv (Equiv.mulLeft x⁻¹) fun y => ?_⟩
    constructor
    · intro r
      have := c.mul (c.refl x⁻¹) r
      simpa using this
    · intro r
      have := c.mul (c.refl x) r
      simpa using this
  · refine ⟨fun x => Rip_class_zero 1 1 x le_rfl, fun x => Rip_class_zero 1 2 x le_rfl, ?_,
      notEq 1 1 le_rfl, notEq 1 2 (by norm_num), ?_, ?_⟩
    · intro h
      have := Rip_inj 1 1 1 2 le_rfl (by norm_num) h
      omega
    · ext x
      exact Rip_class_zero 1 1 x le_rfl
    · have : Set.Ici 1 ⊆ {x | Rip 1 1 1 x} := by
        intro x hx
        exact Or.inr ⟨le_rfl, hx, by omega⟩
      exact (Set.Ici_infinite 1).mono this
  · intro M _ g _
    by_cases h : Function.Injective (fun n : ℕ => n • g)
    · exact Or.inl h
    · right
      apply cong_classify (fun x y => x • g = y • g)
      · exact ⟨⟨fun _ => rfl, Eq.symm, Eq.trans⟩, fun x y a e => by simp [add_nsmul, e]⟩
      · intro h'
        exact h fun x y e => (h' x y).1 e
  · intro p x y
    rw [ZMod.natCast_eq_natCast_iff']
    unfold Rip
    constructor
    · rintro (h | ⟨_, _, h⟩)
      · rw [h]
      · exact h
    · intro h
      exact Or.inr ⟨Nat.zero_le _, Nat.zero_le _, h⟩

/-! ### Definitions that make a choice -/

/-- The number of inversions of a permutation of `Fin n`. -/
def inversions {n : ℕ} (σ : Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun q : Fin n × Fin n => q.1 < q.2 ∧ σ q.2 < σ q.1).card

lemma sign_inversions {n : ℕ} (σ : Perm (Fin n)) : (sign σ : ℤˣ) = (-1) ^ inversions σ := by
  classical
  rw [sign_eq_prod_prod_Iio]
  have h : ∀ j : Fin n, (∏ i ∈ Finset.Iio j, (if σ i < σ j then (1 : ℤˣ) else -1))
      = ∏ i : Fin n, if i < j ∧ σ j < σ i then -1 else 1 := by
    intro j
    rw [show Finset.Iio j = Finset.univ.filter (· < j) by ext; simp, Finset.prod_filter]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hij : i < j
    · have hne : σ i ≠ σ j := fun e => hij.ne (σ.injective e)
      rcases lt_or_gt_of_ne hne with h | h
      · simp [hij, h, h.asymm]
      · simp [hij, h, h.asymm]
    · simp [hij]
  simp_rw [h]
  rw [Finset.prod_comm, ← Fintype.prod_prod_type'
    (f := fun i j : Fin n => if i < j ∧ σ j < σ i then (-1 : ℤˣ) else 1),
    Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  rfl

/-- The product of the differences `x_i - x_j` over `i < j`. -/
noncomputable def diffProd (n : ℕ) : MvPolynomial (Fin n) ℤ :=
  ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (MvPolynomial.X i - MvPolynomial.X j)

lemma diffProd_vandermonde (n : ℕ) (v : Fin n → MvPolynomial (Fin n) ℤ) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v i - v j)) = (Matrix.vandermonde (fun i => - v i)).det := by
  rw [Matrix.det_vandermonde]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => by ring

lemma rename_diffProd {n : ℕ} (σ : Perm (Fin n)) :
    MvPolynomial.rename σ (diffProd n) = ((sign σ : ℤ) : MvPolynomial (Fin n) ℤ) * diffProd n := by
  unfold diffProd
  simp only [map_prod, map_sub, MvPolynomial.rename_X]
  rw [diffProd_vandermonde n (fun i => MvPolynomial.X (σ i)),
    diffProd_vandermonde n (fun i => MvPolynomial.X i), ← Matrix.det_permute]
  rfl

section LinAlg

open Module

lemma indep_greatest (K : Type u) (V : Type v) [DivisionRing K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] :
    IsGreatest {k | ∃ w : Fin k → V, LinearIndependent K w} (finrank K V) := by
  refine ⟨⟨_, (finBasis K V).linearIndependent⟩, ?_⟩
  rintro k ⟨w, hw⟩
  simpa using hw.fintype_card_le_finrank

lemma span_least (K : Type u) (V : Type v) [DivisionRing K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] :
    IsLeast {k | ∃ w : Fin k → V, Submodule.span K (Set.range w) = ⊤} (finrank K V) := by
  refine ⟨⟨_, (finBasis K V).span_eq⟩, ?_⟩
  rintro k ⟨w, hw⟩
  have := finrank_range_le_card (R := K) w
  rw [Set.finrank, hw, finrank_top] at this
  simpa using this

end LinAlg

lemma card_mod_two (A : Type u) [AddCommGroup A] (n : ℕ) (e : A ≃+ (Fin n → ℤ)) :
    Nat.card (A ⧸ (nsmulAddMonoidHom 2 : A →+ A).range) = 2 ^ n := by
  let f : A →+ (Fin n → ZMod 2) :=
    ((Int.castAddHom (ZMod 2)).compLeft (Fin n)).comp e.toAddMonoidHom
  have hf : Function.Surjective f := by
    intro w
    refine ⟨e.symm (fun i => ((w i).val : ℤ)), ?_⟩
    funext i
    simp [f]
  have hk : f.ker = (nsmulAddMonoidHom 2 : A →+ A).range := by
    ext a
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
    constructor
    · intro h
      have h2 : ∀ i, (2 : ℤ) ∣ e a i := fun i => by
        have := congrFun h i
        simp only [f, AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe] at this
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 this
      choose b hb using h2
      refine ⟨e.symm b, e.injective ?_⟩
      funext i
      simp [hb i]
    · rintro ⟨b, rfl⟩
      funext i
      have h2 : (2 : ZMod 2) = 0 := by decide
      simp [f, h2]
  rw [← hk, Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hf).toEquiv]
  simp

/-- x.grp.order.well-defined-map.20.solution -/
theorem wdm20 :
    -- (a)
    (∀ (K : Type u) (V : Type v) [DivisionRing K] [AddCommGroup V] [Module K V]
      [FiniteDimensional K V],
      (∀ (ι κ : Type) [Fintype ι] [Fintype κ], Module.Basis ι K V → Module.Basis κ K V →
        Fintype.card ι = Fintype.card κ) ∧
      IsGreatest {k | ∃ w : Fin k → V, LinearIndependent K w} (Module.finrank K V) ∧
      IsLeast {k | ∃ w : Fin k → V, Submodule.span K (Set.range w) = ⊤} (Module.finrank K V) ∧
      (∀ (ι : Type) [Fintype ι], Module.Basis ι K V → Fintype.card ι = Module.finrank K V)) ∧
    -- (b)
    (∀ (A : Type u) [AddCommGroup A] (n : ℕ), (A ≃+ (Fin n → ℤ)) →
      Nat.card (A ⧸ (nsmulAddMonoidHom 2 : A →+ A).range) = 2 ^ n ∧
      Nat.log 2 (Nat.card (A ⧸ (nsmulAddMonoidHom 2 : A →+ A).range)) = n ∧
      ∀ m : ℕ, (A ≃+ (Fin m → ℤ)) → m = n) ∧
    -- (c)
    (∀ (α : Type u) [Fintype α] [DecidableEq α] (l l' : List (Perm α)),
      (∀ t ∈ l, t.IsSwap) → (∀ t ∈ l', t.IsSwap) → l.prod = l'.prod →
      (-1 : ℤˣ) ^ l.length = (-1) ^ l'.length ∧ l.length % 2 = l'.length % 2) ∧
    (∀ (n : ℕ) (σ : Perm (Fin n)),
      (∀ l : List (Perm (Fin n)), (∀ t ∈ l, t.IsSwap) → l.prod = σ →
        (-1 : ℤˣ) ^ l.length = (-1) ^ inversions σ) ∧
      MvPolynomial.rename σ (diffProd n) = (((-1) ^ inversions σ : ℤ)) * diffProd n ∧
      diffProd n ≠ 0 ∧
      (∀ τ : Perm (Fin n), (-1 : ℤˣ) ^ inversions (σ * τ)
        = (-1) ^ inversions σ * (-1) ^ inversions τ) ∧
      (σ.IsSwap → (-1 : ℤˣ) ^ inversions σ = -1)) ∧
    -- (d)
    (∀ (G : Type u) [Group G] (H : Subgroup G),
      (∃ e : G ⧸ H ≃ Quotient (QuotientGroup.rightRel H), ∀ g : G,
        e (g : G ⧸ H) = Quotient.mk (QuotientGroup.rightRel H) g⁻¹) ∧
      ((∃ f : G ⧸ H → Quotient (QuotientGroup.rightRel H), ∀ g : G,
        f (g : G ⧸ H) = Quotient.mk (QuotientGroup.rightRel H) g) ↔ H.Normal)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K V _ _ _ _
    have h : ∀ (ι : Type) [Fintype ι], Module.Basis ι K V → Fintype.card ι = Module.finrank K V :=
      fun ι _ b => (Module.finrank_eq_card_basis b).symm
    exact ⟨fun ι κ _ _ b c => (h ι b).trans (h κ c).symm, indep_greatest K V, span_least K V, h⟩
  · intro A _ n e
    have h := card_mod_two A n e
    refine ⟨h, by rw [h, Nat.log_pow one_lt_two], fun m e' => ?_⟩
    have h' := card_mod_two A m e'
    exact Nat.pow_right_injective le_rfl (h'.symm.trans h)
  · intro α _ _ l l' hl hl' h
    have e : (-1 : ℤˣ) ^ l.length = (-1) ^ l'.length := by
      rw [← sign_prod_list_swap hl, ← sign_prod_list_swap hl', h]
    refine ⟨e, ?_⟩
    rw [Int.units_pow_eq_pow_mod_two, Int.units_pow_eq_pow_mod_two (-1) l'.length] at e
    rcases Nat.mod_two_eq_zero_or_one l.length with a | a <;>
      rcases Nat.mod_two_eq_zero_or_one l'.length with b | b <;>
      rw [a, b] at e ⊢ <;> exact absurd e (by decide)
  · intro n σ
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro l hl h
      rw [← sign_inversions, ← h, sign_prod_list_swap hl]
    · rw [rename_diffProd, sign_inversions]
      push_cast
      rfl
    · refine Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j hj => ?_
      rw [Finset.mem_Ioi] at hj
      exact sub_ne_zero.2 fun h => hj.ne (MvPolynomial.X_injective h)
    · intro τ
      simp only [← sign_inversions, map_mul]
    · intro h
      rw [← sign_inversions, h.sign_eq]
  · intro G _ H
    have rr : ∀ a b : G, Quotient.mk (QuotientGroup.rightRel H) a
        = Quotient.mk (QuotientGroup.rightRel H) b ↔ b * a⁻¹ ∈ H := by
      intro a b
      rw [Quotient.eq, QuotientGroup.rightRel_apply]
    constructor
    · refine ⟨(QuotientGroup.quotientRightRelEquivQuotientLeftRel H).symm, fun g => ?_⟩
      rfl
    · constructor
      · rintro ⟨f, hf⟩
        refine ⟨fun h hh g => ?_⟩
        have e : (g : G ⧸ H) = ((g * h : G) : G ⧸ H) := by
          rw [QuotientGroup.eq]; simpa using hh
        have := congrArg f e
        rw [hf, hf, rr] at this
        simpa [mul_assoc] using this
      · intro hN
        refine ⟨Quotient.lift (fun g => Quotient.mk (QuotientGroup.rightRel H) g) ?_, fun g => rfl⟩
        intro a b hab
        rw [rr]
        have hab' : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.1 hab
        have := hN.conj_mem _ hab' a
        simpa [mul_assoc] using this

/-! ### Well-orderings -/

/-- `le` is a well-ordering: a total order in which every non-empty set has a least element. -/
def IsWO {α : Type u} (le : α → α → Prop) : Prop :=
  (∀ a, le a a) ∧ (∀ a b, le a b → le b a → a = b) ∧ (∀ a b c, le a b → le b c → le a c) ∧
    (∀ a b, le a b ∨ le b a) ∧ (∀ S : Set α, S.Nonempty → ∃ a ∈ S, ∀ b ∈ S, le a b)

lemma wo_of_linear (α : Type u) [LinearOrder α] [WellFoundedLT α] :
    IsWO (fun a b : α => a ≤ b) := by
  refine ⟨le_refl, fun _ _ => le_antisymm, fun _ _ _ => le_trans, le_total, fun S hS => ?_⟩
  obtain ⟨a, ha, h⟩ := wellFounded_lt.has_min S hS
  exact ⟨a, ha, fun b hb => not_lt.1 (h b hb)⟩

lemma wo_pull {α : Type u} {β : Type v} [LinearOrder β] [WellFoundedLT β] (p : α → β)
    (hp : Function.Injective p) : IsWO (fun a b : α => p a ≤ p b) := by
  obtain ⟨r, a, t, tot, w⟩ := wo_of_linear β
  refine ⟨fun x => r _, fun x y h h' => hp (a _ _ h h'), fun x y z => t _ _ _,
    fun x y => tot _ _, fun S hS => ?_⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ := w (p '' S) (hS.image p)
  exact ⟨x, hx, fun y hy => h _ ⟨y, hy, rfl⟩⟩

def listPos (x : ℤ) : ℕ := if 0 < x then 2 * x.toNat - 1 else 2 * (-x).toNat

lemma listPos_bij : Function.Bijective listPos := by
  constructor
  · intro a b h
    unfold listPos at h
    split_ifs at h <;> omega
  · intro n
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · refine ⟨-(k : ℤ), ?_⟩
      unfold listPos; split_ifs <;> omega
    · refine ⟨(k : ℤ) + 1, ?_⟩
      unfold listPos; split_ifs <;> omega

/-- x.grp.order.zorn-equivalents.01.solution -/
theorem zorn01 :
    -- (a)
    IsWO (fun a b : ℕ => a ≤ b) ∧
    -- (b)
    ((∀ a b : ℤ, a ≤ b ∨ b ≤ a) ∧ (¬ ∃ a : ℤ, ∀ b : ℤ, a ≤ b) ∧ ¬ IsWO (fun a b : ℤ => a ≤ b)) ∧
    -- (c)
    ((∀ a b : ℚ≥0, a ≤ b ∨ b ≤ a) ∧ (∀ b : ℚ≥0, 0 ≤ b) ∧
      (¬ ∃ a : ℚ≥0, 0 < a ∧ ∀ b : ℚ≥0, 0 < b → a ≤ b) ∧ ¬ IsWO (fun a b : ℚ≥0 => a ≤ b)) ∧
    -- (d)
    IsWO (fun x y : ℕ × ℕ => x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 ≤ y.2)) ∧
    -- (e)
    ((¬ ((0, 1) : ℕ × ℕ) ≤ (1, 0)) ∧ (¬ ((1, 0) : ℕ × ℕ) ≤ (0, 1)) ∧
      ¬ IsWO (fun x y : ℕ × ℕ => x ≤ y) ∧
      (∀ S : Set (ℕ × ℕ), S.Nonempty → ∃ m ∈ S, ∀ x ∈ S, ¬ x < m)) ∧
    -- (f)
    IsWO (fun a b : WithTop ℕ => a ≤ b) ∧
    -- (g)
    (Function.Bijective listPos ∧
      [listPos 0, listPos 1, listPos (-1), listPos 2, listPos (-2), listPos 3, listPos (-3)]
        = [0, 1, 2, 3, 4, 5, 6] ∧
      IsWO (fun x y : ℤ => listPos x ≤ listPos y)) ∧
    -- (h)
    IsWO (fun x y : {z : ℤ // z < 0} => y.1 ≤ x.1) := by
  have noZ : ¬ ∃ a : ℤ, ∀ b : ℤ, a ≤ b := by
    rintro ⟨a, h⟩
    have := h (a - 1)
    omega
  have noQ : ¬ ∃ a : ℚ≥0, 0 < a ∧ ∀ b : ℚ≥0, 0 < b → a ≤ b := by
    rintro ⟨a, ha, h⟩
    have h2 : 0 < a / 2 := by positivity
    exact absurd (h _ h2) (not_le.2 (half_lt_self ha))
  have ne01 : ¬ ((0, 1) : ℕ × ℕ) ≤ (1, 0) := by
    rw [Prod.le_def]; omega
  have ne10 : ¬ ((1, 0) : ℕ × ℕ) ≤ (0, 1) := by
    rw [Prod.le_def]; omega
  refine ⟨wo_of_linear ℕ, ⟨le_total, noZ, ?_⟩, ⟨le_total, fun _ => zero_le, noQ, ?_⟩, ?_,
    ⟨ne01, ne10, ?_, ?_⟩, wo_of_linear (WithTop ℕ), ⟨listPos_bij, by decide, wo_pull _ listPos_bij.1⟩,
    ?_⟩
  · rintro ⟨_, _, _, _, w⟩
    obtain ⟨a, _, h⟩ := w Set.univ ⟨0, trivial⟩
    exact noZ ⟨a, fun b => h b trivial⟩
  · rintro ⟨_, _, _, _, w⟩
    obtain ⟨a, ha, h⟩ := w {q | 0 < q} ⟨1, show (0 : ℚ≥0) < 1 by norm_num⟩
    exact noQ ⟨a, ha, h⟩
  · have inj : Function.Injective (fun x : ℕ × ℕ => toLex x) := toLex.injective
    have h := wo_pull (β := ℕ ×ₗ ℕ) _ inj
    have e : (fun x y : ℕ × ℕ => toLex x ≤ toLex y)
        = (fun x y : ℕ × ℕ => x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 ≤ y.2)) := by
      funext x y
      exact propext (Prod.Lex.toLex_le_toLex)
    rwa [e] at h
  · rintro ⟨_, _, _, tot, _⟩
    rcases tot (0, 1) (1, 0) with h | h
    · exact ne01 h
    · exact ne10 h
  · intro S hS
    exact wellFounded_lt.has_min S hS
  · have inj : Function.Injective (fun x : {z : ℤ // z < 0} => (-x.1 - 1).toNat) := by
      intro a b h
      have ha := a.2
      have hb := b.2
      exact Subtype.ext (by simp only at h; omega)
    have h := wo_pull _ inj
    have e : (fun x y : {z : ℤ // z < 0} => (-x.1 - 1).toNat ≤ (-y.1 - 1).toNat)
        = (fun x y : {z : ℤ // z < 0} => y.1 ≤ x.1) := by
      funext x y
      have ha := x.2
      have hb := y.2
      exact propext (by omega)
    rwa [e] at h

/-! ### Representatives of residue classes -/

/-- x.grp.order.zorn-equivalents.03.solution -/
theorem zorn03 (n : ℕ) (hn : 2 ≤ n) :
    let s : ZMod n → ℤ := fun c => (c.val : ℤ)
    let d : ZMod n → ZMod n → ℤ := fun a b => s a + s b - s (a + b)
    -- (a)
    (∀ c : ZMod n, (s c : ZMod n) = c ∧ 0 ≤ s c ∧ s c < n ∧
      ∀ m : ℤ, (m : ZMod n) = c → 0 ≤ m → s c ≤ m) ∧
    (∀ a b : ZMod n, d a b = if a.val + b.val < n then 0 else (n : ℤ)) ∧
    Set.range (fun q : ZMod n × ZMod n => d q.1 q.2) = {0, (n : ℤ)} ∧
    Nat.card {q : ZMod n × ZMod n // d q.1 q.2 ≠ 0} * 2 = n * (n - 1) ∧
    (n = 6 → Nat.card {q : ZMod n × ZMod n // d q.1 q.2 ≠ 0} = 15) ∧
    -- (b)
    (∀ c : ZMod n, {m : ℤ | (m : ZMod n) = c ∧ 0 ≤ m ∧ m < 2 * n}
      = {(c.val : ℤ), (c.val : ℤ) + n}) ∧
    Nat.card {t : ZMod n → ℤ // (∀ c, (t c : ZMod n) = c) ∧ ∀ c, 0 ≤ t c ∧ t c < 2 * n} = 2 ^ n ∧
    -- (c)
    (∀ φ : ZMod n →+ ℤ, φ = 0 ∧ ¬ ∀ c, (φ c : ZMod n) = c) ∧
    (∀ t : ZMod n → ℤ, (∀ c, (t c : ZMod n) = c) → ∃ a b, t a + t b - t (a + b) ≠ 0) ∧
    (∃ t : ZMod n → ℤ, ∀ c, (t c : ZMod n) = c) := by
  intro s d
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨by omega⟩
  have hs : ∀ c : ZMod n, (s c : ZMod n) = c := fun c => by simp [s]
  have hd : ∀ a b : ZMod n, d a b = if a.val + b.val < n then 0 else (n : ℤ) := by
    intro a b
    simp only [d, s]
    split_ifs with h
    · rw [ZMod.val_add_of_lt h]; push_cast; ring
    · have := ZMod.val_add_val_of_le (not_lt.1 h)
      omega
  have hne : ∀ a b : ZMod n, d a b ≠ 0 ↔ n ≤ a.val + b.val := by
    intro a b
    rw [hd]
    split_ifs with h
    · simp; omega
    · constructor
      · intro _; omega
      · intro _; omega
  have count : Nat.card {q : ZMod n × ZMod n // d q.1 q.2 ≠ 0} * 2 = n * (n - 1) := by
    have e : Nat.card {q : ZMod n × ZMod n // d q.1 q.2 ≠ 0}
        = Nat.card {q : Fin n × Fin n // n ≤ q.1.val + q.2.val} := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact Nat.card_congr (Equiv.subtypeEquivRight fun q => hne q.1 q.2)
    have fib : ∀ a : Fin n, Nat.card {b : Fin n // n ≤ a.val + b.val} = a.val := by
      intro a
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have : (Finset.univ.filter fun b : Fin n => n ≤ a.val + b.val)
          = Finset.Ici (⟨n - a.val - 1, by omega⟩ : Fin n) \
            (if h : n ≤ a.val + (n - a.val - 1) then ∅ else {⟨n - a.val - 1, by omega⟩}) := by
        have ha := a.isLt
        have h' : ¬ n ≤ a.val + (n - a.val - 1) := by omega
        rw [dite_eq_right h']
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          Finset.mem_Ici, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]
        omega
      have ha := a.isLt
      have h' : ¬ n ≤ a.val + (n - a.val - 1) := by omega
      rw [this, dite_eq_right h', Finset.sdiff_singleton_eq_erase,
        Finset.card_erase_of_mem (by simp), Fin.card_Ici]
      simp only
      omega
    rw [e, Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype
      fun a b : Fin n => n ≤ a.val + b.val), Nat.card_sigma]
    simp_rw [fib]
    rw [Fin.sum_univ_eq_sum_range (fun i => i) n]
    exact Finset.sum_range_id_mul_two n
  have form : ∀ (c : ZMod n) (m : ℤ), (m : ZMod n) = c → 0 ≤ m → m < 2 * n →
      m = c.val ∨ m = c.val + n := by
    intro c m hm h0 h2
    have h : (n : ℤ) ∣ m - c.val := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [hm]
    obtain ⟨k, hk⟩ := h
    have hc : (c.val : ℤ) < n := by exact_mod_cast ZMod.val_lt c
    have hc0 : (0 : ℤ) ≤ c.val := Int.natCast_nonneg _
    have hn0 : (0 : ℤ) < n := by omega
    have k1 : -1 < k := by
      by_contra hh
      have : (n : ℤ) * k ≤ n * (-1) := mul_le_mul_of_nonneg_left (by omega) hn0.le
      omega
    have k2 : k < 2 := by
      by_contra hh
      have : (n : ℤ) * 2 ≤ n * k := mul_le_mul_of_nonneg_left (by omega) hn0.le
      omega
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl <;> omega
  refine ⟨?_, hd, ?_, count, ?_, ?_, ?_, ?_, ?_, ⟨s, hs⟩⟩
  · intro c
    refine ⟨hs c, Int.natCast_nonneg _, Int.ofNat_lt.2 (ZMod.val_lt c), fun m hm h0 => ?_⟩
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have : c.val = k % n := by
      rw [← hm]; simp [ZMod.val_natCast]
    simp only [s, this]
    exact_mod_cast Nat.mod_le k n
  · ext z
    simp only [Set.mem_range, Prod.exists, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, b, rfl⟩
      rw [hd]; split_ifs <;> simp
    · rintro (rfl | rfl)
      · refine ⟨0, 0, ?_⟩
        rw [hd, ite_eq_left (by simp; omega)]
      · refine ⟨1, -1, ?_⟩
        have h1 : (1 : ZMod n).val = 1 := ZMod.val_one n
        have : NeZero (1 : ZMod n) := ⟨one_ne_zero⟩
        have h2 : (-1 : ZMod n).val = n - 1 := by rw [ZMod.val_neg_of_ne_zero, h1]
        rw [hd, ite_eq_right (by omega)]
  · intro h6
    have := count
    subst h6
    omega
  · intro c
    have hc : (c.val : ℤ) < n := by exact_mod_cast ZMod.val_lt c
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact form c m h1 h2 h3
    · rintro (rfl | rfl)
      · exact ⟨by simp, by omega, by omega⟩
      · exact ⟨by simp, by omega, by omega⟩
  · have e : {t : ZMod n → ℤ // (∀ c, (t c : ZMod n) = c) ∧ ∀ c, 0 ≤ t c ∧ t c < 2 * n}
        ≃ (ZMod n → Fin 2) := by
      refine
        { toFun := fun t c => if t.1 c = c.val then 0 else 1
          invFun := fun b => ⟨fun c => c.val + n * (b c).val, fun c => by simp, fun c => ?_⟩
          left_inv := ?_
          right_inv := ?_ }
      · have hc : (c.val : ℤ) < n := by exact_mod_cast ZMod.val_lt c
        dsimp only
        have : (b c).val = 0 ∨ (b c).val = 1 := by omega
        rcases this with h | h <;> rw [h] <;> push_cast <;> omega
      · rintro ⟨t, h1, h2⟩
        apply Subtype.ext
        funext c
        dsimp only
        rcases form c (t c) (h1 c) (h2 c).1 (h2 c).2 with h | h
        · rw [ite_eq_left h]; simp [h]
        · rw [ite_eq_right (by omega)]; simp [h]
      · intro b
        funext c
        show (if ((c.val : ℤ) + n * ((b c).val : ℤ)) = c.val then (0 : Fin 2) else 1) = b c
        have : b c = 0 ∨ b c = 1 := by omega
        rcases this with h | h
        · simp [h]
        · rw [h, ite_eq_right]
          simp
          omega
    rw [Nat.card_congr e]
    simp
  · intro φ
    have h0 : φ 1 = 0 := by
      have h : (n : ℕ) • φ 1 = 0 := by
        rw [← map_nsmul]
        simp
      rw [nsmul_eq_mul] at h
      rcases mul_eq_zero.1 h with h | h
      · exact absurd h (by exact_mod_cast (NeZero.ne n))
      · exact h
    have hφ : φ = 0 := by
      ext c
      have : c = c.val • (1 : ZMod n) := by simp
      rw [this, map_nsmul, h0]; simp
    refine ⟨hφ, fun h => ?_⟩
    have := h 1
    rw [hφ] at this
    simp at this
  · intro t ht
    by_contra h
    push Not at h
    let φ : ZMod n →+ ℤ := AddMonoidHom.mk' t fun a b => by
      have := h a b
      omega
    have h0 : φ 1 = 0 := by
      have h : (n : ℕ) • φ 1 = 0 := by
        rw [← map_nsmul]
        simp
      rw [nsmul_eq_mul] at h
      rcases mul_eq_zero.1 h with h | h
      · exact absurd h (by exact_mod_cast (NeZero.ne n))
      · exact h
    have := ht 1
    rw [show t 1 = φ 1 from rfl, h0] at this
    simp at this

/-! ### Strictly increasing maps of a well-ordered set -/

/-- x.grp.order.zorn-equivalents.06.solution -/
theorem zorn06 :
    -- (a)
    (∀ (W : Type u) [LinearOrder W] [WellFoundedLT W] (f : W → W), StrictMono f →
      (∀ x, x ≤ f x) ∧ {x | f x < x} = ∅) ∧
    -- (b)
    (∀ (W : Type u) [LinearOrder W] [WellFoundedLT W] (g : W ≃o W), g = OrderIso.refl W) ∧
    (∀ (V : Type u) (W : Type v) [LinearOrder V] [WellFoundedLT V] [LinearOrder W]
      [WellFoundedLT W], Nonempty (V ≃o W) → ∃ φ : V ≃o W, ∀ ψ : V ≃o W, ψ = φ) ∧
    -- (c)
    (∃ t : ℤ ≃o ℤ, (∀ n, t n = n - 1) ∧ (∀ n, t.symm n = n + 1) ∧ StrictMono t ∧
      t ≠ OrderIso.refl ℤ ∧ (∀ n, t n < n) ∧ {x | t x < x} = Set.univ ∧
      ¬ ∃ x0, IsLeast {x | t x < x} x0) ∧
    -- only the existence of a least element is taken from the well-ordering
    (∀ (W : Type u) [LinearOrder W] (f : W → W), StrictMono f →
      ∀ x0, ¬ IsLeast {x | f x < x} x0) := by
  have key : ∀ (W : Type u) [LinearOrder W] (f : W → W), StrictMono f →
      ∀ x0, ¬ IsLeast {x | f x < x} x0 := by
    intro W _ f hf x0 h
    have h1 : f x0 < x0 := h.1
    have h2 : f x0 ∈ {x | f x < x} := hf h1
    exact absurd (h.2 h2) (not_le.2 h1)
  have rid : ∀ (W : Type u) [LinearOrder W] [WellFoundedLT W] (g : W ≃o W),
      g = OrderIso.refl W := by
    intro W _ _ g
    apply DFunLike.ext
    intro x
    have h1 : x ≤ g x := g.strictMono.id_le x
    have h2 : x ≤ g.symm x := g.symm.strictMono.id_le x
    have h3 := g.monotone h2
    rw [g.apply_symm_apply] at h3
    exact le_antisymm h3 h1
  refine ⟨?_, rid, ?_, ?_, key⟩
  · intro W _ _ f hf
    refine ⟨hf.id_le, ?_⟩
    ext x
    simpa using hf.id_le x
  · intro V W _ _ _ _ ⟨φ⟩
    refine ⟨φ, fun ψ => ?_⟩
    have h := rid V (ψ.trans φ.symm)
    apply DFunLike.ext
    intro x
    have := congrArg (fun e : V ≃o V => φ (e x)) h
    simpa using this
  · let t : ℤ ≃o ℤ := OrderIso.subRight 1
    have ht : ∀ n, t n = n - 1 := fun _ => rfl
    have hlt : ∀ n, t n < n := fun n => by rw [ht]; omega
    have huniv : {x | t x < x} = Set.univ := Set.eq_univ_of_forall hlt
    refine ⟨t, ht, fun n => rfl, t.strictMono, fun h => ?_, hlt, huniv, ?_⟩
    · have := DFunLike.congr_fun h 0
      rw [ht] at this
      simp at this
    · rintro ⟨x0, h⟩
      rw [huniv] at h
      have : x0 ≤ x0 - 1 := h.2 (Set.mem_univ _)
      omega

/-! ### The ordering of the proof of the fixed-point theorem -/

section Tower

variable {P : Type u} [PartialOrder P]

/-- A tower above `a`; chains are non-empty. -/
def Tower (f : P → P) (a : P) (T : Set P) : Prop :=
  a ∈ T ∧ (∀ x ∈ T, f x ∈ T) ∧
    ∀ C ⊆ T, C.Nonempty → IsChain (· ≤ ·) C → ∀ s, IsLUB C s → s ∈ T

end Tower

/-- x.grp.order.zorn-equivalents.07.solution -/
theorem zorn07 :
    (∀ (P : Type u) [PartialOrder P] (f : P → P) (a : P),
      (∀ C : Set P, C.Nonempty → IsChain (· ≤ ·) C → ∃ s, IsLUB C s) →
      (∀ x, x ≤ f x) →
      -- the comparison lemma
      (∀ T : Set P, Tower f a T → (∀ T', Tower f a T' → T ⊆ T') → IsChain (· ≤ ·) T) →
      let M : Set P := ⋂₀ {T | Tower f a T}
      -- E
      Tower f a {x | a ≤ x} ∧
      -- G
      (Tower f a M ∧ ∀ T, Tower f a T → M ⊆ T) ∧
      -- D
      IsChain (· ≤ ·) M ∧
      -- A, F, I
      (∃ m, IsLUB M m ∧ m ∈ M ∧ f m ∈ M ∧ f m ≤ m ∧ f m = m ∧ a ≤ m) ∧
      ∃ m, a ≤ m ∧ f m = m) ∧
    -- C: `f` need not be order-preserving
    (∃ f : Fin 3 → Fin 3, (∀ x, x ≤ f x) ∧ ¬ Monotone f ∧
      ∀ C : Set (Fin 3), C.Nonempty → IsChain (· ≤ ·) C → ∃ s, IsLUB C s) ∧
    -- H: `P` need not be finite
    (Infinite (WithTop ℕ) ∧
      ∀ C : Set (WithTop ℕ), C.Nonempty → IsChain (· ≤ ·) C → ∃ s, IsLUB C s) ∧
    -- H: for finite `P` the sequence is eventually constant
    (∀ (P : Type u) [PartialOrder P] [Finite P] (f : P → P) (a : P), (∀ x, x ≤ f x) →
      ∃ n, (∀ m, n ≤ m → f^[m] a = f^[n] a) ∧ f (f^[n] a) = f^[n] a) := by
  refine ⟨?_, ⟨![2, 1, 2], by decide, fun h => ?_, fun C hC _ => ?_⟩, ⟨?_, fun C _ _ => ⟨_, isLUB_sSup C⟩⟩, ?_⟩
  · intro P _ f a hsup hf comp M
    have hU : Tower f a {x | a ≤ x} := by
      refine ⟨show a ≤ a from le_rfl, fun x (hx : a ≤ x) => le_trans hx (hf x),
        fun C hC ⟨c, hc⟩ _ s hs => ?_⟩
      exact le_trans (show a ≤ c from hC hc) (hs.1 hc)
    have hsub : ∀ T, Tower f a T → M ⊆ T := fun T hT => Set.sInter_subset_of_mem hT
    have hM : Tower f a M := by
      refine ⟨?_, ?_, ?_⟩
      · exact Set.mem_sInter.2 fun T hT => hT.1
      · intro x hx
        exact Set.mem_sInter.2 fun T hT => hT.2.1 x (hsub T hT hx)
      · intro C hC hne hch s hs
        exact Set.mem_sInter.2 fun T hT => hT.2.2 C (hC.trans (hsub T hT)) hne hch s hs
    have hch : IsChain (· ≤ ·) M := comp M hM hsub
    obtain ⟨m, hm⟩ := hsup M ⟨a, hM.1⟩ hch
    have hmM : m ∈ M := hM.2.2 M le_rfl ⟨a, hM.1⟩ hch m hm
    have hfm : f m ∈ M := hM.2.1 m hmM
    have hle : f m ≤ m := hm.1 hfm
    have heq : f m = m := le_antisymm hle (hf m)
    have ham : a ≤ m := hm.1 hM.1
    exact ⟨hU, ⟨hM, hsub⟩, hch, ⟨m, hm, hmM, hfm, hle, heq, ham⟩, m, ham, heq⟩
  · have := h (show (0 : Fin 3) ≤ 1 by decide)
    exact absurd this (by decide)
  · have hfin : C.Finite := C.toFinite
    have hne : hfin.toFinset.Nonempty := (Set.Finite.toFinset_nonempty hfin).2 hC
    refine ⟨hfin.toFinset.max' hne, fun x hx => ?_, fun u hu => ?_⟩
    · exact Finset.le_max' _ _ ((Set.Finite.mem_toFinset hfin).2 hx)
    · exact hu ((Set.Finite.mem_toFinset hfin).1 (Finset.max'_mem _ hne))
  · exact inferInstanceAs (Infinite (Option ℕ))
  · intro P _ _ f a hf
    have mono : Monotone (fun n => f^[n] a) := by
      refine monotone_nat_of_le_succ fun n => ?_
      simp only [Function.iterate_succ', Function.comp]
      exact hf _
    obtain ⟨n, hn⟩ := WellFoundedGT.monotone_chain_condition (⟨_, mono⟩ : ℕ →o P)
    refine ⟨n, fun m hm => (hn m hm).symm, ?_⟩
    have := hn (n + 1) (Nat.le_succ n)
    simp only [OrderHom.coe_mk, Function.iterate_succ', Function.comp] at this
    exact this.symm

end Arche.Lessons.Sol.L2.B35
