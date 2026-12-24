import Arche.Lessons.Completion.Adic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Int.Basic

/-! The completion of the integers with respect to `(10)`: four idempotents and two components. -/

namespace Arche.Lessons.Completion.Ten

open Adic

/-- The completion of the integers with respect to `(a)`. -/
abbrev Comp (a : ℤ) : Type := AdicCompletion (Ideal.span {a}) ℤ

theorem mem_iff {a x : ℤ} {n : ℕ} :
    x ∈ (Ideal.span {a} ^ n • ⊤ : Submodule ℤ ℤ) ↔ a ^ n ∣ x := by
  rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]

theorem dvd_step {a : ℤ} {y : ℕ → ℤ} (hy : Represents (Ideal.span {a}) y) (n : ℕ) :
    a ^ n ∣ y (n + 1) - y n := mem_iff.1 (hy n)

theorem represents {a : ℤ} {y : ℕ → ℤ} (h : ∀ n, a ^ n ∣ y (n + 1) - y n) :
    Represents (Ideal.span {a}) y := fun n => mem_iff.2 (h n)

theorem val_eq_iff {a u v : ℤ} {n : ℕ} :
    (Submodule.Quotient.mk u : ℤ ⧸ (Ideal.span {a} ^ n • ⊤ : Submodule ℤ ℤ)) =
      Submodule.Quotient.mk v ↔ a ^ n ∣ u - v := by
  rw [Submodule.Quotient.eq, mem_iff]

/-- If `b` divides `a`, remainders modulo `aⁿ` give remainders modulo `bⁿ`. -/
noncomputable def reduce {a b : ℤ} (h : b ∣ a) : Comp a →+* Comp b :=
  have hle : ∀ n, Ideal.span {a} ^ n ≤ Ideal.span {b} ^ n := fun n =>
    Ideal.pow_right_mono (Ideal.span_singleton_le_span_singleton.2 h) n
  AdicCompletion.liftRingHom _
    (fun n => (Ideal.Quotient.factor (hle n)).comp (AdicCompletion.evalₐ _ n).toRingHom)
    fun {m n} hmn => RingHom.ext fun x => by
      obtain ⟨y, hy, rfl⟩ := exists_elt x
      change Ideal.Quotient.mk _ (y n) = Ideal.Quotient.mk _ (y m)
      rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem]
      have := hle m (by simpa using hy.far hmn)
      exact this

theorem reduce_elt {a b : ℤ} (h : b ∣ a) {y : ℕ → ℤ} (hy : Represents (Ideal.span {a}) y) :
    reduce h (elt y hy) =
      elt y (represents fun n => (pow_dvd_pow_of_dvd h n).trans (dvd_step hy n)) := rfl

/-- The two numbers `2ⁿ` and `5ⁿ` have no common factor. -/
theorem coprime (n : ℕ) : IsCoprime ((2 : ℤ) ^ n) (5 ^ n) :=
  IsCoprime.pow ⟨-2, 1, by norm_num⟩

theorem ten_dvd {n : ℕ} {x : ℤ} (h2 : (2 : ℤ) ^ n ∣ x) (h5 : (5 : ℤ) ^ n ∣ x) :
    (10 : ℤ) ^ n ∣ x := by
  rw [show (10 : ℤ) = 2 * 5 by norm_num, mul_pow]
  exact (coprime n).mul_dvd h2 h5

/-- The Chinese remainder theorem: remainders modulo `2ⁿ` and `5ⁿ` can be prescribed. -/
theorem prescribe (n : ℕ) (u v : ℤ) : ∃ z : ℤ, (2 : ℤ) ^ n ∣ z - u ∧ (5 : ℤ) ^ n ∣ z - v := by
  obtain ⟨s, t, h⟩ := coprime n
  exact ⟨u * (t * 5 ^ n) + v * (s * 2 ^ n), ⟨(v - u) * s, by linear_combination u * h⟩,
    ⟨(u - v) * t, by linear_combination v * h⟩⟩

/-- The map of (c): the systems of remainders modulo `2ⁿ` and modulo `5ⁿ`. -/
noncomputable def both : Comp 10 →+* Comp 2 × Comp 5 :=
  (reduce (by norm_num)).prod (reduce (by norm_num))

/-- Step 1. The map is bijective. -/
theorem both_bijective : Function.Bijective both := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, hy, rfl⟩ := exists_elt x
    have e2 : reduce (b := 2) (by norm_num) (elt y hy) = 0 := congrArg Prod.fst hx
    have e5 : reduce (b := 5) (by norm_num) (elt y hy) = 0 := congrArg Prod.snd hx
    rw [reduce_elt] at e2 e5
    have h2 := elt_eq_zero_iff.1 e2
    have h5 := elt_eq_zero_iff.1 e5
    exact elt_eq_zero_iff.2 fun n => mem_iff.2 (ten_dvd (mem_iff.1 (h2 n)) (mem_iff.1 (h5 n)))
  · rintro ⟨x, x'⟩
    obtain ⟨u, hu, rfl⟩ := exists_elt x
    obtain ⟨v, hv, rfl⟩ := exists_elt x'
    choose z hz2 hz5 using fun n => prescribe n (u n) (v n)
    -- The solutions are compatible with the reduction from `n + 1` to `n`.
    have compat : ∀ {p : ℤ} {w : ℕ → ℤ}, (∀ n, p ^ n ∣ w (n + 1) - w n) →
        (∀ n, p ^ n ∣ z n - w n) → ∀ n, p ^ n ∣ z (n + 1) - z n := by
      intro p w hw hzw n
      have h1 := (pow_dvd_pow p n.le_succ).trans (hzw (n + 1))
      have := dvd_sub (dvd_add h1 (hw n)) (hzw n)
      convert this using 1
      ring
    have hz : Represents (Ideal.span {(10 : ℤ)}) z := represents fun n =>
      ten_dvd (compat (dvd_step hu) hz2 n) (compat (dvd_step hv) hz5 n)
    refine ⟨elt z hz, Prod.ext ?_ ?_⟩
    · change reduce (b := 2) (by norm_num) (elt z hz) = elt u hu
      rw [reduce_elt]
      exact elt_eq_iff.2 fun n => mem_iff.2 (hz2 n)
    · change reduce (b := 5) (by norm_num) (elt z hz) = elt v hv
      rw [reduce_elt]
      exact elt_eq_iff.2 fun n => mem_iff.2 (hz5 n)

/-- Part (c). -/
noncomputable def iso : Comp 10 ≃+* Comp 2 × Comp 5 := RingEquiv.ofBijective both both_bijective

/-- If `pⁿ` divides `e(e-1)`, it divides `e` or `e-1`, whichever is divisible by `p`. -/
theorem one_factor {p : ℤ} (hp : Prime p) {n : ℕ} {e : ℤ} (h : p ^ n ∣ e * (e - 1)) :
    (p ∣ e → p ^ n ∣ e) ∧ (¬ p ∣ e → p ^ n ∣ e - 1) := by
  constructor
  · intro he
    refine hp.pow_dvd_of_dvd_mul_right n (fun h1 => hp.not_dvd_one ?_) h
    have := dvd_sub he h1
    rwa [sub_sub_cancel] at this
  · exact fun he => hp.pow_dvd_of_dvd_mul_left n he h

/-- Step 2, one prime: the only solutions of `e² = e` are `0` and `1`. -/
theorem prime_solutions {p : ℤ} (hp : Prime p) {e : Comp p} (he : e ^ 2 = e) :
    e = 0 ∨ e = 1 := by
  obtain ⟨y, hy, rfl⟩ := exists_elt e
  have h : ∀ n, p ^ n ∣ y n * (y n - 1) := by
    intro n
    have h1 := congrArg (fun x : Comp p => x.val n) he
    have h2 : p ^ n ∣ y n ^ 2 - y n := val_eq_iff.1 h1
    rwa [show y n ^ 2 - y n = y n * (y n - 1) by ring] at h2
  -- All members from the first one on have the same remainder modulo `p`.
  have hsame : ∀ n, 1 ≤ n → (p ∣ y n ↔ p ∣ y 1) := by
    intro n hn
    have h1 : p ∣ y n - y 1 := by simpa using mem_iff.1 (hy.far hn)
    exact ⟨fun h2 => by simpa using dvd_sub h2 h1, fun h2 => by simpa using dvd_add h1 h2⟩
  by_cases h1 : p ∣ y 1
  · left
    refine elt_eq_zero_iff.2 fun n => mem_iff.2 ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact (one_factor hp (h n)).1 ((hsame n hn).2 h1)
  · right
    refine AdicCompletion.ext fun n => ?_
    change _ = Submodule.Quotient.mk (1 : ℤ)
    rw [elt_val, val_eq_iff]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact (one_factor hp (h n)).2 fun h2 => h1 ((hsame n hn).1 h2)

/-- The number `d < 10000` gives the last four digits of `x`. -/
def LastFour (x : Comp 10) (d : ℕ) : Prop := d < 10000 ∧ x.val 4 = Submodule.Quotient.mk (d : ℤ)

/-- Every element has exactly one group of last four digits. -/
theorem lastFour_unique (x : Comp 10) : ∃! d, LastFour x d := by
  obtain ⟨y, hy, rfl⟩ := exists_elt x
  refine ⟨(y 4 % 10000).toNat, ⟨by omega, ?_⟩, ?_⟩
  · rw [elt_val, val_eq_iff]; omega
  · rintro d ⟨hd, h⟩
    rw [elt_val, val_eq_iff] at h
    omega

/-- The solution `(1, 0)`. -/
noncomputable def e₁ : Comp 10 := iso.symm (1, 0)

/-- The solution `(0, 1)`. -/
noncomputable def e₂ : Comp 10 := iso.symm (0, 1)

/-- Step 2. The solutions are `(0,0)`, `(1,1)`, `(1,0)` and `(0,1)`. -/
theorem solutions (e : Comp 10) : e ^ 2 = e ↔ e = 0 ∨ e = 1 ∨ e = e₁ ∨ e = e₂ := by
  constructor
  · intro h
    have h1 : iso e ^ 2 = iso e := by rw [← map_pow, h]
    have h2 := prime_solutions Int.prime_two (congrArg Prod.fst h1)
    have h3 := prime_solutions (Int.prime_iff_natAbs_prime.2 (by norm_num))
      (congrArg Prod.snd h1)
    have back : ∀ c, iso e = c → e = iso.symm c := fun c hc => by
      rw [← hc, RingEquiv.symm_apply_apply]
    rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
    · left; rw [back 0 (Prod.ext h2 h3), map_zero]
    · right; right; right; exact back (0, 1) (Prod.ext h2 h3)
    · right; right; left; exact back (1, 0) (Prod.ext h2 h3)
    · right; left; rw [back 1 (Prod.ext h2 h3), map_one]
  · rintro (rfl | rfl | rfl | rfl)
    · simp
    · simp
    · rw [e₁, ← map_pow, Prod.pow_mk, one_pow, zero_pow two_ne_zero]
    · rw [e₂, ← map_pow, Prod.pow_mk, one_pow, zero_pow two_ne_zero]

/-- The solution `(0, 1)` is `1` minus the solution `(1, 0)`. -/
theorem e₂_eq : e₂ = 1 - e₁ := by
  rw [e₁, e₂, ← map_one iso.symm, ← map_sub, Prod.one_eq_mk, Prod.mk_sub_mk, sub_self, sub_zero]

/-- Step 3: the remainder `1` modulo `16` and `0` modulo `625` give `625`; `10001 - 625 = 9376`. -/
theorem digits : LastFour e₁ 625 ∧ LastFour e₂ 9376 := by
  obtain ⟨y, hy, h⟩ := exists_elt e₁
  have h1 : both (elt y hy) = (1, 0) := by
    rw [← h]; exact iso.apply_symm_apply _
  have h2 : (2 : ℤ) ^ 4 ∣ y 4 - 1 :=
    val_eq_iff.1 (congrArg (fun x : Comp 2 × Comp 5 => x.1.val 4) h1)
  have h5 : (5 : ℤ) ^ 4 ∣ y 4 - 0 :=
    val_eq_iff.1 (congrArg (fun x : Comp 2 × Comp 5 => x.2.val 4) h1)
  refine ⟨⟨by norm_num, ?_⟩, by norm_num, ?_⟩
  · rw [h, elt_val, val_eq_iff]
    push_cast
    omega
  · rw [e₂_eq, h]
    change Submodule.Quotient.mk (1 - y 4) = _
    rw [val_eq_iff]
    push_cast
    omega

/-- The check by squares at the end of step 3. -/
theorem squares : 625 ^ 2 = 390625 ∧ 9376 ^ 2 = 87909376 := by norm_num

theorem digits_zero_one : LastFour 0 0 ∧ LastFour 1 1 :=
  ⟨⟨by norm_num, rfl⟩, by norm_num, rfl⟩

/-- Different last digits belong to different elements. -/
theorem ne_of_digits {x y : Comp 10} {c d : ℕ} (hx : LastFour x c) (hy : LastFour y d)
    (h : c ≠ d) : x ≠ y := by
  rintro rfl
  exact h ((lastFour_unique x).unique hx hy)

/-- x.ring.completion.ten.solution. (a) The equation `e² = e` has exactly four solutions, and
they end in 0000, 0001, 0625 and 9376; (b) the ring is not an integral domain; (c) the systems of
remainders modulo `2ⁿ` and `5ⁿ` give an isomorphism of rings with the product. -/
theorem certificate :
    (∃ a b c d : Comp 10, {e : Comp 10 | e ^ 2 = e} = {a, b, c, d} ∧
      {e : Comp 10 | e ^ 2 = e}.ncard = 4 ∧
      LastFour a 0 ∧ LastFour b 1 ∧ LastFour c 625 ∧ LastFour d 9376) ∧
    (∀ x : Comp 10, ∃! d, LastFour x d) ∧
    ¬ IsDomain (Comp 10) ∧
    ∃ φ : Comp 10 ≃+* Comp 2 × Comp 5, ∀ (x : Comp 10) (n : ℕ) (m : ℤ),
      x.val n = Submodule.Quotient.mk m →
        (φ x).1.val n = Submodule.Quotient.mk m ∧ (φ x).2.val n = Submodule.Quotient.mk m := by
  obtain ⟨d0, d1⟩ := digits_zero_one
  obtain ⟨d2, d3⟩ := digits
  have hset : {e : Comp 10 | e ^ 2 = e} = {0, 1, e₁, e₂} := Set.ext fun e => solutions e
  refine ⟨⟨0, 1, e₁, e₂, hset, ?_, d0, d1, d2, d3⟩, lastFour_unique, ?_, iso, ?_⟩
  · rw [hset]
    have h01 := ne_of_digits d0 d1 (by norm_num)
    have h02 := ne_of_digits d0 d2 (by norm_num)
    have h03 := ne_of_digits d0 d3 (by norm_num)
    have h12 := ne_of_digits d1 d2 (by norm_num)
    have h13 := ne_of_digits d1 d3 (by norm_num)
    have h23 := ne_of_digits d2 d3 (by norm_num)
    rw [Set.ncard_insert_of_notMem (by simp [h01, h02, h03]),
      Set.ncard_insert_of_notMem (by simp [h12, h13]), Set.ncard_pair h23]
  · -- Step 4: `e (1 - e) = e - e² = 0`.
    intro hdom
    have h : e₁ * (1 - e₁) = 0 := by
      have := (solutions e₁).2 (Or.inr (Or.inr (Or.inl rfl)))
      linear_combination -this
    rcases mul_eq_zero.1 h with h | h
    · exact ne_of_digits d2 d0 (by norm_num) h
    · exact ne_of_digits d3 d0 (by norm_num) (e₂_eq.trans h)
  · intro x n m hx
    obtain ⟨y, hy, rfl⟩ := exists_elt x
    have h := val_eq_iff.1 hx
    exact ⟨val_eq_iff.2 ((pow_dvd_pow_of_dvd (by norm_num) n).trans h),
      val_eq_iff.2 ((pow_dvd_pow_of_dvd (by norm_num) n).trans h)⟩

end Arche.Lessons.Completion.Ten
