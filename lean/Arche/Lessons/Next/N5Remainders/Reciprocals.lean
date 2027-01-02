import Arche.Lessons.Modular.PowerSums

/-! The numerator of `1 + 1/2^k + ⋯ + 1/(p-1)^k` modulo `p ^ 2`, for odd `k`. -/

namespace Arche.Lessons.Next.N5Remainders.Reciprocals
open Finset

/-- The congruence of fractions modulo `p ^ e`: the difference is `p ^ e` times a fraction whose
denominator `p` does not divide. -/
def Cong (p e : ℕ) (u v : ℚ) : Prop :=
  ∃ a b : ℤ, ¬ (p : ℤ) ∣ b ∧ u - v = p ^ e * (a / b)

section Rules
variable {p : ℕ} [hp : Fact p.Prime] {e : ℕ} {u v w u' v' : ℚ}

lemma prime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out

omit hp in
lemma cast_ne {b : ℤ} (h : ¬ (p : ℤ) ∣ b) : (b : ℚ) ≠ 0 := by
  rintro h0
  exact h (by rw [Int.cast_eq_zero.mp h0]; exact dvd_zero _)

lemma one_not : ¬ (p : ℤ) ∣ 1 := prime_int.not_dvd_one

lemma Cong.refl (u : ℚ) : Cong p e u u := ⟨0, 1, one_not, by simp⟩

omit hp in
lemma Cong.symm (h : Cong p e u v) : Cong p e v u := by
  obtain ⟨a, b, hb, h⟩ := h
  exact ⟨-a, b, hb, by push_cast; linear_combination -h⟩

lemma Cong.add (h : Cong p e u v) (h' : Cong p e u' v') : Cong p e (u + u') (v + v') := by
  obtain ⟨a, b, hb, h⟩ := h
  obtain ⟨a', b', hb', h'⟩ := h'
  have := cast_ne hb
  have := cast_ne hb'
  refine ⟨a * b' + a' * b, b * b', prime_int.not_dvd_mul hb hb', ?_⟩
  rw [show u + u' - (v + v') = (u - v) + (u' - v') by ring, h, h']
  push_cast
  field_simp

lemma Cong.trans (h : Cong p e u v) (h' : Cong p e v w) : Cong p e u w := by
  obtain ⟨a, b, hb, h1⟩ := h.add h'
  exact ⟨a, b, hb, by linear_combination h1⟩

/-- A congruence may be multiplied by a fraction whose denominator `p` does not divide. -/
lemma Cong.mul (h : Cong p e u v) {c d : ℤ} (hd : ¬ (p : ℤ) ∣ d) :
    Cong p e (c / d * u) (c / d * v) := by
  obtain ⟨a, b, hb, h⟩ := h
  have := cast_ne hb
  have := cast_ne hd
  refine ⟨c * a, d * b, prime_int.not_dvd_mul hd hb, ?_⟩
  rw [← mul_sub, h]
  push_cast
  field_simp

omit hp in
/-- The factor `p` raises the modulus from `p ^ e` to `p ^ (e + 1)`. -/
lemma Cong.lift (h : Cong p e u v) : Cong p (e + 1) (p * u) (p * v) := by
  obtain ⟨a, b, hb, h⟩ := h
  exact ⟨a, b, hb, by rw [← mul_sub, h]; ring⟩

lemma Cong.sum {ι : Type*} (s : Finset ι) {f g : ι → ℚ} (h : ∀ i ∈ s, Cong p e (f i) (g i)) :
    Cong p e (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Cong.refl _
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

/-- For a fraction in lowest terms the congruence with `0` is divisibility of the numerator. -/
lemma cong_zero {N D : ℤ} (hD : D ≠ 0) (hc : IsCoprime N D) (he : e ≠ 0) :
    Cong p e (N / D) 0 ↔ (p : ℤ) ^ e ∣ N := by
  have hD' : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD
  constructor
  · rintro ⟨a, b, hb, h⟩
    have := cast_ne hb
    rw [sub_zero] at h
    field_simp at h
    have h1 : N * b = p ^ e * (a * D) := by
      have : ((N * b : ℤ) : ℚ) = ((p ^ e * (a * D) : ℤ) : ℚ) := by push_cast; linarith
      exact_mod_cast this
    have cop : IsCoprime ((p : ℤ) ^ e) b := ((prime_int.coprime_iff_not_dvd).mpr hb).pow_left
    exact cop.dvd_of_dvd_mul_right ⟨_, h1⟩
  · rintro ⟨c, rfl⟩
    refine ⟨c, D, fun h => ?_, by push_cast; ring⟩
    exact prime_int.not_isUnit (hc.isUnit_of_dvd' ((dvd_pow_self _ he).mul_right c) h)

lemma cong_int {t : ℤ} (he : e ≠ 0) : Cong p e t 0 ↔ (p : ℤ) ^ e ∣ t := by
  simpa using cong_zero (p := p) (N := t) one_ne_zero isCoprime_one_right he

end Rules

section Proof
variable {p : ℕ} [hp : Fact p.Prime] {k : ℕ}

omit hp in
/-- Step 1, from the binomial theorem. -/
lemma step1 (hk : Odd k) (j : ℤ) :
    ∃ c : ℤ, j ^ k + (p - j) ^ k = k * p * j ^ (k - 1) + p ^ 2 * c := by
  obtain ⟨c, hc⟩ := add_pow_expansion (-j) (p : ℤ) k
  refine ⟨c, ?_⟩
  rw [show (p : ℤ) - j = -j + p by ring, hc, hk.neg_pow, (Nat.Odd.sub_odd hk odd_one).neg_pow]
  ring

/-- Step 2: two opposite reciprocals. -/
lemma step2 (hk : Odd k) {j : ℤ} (hj : ¬ (p : ℤ) ∣ j) :
    Cong p 2 (1 / (j : ℚ) ^ k + 1 / ((p : ℚ) - j) ^ k) (-(k * p) * (1 / (j : ℚ) ^ (k + 1))) := by
  have hj' : ¬ (p : ℤ) ∣ p - j := fun h => hj ((dvd_sub_right dvd_rfl).mp h)
  have q1 : (j : ℚ) ≠ 0 := cast_ne hj
  have q2 : (p : ℚ) - j ≠ 0 := by simpa using cast_ne hj'
  have hA := fun n => mt (prime_int (p := p)).dvd_of_dvd_pow (a := (p : ℤ) ∣ j ^ n) hj
  have hB := mt (prime_int (p := p)).dvd_of_dvd_pow (a := (p : ℤ) ∣ (p - j) ^ k) hj'
  obtain ⟨c, hc⟩ := step1 (p := p) hk j
  have hq : (j : ℚ) ^ k + ((p : ℚ) - j) ^ k = k * p * (j : ℚ) ^ (k - 1) + p ^ 2 * c := by
    exact_mod_cast hc
  have hjk : (j : ℚ) ^ k = j ^ (k - 1) * j := by
    rw [← pow_succ, Nat.sub_add_cancel hk.pos]
  -- the left side is the number of step 1 divided by `j ^ k (p - j) ^ k`
  have first : Cong p 2 (1 / (j : ℚ) ^ k + 1 / ((p : ℚ) - j) ^ k)
      (p * (k * (j : ℚ) ^ (k - 1) / (j ^ k * ((p : ℚ) - j) ^ k))) := by
    refine ⟨c, j ^ k * (p - j) ^ k, prime_int.not_dvd_mul (hA k) hB, ?_⟩
    push_cast
    have e1 : 1 / (j : ℚ) ^ k + 1 / ((p : ℚ) - j) ^ k =
        (j ^ k + ((p : ℚ) - j) ^ k) / (j ^ k * ((p : ℚ) - j) ^ k) := by
      field_simp
      ring
    rw [e1, hq]
    ring
  -- the second factor matters only modulo `p`
  have second : Cong p 1 (k * (j : ℚ) ^ (k - 1) / (j ^ k * ((p : ℚ) - j) ^ k))
      (-(k / (j : ℚ) ^ (k + 1))) := by
    refine ⟨k * (k * j ^ (k - 1) + p * c), (p - j) ^ k * j ^ (k + 1),
      prime_int.not_dvd_mul hB (hA _), ?_⟩
    push_cast
    have e2 : k * (j : ℚ) ^ (k - 1) / (j ^ k * ((p : ℚ) - j) ^ k) - -(k / (j : ℚ) ^ (k + 1)) =
        k * (j ^ k + ((p : ℚ) - j) ^ k) / (((p : ℚ) - j) ^ k * j ^ (k + 1)) := by
      rw [pow_succ, hjk]
      field_simp
      ring
    rw [e2, hq]
    ring
  have := first.trans second.lift
  convert this using 1
  ring

/-- The sum of the reciprocal powers. -/
def S (p k : ℕ) : ℚ := ∑ j ∈ Icc 1 (p - 1), 1 / (j : ℚ) ^ k

omit hp in
lemma not_dvd_of_mem {j : ℕ} (hj : j ∈ Icc 1 (p - 1)) : ¬ (p : ℤ) ∣ (j : ℤ) := by
  rw [mem_Icc] at hj
  rw [Int.natCast_dvd_natCast]
  intro h
  have := Nat.le_of_dvd (by omega) h
  omega

/-- Step 3: add step 2 over all `j`. -/
lemma step3 (hk : Odd k) : Cong p 2 (2 * S p k) (-(k * p) * S p (k + 1)) := by
  have flip : S p k = ∑ j ∈ Icc 1 (p - 1), 1 / ((p : ℚ) - j) ^ k := by
    refine sum_nbij' (p - ·) (p - ·) ?_ ?_ ?_ ?_ ?_ <;> intro j hj <;> rw [mem_Icc] at hj
    · rw [mem_Icc]; omega
    · rw [mem_Icc]; omega
    · omega
    · omega
    · rw [Nat.cast_sub (by omega)]; simp
  have : 2 * S p k = ∑ j ∈ Icc 1 (p - 1), (1 / (j : ℚ) ^ k + 1 / ((p : ℚ) - j) ^ k) := by
    rw [sum_add_distrib, ← flip, ← S, two_mul]
  rw [this, S, mul_sum]
  refine Cong.sum _ fun j hj => ?_
  simpa using step2 hk (not_dvd_of_mem hj)

/-- When `j` runs from `1` to `p - 1`, its class runs through the nonzero classes. -/
lemma over_classes (g : ZMod p → ZMod p) :
    ∑ j ∈ Icc 1 (p - 1), g (j : ZMod p) = ∑ x ∈ univ.erase (0 : ZMod p), g x := by
  have := hp.out.two_le
  refine sum_nbij' (fun j => (j : ZMod p)) ZMod.val ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    rw [mem_erase]
    refine ⟨fun h => not_dvd_of_mem hj ?_, mem_univ _⟩
    exact Int.natCast_dvd_natCast.mpr ((ZMod.natCast_eq_zero_iff _ _).mp h)
  · intro x hx
    have h1 := ZMod.val_lt x
    have h2 : x.val ≠ 0 := (ZMod.val_ne_zero x).mpr (ne_of_mem_erase hx)
    rw [mem_Icc]; omega
  · intro j hj
    rw [mem_Icc] at hj
    exact ZMod.val_cast_of_lt (by omega)
  · intro x _
    exact ZMod.natCast_zmod_val x

/-- Step 4: the sum of the `1 / j ^ n` is congruent to an integer `t`, the sum of the `n`-th powers
of the inverses, and `t` is `-1` or `0` modulo `p`. -/
lemma step4 {n : ℕ} (hn : 1 ≤ n) :
    ∃ t : ℤ, Cong p 1 (S p n) t ∧ (t : ZMod p) = if p - 1 ∣ n then -1 else 0 := by
  let i (j : ℕ) : ℤ := ((j : ZMod p)⁻¹).val
  refine ⟨∑ j ∈ Icc 1 (p - 1), i j ^ n, ?_, ?_⟩
  · push_cast
    refine Cong.sum _ fun j hj => ?_
    have hj1 := not_dvd_of_mem hj
    have q1 : (j : ℚ) ≠ 0 := by simpa using cast_ne hj1
    have hj0 : (j : ZMod p) ≠ 0 := fun h => hj1
      (Int.natCast_dvd_natCast.mpr ((ZMod.natCast_eq_zero_iff _ _).mp h))
    have h1 : (p : ℤ) ∣ 1 - (i j * j) ^ n := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [i, inv_mul_cancel₀ hj0]
    obtain ⟨a, ha⟩ := h1
    refine ⟨a, j ^ n, mt prime_int.dvd_of_dvd_pow hj1, ?_⟩
    have ha' : 1 - ((i j : ℚ) * j) ^ n = p * a := by exact_mod_cast ha
    push_cast
    rw [pow_one, ← mul_div_assoc, ← ha', mul_pow]
    field_simp
  · have h1 : ((∑ j ∈ Icc 1 (p - 1), i j ^ n : ℤ) : ZMod p) =
        ∑ j ∈ Icc 1 (p - 1), ((j : ZMod p)⁻¹) ^ n := by simp [i]
    rw [h1, over_classes fun x => x⁻¹ ^ n]
    -- the inverse runs through all nonzero classes
    have h2 : ∑ x ∈ univ.erase (0 : ZMod p), x⁻¹ ^ n = ∑ x ∈ univ.erase (0 : ZMod p), x ^ n :=
      sum_nbij' (·⁻¹) (·⁻¹) (by simp) (by simp) (by simp) (by simp) (by simp)
    have h3 := Arche.Lessons.Modular.PowerSums.powerSum (ZMod p) n
    rw [← add_sum_erase _ _ (mem_univ (0 : ZMod p)), zero_pow (by omega), zero_add,
      ZMod.card] at h3
    rw [h2, h3]
    simp [show 0 < n by omega]

/-- Step 5. -/
lemma step5 (h2 : p ≠ 2) (hk : Odd k) {N D : ℕ} (hD : 0 < D) (hc : N.Coprime D)
    (h : S p k = N / D) :
    p ∣ N ∧ (p ^ 2 ∣ N ↔ ¬ p - 1 ∣ k + 1 ∨ p ∣ k) := by
  obtain ⟨t, ht, ht'⟩ := step4 (p := p) (n := k + 1) (by omega)
  have main : Cong p 2 (2 * S p k) ((-(k * t) * p : ℤ) : ℚ) := by
    have := (ht.mul (c := -k) (d := 1) one_not).lift
    refine (step3 hk).trans ?_
    convert this using 1 <;> push_cast <;> ring
  have odd2 : ¬ (p : ℤ) ∣ 2 := by
    intro h
    have : p ∣ 2 := by exact_mod_cast h
    exact h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp this)
  -- since `p` is odd, `S` can take the place of `2 S`
  have replace (e : ℕ) (he : e ≠ 0) : Cong p e (2 * S p k) 0 ↔ p ^ e ∣ N := by
    have h1 : Cong p e (2 * S p k) 0 ↔ Cong p e (S p k) 0 := by
      constructor
      · intro h
        have := h.mul (c := 1) odd2
        convert this using 1 <;> push_cast <;> ring
      · intro h
        have := h.mul (c := 2) one_not
        convert this using 1 <;> push_cast <;> ring
    have h3 := cong_zero (p := p) (e := e) (N := N) (D := D) (by exact_mod_cast hD.ne')
      (Nat.isCoprime_iff_coprime.mpr hc) he
    rw [h1, h]
    push_cast at h3
    rw [h3]
    exact_mod_cast Iff.rfl
  have weaken {u v : ℚ} (h : Cong p 2 u v) : Cong p 1 u v := by
    obtain ⟨a, b, hb, h⟩ := h
    exact ⟨p * a, b, hb, by rw [h]; push_cast; ring⟩
  constructor
  · rw [← pow_one p, ← replace 1 one_ne_zero]
    refine (weaken main).trans ((cong_int one_ne_zero).mpr ?_)
    rw [pow_one]; exact dvd_mul_left _ _
  · rw [← replace 2 two_ne_zero]
    have h4 : Cong p 2 (2 * S p k) 0 ↔ (p : ℤ) ^ 2 ∣ -(k * t) * p := by
      rw [← cong_int two_ne_zero]
      exact ⟨main.symm.trans, main.trans⟩
    have h5 : (p : ℤ) ∣ t ↔ ¬ p - 1 ∣ k + 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ht']
      split_ifs with h <;> simp [h]
    rw [h4, pow_two, mul_dvd_mul_iff_right prime_int.ne_zero, dvd_neg, prime_int.dvd_mul, h5,
      Int.natCast_dvd_natCast, or_comm]

end Proof

/-- Certifies `nt.remainders.negative-powers.proof`, with the examples of the statement. -/
theorem negativePowers :
    (∀ p k : ℕ, p.Prime → p ≠ 2 → Odd k → ∀ N D : ℕ, 0 < N → 0 < D → N.Coprime D →
      ∑ j ∈ Icc 1 (p - 1), 1 / (j : ℚ) ^ k = (N : ℚ) / D →
      p ∣ N ∧ (p ^ 2 ∣ N ↔ ¬ p - 1 ∣ k + 1 ∨ p ∣ k)) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → (p - 1 ∣ 1 + 1 ↔ p = 3)) ∧
    (∀ p : ℕ, p.Prime → 5 ≤ p → ∀ N D : ℕ, 0 < N → 0 < D → N.Coprime D →
      ∑ j ∈ Icc 1 (p - 1), 1 / (j : ℚ) ^ 1 = (N : ℚ) / D → p ^ 2 ∣ N) ∧
    (S 5 1 = 25 / 12 ∧ Nat.Coprime 25 12 ∧ 5 ^ 2 ∣ 25) ∧
    (S 7 1 = 49 / 20 ∧ Nat.Coprime 49 20 ∧ 7 ^ 2 ∣ 49) ∧
    (S 11 1 = 7381 / 2520 ∧ Nat.Coprime 7381 2520 ∧ 11 ^ 2 ∣ 7381) ∧
    S 3 1 = 3 / 2 ∧
    (5 - 1 ∣ 3 + 1 ∧ S 5 3 = 2035 / 1728 ∧ Nat.Coprime 2035 1728 ∧ 2035 = 5 * 11 * 37 ∧
      Nat.Prime 11 ∧ Nat.Prime 37 ∧ ¬ 5 ^ 2 ∣ 2035) := by
  have main : ∀ p k : ℕ, p.Prime → p ≠ 2 → Odd k → ∀ N D : ℕ, 0 < N → 0 < D → N.Coprime D →
      ∑ j ∈ Icc 1 (p - 1), 1 / (j : ℚ) ^ k = (N : ℚ) / D →
      p ∣ N ∧ (p ^ 2 ∣ N ↔ ¬ p - 1 ∣ k + 1 ∨ p ∣ k) := by
    intro p k hp h2 hk N D _ hD hc h
    have := Fact.mk hp
    exact step5 h2 hk hD hc h
  have three (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) : p - 1 ∣ 1 + 1 ↔ p = 3 := by
    have := hp.two_le
    constructor
    · intro h
      have := Nat.le_of_dvd (by norm_num) h
      omega
    · rintro rfl; norm_num
  refine ⟨main, three, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp h5 N D hN hD hc h
    refine (main p 1 hp (by omega) odd_one N D hN hD hc h).2.mpr (Or.inl ?_)
    rw [three p hp (by omega)]
    omega
  all_goals norm_num [S, sum_Icc_succ_top]

end Arche.Lessons.Next.N5Remainders.Reciprocals
