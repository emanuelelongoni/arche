import Arche.Lessons.FiniteEquations.Diagonal

noncomputable section
open Finset
open scoped Classical
namespace Arche.Lessons.FiniteEquations.TwoPowers

variable {F : Type*} [Field F] [Fintype F]

local notation "q" => Fintype.card F

/-- The number of the solutions of `x^n + y^n = b`. -/
def N (F : Type*) [Field F] (n : ℕ) (b : F) : ℕ := Nat.card {z : F × F // z.1 ^ n + z.2 ^ n = b}

/-- `F^×` is cyclic, so the `n`-th powers and the `m`-th powers in it are the same for
`m = gcd(n, q - 1)`. -/
lemma powers {n : ℕ} (hn : 1 ≤ n) (t : F) :
    (∃ x, x ^ n = t) ↔ ∃ x, x ^ n.gcd (q - 1) = t := by
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨j, hj⟩ := Nat.gcd_dvd_left n (q - 1)
    exact ⟨x ^ j, by rw [← pow_mul, mul_comm j, ← hj]⟩
  · rintro ⟨x, rfl⟩
    by_cases hx : x = 0
    · have : 0 < n.gcd (q - 1) := Nat.gcd_pos_of_pos_left _ hn
      exact ⟨0, by rw [hx, zero_pow (by omega), zero_pow (by omega)]⟩
    · refine ⟨x ^ n.gcdA (q - 1), ?_⟩
      have e : x ^ (((n.gcd (q - 1) : ℕ) : ℤ)) = (x ^ n.gcdA (q - 1)) ^ (n : ℤ) := by
        rw [Nat.gcd_eq_gcd_ab, zpow_add₀ hx, zpow_mul x ((q - 1 : ℕ) : ℤ), zpow_natCast x (q - 1),
          FiniteField.pow_card_sub_one_eq_one x hx, one_zpow, mul_one, mul_comm, zpow_mul]
      exact_mod_cast e.symm

/-- The equations `x^n = t` and `x^m = t` have the same number of solutions, since both powers have the
same kernel and the same image in `F^×`. -/
lemma fibre {n : ℕ} (hn : 1 ≤ n) (t : F) :
    #{x : F | x ^ n = t} = #{x : F | x ^ n.gcd (q - 1) = t} := by
  have m0 : 0 < n.gcd (q - 1) := Nat.gcd_pos_of_pos_left _ hn
  by_cases ht : t = 0
  · subst ht
    congr 1; ext x; rw [mem_filter_univ, mem_filter_univ, pow_eq_zero_iff (by omega), pow_eq_zero_iff m0.ne']
  have kernel (u : F) : u ^ n = 1 ↔ u ^ n.gcd (q - 1) = 1 := by
    constructor
    · intro h
      have u0 : u ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at h; exact zero_ne_one h
      exact pow_gcd_eq_one.mpr ⟨h, FiniteField.pow_card_sub_one_eq_one u u0⟩
    · intro h
      obtain ⟨j, hj⟩ := Nat.gcd_dvd_left n (q - 1)
      rw [hj, pow_mul, h, one_pow]
  by_cases hx : ∃ x, x ^ n = t
  · obtain ⟨y, hy⟩ := (powers hn t).mp hx
    obtain ⟨x, hx⟩ := hx
    have x0 : x ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at hx; exact ht hx.symm
    have y0 : y ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at hy; exact ht hy.symm
    refine card_bij' (fun z _ => z / x * y) (fun z _ => z / y * x) ?_ ?_ ?_ ?_
    · intro z hz
      have hz := (mem_filter.mp hz).2
      have := (kernel (z / x)).mp (by rw [div_pow, hz, hx, div_self ht])
      simp [mul_pow, this, hy]
    · intro z hz
      have hz := (mem_filter.mp hz).2
      have := (kernel (z / y)).mpr (by rw [div_pow, hz, hy, div_self ht])
      simp [mul_pow, this, hx]
    · intro z _; field_simp
    · intro z _; field_simp
  · have hy : ¬ ∃ y, y ^ n.gcd (q - 1) = t := fun h => hx ((powers hn t).mpr h)
    push Not at hx hy
    rw [filter_false_of_mem fun x _ => hx x, filter_false_of_mem fun x _ => hy x]

/-- So the numbers of the solutions of `x^n + y^n = b` and `x^m + y^m = b` are equal. -/
lemma same {n : ℕ} (hn : 1 ≤ n) (b : F) : N F n b = N F (n.gcd (q - 1)) b := by
  have split (k : ℕ) : N F k b =
      ∑ t : F × F with t.1 + t.2 = b, #{x : F | x ^ k = t.1} * #{x : F | x ^ k = t.2} := by
    rw [N, Nat.card_eq_fintype_card, Fintype.card_subtype,
      card_eq_sum_card_fiberwise (f := fun z : F × F => (z.1 ^ k, z.2 ^ k))
      (t := {t : F × F | t.1 + t.2 = b}) (fun x hx => by simpa using hx)]
    refine sum_congr rfl fun t ht => ?_
    rw [← card_product]
    congr 1
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_product, Prod.ext_iff]
    exact ⟨fun h => h.2, fun h => ⟨by rw [h.1, h.2]; exact (mem_filter.mp ht).2, h⟩⟩
  rw [split, split]
  exact sum_congr rfl fun t _ => by rw [fibre hn, fibre hn]

/-- The number of the solutions of `x^m + y^m = b` is at least `q - (m - 1)²√q`. -/
lemma lower {m : ℕ} (hm : m ∣ q - 1) {b : F} (hb : b ≠ 0) :
    (q : ℝ) - ((m : ℝ) - 1) ^ 2 * √q ≤ N F m b := by
  have h := (Diagonal.diagonal F le_rfl (fun _ => m) (fun _ => hm) (fun _ => 1)
    (fun _ => one_ne_zero) b hb).2
  have e : N F m b = Nat.card {x : Fin 2 → F // ∑ i, (fun _ => (1 : F)) i * x i ^ m = b} :=
    Nat.card_congr ((finTwoArrowEquiv _).symm.subtypeEquiv fun z => by simp [Fin.sum_univ_two])
  rw [← e, Fin.prod_univ_two, ← sq] at h
  have r : (q : ℝ) ^ (((2 : ℕ) - 1 : ℝ) / 2) = √q := by
    rw [Real.sqrt_eq_rpow]; norm_num
  rw [r] at h
  have := (abs_le.mp h).1
  simp only [Nat.add_one_sub_one, pow_one] at this
  linarith

omit [Field F] in
/-- For `q > (n - 1)⁴` the main term `q` wins. -/
lemma wins {n : ℕ} (hq : (n - 1) ^ 4 < q) (hn : 1 ≤ n) : 0 < (q : ℝ) - ((n : ℝ) - 1) ^ 2 * √q := by
  have h : ((n : ℝ) - 1) ^ 4 < q := by
    have : (((n - 1) ^ 4 : ℕ) : ℝ) < q := by exact_mod_cast hq
    rwa [Nat.cast_pow, Nat.cast_sub hn, Nat.cast_one] at this
  have r : ((n : ℝ) - 1) ^ 2 < √q := Real.lt_sqrt_of_sq_lt (by rw [← pow_mul]; exact h)
  have s : (√(q : ℝ)) ^ 2 = q := Real.sq_sqrt (Nat.cast_nonneg _)
  have pos : 0 < √(q : ℝ) := (sq_nonneg _).trans_lt r
  nlinarith

/-- Step 2. The cubes modulo `7` are `0, 1, 6`. -/
lemma cubes : ∀ t : ZMod 7, (∃ x, x ^ 3 = t) ↔ t = 0 ∨ t = 1 ∨ t = 6 := by decide

/-- Step 2. The sums of two cubes modulo `7` are `0, 1, 2, 5, 6`. -/
lemma sums (b : ZMod 7) : (∃ x y, x ^ 3 + y ^ 3 = b) ↔ b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 5 ∨ b = 6 := by
  have : (∃ x y, x ^ 3 + y ^ 3 = b) ↔
      ∃ s t : ZMod 7, (s = 0 ∨ s = 1 ∨ s = 6) ∧ (t = 0 ∨ t = 1 ∨ t = 6) ∧ s + t = b := by
    simp only [← cubes]
    constructor
    · rintro ⟨x, y, h⟩; exact ⟨_, _, ⟨x, rfl⟩, ⟨y, rfl⟩, h⟩
    · rintro ⟨_, _, ⟨x, rfl⟩, ⟨y, rfl⟩, h⟩; exact ⟨x, y, h⟩
  rw [this]
  revert b
  decide

/-- x.nt.finite-equations.two-powers.solution. For `q > (n - 1)⁴` and `b ≠ 0` the number of the
solutions of `x^n + y^n = b` is at least `q - (n - 1)²√q > 0`, and every `b` is a sum of two `n`-th
powers. For `n = 3` and `q = 7` the numbers `3` and `4` are missing. -/
theorem twoPowers.{u} :
    (∀ (F : Type u) [Field F] [Fintype F] (n : ℕ), 1 ≤ n → (n - 1) ^ 4 < Fintype.card F →
      (∀ b : F, b ≠ 0 → (Fintype.card F : ℝ) - ((n : ℝ) - 1) ^ 2 * √(Fintype.card F) ≤ N F n b ∧
        0 < (Fintype.card F : ℝ) - ((n : ℝ) - 1) ^ 2 * √(Fintype.card F)) ∧
      ∀ b : F, ∃ x y, x ^ n + y ^ n = b) ∧
    (∀ b : ZMod 7, (∃ x y, x ^ 3 + y ^ 3 = b) ↔ b ≠ 3 ∧ b ≠ 4) ∧ 7 < (3 - 1) ^ 4 := by
  refine ⟨fun F _ _ n hn hq => ?_, fun b => ?_, by norm_num⟩
  · have count (b : F) (hb : b ≠ 0) :
        (Fintype.card F : ℝ) - ((n : ℝ) - 1) ^ 2 * √(Fintype.card F) ≤ N F n b := by
      rw [same hn]
      refine le_trans ?_ (lower (Nat.gcd_dvd_right n _) hb)
      have m1 : (1 : ℝ) ≤ (n.gcd (Fintype.card F - 1) : ℕ) := by
        exact_mod_cast Nat.gcd_pos_of_pos_left _ hn
      have mn : ((n.gcd (Fintype.card F - 1) : ℕ) : ℝ) ≤ n := by
        exact_mod_cast Nat.gcd_le_left _ hn
      have : ((n.gcd (Fintype.card F - 1) : ℕ) - 1 : ℝ) ^ 2 ≤ ((n : ℝ) - 1) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      have := mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg (Fintype.card F))
      linarith
    refine ⟨fun b hb => ⟨count b hb, wins hq hn⟩, fun b => ?_⟩
    by_cases hb : b = 0
    · exact ⟨0, 0, by rw [hb, zero_pow (by omega), add_zero]⟩
    · have pos : 0 < N F n b := by exact_mod_cast (wins hq hn).trans_le (count b hb)
      obtain ⟨⟨⟨x, y⟩, h⟩⟩ := (Nat.card_pos_iff.mp pos).1
      exact ⟨x, y, h⟩
  · rw [sums]; revert b; decide

end Arche.Lessons.FiniteEquations.TwoPowers
