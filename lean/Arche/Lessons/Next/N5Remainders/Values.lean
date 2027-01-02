import Arche.Lessons.Modular.PowerSums

/-! The sum of all values of a polynomial over a finite field, and two uses of it. -/

namespace Arche.Lessons.Next.N5Remainders.Values
open Finset Polynomial
open Arche.Lessons.Modular.PowerSums (powerSum positiveExponent)

variable {F : Type*} [Field F] [Fintype F]

local notation "q" => Fintype.card F

/-- Step 1: add the power sums, each with its coefficient. The bound `N` may be any number from the
degree on, since the later coefficients are `0`. -/
lemma sum_values (f : F[X]) {N : ℕ} (hN : f.natDegree ≤ N) :
    ∑ x : F, f.eval x = -∑ j ∈ Icc 1 N, f.coeff (j * (q - 1)) := by
  have hq := positiveExponent F
  have hb : f.natDegree < N * (q - 1) + 1 := by nlinarith
  simp_rw [eval_eq_sum_range' hb]
  rw [sum_comm]
  simp_rw [← mul_sum, powerSum, mul_ite, mul_neg, mul_one, mul_zero]
  rw [← sum_filter, sum_neg_distrib, neg_inj]
  have hs : (range (N * (q - 1) + 1)).filter (fun k => 0 < k ∧ q - 1 ∣ k)
      = (Icc 1 N).image (· * (q - 1)) := by
    ext k
    simp only [mem_filter, mem_range, mem_image, mem_Icc]
    constructor
    · rintro ⟨h1, h2, j, rfl⟩
      refine ⟨j, ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at h2), ?_⟩, mul_comm _ _⟩
      exact Nat.le_of_mul_le_mul_right (by rw [mul_comm j]; omega) hq
    · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
      exact ⟨Nat.lt_succ_of_le (Nat.mul_le_mul_right _ h2), Nat.mul_pos h1 hq, dvd_mul_left _ _⟩
  rw [hs, sum_image fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hq h]

/-- Certifies `nt.remainders.value-sum.proof`. -/
theorem valueSum (f : F[X]) :
    (∀ N, f.natDegree ≤ N → ∑ x : F, f.eval x = -∑ j ∈ Icc 1 N, f.coeff (j * (q - 1))) ∧
    (f.natDegree < q - 1 → ∑ x : F, f.eval x = 0) ∧
    ∀ c : F, ((f.eval c ≠ 0 ∧ ∀ x, x ≠ c → f.eval x = 0) → q - 1 ≤ f.natDegree) ∧
      (1 - (X - C c) ^ (q - 1) : F[X]).eval c = 1 ∧
      ∀ x, x ≠ c → (1 - (X - C c) ^ (q - 1) : F[X]).eval x = 0 := by
  have small : f.natDegree < q - 1 → ∑ x : F, f.eval x = 0 := by
    intro h
    rw [sum_values f le_rfl, neg_eq_zero]
    refine sum_eq_zero fun j hj => coeff_eq_zero_of_natDegree_lt (h.trans_le ?_)
    exact Nat.le_mul_of_pos_left _ (mem_Icc.mp hj).1
  refine ⟨fun N hN => sum_values f hN, small, fun c => ⟨?_, ?_, ?_⟩⟩
  · rintro ⟨h1, h2⟩
    by_contra! h
    have hs := small h
    rw [sum_eq_single c (fun x _ hx => h2 x hx) (by simp)] at hs
    exact h1 hs
  · simp [zero_pow (positiveExponent F).ne']
  · intro x hx
    simp [FiniteField.pow_card_sub_one_eq_one _ (sub_ne_zero.mpr hx)]

/-- For a degree smaller than `2 (q - 1)` only one coefficient is left. -/
lemma one_coefficient (f : F[X]) (h : f.natDegree < 2 * (q - 1)) :
    ∑ x : F, f.eval x = -f.coeff (q - 1) := by
  rw [(valueSum f).1 (f.natDegree + 1) (Nat.le_succ _), neg_inj,
    sum_eq_single 1 _ (by simp), one_mul]
  intro j hj hj1
  have := (mem_Icc.mp hj).1
  exact coeff_eq_zero_of_natDegree_lt (h.trans_le (Nat.mul_le_mul_right _ (by omega)))

/-- The main part of `nt.remainders.no-permutation`. -/
lemma repeats (f : F[X]) (hd : 2 ≤ f.natDegree) (hdvd : f.natDegree ∣ q - 1) :
    ∃ x y : F, x ≠ y ∧ f.eval x = f.eval y := by
  have hq := positiveExponent F
  obtain ⟨m, hm⟩ := hdvd
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hm2 : m < q - 1 := by nlinarith
  -- Step 3, with the two steps inside
  by_contra! hn
  have inj : Function.Injective fun x : F => f.eval x := fun x y h =>
    by_contra fun hxy => hn x y hxy h
  have step1 : ∑ x : F, (f.eval x) ^ m = 0 := by
    rw [(Finite.injective_iff_bijective.mp inj).sum_comp (fun y : F => y ^ m), powerSum,
      ite_eq_right fun h => hm2.not_ge (Nat.le_of_dvd h.1 h.2)]
  have deg : (f ^ m).natDegree = q - 1 := by rw [natDegree_pow, hm, mul_comm]
  have step2 : ∑ x : F, (f.eval x) ^ m = -f.leadingCoeff ^ m := by
    have := one_coefficient (f ^ m) (by omega)
    simp only [eval_pow] at this
    rw [this, ← deg, coeff_natDegree, leadingCoeff_pow]
  have h0 : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hd)
  rw [step1, zero_eq_neg] at step2
  exact pow_ne_zero m h0 step2

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩

/-- Certifies `nt.remainders.no-permutation.proof`, with the examples of the statement. -/
theorem noPermutation :
    (∀ f : F[X], 2 ≤ f.natDegree → f.natDegree ∣ q - 1 →
      ∃ x y : F, x ≠ y ∧ f.eval x = f.eval y) ∧
    (∀ f : (ZMod 7)[X], f.natDegree = 3 → (univ.image fun x => f.eval x).card ≠ 7) ∧
    ((List.range 5).map (fun n => (X ^ 3 : (ZMod 5)[X]).eval (n : ZMod 5)) = [0, 1, 3, 2, 4] ∧ ¬ 3 ∣ 5 - 1) ∧
    ((X ^ 4 + 3 * X : (ZMod 7)[X]).natDegree = 4 ∧
      (List.range 7).map (fun n => (X ^ 4 + 3 * X : (ZMod 7)[X]).eval (n : ZMod 7))
        = [0, 4, 1, 6, 2, 3, 5] ∧
      ¬ 4 ∣ 7 - 1) := by
  refine ⟨repeats, ?_, ⟨?_, by norm_num⟩, ?_, ?_, by norm_num⟩
  · intro f hf hc
    obtain ⟨x, y, hxy, h⟩ := repeats f (by omega) (by rw [hf, ZMod.card]; norm_num)
    exact hxy (card_image_iff.mp (hc.trans (by simp [ZMod.card])) (mem_univ x) (mem_univ y) h)
  · simp only [eval_pow, eval_X]
    decide
  · have : (3 : (ZMod 7)[X]) = C 3 := rfl
    rw [this]
    compute_degree!
  · have (x : ZMod 7) : (3 : (ZMod 7)[X]).eval x = 3 := eval_ofNat 3 x
    simp only [eval_add, eval_mul, eval_pow, eval_X, this]
    decide

end Arche.Lessons.Next.N5Remainders.Values
