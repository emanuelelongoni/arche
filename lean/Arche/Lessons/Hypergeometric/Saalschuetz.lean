import Arche.Lessons.Hypergeometric.SharedB

namespace Arche.Lessons.Hypergeometric.Saalschuetz
open Finset SharedB

section Ring
variable {R : Type*} [CommRing R]

/-- The term `T(m,k)`, with `e = c-a-b`. It is `0` for `k > m`. -/
def T (a b c : R) (m k : ℕ) : R :=
  m.choose k * rise a k * rise b k * rise (c+k) (m-k) * rise (c-a-b) (m-k)

private lemma outside (a b c : R) {m k : ℕ} (h : m < k) : T a b c m k = 0 := by
  simp [T, Nat.choose_eq_zero_of_lt h]

/-- Step 1 for `k = 0`, where the last term is absent. -/
private lemma ruleZero (a b c : R) (m : ℕ) :
    T a b c (m+1) 0 = ((c-a+m)*(c-b+m) - (a+(0:ℕ))*(b+(0:ℕ))) * T a b c m 0 := by
  simp only [T, Nat.sub_zero, rise_succ, Nat.choose_zero_right]
  push_cast; simp only [rise_zero]; ring

/-- Step 1 for the place `k+1`, `0 ≤ k ≤ m`. -/
private lemma rule (a b c : R) {m k : ℕ} (h : k ≤ m) :
    T a b c (m+1) (k+1) =
      ((c-a+m)*(c-b+m) - (a+(k+1:ℕ))*(b+(k+1:ℕ))) * T a b c m (k+1) +
        (a+k)*(b+k) * T a b c m k := by
  rcases h.eq_or_lt with rfl | h
  · -- both sides are (a)_{m+1} (b)_{m+1}
    rw [outside a b c (Nat.lt_succ_self k)]
    simp only [T, Nat.choose_self, Nat.sub_self, rise_zero, rise_succ]
    ring
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt h
  let E := rise a (k+1) * rise b (k+1) * rise (c+(k+1:ℕ)) j * rise (c-a-b) j
  -- the bracket factors
  have bracket : (c-a+(k+j+1:ℕ))*(c-b+(k+j+1:ℕ)) - (a+(k+1:ℕ))*(b+(k+1:ℕ)) =
      (c+(k+j+1:ℕ)+(k+1:ℕ)) * (c-a-b+j) := by push_cast; ring
  have next : T a b c (k+j+1+1) (k+1) =
      (k+j+1+1).choose (k+1) * (c+(k+j+1:ℕ)) * (c-a-b+j) * E := by
    simp only [T, E]
    rw [show k+j+1+1-(k+1) = j+1 by omega, rise_succ (c+_), rise_succ (c-a-b)]
    push_cast; ring
  have same : T a b c (k+j+1) (k+1) = (k+j+1).choose (k+1) * E := by
    simp only [T, E]
    rw [show k+j+1-(k+1) = j by omega]; ring
  have before : (a+k)*(b+k) * T a b c (k+j+1) k =
      (k+j+1).choose k * (c+k) * (c-a-b+j) * E := by
    simp only [T, E]
    rw [show k+j+1-k = j+1 by omega, rise_succ' (c+_), rise_succ (c-a-b), rise_succ a,
      rise_succ b, show c+(k:R)+1 = c+(k+1:ℕ) by push_cast; ring]
    ring
  have pascal : ((k+j+1+1).choose (k+1) : R) = (k+j+1).choose k + (k+j+1).choose (k+1) := by
    rw [Nat.choose_succ_succ' (k+j+1) k, Nat.cast_add]
  have exchange : ((k+j+1).choose (k+1) : R) * (k+1) = (k+j+1).choose k * (j+1) := by
    have := Nat.choose_succ_right_eq (k+j+1) k
    rw [show k+j+1-k = j+1 by omega] at this
    simpa using congrArg (Nat.cast : ℕ → R) this
  rw [next, same, before, bracket, pascal]
  push_cast
  linear_combination -(c-a-b+j) * E * exchange

/-- Step 2. Sum the rule over all places. -/
private lemma recurrence (a b c : R) (m : ℕ) :
    ∑ k ∈ range (m+2), T a b c (m+1) k =
      (c-a+m)*(c-b+m) * ∑ k ∈ range (m+1), T a b c m k := by
  let u : ℕ → R := fun k => ((c-a+m)*(c-b+m) - (a+k)*(b+k)) * T a b c m k
  have whole : ∑ k ∈ range (m+1), u (k+1) + u 0 = ∑ k ∈ range (m+1), u k := by
    rw [← sum_range_succ', sum_range_succ]
    simp [u, outside a b c (Nat.lt_succ_self m)]
  rw [sum_range_succ', ruleZero,
    sum_congr rfl fun k hk => rule a b c (Nat.le_of_lt_succ (mem_range.mp hk)),
    sum_add_distrib, add_right_comm]
  change ∑ k ∈ range (m+1), u (k+1) + u 0 + _ = _
  rw [whole, ← sum_add_distrib, mul_sum]
  exact sum_congr rfl fun k _ => by simp only [u]; ring

/-- Step 2. Part (a). -/
lemma ringForm (a b c : R) (m : ℕ) :
    ∑ k ∈ range (m+1), T a b c m k = rise (c-a) m * rise (c-b) m := by
  induction m with
  | zero => simp [T]
  | succ m ih => rw [recurrence, ih, rise_succ, rise_succ]; ring

end Ring

/-- Step 3. Part (b), with the remark that no denominator is 0. -/
lemma quotientForm {K : Type*} [Field K] [CharZero K] (a b c : K) (m : ℕ)
    (hc : rise c m ≠ 0) (he : rise (c-a-b) m ≠ 0) :
    (∀ k ≤ m, rise c k * rise (1+a+b-c-m) k * k.factorial ≠ 0) ∧
    ∑ k ∈ range (m+1), rise a k * rise b k * rise (-(m:K)) k /
        (rise c k * rise (1+a+b-c-m) k * k.factorial) =
      rise (c-a) m * rise (c-b) m / (rise c m * rise (c-a-b) m) := by
  have fact (k : ℕ) : (k.factorial : K) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have splitC {k : ℕ} (hk : k ≤ m) := rise_split c hk
  have splitE {k : ℕ} (hk : k ≤ m) :
      rise (c-a-b) m = rise (c-a-b) (m-k) * rise (c-a-b+(m-k:ℕ)) k := by
    rw [← rise_add, Nat.sub_add_cancel hk]
  have reflect {k : ℕ} (hk : k ≤ m) :
      rise (1+a+b-c-m) k = (-1)^k * rise (c-a-b+(m-k:ℕ)) k := by
    rw [← rise_reflect, Nat.cast_sub hk]
    congr 1; ring
  have sign (k : ℕ) : ((-1:K)^k) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  constructor
  · intro k hk
    rw [splitC hk] at hc
    rw [splitE hk] at he
    rw [reflect hk]
    exact mul_ne_zero (mul_ne_zero (left_ne_zero_of_mul hc)
      (mul_ne_zero (sign k) (right_ne_zero_of_mul he))) (fact k)
  · rw [← ringForm, sum_div]
    apply sum_congr rfl
    intro k hk
    have hk := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [splitC hk] at hc ⊢
    rw [splitE hk] at he ⊢
    have h1 := left_ne_zero_of_mul hc
    have h2 := right_ne_zero_of_mul hc
    have h3 := left_ne_zero_of_mul he
    have h4 := right_ne_zero_of_mul he
    have h5 := fact k
    have h6 := sign k
    rw [reflect hk, rise_neg, T]
    field_simp

/-- comb.hypergeometric.saalschuetz.proof. Part (a) in every commutative ring and part (b)
in every field of characteristic 0; the last clause is the remark on the parameters. -/
theorem saalschuetz (m : ℕ) :
    (∀ {R : Type*} [CommRing R] (a b c : R),
      ∑ k ∈ range (m+1), m.choose k * rise a k * rise b k * rise (c+k) (m-k) *
        rise (c-a-b) (m-k) = rise (c-a) m * rise (c-b) m) ∧
    (∀ {K : Type*} [Field K] [CharZero K] (a b c : K),
      rise c m ≠ 0 → rise (c-a-b) m ≠ 0 →
      (∀ k ≤ m, rise c k * rise (1+a+b-c-m) k * k.factorial ≠ 0) ∧
      ∑ k ∈ range (m+1), rise a k * rise b k * rise (-(m:K)) k /
          (rise c k * rise (1+a+b-c-m) k * k.factorial) =
        rise (c-a) m * rise (c-b) m / (rise c m * rise (c-a-b) m) ∧
      c + (1+a+b-c-m) = a + b + -m + 1) :=
  ⟨fun a b c => ringForm a b c m, fun a b c hc he =>
    ⟨(quotientForm a b c m hc he).1, (quotientForm a b c m hc he).2, by ring⟩⟩

end Arche.Lessons.Hypergeometric.Saalschuetz
