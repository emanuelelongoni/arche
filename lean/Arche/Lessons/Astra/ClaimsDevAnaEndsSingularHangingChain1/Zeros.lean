import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaEndsSingularHangingChain1.Zeros
noncomputable section
open Set Finset
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

def term (k n : ℕ) (x : ℝ) := (-x)^n / ((n.factorial : ℝ) * (k+n).factorial)
def F (k : ℕ) (x : ℝ) := ∑' n, term k n x

lemma major (k n : ℕ) (x R : ℝ) (h : |x| ≤ R) :
    ‖term k n x‖ ≤ R^n / n.factorial := by
  rw [term, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_of_pos (by positivity : 0 < (n.factorial : ℝ) * (k+n).factorial)]
  exact div_le_div₀ (pow_nonneg ((abs_nonneg x).trans h) _)
    (pow_le_pow_left₀ (abs_nonneg x) h n) (by positivity)
    (le_mul_of_one_le_right (by positivity) (by exact_mod_cast Nat.factorial_pos (k+n)))

lemma summ (k : ℕ) (x : ℝ) : Summable fun n => term k n x :=
  .of_norm_bounded (Real.summable_pow_div_factorial |x|) fun n => major k n x _ le_rfl

lemma diff (k : ℕ) (x : ℝ) : HasDerivAt (F k) (-F (k+1) x) x := by
  let R := |x| + 1
  have hx : x ∈ Ioo (-R) R := abs_lt.mp (by unfold R; linarith)
  have d : ∀ n : ℕ, ∀ y : ℝ, y ∈ Ioo (-R) R →
      HasDerivAt (term k (n+1)) (-term (k+1) n y) y := by
    intro n y _
    unfold term
    convert (((hasDerivAt_id' y).neg.pow (n+1)).div_const
      (((n+1).factorial : ℝ) * (k+(n+1)).factorial)) using 1
    rw [Nat.factorial_succ, show k+(n+1) = k+1+n by omega]
    push_cast
    field_simp
    <;> ring
  have h := hasDerivAt_tsum_of_isPreconnected (Real.summable_pow_div_factorial R)
    isOpen_Ioo isPreconnected_Ioo d (fun n y hy => by
      rw [norm_neg]; exact major _ _ _ _ (abs_lt.mpr hy).le)
    hx ((summable_nat_add_iff 1).mpr (summ k x)) hx
  rw [tsum_neg] at h
  have eq : F k = fun y => 1 / (k.factorial : ℝ) + ∑' n, term k (n+1) y := by
    funext y
    rw [F, (summ k y).tsum_eq_zero_add]
    simp [term]
  rw [eq]
  exact h.const_add _

lemma cont (k : ℕ) : Continuous (F k) := continuous_iff_continuousAt.mpr
  fun x => (diff k x).continuousAt

lemma tail (k n : ℕ) {x : ℝ} (hx : |x| ≤ 35) (hn : 20 ≤ n ∨ 70 ≤ k) :
    |F k x - ∑ i ∈ range (n+1), term k i x| ≤ ‖term k n x‖ := by
  have ratio (j : ℕ) (hj : n ≤ j) : ‖term k (j+1) x‖ ≤ ‖term k j x‖ * (1/2) := by
    have w : |x| * 2 ≤ ((j:ℝ)+1) * (k+j+1 : ℝ) := by
      rcases hn with a|a
      · have b : (20:ℝ) ≤ j := by exact_mod_cast a.trans hj
        nlinarith [show 0 ≤ (k:ℝ) by positivity, show 0 ≤ (k:ℝ)*j by positivity]
      · have b : (70:ℝ) ≤ k := by exact_mod_cast a
        nlinarith [show 0 ≤ (j:ℝ) by positivity, show 0 ≤ (k:ℝ)*j by positivity]
    have e : term k (j+1) x = term k j x * (-x / (((j:ℝ)+1) * (k+j+1 : ℝ))) := by
      simp only [term, pow_succ, ← Nat.add_assoc, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one]
      field_simp
    rw [e, norm_mul]
    gcongr
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (by positivity : 0 < ((j:ℝ)+1)*(k+j+1:ℝ))]
    exact (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
  have b (i : ℕ) : ‖term k (i+n) x‖ ≤ ‖term k n x‖ * (1/2:ℝ)^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.succ_add, pow_succ, ← mul_assoc]
      exact (ratio _ (by omega)).trans (mul_le_mul_of_nonneg_right ih (by norm_num))
  rw [F, ← (summ k x).sum_add_tsum_nat_add (n+1), add_sub_cancel_left, ← Real.norm_eq_abs]
  have h := (hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_left (‖term k n x‖ / 2)
  refine (tsum_of_norm_bounded h ?_).trans (by norm_num)
  intro i
  rw [show i+(n+1) = (i+1)+n by omega]
  exact (b (i+1)).trans (by rw [pow_succ]; exact le_of_eq (by ring))

def num (k a b : ℕ) : ℕ → ℤ
  | 0 => 1
  | n+1 => ((n:ℤ)+1)*(k+n+1)*b*num k a b n + (-(a:ℤ))^(n+1)

def den (k b n : ℕ) : ℝ := (n.factorial : ℝ) * (k+n).factorial * (b:ℝ)^n

lemma evalSum (k a b n : ℕ) (hb : 0 < b) :
    (∑ i ∈ range (n+1), term k i (a / (b:ℝ))) * den k b n = num k a b n := by
  induction n with
  | zero => simp [term, den, num, Nat.factorial_ne_zero]
  | succ n ih =>
    have e : den k b (n+1) = den k b n * (((n:ℝ)+1)*(k+n+1)*b) := by
      simp only [den, ← Nat.add_assoc, Nat.factorial_succ, pow_succ]
      push_cast
      ring
    rw [sum_range_succ, add_mul, e, ← mul_assoc, ih, ← e, num]
    push_cast
    unfold term den
    rw [← neg_div, div_pow]
    field_simp

lemma signs (k a b : ℕ) (hb : 0 < b) (ha : a ≤ 35*b) :
    ((a:ℤ)^22 < num k a b 22 → 0 < F k (a / (b:ℝ))) ∧
    (num k a b 22 < -((a:ℤ)^22) → F k (a / (b:ℝ)) < 0) := by
  have e := evalSum k a b 22 hb
  have h := tail k 22 (x := a / (b:ℝ)) (by
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    exact_mod_cast ha) (.inl (by decide))
  have hd : 0 < den k b 22 := by unfold den; positivity
  have t : ‖term k 22 (a / (b:ℝ))‖ * den k b 22 = (a:ℝ)^22 := by
    rw [term, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (a:ℝ)/b),
      abs_of_pos (by positivity : 0 < ((22:ℕ).factorial:ℝ) * (k+22).factorial), div_pow]
    unfold den
    field_simp
  have l := mul_le_mul_of_nonneg_right (abs_le.mp h).1 hd.le
  have u := mul_le_mul_of_nonneg_right (abs_le.mp h).2 hd.le
  constructor
  · intro z
    have q : (a:ℝ)^22 < num k a b 22 := by exact_mod_cast z
    apply pos_of_mul_pos_left _ hd.le
    linarith
  · intro z
    have q : (num k a b 22:ℝ) < -(a:ℝ)^22 := by exact_mod_cast z
    apply neg_of_mul_neg_left _ hd.le
    linarith

lemma high : ∀ k, 8 ≤ k → k ≤ 70 → 0 < F k 35 := by
  have q : ∀ k : Fin 71, 8 ≤ k.val → (35:ℤ)^22 < num k.val 35 1 22 := by
    decide +kernel
  intro k hk h
  simpa using (signs k 35 1 (by decide) (by decide)).1 (q ⟨k,by omega⟩ hk)

lemma slope (k : ℕ) {a b : ℝ} (h : a < b) :
    ∃ c ∈ Ioo a b, F (k+1) c * (b-a) = F k a - F k b := by
  obtain ⟨c,hc,e⟩ := exists_hasDerivAt_eq_slope (F k) (fun x => -F (k+1) x)
    h (cont k).continuousOn (fun x _ => diff k x)
  refine ⟨c,hc,?_⟩
  have v := (eq_div_iff (sub_ne_zero.mpr h.ne')).mp e
  linarith

lemma positive (k : ℕ) (hk : 8 ≤ k) (h : k ≤ 70) (x : ℝ) (hx : x ∈ Ioo 0 35) :
    0 < F k x := by
  obtain ⟨c,hc,e⟩ := slope k hx.2
  have p : 0 ≤ F (k+1) c := by
    by_cases hh : k = 70
    · have q := (abs_le.mp (tail (k+1) 0 (x := c) (by
        rw [abs_of_pos (hx.1.trans hc.1)]; exact hc.2.le) (.inr (by omega)))).1
      rw [sum_range_one, Real.norm_eq_abs, abs_of_pos (by simp [term]; positivity)] at q
      linarith
    exact (positive (k+1) (by omega) (by omega) c ⟨hx.1.trans hc.1,hc.2⟩).le
  linarith [mul_nonneg p (sub_nonneg.mpr hx.2.le), high k hk h]
termination_by 70-k

