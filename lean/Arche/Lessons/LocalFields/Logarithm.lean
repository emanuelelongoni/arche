import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Arche.Lessons.LocalFields.Basic

/-!
# The logarithm on the small units of a local field

What `nt.local-fields.units-mixed.proof` cites from `nt.padic-analysis.logarithm`. Let `v(p) = e` be
positive and `s (p - 1) > e`. For `v(u - 1) ≥ s` the number `lg v p u` is the limit of
`(u^{p^k} - 1) / p^k`. It is the sum of the series `∑ (-1)^n (u-1)^{n+1} / (n+1)` (`conv_series`), it is
additive (`lg_mul`), it satisfies `v(log u) = v(u - 1)` (`val_lg`), and it takes every value `y` with
`v(y) ≥ s` (`exists_lg`).
-/
namespace Arche.Lessons.LocalFields.Logarithm

open Basic

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)} {p e s : ℕ}

theorem val_nat (n : ℕ) : 0 ≤ v (n : K) := (n : 𝒪 v).2

open Classical in
/-- The logarithm, as the limit of `(u^{p^k} - 1) / p^k`. -/
noncomputable def lg (v : AddValuation K (WithTop ℤ)) (p : ℕ) (u : K) : K :=
  if h : ∃ y, Conv v (fun k => (u ^ p ^ k - 1) / (p : K) ^ k) y then h.choose else 0

section
variable (hp : p.Prime) (he : v (p : K) = ((e : ℤ) : WithTop ℤ)) (e0 : 0 < e)
  (hs : e < s * (p - 1))
include hp he

omit hp in
theorem val_div {k : ℕ} {m : ℤ} {x : K} (h : ((m + k * e : ℤ) : WithTop ℤ) ≤ v x) :
    ((m : ℤ) : WithTop ℤ) ≤ v (x / (p : K) ^ k) := by
  have hp0 : (p : K) ≠ 0 := ne_zero_of_eq v he
  by_cases hx : x = 0
  · simp [hx]
  rw [le_iff_ord v (div_ne_zero hx (pow_ne_zero k hp0)), ord_div v hx (pow_ne_zero k hp0),
    ord_pow v hp0, ord_eq v he]
  have := (le_iff_ord v hx).1 h
  omega

/-- `(1+x)^p = 1 + p x + r`, where all terms of `r` are small. -/
theorem pow_step {m : ℤ} (hm : 1 ≤ m) {x : K} (hx : (m : WithTop ℤ) ≤ v x) {t : ℤ}
    (h1 : t ≤ e + 2 * m) (h2 : t ≤ p * m) : (t : WithTop ℤ) ≤ v ((1 + x) ^ p - 1 - p * x) := by
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 2 := ⟨p - 2, by have := hp.two_le; omega⟩
  have e1 : (1 + x) ^ (r + 2) - 1 - ((r + 2 : ℕ) : K) * x =
      ∑ i ∈ Finset.range (r + 1), x ^ (i + 2) * ((r + 2).choose (i + 2) : K) := by
    rw [add_comm 1 x, add_pow, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [one_pow, mul_one, Nat.choose_zero_right, Nat.choose_one_right, zero_add, pow_zero,
      pow_one, Nat.cast_one, add_assoc, one_add_one_eq_two]
    ring
  rw [e1]
  refine v.map_le_sum fun i hi => ?_
  have h3 := coe_mul_le_pow v hx (i + 2)
  rcases Nat.lt_or_ge i r with h | h
  · obtain ⟨c, hc⟩ := hp.dvd_choose_self (k := i + 2) (by omega) (by omega)
    have h4 : ((e : ℤ) : WithTop ℤ) ≤ v ((r + 2).choose (i + 2) : K) := by
      rw [hc, Nat.cast_mul]
      simpa using coe_add_le v he.ge (val_nat (v := v) c)
    refine le_trans (WithTop.coe_le_coe.2 ?_) (coe_add_le v h3 h4)
    push_cast; nlinarith
  · obtain rfl : i = r := by have := Finset.mem_range.1 hi; omega
    refine le_trans (WithTop.coe_le_coe.2 ?_) (coe_add_le v h3 (val_nat (v := v) _))
    push_cast at h2 ⊢; linarith

include e0 hs

/-- `v(u^{p^k} - 1) ≥ m + k e` if `v(u - 1) ≥ m ≥ s`. -/
theorem pow_pow_near {m : ℤ} (hm : s ≤ m) {u : K} (hu : (m : WithTop ℤ) ≤ v (u - 1)) (k : ℕ) :
    ((m + k * e : ℤ) : WithTop ℤ) ≤ v (u ^ p ^ k - 1) := by
  have hs1 : 1 ≤ s := Nat.pos_of_ne_zero fun h => by simp [h] at hs
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
  have hs' : (e : ℤ) + 1 ≤ s * r := by exact_mod_cast hs
  induction k with
  | zero => simpa using hu
  | succ k ih =>
    have h0 : (0 : ℤ) ≤ k * e := by positivity
    have hr : (1 : ℤ) ≤ r := by have := hp.two_le; omega
    have h1 := pow_step hp he (m := m + k * e) (by omega) ih (t := m + k * e + e) (by nlinarith) (by
      push_cast; nlinarith)
    have h2 := coe_add_le v he.ge ih
    have h3 := v.map_le_add h1 (le_trans (WithTop.coe_le_coe.2 (by omega)) h2)
    rw [show u ^ (r + 1) ^ (k + 1) - 1 = ((1 + (u ^ (r + 1) ^ k - 1)) ^ (r + 1) - 1 -
      ((r + 1 : ℕ) : K) * (u ^ (r + 1) ^ k - 1)) + ((r + 1 : ℕ) : K) * (u ^ (r + 1) ^ k - 1) by
        rw [pow_succ (r + 1) k, pow_mul]; ring]
    refine le_trans (WithTop.coe_le_coe.2 ?_) h3
    push_cast; linarith

theorem diff {m : ℤ} (hm : s ≤ m) {u : K} (hu : (m : WithTop ℤ) ≤ v (u - 1)) (k : ℕ) :
    ((m + 1 + k : ℤ) : WithTop ℤ) ≤
      v ((u ^ p ^ (k + 1) - 1) / (p : K) ^ (k + 1) - (u ^ p ^ k - 1) / (p : K) ^ k) := by
  have hs1 : 1 ≤ s := Nat.pos_of_ne_zero fun h => by simp [h] at hs
  have hp0 : (p : K) ≠ 0 := ne_zero_of_eq v he
  rw [show (u ^ p ^ (k + 1) - 1) / (p : K) ^ (k + 1) - (u ^ p ^ k - 1) / (p : K) ^ k =
    ((1 + (u ^ p ^ k - 1)) ^ p - 1 - p * (u ^ p ^ k - 1)) / (p : K) ^ (k + 1) by
      rw [pow_succ p k, pow_mul, pow_succ (p : K) k]; field_simp; ring]
  apply val_div he
  obtain ⟨r, hr⟩ : ∃ r, p = r + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
  have hs' : (e : ℤ) + 1 ≤ s * r := by rw [hr] at hs; exact_mod_cast hs
  have hr1 : (1 : ℤ) ≤ r := by have := hp.two_le; omega
  have hk : (k : ℤ) ≤ k * e := by nlinarith
  have hk' : (k * e : ℤ) ≤ r * (k * e) := by nlinarith
  have hm' : (s * r : ℤ) ≤ m * r := by nlinarith
  apply pow_step hp he (m := m + k * e) (by omega) (pow_pow_near hp he e0 hs hm hu k)
  · push_cast; nlinarith
  · rw [hr]; push_cast; nlinarith

theorem lg_conv (hv : IsLocalField v) {u : K} (hu : ((s : ℤ) : WithTop ℤ) ≤ v (u - 1)) :
    Conv v (fun k => (u ^ p ^ k - 1) / (p : K) ^ k) (lg v p u) := by
  have h : ∃ y, Conv v (fun k => (u ^ p ^ k - 1) / (p : K) ^ k) y :=
    hv.complete _ (toInf_of_le fun k => le_trans (WithTop.coe_le_coe.2 (by omega))
      (diff hp he e0 hs le_rfl hu k))
  rw [lg, dite_eq_left h]; exact h.choose_spec

/-- `log u` is near `u - 1`. -/
theorem lg_near (hv : IsLocalField v) {m : ℤ} (hm : s ≤ m) {u : K}
    (hu : (m : WithTop ℤ) ≤ v (u - 1)) : ((m + 1 : ℤ) : WithTop ℤ) ≤ v (lg v p u - (u - 1)) := by
  have h := (lg_conv hp he e0 hs hv ((WithTop.coe_le_coe.2 hm).trans hu)).le_val_sub (m := m + 1)
    (N := 0) fun k _ => le_trans (WithTop.coe_le_coe.2 (by omega)) (diff hp he e0 hs hm hu k)
  simpa using h

/-- `v(log u) = v(u - 1)`. -/
theorem val_lg (hv : IsLocalField v) {u : K} (hu : ((s : ℤ) : WithTop ℤ) ≤ v (u - 1)) :
    v (lg v p u) = v (u - 1) := by
  by_cases h : u - 1 = 0
  · have h1 : lg v p u = 0 := eq_zero_of_forall v fun m => by
      have h2 := lg_near hp he e0 hs hv (m := max m s) (le_max_right _ _) (u := u) (by simp [h])
      rw [h, sub_zero] at h2
      exact le_trans (WithTop.coe_le_coe.2 (by omega)) h2
    rw [h1, h]
  · have h1 := lg_near hp he e0 hs hv ((le_iff_ord v h).1 hu) (coe_ord v h).le
    refine v.map_eq_of_lt_sub (lt_of_lt_of_le ?_ h1)
    rw [← coe_ord v h]; exact WithTop.coe_lt_coe.2 (by omega)

/-- `log (u w) = log u + log w`. -/
theorem lg_mul (hv : IsLocalField v) {u w : K} (hu : ((s : ℤ) : WithTop ℤ) ≤ v (u - 1))
    (hw : ((s : ℤ) : WithTop ℤ) ≤ v (w - 1)) : lg v p (u * w) = lg v p u + lg v p w := by
  have huw : ((s : ℤ) : WithTop ℤ) ≤ v (u * w - 1) := by
    rw [show u * w - 1 = (u - 1) * (w - 1) + ((u - 1) + (w - 1)) by ring]
    exact v.map_le_add (le_trans (WithTop.coe_le_coe.2 (by omega)) (coe_add_le v hu hw))
      (v.map_le_add hu hw)
  have h1 := (lg_conv hp he e0 hs hv huw).sub
    ((lg_conv hp he e0 hs hv hu).add (lg_conv hp he e0 hs hv hw))
  refine sub_eq_zero.1 (h1.eq_zero (toInf_of_le fun k => ?_))
  rw [show (((u * w) ^ p ^ k - 1) / (p : K) ^ k -
      ((u ^ p ^ k - 1) / (p : K) ^ k + (w ^ p ^ k - 1) / (p : K) ^ k)) =
      ((u ^ p ^ k - 1) * (w ^ p ^ k - 1)) / (p : K) ^ k by rw [mul_pow]; ring]
  apply val_div he
  refine le_trans (WithTop.coe_le_coe.2 ?_) (coe_add_le v (pow_pow_near hp he e0 hs le_rfl hu k)
    (pow_pow_near hp he e0 hs le_rfl hw k))
  have : (k : ℤ) ≤ k * e := by nlinarith
  omega

/-- The logarithm takes every value `y` with `v(y) ≥ s`. -/
theorem exists_lg (hv : IsLocalField v) {y : K} (hy : ((s : ℤ) : WithTop ℤ) ≤ v y) :
    ∃ u, ((s : ℤ) : WithTop ℤ) ≤ v (u - 1) ∧ lg v p u = y := by
  have hs1 : 1 ≤ s := Nat.pos_of_ne_zero fun h => by simp [h] at hs
  -- one correction
  have near {r : K} (hr : ((s : ℤ) : WithTop ℤ) ≤ v r) : v (1 + r) = 0 := by
    have h1 : v (1 : K) < v r := by
      rw [v.map_one]; exact pos_of_one_le (le_trans (WithTop.coe_le_coe.2 (by omega)) hr)
    rw [v.map_add_eq_of_lt_left h1, v.map_one]
  let S (j : ℕ) := {u : K // ((s : ℤ) : WithTop ℤ) ≤ v (u - 1) ∧
    ((s + j : ℤ) : WithTop ℤ) ≤ v (y - lg v p u)}
  have step (j : ℕ) (u : S j) : ∃ u' : S (j + 1), ((j : ℤ) : WithTop ℤ) ≤ v (u'.1 - u.1) := by
    obtain ⟨u, h1, h2⟩ := u
    set r := y - lg v p u
    have hr : ((s : ℤ) : WithTop ℤ) ≤ v r := le_trans (WithTop.coe_le_coe.2 (by omega)) h2
    have h3 : v u = 0 := by have := near h1; rwa [add_sub_cancel] at this
    have h4 : ((s + j : ℤ) : WithTop ℤ) ≤ v (u * (1 + r) - u) := by
      rw [show u * (1 + r) - u = u * r by ring, v.map_mul, h3, zero_add]; exact h2
    have h1r : ((s + j : ℤ) : WithTop ℤ) ≤ v (1 + r - 1) := by rwa [add_sub_cancel_left]
    refine ⟨⟨u * (1 + r), ?_, ?_⟩, le_trans (WithTop.coe_le_coe.2 (by omega)) h4⟩
    · have := v.map_le_add (le_trans (WithTop.coe_le_coe.2 (by omega)) h4) h1
      rwa [sub_add_sub_cancel] at this
    · rw [lg_mul hp he e0 hs hv h1 (by rwa [add_sub_cancel_left])]
      have h5 := lg_near hp he e0 hs hv (m := s + j) (by omega) h1r
      rw [show y - (lg v p u + lg v p (1 + r)) = -(lg v p (1 + r) - (1 + r - 1)) by
        simp only [r]; ring, v.map_neg]
      exact le_trans (WithTop.coe_le_coe.2 (by push_cast; omega)) h5
  choose nxt hnxt using step
  have hl1 : lg v p (1 : K) = 0 := by
    have := val_lg hp he e0 hs hv (u := 1) (by simp)
    rw [sub_self, v.map_zero] at this
    exact (v.top_iff).1 this
  let a (j : ℕ) : S j := Nat.rec ⟨1, by simp, by simpa [hl1] using hy⟩ nxt j
  obtain ⟨u, hu, -⟩ := hv.exists_limit (x := fun j => (a j).1) fun j => hnxt j (a j)
  have hu1 : ((s : ℤ) : WithTop ℤ) ≤ v (u - 1) :=
    (hu.sub (conv_const 1)).le_val (M := 0) fun j _ => (a j).2.1
  refine ⟨u, hu1, ?_⟩
  -- the logarithm is continuous
  have h0 {j : ℕ} : v (a j).1 = 0 := by have := near (a j).2.1; rwa [add_sub_cancel] at this
  have hlim : Conv v (fun j => lg v p (a j).1) (lg v p u) := by
    intro m
    obtain ⟨N, hN⟩ := hu (max m s)
    refine ⟨N, fun j hj => ?_⟩
    have ha : (a j).1 ≠ 0 := ne_zero_of_eq v (m := 0) h0
    have h6 : ((max m s : ℤ) : WithTop ℤ) ≤ v (u / (a j).1 - 1) := by
      rw [show u / (a j).1 - 1 = (u - (a j).1) * (a j).1⁻¹ by field_simp, v.map_mul,
        AddValuation.map_inv, h0]
      simpa using hN j hj
    have h7 : ((s : ℤ) : WithTop ℤ) ≤ v (u / (a j).1 - 1) :=
      le_trans (WithTop.coe_le_coe.2 (le_max_right _ _)) h6
    have h8 := lg_mul hp he e0 hs hv (a j).2.1 h7
    rw [mul_div_cancel₀ _ ha] at h8
    beta_reduce
    rw [h8, add_sub_cancel_left, val_lg hp he e0 hs hv h7]
    exact le_trans (WithTop.coe_le_coe.2 (le_max_left _ _)) h6
  exact hlim.unique (toInf_of_le fun j =>
    le_trans (WithTop.coe_le_coe.2 (by omega)) (a j).2.2)

omit e0 hs in
/-- `v(n) (p - 1) ≤ e (n - 1)` for `n ≥ 1`. -/
theorem val_nat_le {n : ℕ} (hn : 1 ≤ n) (hc : (n : K) ≠ 0) (hv : ∀ a : ℕ, ¬ p ∣ a → v (a : K) = 0) :
    ord v (n : K) * (p - 1) ≤ e * (n - 1) := by
  obtain ⟨t, a, ha, hna⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := n) (by omega) p hp.ne_one
  have ha0 : a ≠ 0 := by rintro rfl; exact ha (dvd_zero _)
  have hp0 : (p : K) ≠ 0 := ne_zero_of_eq v he
  have h1 : ord v (n : K) = t * e := by
    rw [hna, Nat.cast_mul, Nat.cast_pow] at hc ⊢
    rw [ord_mul v (pow_ne_zero t hp0) (right_ne_zero_of_mul hc), ord_pow v hp0, ord_eq v he,
      ord_eq v (m := 0) (hv a ha), add_zero]
  have h2 : (1 : ℤ) + t * (p - 1) ≤ p ^ t := by
    have := one_add_mul_le_pow (a := (p : ℤ) - 1) (by have := hp.two_le; omega) t
    simpa using this
  have h3 : (p : ℤ) ^ t ≤ n := by
    rw [hna]; push_cast
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast Nat.pos_of_ne_zero ha0)
  rw [h1]
  have h4 : (t : ℤ) * (p - 1) ≤ n - 1 := by linarith
  calc (t : ℤ) * e * (p - 1) = e * (t * (p - 1)) := by ring
    _ ≤ e * (n - 1) := mul_le_mul_of_nonneg_left h4 (by positivity)

/-- `log (1 + x) = ∑ (-1)^n x^{n+1} / (n+1)`. -/
theorem conv_series [CharZero K] (hv : IsLocalField v) (hint : ∀ a : ℕ, ¬ p ∣ a → v (a : K) = 0)
    {x : K} (hx : ((s : ℤ) : WithTop ℤ) ≤ v x) :
    Conv v (fun N => ∑ n ∈ Finset.range N, (-1) ^ n * x ^ (n + 1) / ((n + 1 : ℕ) : K))
      (lg v p (1 + x)) := by
  have hp0 : (p : K) ≠ 0 := ne_zero_of_eq v he
  have hp2 := hp.two_le
  -- the terms are small
  have small (n : ℕ) : ∀ m : ℤ, m * p ≤ n → (m : WithTop ℤ) ≤ v (x ^ (n + 1) / ((n + 1 : ℕ) : K)) := by
    intro m hm
    have hn0 : ((n + 1 : ℕ) : K) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    by_cases h : x = 0
    · simp [h]
    rw [le_iff_ord v (div_ne_zero (pow_ne_zero _ h) hn0), ord_div v (pow_ne_zero _ h) hn0, ord_pow v h]
    have h1 := (le_iff_ord v h).1 hx
    have h2 := val_nat_le hp he (n := n + 1) (by omega) hn0 hint
    have hs' : (e : ℤ) + 1 ≤ s * (p - 1) := by
      have : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
      rw [← this]; exact_mod_cast hs
    have hp1 : (0 : ℤ) < p - 1 := by omega
    push_cast at h2 ⊢
    by_contra! hlt
    have h3 : ((n + 1 : ℤ) * ord v x - ord v ((n : K) + 1)) * (p - 1) ≤ (m - 1) * (p - 1) :=
      mul_le_mul_of_nonneg_right (by omega) hp1.le
    have h4 : (n + 1 : ℤ) * (e + 1) ≤ (n + 1) * (ord v x * (p - 1)) :=
      mul_le_mul_of_nonneg_left (hs'.trans (mul_le_mul_of_nonneg_right h1 hp1.le)) (by positivity)
    have h5 : (m - 1) * (p - 1 : ℤ) = m * p - m - p + 1 := by ring
    rcases le_or_gt 0 m with h6 | h6
    · nlinarith
    · nlinarith
  -- the coefficients `C(p^k - 1, n)` tend to `(-1)^n`
  have coeff (n k : ℕ) (hk : n < p ^ k) : ((k * e - ord v (n.factorial : K) : ℤ) : WithTop ℤ) ≤
      v (((p ^ k - 1).choose n : K) - (-1) ^ n) := by
    have hf0 : (n.factorial : K) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have h1 : ∃ c : ℤ, ((p ^ k - 1).choose n * n.factorial : ℤ) = (-1) ^ n * n.factorial + p ^ k * c := by
      induction n with
      | zero => exact ⟨0, by simp⟩
      | succ n ih =>
        obtain ⟨c, hc⟩ := ih (by omega) (by exact_mod_cast n.factorial_ne_zero)
        have h2 := Nat.choose_succ_right_eq (p ^ k - 1) n
        have h3 : ((p ^ k - 1 - n : ℕ) : ℤ) = p ^ k - (n + 1) := by
          rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
        have h4 : (((p ^ k - 1).choose (n + 1) : ℤ)) * (n + 1) =
            (p ^ k - 1).choose n * (p ^ k - (n + 1)) := by rw [← h3]; exact_mod_cast h2
        refine ⟨(-1) ^ n * n.factorial + c * (p ^ k - (n + 1)), ?_⟩
        rw [Nat.factorial_succ]; push_cast
        linear_combination (n.factorial : ℤ) * h4 + (p ^ k - (n + 1) : ℤ) * hc
    obtain ⟨c, hc⟩ := h1
    have h2 : (((p ^ k - 1).choose n : K) - (-1) ^ n) = p ^ k * c / n.factorial := by
      have := congrArg (Int.cast : ℤ → K) hc
      push_cast at this
      field_simp; linear_combination this
    by_cases h0 : (c : K) = 0
    · rw [h2, h0]; simp
    rw [h2, le_iff_ord v (div_ne_zero (mul_ne_zero (pow_ne_zero k hp0) h0) hf0),
      ord_div v (mul_ne_zero (pow_ne_zero k hp0) h0) hf0, ord_mul v (pow_ne_zero k hp0) h0,
      ord_pow v hp0, ord_eq v he]
    have h3 := (le_iff_ord v (m := 0) h0).1 (c : 𝒪 v).2
    omega
  -- the approximations as sums
  have expand (k : ℕ) : ((1 + x) ^ p ^ k - 1) / (p : K) ^ k = ∑ n ∈ Finset.range (p ^ k),
      ((p ^ k - 1).choose n : K) * (x ^ (n + 1) / ((n + 1 : ℕ) : K)) := by
    rw [add_comm 1 x, add_pow, Finset.sum_range_succ']
    simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, add_sub_cancel_right]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hn0 : ((n + 1 : ℕ) : K) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    have h1 := Nat.add_one_mul_choose_eq (p ^ k - 1) n
    rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos)] at h1
    have h2 := congrArg (Nat.cast : ℕ → K) h1
    simp only [Nat.cast_mul, Nat.cast_pow] at h2
    field_simp
    linear_combination -x ^ (n + 1) * h2
  intro M
  have hx' : ((s : ℤ) : WithTop ℤ) ≤ v (1 + x - 1) := by rwa [add_sub_cancel_left]
  refine ⟨(max M 0 * p).toNat, fun N hN => ?_⟩
  have hNM : max M 0 * p ≤ N := by omega
  -- a large `k`
  obtain ⟨k1, hk1⟩ := lg_conv hp he e0 hs hv hx' M
  let B := ∑ n ∈ Finset.range N, (ord v (n.factorial : K)).toNat
  let k := max k1 (N + (B + M.toNat))
  have hkN : N ≤ p ^ k := ((le_max_right k1 _).trans' (by omega)).trans (Nat.lt_pow_self hp.one_lt).le
  have h1 := hk1 k (le_max_left _ _)
  beta_reduce at h1
  rw [expand, ← Finset.sum_range_add_sum_Ico _ hkN] at h1
  have h2 : (M : WithTop ℤ) ≤ v (∑ n ∈ Finset.Ico N (p ^ k),
      ((p ^ k - 1).choose n : K) * (x ^ (n + 1) / ((n + 1 : ℕ) : K))) := by
    refine v.map_le_sum fun n hn => ?_
    have h3 := small n (max M 0) (hNM.trans (by exact_mod_cast (Finset.mem_Ico.1 hn).1))
    refine le_trans (WithTop.coe_le_coe.2 ?_) (coe_add_le v (val_nat (v := v) _) h3)
    omega
  have h3 : (M : WithTop ℤ) ≤ v (∑ n ∈ Finset.range N, (((p ^ k - 1).choose n : K) - (-1) ^ n) *
      (x ^ (n + 1) / ((n + 1 : ℕ) : K))) := by
    refine v.map_le_sum fun n hn => ?_
    have h4 := coeff n k ((Finset.mem_range.1 hn).trans_le hkN)
    have h5 := small n 0 (by simp)
    refine le_trans (WithTop.coe_le_coe.2 ?_) (coe_add_le v h4 h5)
    have h6 : (ord v (n.factorial : K)).toNat ≤ B :=
      Finset.single_le_sum (f := fun n => (ord v (n.factorial : K)).toNat) (fun _ _ => Nat.zero_le _) hn
    have h7 : (k : ℤ) ≤ k * e := by nlinarith
    have h8 : N + (B + M.toNat) ≤ k := le_max_right _ _
    omega
  have h4 := v.map_le_add (v.map_le_add h1 h2) h3
  beta_reduce
  convert h4 using 2
  simp only [sub_mul, Finset.sum_sub_distrib, mul_div_assoc]
  ring

end

end Arche.Lessons.LocalFields.Logarithm
