import Arche.Lessons.Next.C4Numeric.ManyRoundings
import Mathlib.Data.Matrix.Mul

/-!
# Solving a triangular system with rounding

The certificate of `lin.numeric.triangular.proof`. The places are `0, …, n - 1`, and `s i k` is the
value of `s` in row `i` after `k` subtractions.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.C4Numeric.Triangular

open Finset Arche.Lessons.Next.C4Numeric.Shared Arche.Lessons.Next.C4Numeric.ManyRoundings

variable {n : ℕ}

/-- `y` is calculated from the upper triangular `T` and `b` with the accuracy `u`:
`s := b_i`, then `s := s - t_ij y_j` for `j = i + 1, …, n - 1` in this order (each product and each
difference is rounded), then `y_i := s / t_ii`. -/
structure UpperSolve (u : ℝ) (T : Matrix (Fin n) (Fin n) ℝ) (b y : Fin n → ℝ)
    (s : Fin n → ℕ → ℝ) : Prop where
  start : ∀ i, s i 0 = b i
  step : ∀ i j : Fin n, i < j → ∃ p, Acc u (T i j * y j) p ∧
    Acc u (s i (j - i - 1) - p) (s i (j - i))
  finish : ∀ i : Fin n, Acc u (s i (n - 1 - i) / T i i) (y i)

/-- The same for a lower triangular `T`, with `j = 0, …, i - 1` in this order. -/
structure LowerSolve (u : ℝ) (T : Matrix (Fin n) (Fin n) ℝ) (b y : Fin n → ℝ)
    (s : Fin n → ℕ → ℝ) : Prop where
  start : ∀ i, s i 0 = b i
  step : ∀ i j : Fin n, j < i → ∃ p, Acc u (T i j * y j) p ∧ Acc u (s i j - p) (s i (j + 1))
  finish : ∀ i : Fin n, Acc u (s i i / T i i) (y i)

/-- Step 1 for one row with `m` subtractions, in whatever order the columns come: `c k` is the
exact product `t_{i j_k} y_{j_k}` and `d = t_ii`. -/
lemma row {u : ℝ} (hu1 : u < 1) (m : ℕ) (s c : ℕ → ℝ) (d z : ℝ) (hd : d ≠ 0)
    (h : ∀ k < m, ∃ p, Acc u (c k) p ∧ Acc u (s k - p) (s (k + 1)))
    (hz : Acc u (s m / d) z) :
    ∃ (f : ℕ → ℝ) (P : ℝ), (∀ k < m, Rounds u (k + 1) (f k)) ∧ Rounds u (m + 1) P ∧
      s 0 = ∑ k ∈ range m, c k * f k + d * P * z := by
  obtain ⟨f, P, hf, hP, hs⟩ := unroll ((abs_nonneg _).trans hz.choose_spec.1) hu1 m s c h
  obtain ⟨ε, hε, hz⟩ := hz
  have h1 := one_add_ne_zero hu1 hε
  refine ⟨f, P / (1 + ε), hf, hP.div hε, ?_⟩
  rw [hs, hz]
  field_simp

lemma lt_one {u : ℝ} (hn : 1 ≤ n) (hnu : n * u < 1) : u < 1 := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

/-- `|t (x - 1)| ≤ γ_n |t|` for a product `x` of at most `n` roundings. -/
lemma entry_le {u x t : ℝ} {k : ℕ} (hx : Rounds u k x) (hk : k ≤ n) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hnu : n * u < 1) : |t * (x - 1)| ≤ γ u n * |t| := by
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hx.abs_sub_one_le hk hu0 hu1 hnu) (abs_nonneg t)

/-- `lin.numeric.triangular.proof`, upper triangular matrices. -/
theorem upper (u : ℝ) (hu0 : 0 ≤ u) (hn : 1 ≤ n) (hnu : n * u < 1)
    (T : Matrix (Fin n) (Fin n) ℝ) (hT : ∀ i j, j < i → T i j = 0) (hd : ∀ i, T i i ≠ 0)
    (b y : Fin n → ℝ) (s : Fin n → ℕ → ℝ) (hy : UpperSolve u T b y s) :
    ∃ E : Matrix (Fin n) (Fin n) ℝ, (∀ i j, j < i → E i j = 0) ∧ (T + E).mulVec y = b ∧
      ∀ i j, |E i j| ≤ γ u n * |T i j| := by
  have hu1 := lt_one hn hnu
  -- the products `t_{i j_k} y_{j_k}` with `j_k = i + 1 + k`
  let c : Fin n → ℕ → ℝ := fun i k =>
    if h : i + 1 + k < n then T i ⟨i + 1 + k, h⟩ * y ⟨i + 1 + k, h⟩ else 0
  have hrow : ∀ i : Fin n, ∃ (f : ℕ → ℝ) (P : ℝ), (∀ k < n - 1 - i, Rounds u (k + 1) (f k)) ∧
      Rounds u (n - 1 - i + 1) P ∧
      b i = ∑ k ∈ range (n - 1 - i), c i k * f k + T i i * P * y i := by
    intro i
    rw [← hy.start i]
    refine row hu1 _ (s i) (c i) (T i i) (y i) (hd i) (fun k hk => ?_) (hy.finish i)
    have hk' : i + 1 + k < n := by omega
    have := hy.step i ⟨i + 1 + k, hk'⟩ (Fin.lt_def.mpr (by simp only; omega))
    simp only [show (i : ℕ) + 1 + k - i = k + 1 by omega, Nat.add_sub_cancel] at this
    simpa only [c, dite_eq_left hk'] using this
  choose f P hf hP hb using hrow
  -- Step 2
  let E : Matrix (Fin n) (Fin n) ℝ := fun i j =>
    if j < i then 0 else if j = i then T i i * (P i - 1) else T i j * (f i (j - i - 1) - 1)
  have E0 : ∀ i j, j < i → E i j = 0 := fun i j h => ite_eq_left h
  have E1 : ∀ i, E i i = T i i * (P i - 1) := fun i => by simp [E]
  have E2 : ∀ i j, ¬ j < i → j ≠ i → E i j = T i j * (f i (j - i - 1) - 1) := fun i j h h' => by
    simp [E, h, h']
  refine ⟨E, E0, ?_, fun i j => ?_⟩
  · funext i
    let G : ℕ → ℝ := fun j => if h : j < n then (T + E) i ⟨j, h⟩ * y ⟨j, h⟩ else 0
    have h1 : (T + E).mulVec y i = ∑ j ∈ range n, G j := by
      change ∑ j, (T + E) i j * y j = _
      rw [← Fin.sum_univ_eq_sum_range G]
      refine sum_congr rfl fun j _ => ?_
      simp only [G, dite_eq_left j.2, Fin.eta]
    have h2 : range n = range (i + 1 + (n - 1 - i)) := by congr 1; omega
    have h3 : ∑ j ∈ range (i : ℕ), G j = 0 := by
      refine sum_eq_zero fun j hj => ?_
      have hj := mem_range.mp hj
      have hjn : j < n := by omega
      have hlt : (⟨j, hjn⟩ : Fin n) < i := Fin.lt_def.mpr hj
      simp only [G, dite_eq_left hjn, Matrix.add_apply, E0 _ _ hlt, hT _ _ hlt]; ring
    have h4 : G i = T i i * P i * y i := by
      simp only [G, dite_eq_left i.2, Matrix.add_apply, Fin.eta, E1]
      ring
    have h5 : ∑ k ∈ range (n - 1 - i), G (i + 1 + k) =
        ∑ k ∈ range (n - 1 - i), c i k * f i k := by
      refine sum_congr rfl fun k hk => ?_
      have hk := mem_range.mp hk
      have hk' : i + 1 + k < n := by omega
      have n1 : ¬ (⟨i + 1 + k, hk'⟩ : Fin n) < i := by rw [Fin.lt_def]; simp only; omega
      have n2 : (⟨i + 1 + k, hk'⟩ : Fin n) ≠ i := by rw [Ne, Fin.ext_iff]; simp only; omega
      simp only [G, c, dite_eq_left hk', Matrix.add_apply, E2 _ _ n1 n2,
        show (i : ℕ) + 1 + k - i - 1 = k by omega]
      ring
    rw [h1, h2, sum_range_add, sum_range_succ, h3, h4, h5, hb i]
    ring
  · by_cases h1 : j < i
    · simp [E0 _ _ h1, hT i j h1]
    · by_cases h2 : j = i
      · subst h2
        rw [E1]
        exact entry_le (hP j) (by omega) hu0 hu1 hnu
      · have h3 : (i : ℕ) < j := by
          have := Fin.val_ne_of_ne h2; rw [Fin.lt_def] at h1; omega
        rw [E2 _ _ h1 h2]
        exact entry_le (hf i _ (by omega)) (by omega) hu0 hu1 hnu

/-- `lin.numeric.triangular.proof`, lower triangular matrices. The columns come in the order
`j = 0, …, i - 1`, and the factor at `y_j` has `j + 1` roundings. -/
theorem lower (u : ℝ) (hu0 : 0 ≤ u) (hn : 1 ≤ n) (hnu : n * u < 1)
    (T : Matrix (Fin n) (Fin n) ℝ) (hT : ∀ i j, i < j → T i j = 0) (hd : ∀ i, T i i ≠ 0)
    (b y : Fin n → ℝ) (s : Fin n → ℕ → ℝ) (hy : LowerSolve u T b y s) :
    ∃ E : Matrix (Fin n) (Fin n) ℝ, (∀ i j, i < j → E i j = 0) ∧ (T + E).mulVec y = b ∧
      ∀ i j, |E i j| ≤ γ u n * |T i j| := by
  have hu1 := lt_one hn hnu
  let c : Fin n → ℕ → ℝ := fun i k => if h : k < n then T i ⟨k, h⟩ * y ⟨k, h⟩ else 0
  have hrow : ∀ i : Fin n, ∃ (f : ℕ → ℝ) (P : ℝ), (∀ k < (i : ℕ), Rounds u (k + 1) (f k)) ∧
      Rounds u (i + 1) P ∧
      b i = ∑ k ∈ range i, c i k * f k + T i i * P * y i := by
    intro i
    rw [← hy.start i]
    refine row hu1 _ (s i) (c i) (T i i) (y i) (hd i) (fun k hk => ?_) (hy.finish i)
    have hk' : k < n := by omega
    simpa only [c, dite_eq_left hk'] using hy.step i ⟨k, hk'⟩ (Fin.lt_def.mpr hk)
  choose f P hf hP hb using hrow
  let E : Matrix (Fin n) (Fin n) ℝ := fun i j =>
    if i < j then 0 else if j = i then T i i * (P i - 1) else T i j * (f i j - 1)
  have E0 : ∀ i j, i < j → E i j = 0 := fun i j h => ite_eq_left h
  have E1 : ∀ i, E i i = T i i * (P i - 1) := fun i => by simp [E]
  have E2 : ∀ i j, ¬ i < j → j ≠ i → E i j = T i j * (f i j - 1) := fun i j h h' => by
    simp [E, h, h']
  refine ⟨E, E0, ?_, fun i j => ?_⟩
  · funext i
    have h1 := sum_fin_eq i.2 (fun j => (T + E) i j * y j)
      (fun k => if k = i then T i i * P i * y i else c i k * f i k) (fun k hk => ?_)
      (fun k hk => ?_)
    · change ∑ j, (T + E) i j * y j = b i
      rw [h1, hb i, ite_eq_left rfl]
      congr 1
      exact sum_congr rfl fun k hk => ite_eq_right (by have := mem_range.mp hk; omega)
    · have n1 : ¬ i < k := by rw [Fin.lt_def]; omega
      by_cases hki : k = i
      · subst hki
        simp only [Matrix.add_apply, E1, ite_true]
        ring
      · have : (k : ℕ) ≠ i := Fin.val_ne_of_ne hki
        simp only [Matrix.add_apply, E2 _ _ n1 hki, ite_eq_right this, c, dite_eq_left k.2, Fin.eta]
        ring
    · have hlt : i < k := Fin.lt_def.mpr hk
      simp [E0 _ _ hlt, hT i k hlt]
  · by_cases h1 : i < j
    · simp [E0 _ _ h1, hT i j h1]
    · by_cases h2 : j = i
      · subst h2
        rw [E1]
        exact entry_le (hP j) (by omega) hu0 hu1 hnu
      · have h3 : (j : ℕ) < i := by
          have := Fin.val_ne_of_ne h2; rw [Fin.lt_def] at h1; omega
        rw [E2 _ _ h1 h2]
        exact entry_le (hf i _ h3) (by omega) hu0 hu1 hnu

end Arche.Lessons.Next.C4Numeric.Triangular
