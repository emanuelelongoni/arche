import Arche.Lessons.Next.C4Numeric.Shared
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Many roundings in one factor

The certificate of `lin.numeric.many-roundings.proof`, and two tools for the atoms that use it:
`Rounds u k x` says that `x` is a product of `k` factors `(1 + δ)^{±1}` with `|δ| ≤ u`, and `unroll`
reads a loop `s := s - c_k` with rounding backwards.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.C4Numeric.ManyRoundings

open Finset Arche.Lessons.Next.C4Numeric.Shared

/-- Step 1, the factor `1 + δ`: it lies between `1 - u` and `1 / (1 - u)`. -/
lemma factor_mem {u δ : ℝ} (hu1 : u < 1) (hδ : |δ| ≤ u) :
    1 - u ≤ 1 + δ ∧ 1 + δ ≤ (1 - u)⁻¹ := by
  obtain ⟨h1, h2⟩ := abs_le.mp hδ
  have h : (1 + u) * (1 - u) ≤ 1 := by nlinarith [sq_nonneg u]
  have h3 : 1 + u ≤ (1 - u)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by linarith)]; exact h
  exact ⟨by linarith, by linarith⟩

/-- Step 1, the inverse factor lies between the same numbers. -/
lemma factor_inv_mem {u δ : ℝ} (hu1 : u < 1) (hδ : |δ| ≤ u) :
    1 - u ≤ (1 + δ)⁻¹ ∧ (1 + δ)⁻¹ ≤ (1 - u)⁻¹ := by
  obtain ⟨h1, h2⟩ := factor_mem hu1 hδ
  have hp : 0 < 1 - u := by linarith
  refine ⟨?_, inv_anti₀ hp h1⟩
  have := inv_anti₀ (by linarith) h2
  rwa [inv_inv] at this

/-- Step 1: the product lies between `(1 - u)^k` and `(1 - u)^{-k}`. -/
lemma prod_mem {k : ℕ} {u : ℝ} (hu1 : u < 1) (δ : Fin k → ℝ) (ρ : Fin k → ℤ)
    (hδ : ∀ i, |δ i| ≤ u) (hρ : ∀ i, ρ i = 1 ∨ ρ i = -1) :
    (1 - u) ^ k ≤ ∏ i, (1 + δ i) ^ ρ i ∧ ∏ i, (1 + δ i) ^ ρ i ≤ ((1 - u) ^ k)⁻¹ := by
  have hp : 0 < 1 - u := by linarith
  have key : ∀ i, 1 - u ≤ (1 + δ i) ^ ρ i ∧ (1 + δ i) ^ ρ i ≤ (1 - u)⁻¹ := by
    intro i
    rcases hρ i with h | h
    · rw [h, zpow_one]; exact factor_mem hu1 (hδ i)
    · rw [h, zpow_neg_one]; exact factor_inv_mem hu1 (hδ i)
  constructor
  · calc (1 - u) ^ k = ∏ _i : Fin k, (1 - u) := by simp
      _ ≤ _ := prod_le_prod₀ (fun _ _ => hp.le) (fun i _ => (key i).1)
  · calc _ ≤ ∏ _i : Fin k, (1 - u)⁻¹ :=
          prod_le_prod₀ (fun i _ => hp.le.trans (key i).1) (fun i _ => (key i).2)
      _ = _ := by simp

/-- Step 2: Bernoulli's inequality `(1 - u)^k ≥ 1 - k u`, by induction. -/
lemma bernoulli {u : ℝ} (hu1 : u < 1) (k : ℕ) : 1 - k * u ≤ (1 - u) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 1 - ((k + 1 : ℕ) : ℝ) * u ≤ (1 - k * u) * (1 - u) := by
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg u)]
    calc _ ≤ (1 - k * u) * (1 - u) := h1
      _ ≤ (1 - u) ^ k * (1 - u) := mul_le_mul_of_nonneg_right ih (by linarith)
      _ = _ := (pow_succ _ _).symm

lemma one_add_γ {u : ℝ} {k : ℕ} (hk : k * u < 1) : 1 + γ u k = (1 - k * u)⁻¹ := by
  have : (1 - k * u) ≠ 0 := by linarith
  unfold γ; field_simp; ring

/-- `γ_k ≥ k u`. -/
lemma le_γ {u : ℝ} {k : ℕ} (hu0 : 0 ≤ u) (hk : k * u < 1) : k * u ≤ γ u k := by
  have h0 : 0 ≤ (k : ℝ) * u := by positivity
  unfold γ
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- The last sentence of the statement: `γ_j ≤ γ_k` for `j ≤ k`. -/
lemma γ_mono {u : ℝ} {j k : ℕ} (hu0 : 0 ≤ u) (hk : k * u < 1) (hjk : j ≤ k) :
    γ u j ≤ γ u k := by
  have h : (j : ℝ) * u ≤ k * u := mul_le_mul_of_nonneg_right (by exact_mod_cast hjk) hu0
  have h0 : 0 ≤ (k : ℝ) * u := by positivity
  exact div_le_div₀ h0 h (by linarith) (by linarith)

lemma γ_nonneg {u : ℝ} {k : ℕ} (hu0 : 0 ≤ u) (hk : k * u < 1) : 0 ≤ γ u k :=
  le_trans (by positivity) (le_γ hu0 hk)

/-- `lin.numeric.many-roundings.proof`: a product of `k` factors `(1 + δ_i)^{±1}` is `1 + θ` with
`|θ| ≤ γ_k`, and `γ_j ≤ γ_k` for `j ≤ k`. -/
theorem manyRoundings (k : ℕ) (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u < 1) (hk : k * u < 1) :
    (∀ (δ : Fin k → ℝ) (ρ : Fin k → ℤ), (∀ i, |δ i| ≤ u) → (∀ i, ρ i = 1 ∨ ρ i = -1) →
      ∃ θ : ℝ, ∏ i, (1 + δ i) ^ ρ i = 1 + θ ∧ |θ| ≤ γ u k) ∧
    ∀ j ≤ k, γ u j ≤ γ u k := by
  refine ⟨fun δ ρ hδ hρ => ⟨∏ i, (1 + δ i) ^ ρ i - 1, by ring, ?_⟩,
    fun j hj => γ_mono hu0 hk hj⟩
  obtain ⟨h1, h2⟩ := prod_mem hu1 δ ρ hδ hρ
  have hb := bernoulli hu1 k
  have h3 : ((1 - u) ^ k)⁻¹ ≤ 1 + γ u k := by
    rw [one_add_γ hk]; exact inv_anti₀ (by linarith) hb
  have h4 := le_γ hu0 hk
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ### Products of roundings -/

/-- `x` is a product of `k` factors `(1 + δ)^{±1}` with `|δ| ≤ u`. -/
inductive Rounds (u : ℝ) : ℕ → ℝ → Prop
  | one : Rounds u 0 1
  | mul {k : ℕ} {x δ : ℝ} : Rounds u k x → |δ| ≤ u → Rounds u (k + 1) (x * (1 + δ))
  | div {k : ℕ} {x δ : ℝ} : Rounds u k x → |δ| ≤ u → Rounds u (k + 1) (x / (1 + δ))

lemma Rounds.exists_prod {u x : ℝ} {k : ℕ} (h : Rounds u k x) :
    ∃ (δ : Fin k → ℝ) (ρ : Fin k → ℤ), (∀ i, |δ i| ≤ u) ∧ (∀ i, ρ i = 1 ∨ ρ i = -1) ∧
      x = ∏ i, (1 + δ i) ^ ρ i := by
  induction h with
  | one => exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩
  | @mul k x d _ hd ih =>
    obtain ⟨δ, ρ, h1, h2, h3⟩ := ih
    refine ⟨Fin.snoc δ d, Fin.snoc ρ 1, fun i => ?_, fun i => ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using hd
      · simpa using h1 j
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simp
      · simpa using h2 j
    · rw [Fin.prod_univ_castSucc, h3]; simp
  | @div k x d _ hd ih =>
    obtain ⟨δ, ρ, h1, h2, h3⟩ := ih
    refine ⟨Fin.snoc δ d, Fin.snoc ρ (-1), fun i => ?_, fun i => ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using hd
      · simpa using h1 j
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simp
      · simpa using h2 j
    · rw [Fin.prod_univ_castSucc, h3]; simp [div_eq_mul_inv]

/-- `lin.numeric.many-roundings` in the form in which it is used: at most `n` factors. -/
lemma Rounds.abs_sub_one_le {u x : ℝ} {k n : ℕ} (h : Rounds u k x) (hkn : k ≤ n)
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hn : n * u < 1) : |x - 1| ≤ γ u n := by
  have hk : (k : ℝ) * u < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hkn) hu0) hn
  obtain ⟨δ, ρ, h1, h2, h3⟩ := h.exists_prod
  obtain ⟨θ, h4, h5⟩ := (manyRoundings k u hu0 hu1 hk).1 δ ρ h1 h2
  rw [h3, h4, add_sub_cancel_left]
  exact h5.trans (γ_mono hu0 hn hkn)

lemma one_add_ne_zero {u δ : ℝ} (hu1 : u < 1) (hδ : |δ| ≤ u) : 1 + δ ≠ 0 := by
  have := (factor_mem hu1 hδ).1
  linarith

/-- The loop `s := s - c_k` for `k = 0, …, m - 1`, where `c_k` is itself a rounded result and each
subtraction is rounded. With `π_k = (1 + ε_0) ⋯ (1 + ε_{k-1})` one divides the `k`-th equation by
`π_{k+1}` and adds up: `s_0 = s_m / π_m + ∑ c_k (1 + δ_k) / π_k`. -/
lemma unroll {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (m : ℕ) (s c : ℕ → ℝ)
    (h : ∀ k < m, ∃ p, Acc u (c k) p ∧ Acc u (s k - p) (s (k + 1))) :
    ∃ (f : ℕ → ℝ) (P : ℝ), (∀ k < m, Rounds u (k + 1) (f k)) ∧ Rounds u m P ∧
      s 0 = ∑ k ∈ range m, c k * f k + s m * P := by
  have h' : ∀ k, ∃ δ ε : ℝ, |δ| ≤ u ∧ |ε| ≤ u ∧
      (k < m → s (k + 1) = (s k - c k * (1 + δ)) * (1 + ε)) := by
    intro k
    by_cases hk : k < m
    · obtain ⟨p, ⟨δ, hδ, rfl⟩, ⟨ε, hε, h2⟩⟩ := h k hk
      exact ⟨δ, ε, hδ, hε, fun _ => h2⟩
    · exact ⟨0, 0, by simpa, by simpa, fun h => absurd h hk⟩
  choose δ ε hδ hε hs using h'
  let q : ℕ → ℝ := fun k => ∏ i ∈ range k, (1 + ε i)
  have hq : ∀ k, q k ≠ 0 := fun k => prod_ne_zero_iff.mpr fun i _ => one_add_ne_zero hu1 (hε i)
  have hqs : ∀ k, q (k + 1) = q k * (1 + ε k) := fun k => prod_range_succ _ _
  have hR : ∀ k, Rounds u k (1 / q k) := by
    intro k
    induction k with
    | zero => simpa [q] using Rounds.one
    | succ k ih => rw [hqs, ← div_div]; exact ih.div (hε k)
  -- one equation, divided by `π_{k+1}`
  have hdiv : ∀ k < m, s (k + 1) / q (k + 1) = s k / q k - c k * ((1 + δ k) / q k) := by
    intro k hk
    have h1 := one_add_ne_zero hu1 (hε k)
    have h2 := hq k
    rw [hs k hk, hqs]; field_simp
  -- the sum of the equations
  have hsum : ∀ j ≤ m, s 0 = ∑ k ∈ range j, c k * ((1 + δ k) / q k) + s j / q j := by
    intro j
    induction j with
    | zero => intro _; simp [q]
    | succ j ih =>
      intro hj
      rw [sum_range_succ, hdiv j hj]
      linarith [ih (by omega)]
  refine ⟨fun k => (1 + δ k) / q k, 1 / q m, fun k _ => ?_, hR m, ?_⟩
  · have := (hR k).mul (hδ k)
    rwa [one_div_mul_eq_div] at this
  · rw [mul_one_div]; exact hsum m le_rfl

/-- A sum over `Fin n` whose terms after the place `m` are `0`. -/
lemma sum_fin_eq {n m : ℕ} (hm : m < n) (g : Fin n → ℝ) (G : ℕ → ℝ)
    (h : ∀ k : Fin n, (k : ℕ) ≤ m → g k = G k) (h0 : ∀ k : Fin n, m < (k : ℕ) → g k = 0) :
    ∑ k, g k = ∑ k ∈ range m, G k + G m := by
  have h1 : ∀ k : Fin n, g k = (fun j : ℕ => if j ≤ m then G j else 0) k := by
    intro k
    by_cases hk : (k : ℕ) ≤ m
    · simp [hk, h k hk]
    · simp [hk, h0 k (by omega)]
  rw [sum_congr rfl fun k _ => h1 k,
    Fin.sum_univ_eq_sum_range (fun j : ℕ => if j ≤ m then G j else 0), ← sum_range_succ]
  have hsub : range (m + 1) ⊆ range n := range_subset_range.mpr hm
  rw [← sum_subset hsub]
  · exact sum_congr rfl fun k hk => ite_eq_left (by have := mem_range.mp hk; omega)
  · intro k _ hk
    exact ite_eq_right (by have := mt mem_range.mpr hk; omega)

end Arche.Lessons.Next.C4Numeric.ManyRoundings
