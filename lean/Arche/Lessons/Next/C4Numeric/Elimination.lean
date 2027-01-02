import Arche.Lessons.Next.C4Numeric.ManyRoundings
import Mathlib.Data.Matrix.Mul

/-!
# What elimination with rounding really factorises

The certificate of `lin.numeric.elimination.proof`. The places are `0, …, n - 1`, and `s i j k` is
the value of `s` at the place `(i, j)` after `k` subtractions.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.C4Numeric.Elimination

open Finset Arche.Lessons.Next.C4Numeric.Shared Arche.Lessons.Next.C4Numeric.ManyRoundings

variable {n : ℕ}

/-- `L` and `U` are calculated from `A` by elimination without exchange of rows, with the accuracy
`u`: `s := a_ij`, then `s := s - l_ik u_kj` for `k < min(i, j)` in this order, and at the end
`u_ij := s` if `i ≤ j`, `l_ij := s / u_jj` if `j < i`. The other entries are those of the
statement. -/
structure Eliminates (u : ℝ) (A L U : Matrix (Fin n) (Fin n) ℝ)
    (s : Fin n → Fin n → ℕ → ℝ) : Prop where
  start : ∀ i j, s i j 0 = A i j
  step : ∀ i j k : Fin n, k < i → k < j → ∃ p, Acc u (L i k * U k j) p ∧
    Acc u (s i j k - p) (s i j (k + 1))
  upper : ∀ i j : Fin n, i ≤ j → U i j = s i j i
  lower : ∀ i j : Fin n, j < i → Acc u (s i j j / U j j) (L i j)
  diag : ∀ i, L i i = 1
  L_zero : ∀ i j, i < j → L i j = 0
  U_zero : ∀ i j, j < i → U i j = 0

/-- Step 1: `a_ij = ∑ l_ik u_kj (1 + θ_k)`, where `1 + θ_k` is a product of at most `n` roundings
for `k ≤ min(i, j)`; the later products `l_ik u_kj` are `0`. -/
lemma entry {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) {A L U : Matrix (Fin n) (Fin n) ℝ}
    {s : Fin n → Fin n → ℕ → ℝ} (h : Eliminates u A L U s)
    (hU : ∀ j : Fin n, (j : ℕ) + 1 < n → U j j ≠ 0) (i j : Fin n) :
    ∃ g : ℕ → ℝ, (∀ k : Fin n, (k : ℕ) ≤ min (i : ℕ) j → ∃ r ≤ n, Rounds u r (g k)) ∧
      A i j = ∑ k : Fin n, L i k * U k j * (if (k : ℕ) ≤ min (i : ℕ) j then g k else 1) := by
  set m := min (i : ℕ) j with hm
  have hmn : m < n := by omega
  let c : ℕ → ℝ := fun k => if h : k < n then L i ⟨k, h⟩ * U ⟨k, h⟩ j else 0
  have hstep : ∀ k < m, ∃ p, Acc u (c k) p ∧ Acc u (s i j k - p) (s i j (k + 1)) := by
    intro k hk
    have hk' : k < n := by omega
    simpa only [c, dite_eq_left hk'] using
      h.step i j ⟨k, hk'⟩ (Fin.lt_def.mpr (by simp only; omega))
        (Fin.lt_def.mpr (by simp only; omega))
  obtain ⟨f, P, hf, hP, hs⟩ := unroll hu0 hu1 m (s i j) c hstep
  -- the term for `k = min(i, j)`
  have hlast : ∃ Q : ℝ, (∃ r ≤ n, Rounds u r Q) ∧ s i j m * P = c m * Q := by
    rcases le_or_gt i j with hij | hij
    · have hmi : m = i := by rw [Fin.le_def] at hij; omega
      refine ⟨P, ⟨m, hmn.le, hP⟩, ?_⟩
      simp only [c, dite_eq_left hmn]
      simp only [hmi, Fin.eta, h.diag, ← h.upper i j hij, one_mul]
    · have hmj : m = j := by rw [Fin.lt_def] at hij; omega
      obtain ⟨ε, hε, hl⟩ := h.lower i j hij
      have h1 := one_add_ne_zero hu1 hε
      have h2 : U j j ≠ 0 := hU j (by rw [Fin.lt_def] at hij; omega)
      refine ⟨P / (1 + ε), ⟨m + 1, hmn, hP.div hε⟩, ?_⟩
      simp only [c, dite_eq_left hmn]
      simp only [hmj, Fin.eta, hl]
      field_simp
  obtain ⟨Q, hQ, hsQ⟩ := hlast
  refine ⟨fun k => if k = m then Q else f k, fun k hk => ?_, ?_⟩
  · by_cases hkm : (k : ℕ) = m
    · simpa only [hkm, ite_true] using hQ
    · simp only [ite_eq_right hkm]
      exact ⟨k + 1, by omega, hf k (by omega)⟩
  · rw [sum_fin_eq hmn _ (fun k => c k * (if k = m then Q else f k))
      (fun k hk => by simp only [c, dite_eq_left k.2, Fin.eta, ite_eq_left hk]) (fun k hk => ?_),
      ← h.start i j, hs, hsQ, ite_eq_left rfl]
    · congr 1
      exact sum_congr rfl fun k hk => by
        rw [ite_eq_right (by have := mem_range.mp hk; omega)]
    · rcases lt_or_ge (i : ℕ) k with hik | hik
      · rw [h.L_zero i k (Fin.lt_def.mpr hik)]; ring
      · rw [h.U_zero k j (Fin.lt_def.mpr (by omega))]; ring

/-- `lin.numeric.elimination.proof`: the calculated factors satisfy `L U = A + E` with
`|e_ij| ≤ γ_n ∑_k |l_ik| |u_kj|`. -/
theorem elimination (u : ℝ) (hu0 : 0 ≤ u) (hn : 1 ≤ n) (hnu : n * u < 1)
    (A L U : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → Fin n → ℕ → ℝ) (h : Eliminates u A L U s)
    (hU : ∀ j : Fin n, (j : ℕ) + 1 < n → U j j ≠ 0) :
    ∃ E : Matrix (Fin n) (Fin n) ℝ, L * U = A + E ∧
      ∀ i j, |E i j| ≤ γ u n * ∑ k, |L i k| * |U k j| := by
  have hu1 : u < 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  refine ⟨L * U - A, by abel, fun i j => ?_⟩
  obtain ⟨g, hg, hA⟩ := entry hu0 hu1 h hU i j
  -- Step 2: `e_ij = -∑ l_ik u_kj θ_k`
  have hE : (L * U - A) i j =
      -∑ k : Fin n, L i k * U k j * ((if (k : ℕ) ≤ min (i : ℕ) j then g k else 1) - 1) := by
    rw [Matrix.sub_apply, Matrix.mul_apply, hA, ← sum_sub_distrib, ← sum_neg_distrib]
    exact sum_congr rfl fun k _ => by ring
  rw [hE, abs_neg, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [abs_mul, abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  split_ifs with hk
  · obtain ⟨r, hr, hR⟩ := hg k hk
    exact hR.abs_sub_one_le hr hu0 hu1 hnu
  · simpa using γ_nonneg hu0 hnu

end Arche.Lessons.Next.C4Numeric.Elimination
