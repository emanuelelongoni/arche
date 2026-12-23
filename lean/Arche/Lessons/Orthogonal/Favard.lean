import Mathlib
noncomputable section
open Matrix MeasureTheory Finset
namespace Arche.Lessons.Orthogonal.Favard

variable (a b : ℕ → ℝ)
def J (N : ℕ) : Matrix (Fin (N+1)) (Fin (N+1)) ℝ :=
  Matrix.of fun i j =>
    (if j = i then a i else 0) +
    (if j.val = i.val+1 then Real.sqrt (b j) else 0) +
    (if i.val = j.val+1 then Real.sqrt (b i) else 0)

lemma herm (N : ℕ) : (J a b N).IsHermitian := by
  ext i j
  simp [J, eq_comm (a := i) (b := j), add_right_comm]
  split_ifs with h <;> simp_all

def p : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x - a 0
  | n+2, x => (x - a (n+1)) * p (n+1) x - b (n+1) * p n x

def d (n : ℕ) := ∏ k ∈ range n, Real.sqrt (b (k+1))

variable {N : ℕ}
abbrev V (j : Fin (N+1)) := (herm a b N).eigenvectorBasis j
abbrev node (j : Fin (N+1)) := (herm a b N).eigenvalues j

lemma row (j : Fin (N+1)) (n : ℕ) (hn : n < N) :
    node a b j * V a b j ⟨n,by omega⟩ =
      a n * V a b j ⟨n,by omega⟩ +
      Real.sqrt (b (n+1)) * V a b j ⟨n+1,by omega⟩ +
      (if n = 0 then 0 else Real.sqrt (b n) * V a b j ⟨n-1,by omega⟩) := by
  have t := congrFun ((herm a b N).mulVec_eigenvectorBasis j) (⟨n,by omega⟩ : Fin (N+1))
  rw [mulVec, dotProduct] at t
  change _ = node a b j * V a b j ⟨n,by omega⟩ at t
  rw [← t]
  have up (k : Fin (N+1)) : k.val = n+1 ↔ k = (⟨n+1,Nat.succ_lt_succ hn⟩ : Fin (N+1)) := by rw [Fin.ext_iff]
  simp only [J, of_apply, add_mul, sum_add_distrib, ite_mul, zero_mul, up, sum_ite_eq',
    mem_univ, ite_true, V]
  by_cases h : n = 0
  · subst n; simp
  · have down (k : Fin (N+1)) : n = k.val+1 ↔ k = ⟨n-1,Nat.lt_succ_of_le ((Nat.sub_le n 1).trans hn.le)⟩ := by
      rw [Fin.ext_iff]; change n = k.val+1 ↔ k.val = n-1; omega
    simp [down, h]

lemma coordinate (hb : ∀ i, 0 < b (i+1)) (j : Fin (N+1)) (n : ℕ) (hn : n ≤ N) :
    p a b n (node a b j) * V a b j 0 = d b n * V a b j ⟨n,by omega⟩ := by
  induction n using Nat.twoStepInduction with
  | zero => simp [p,d]
  | one =>
    have t := row a b j 0 (by omega)
    simp [p,d] at t ⊢
    linear_combination t
  | more n h₀ h₁ =>
    rw [p, sub_mul, mul_assoc, h₁ (by omega), mul_assoc, h₀ (by omega)]
    have t := row a b j (n+1) (by omega)
    have idx : (⟨n+1-1,by omega⟩ : Fin (N+1)) = ⟨n,by omega⟩ := Fin.ext (Nat.add_sub_cancel n 1)
    rw [ite_eq_right (by omega), idx] at t
    have ds (r : ℕ) : d b (r+1) = d b r * Real.sqrt (b (r+1)) := prod_range_succ _ _
    rw [ds (n+1), ds n]
    linear_combination d b n * Real.sqrt (b (n+1)) * t +
      d b n * V a b j ⟨n,by omega⟩ * Real.sq_sqrt (hb n).le

lemma rows (i k : Fin (N+1)) :
    ∑ j : Fin (N+1), V a b j i * V a b j k = if i=k then 1 else 0 := by
  have t := congrArg (fun M : Matrix (Fin (N+1)) (Fin (N+1)) ℝ => M i k)
    (Unitary.coe_mul_star_self (herm a b N).eigenvectorUnitary)
  simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.star_apply, V,
    Matrix.IsHermitian.eigenvectorUnitary_apply] using t

def μ (N : ℕ) : Measure ℝ :=
  ∑ j : Fin (N+1), ENNReal.ofReal ((V a b j 0)^2) • Measure.dirac (node a b j)

lemma weights (f : ℝ → ℝ) :
    (∫ x, f x ∂μ a b N) = ∑ j : Fin (N+1), (V a b j 0)^2 * f (node a b j) := by
  unfold μ
  rw [integral_finsetSum_measure]
  · simp [integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg _)]
  · intro j _
    exact (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

/-- ana.orthogonal.favard.proof, finite spectral measure and orthogonality in step 1. -/
theorem finiteSection (hb : ∀ i, 0 < b (i+1)) (N : ℕ) :
    IsProbabilityMeasure (μ a b N) ∧
    ∀ i k : Fin (N+1), (∫ x, p a b i x * p a b k x ∂μ a b N) =
      if i=k then ∏ r ∈ range i.val, b (r+1) else 0 := by
  constructor
  · constructor
    have e := rows a b (0 : Fin (N+1)) 0
    simp only [ite_true] at e
    unfold μ
    rw [sum_apply]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    simp only [sq, e, ENNReal.ofReal_one]
  intro i k
  rw [weights]
  have term (j : Fin (N+1)) :
      (V a b j 0)^2 * (p a b i (node a b j) * p a b k (node a b j)) =
        d b i * d b k * (V a b j i * V a b j k) := by
    have e (r : Fin (N+1)) : p a b r (node a b j) * V a b j 0 =
        d b r * V a b j r := coordinate a b hb j r (Nat.le_of_lt_succ r.isLt)
    rw [show (V a b j 0)^2 * (p a b i (node a b j) * p a b k (node a b j)) =
      (p a b i (node a b j) * V a b j 0) * (p a b k (node a b j) * V a b j 0) by ring,
      e, e]
    ring
  simp_rw [term, ← mul_sum, rows]
  split_ifs with h
  · subst k
    rw [mul_one, ← sq, d, ← prod_pow]
    exact prod_congr rfl fun r _ => Real.sq_sqrt (hb r).le
  · exact mul_zero _


def M (N : ℕ) (f : ℝ → ℝ) :=
  ∑ j : Fin (N+1), (V a b j 0)^2 * f (node a b j)

lemma spanPower (N K : ℕ) (f : ℝ → ℝ) (r i : ℕ)
    (h : ∀ l ≤ i+r, M a b N (fun x => p a b l x * f x) =
      M a b K (fun x => p a b l x * f x)) :
    M a b N (fun x => x^r * p a b i x * f x) =
      M a b K (fun x => x^r * p a b i x * f x) := by
  induction r generalizing i with
  | zero => simpa using h i (by omega)
  | succ r ih =>
    have step (x : ℝ) : x * p a b i x =
        p a b (i+1) x + a i * p a b i x +
          (if i=0 then 0 else b i) * p a b (i-1) x := by
      cases i with
      | zero => simp [p]
      | succ i => rw [p, ite_eq_right (by omega), Nat.succ_sub_one]; ring
    have e (T : ℕ) : M a b T (fun x => x^(r+1) * p a b i x * f x) =
        M a b T (fun x => x^r * p a b (i+1) x * f x) +
        a i * M a b T (fun x => x^r * p a b i x * f x) +
        (if i=0 then 0 else b i) * M a b T (fun x => x^r * p a b (i-1) x * f x) := by
      simp only [M, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      rw [pow_succ (node a b j) r, mul_assoc (_^r) (node a b j) (p a b i _), step]
      ring
    rw [e, e, ih (i+1) (fun l hl => h l (by omega)), ih i (fun l hl => h l (by omega)),
      ih (i-1) (fun l hl => h l (by omega))]

lemma powers (N K : ℕ) (f : ℝ → ℝ) (r : ℕ)
    (h : ∀ l ≤ r, M a b N (fun x => p a b l x * f x) =
      M a b K (fun x => p a b l x * f x)) :
    M a b N (fun x => x^r * f x) = M a b K (fun x => x^r * f x) := by
  simpa [p] using spanPower a b N K f r 0 (by simpa using h)

/-- ana.orthogonal.favard.proof, step 2. Sections of size N+1 agree through order 2N. -/
theorem stable (hb : ∀ i, 0 < b (i+1)) (N K r : ℕ) (hn : r ≤ 2*N) (hk : r ≤ 2*K) :
    (∫ x, x^r ∂μ a b N) = ∫ x, x^r ∂μ a b K := by
  rw [weights, weights]
  change M a b N (fun x => x^r) = M a b K (fun x => x^r)
  have e : (fun x : ℝ => x^r) = fun x => x^(r/2) * x^(r-r/2) := by
    funext x
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  rw [e]
  apply powers
  intro i hi
  simp_rw [mul_comm (p a b i _)]
  apply powers
  intro j hj
  have t (T : ℕ) (ht : r ≤ 2*T) :
      M a b T (fun x => p a b j x * p a b i x) =
        if j=i then ∏ s ∈ range j, b (s+1) else 0 := by
    have u := (finiteSection a b hb T).2 ⟨j,by omega⟩ ⟨i,by omega⟩
    rw [weights] at u
    simpa [M, Fin.ext_iff] using u
  exact (t N hn).trans (t K hk).symm

end Arche.Lessons.Orthogonal.Favard
