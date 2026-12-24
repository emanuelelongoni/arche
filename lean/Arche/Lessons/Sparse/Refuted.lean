import Arche.Lessons.Sparse.Duality
import Arche.Lessons.Sparse.Spark
import Mathlib.Analysis.Convex.Basic

/-! Two refuted claims: `ana.sparse.false-certificate` and `ana.sparse.false-zero`. -/

namespace Arche.Lessons.Sparse.Refuted

open Finset Matrix Shared

variable {n : ℕ}

/-- The matrix with the one row `(1, 1, 0)`. -/
def row : Matrix (Fin 1) (Fin 3) ℝ := !![1, 1, 0]

lemma supp_row : supp ![1, 1, 0] = ({0, 1} : Finset (Fin 3)) := by
  ext i; fin_cases i <;> simp [mem_supp]

/-- If `x` is recovered, the columns on its support are independent: a relation between them
could be added to `x` with both signs, and one of the two does not raise the sum. -/
lemma independent_of_recovered {m : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {x : Fin n → ℝ}
    (hr : Recovered A x) : LinearIndependent ℝ fun j : supp x => fun k => A k j := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let h : Fin n → ℝ := fun j => if hj : j ∈ supp x then g ⟨j, hj⟩ else 0
  have h0 : ∀ j ∉ supp x, h j = 0 := fun j hj => by simp [h, hj]
  have hhg : ∀ j : supp x, h j = g j := fun j => by simp [h]
  have hA : A *ᵥ h = 0 := by
    rw [Spark.mulVec_eq_sum A h0]
    simpa only [hhg] using hg
  have hz : h = 0 := by
    by_contra hne
    have step : ∀ k : Fin n → ℝ, k ≠ 0 → A *ᵥ k = 0 → (∀ j ∉ supp x, k j = 0) →
        0 < ∑ i ∈ supp x, x i / |x i| * k i := by
      intro k hk hAk hk0
      obtain ⟨t, ht, e⟩ := Duality.small_step x k
      have hlt := hr (x + t • k) (by simp [ht.ne', hk])
        (by rw [mulVec_add, mulVec_smul, hAk, smul_zero, add_zero])
      have hoff : ∑ i ∈ (supp x)ᶜ, |k i| = 0 :=
        sum_eq_zero fun i hi => by rw [hk0 i (mem_compl.mp hi), abs_zero]
      rw [e, hoff, mul_zero, add_zero] at hlt
      exact pos_of_mul_pos_right (by linarith) ht.le
    have h1 := step h hne hA h0
    have h2 := step (-h) (neg_ne_zero.mpr hne) (by rw [mulVec_neg, hA, neg_zero])
      fun j hj => by simp [h0 j hj]
    simp only [Pi.neg_apply, mul_neg, sum_neg_distrib] at h2
    linarith
  intro j
  rw [← hhg, hz]
  rfl

/-- `ana.sparse.false-certificate.witness`. For `A = (1 1 0)`, `x = (1,1,0)` and `w = 1` the
certificate is strict outside the support, but `z = (2,0,0)` has the same measurement and the same
sum. What is true: a strict certificate proves that the sum of `x` is least and that every
solution with this sum is zero outside the support; and `x` is the only one exactly when the
columns on the support are independent. -/
theorem falseCertificate :
    (∃ w : Fin 1 → ℝ,
      (∀ i ∈ supp ![1, 1, 0], ∑ k, row k i * w k = ![1, 1, 0] i / |![1, 1, 0] i|) ∧
      ∀ i ∉ supp ![1, 1, 0], |∑ k, row k i * w k| < 1) ∧
    (![2, 0, 0] : Fin 3 → ℝ) ≠ ![1, 1, 0] ∧ row *ᵥ ![2, 0, 0] = row *ᵥ ![1, 1, 0] ∧
    l1 ![2, 0, 0] = 2 ∧ l1 ![1, 1, 0] = 2 ∧
    (¬ ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ),
      (∃ w : Fin m → ℝ, (∀ i ∈ supp x, ∑ k, A k i * w k = x i / |x i|) ∧
        ∀ i ∉ supp x, |∑ k, A k i * w k| < 1) →
      ∀ z, z ≠ x → A *ᵥ z = A *ᵥ x → l1 x < l1 z) ∧
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ),
      (∃ w : Fin m → ℝ, (∀ i ∈ supp x, ∑ k, A k i * w k = x i / |x i|) ∧
        ∀ i ∉ supp x, |∑ k, A k i * w k| < 1) →
      (∀ z, A *ᵥ z = A *ᵥ x → l1 x ≤ l1 z ∧ (l1 z = l1 x → ∀ i ∉ supp x, z i = 0)) ∧
      (Recovered A x ↔ LinearIndependent ℝ fun j : supp x => fun k => A k j)) := by
  have cert : ∃ w : Fin 1 → ℝ,
      (∀ i ∈ supp ![1, 1, 0], ∑ k, row k i * w k = ![1, 1, 0] i / |![1, 1, 0] i|) ∧
      ∀ i ∉ supp ![1, 1, 0], |∑ k, row k i * w k| < 1 := by
    refine ⟨![1], ?_, ?_⟩ <;> rw [supp_row] <;> intro i hi <;> fin_cases i <;>
      simp_all [row]
  have hne : (![2, 0, 0] : Fin 3 → ℝ) ≠ ![1, 1, 0] := fun h => by simpa using congrFun h 1
  have hA : row *ᵥ ![2, 0, 0] = row *ᵥ ![1, 1, 0] := by
    funext i; fin_cases i; norm_num [row, mulVec, dotProduct, Fin.sum_univ_three]
  have h2 : l1 ![2, 0, 0] = 2 := by simp [l1, Fin.sum_univ_three]
  have h1 : l1 ![1, 1, 0] = 2 := by norm_num [l1, Fin.sum_univ_three]
  refine ⟨cert, hne, hA, h2, h1, fun h => ?_, ?_⟩
  · have := h 1 3 row ![1, 1, 0] cert ![2, 0, 0] hne hA
    rw [h1, h2] at this
    exact lt_irrefl _ this
  · rintro m n A x ⟨w, hw, hs⟩
    have hc : Duality.Certificate A x w := ⟨hw, fun i hi => (hs i hi).le⟩
    exact ⟨fun z hz => ⟨Duality.bound hc hz, Duality.zero_outside hc hs hz⟩,
      independent_of_recovered, fun hi z hne hz => Duality.unique hc hs hi hne hz⟩

/-- The number of nonzero entries. -/
noncomputable def count (x : Fin n → ℝ) : ℕ := (supp x).card

lemma count_single (i : Fin n) {c : ℝ} (hc : c ≠ 0) : count (Pi.single i c) = 1 := by
  have : supp (Pi.single i c) = {i} := by
    ext j
    by_cases h : j = i <;> simp [mem_supp, h, hc]
  rw [count, this, card_singleton]

/-- `ana.sparse.false-zero.witness`. No absolutely homogeneous function, so no norm, agrees with
the number of nonzero entries, for any `n ≥ 1`: doubling `(1,0,…,0)` does not change the count.
What is true: the count is zero only at zero and satisfies the triangle inequality; for `n ≥ 2`
the vectors with count at most one are not a convex set, while the unit ball of every norm is
convex; and the sum of the absolute values is a norm. -/
theorem falseZero :
    (∀ n, 1 ≤ n → ¬ ∃ N : (Fin n → ℝ) → ℝ,
      (∀ (c : ℝ) x, N (c • x) = |c| * N x) ∧ ∀ x, N x = count x) ∧
    (∀ n (x : Fin n → ℝ), count x = 0 ↔ x = 0) ∧
    (∀ n (x y : Fin n → ℝ), count (x + y) ≤ count x + count y) ∧
    (∀ n, 2 ≤ n → ¬ Convex ℝ {x : Fin n → ℝ | count x ≤ 1}) ∧
    (∀ n (N : (Fin n → ℝ) → ℝ), (∀ (c : ℝ) x, N (c • x) = |c| * N x) →
      (∀ x y, N (x + y) ≤ N x + N y) → Convex ℝ {x | N x ≤ 1}) ∧
    (∀ n, (∀ x : Fin n → ℝ, l1 x = 0 ↔ x = 0) ∧
      (∀ (c : ℝ) (x : Fin n → ℝ), l1 (c • x) = |c| * l1 x) ∧
      ∀ x y : Fin n → ℝ, l1 (x + y) ≤ l1 x + l1 y) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun n => ⟨?_, ?_, l1_add_le⟩⟩
  · rintro n hn ⟨N, hom, hN⟩
    let i : Fin n := ⟨0, hn⟩
    have h := hom 2 (Pi.single i 1)
    rw [← Pi.single_smul, smul_eq_mul, mul_one, hN, hN, count_single i two_ne_zero,
      count_single i one_ne_zero] at h
    norm_num at h
  · intro n x
    rw [count, card_eq_zero, eq_empty_iff_forall_notMem]
    simp only [mem_supp, not_not]
    exact ⟨funext, fun h i => congrFun h i⟩
  · intro n x y
    refine (card_le_card fun i hi => ?_).trans (card_union_le _ _)
    rw [mem_union, mem_supp, mem_supp]
    by_contra! h
    exact mem_supp.mp hi (by simp [h.1, h.2])
  · intro n hn hc
    let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    have hij : i ≠ j := by simp [i, j]
    have half := hc (x := Pi.single i 1) (count_single i one_ne_zero).le
      (y := Pi.single j 1) (count_single j one_ne_zero).le
      (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    have hsub : ({i, j} : Finset (Fin n)) ⊆
        supp ((1 / 2 : ℝ) • Pi.single i 1 + (1 / 2 : ℝ) • Pi.single j 1) := by
      intro k hk
      rw [mem_supp]
      rcases mem_insert.mp hk with rfl | hk
      · simp [hij]
      · rw [mem_singleton.mp hk]
        simp [hij.symm]
    have := (card_le_card hsub).trans half
    rw [card_pair hij] at this
    omega
  · intro n N hom tri x hx y hy a b ha hb hab
    change N x ≤ 1 at hx
    change N y ≤ 1 at hy
    change N (a • x + b • y) ≤ 1
    have := tri (a • x) (b • y)
    rw [hom, hom, abs_of_nonneg ha, abs_of_nonneg hb] at this
    nlinarith
  · intro x
    rw [l1, sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg _]
    simp only [mem_univ, true_implies, abs_eq_zero]
    exact ⟨funext, fun h i => congrFun h i⟩
  · intro c x
    simp only [l1, Pi.smul_apply, smul_eq_mul, abs_mul, mul_sum]

end Arche.Lessons.Sparse.Refuted
