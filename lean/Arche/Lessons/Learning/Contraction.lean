import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic

/-!
# Random signs and contractions

`prob.learning.contraction.proof`. The expectation over `n` independent signs is the mean over the
`2 ^ n` functions `Fin n → Bool`.
-/

namespace Arche.Lessons.Learning.Contraction

open Finset

variable {n : ℕ}

/-- The sign that belongs to a truth value. -/
def sign (b : Bool) : ℝ := if b then 1 else -1

/-- The mean over all `2 ^ n` choices of the signs. -/
noncomputable def mean (f : (Fin n → Bool) → ℝ) : ℝ := (∑ s, f s) / 2 ^ n

/-- The Rademacher average of a set of vectors. -/
noncomputable def average (A : Set (Fin n → ℝ)) : ℝ :=
  mean fun s => ⨆ a : A, 1 / (n : ℝ) * ∑ i, sign (s i) * (a : Fin n → ℝ) i

theorem abs_sign (b : Bool) : |sign b| = 1 := by cases b <;> simp [sign]

/-- Step 1. The two suprema for one sign. The set `B` of pairs is the range of `(u, v)`; it is
enough that `u` and `v` are bounded. -/
theorem one_sign {ι : Type*} [Nonempty ι] (u v : ι → ℝ) {M : ℝ} (hu : ∀ a, |u a| ≤ M)
    (hv : ∀ a, |v a| ≤ M) {L : ℝ} (hL : 0 ≤ L) (ψ : ℝ → ℝ)
    (hψ : ∀ s t, |ψ s - ψ t| ≤ L * |s - t|) :
    (⨆ a, (u a + ψ (v a))) + ⨆ a, (u a - ψ (v a)) ≤
      (⨆ a, (u a + L * v a)) + ⨆ a, (u a - L * v a) := by
  have hLv : ∀ a, |L * v a| ≤ L * M := fun a => by
    rw [abs_mul, abs_of_nonneg hL]
    exact mul_le_mul_of_nonneg_left (hv a) hL
  have b1 : BddAbove (Set.range fun a => u a + L * v a) := by
    refine ⟨M + L * M, ?_⟩
    rintro _ ⟨a, rfl⟩
    exact add_le_add ((le_abs_self _).trans (hu a)) ((le_abs_self _).trans (hLv a))
  have b2 : BddAbove (Set.range fun a => u a - L * v a) := by
    refine ⟨M + L * M, ?_⟩
    rintro _ ⟨a, rfl⟩
    have h1 := (le_abs_self _).trans (hu a)
    have h2 := (neg_abs_le _).trans' (neg_le_neg (hLv a))
    simp only
    linarith
  -- the left side is a supremum over two independent points
  apply ciSup_add_ciSup_le
  intro a b
  have h := (le_abs_self _).trans (hψ (v a) (v b))
  rcases le_total (v b) (v a) with hab | hab
  · have h1 := le_ciSup b1 a
    have h2 := le_ciSup b2 b
    rw [abs_of_nonneg (sub_nonneg.2 hab)] at h
    linarith
  · have h1 := le_ciSup b1 b
    have h2 := le_ciSup b2 a
    rw [abs_of_nonpos (sub_nonpos.2 hab)] at h
    linarith

/-- The mean over all signs is the mean over the signs other than the one at `k`, taken for the
sum of the two values at `k`. -/
theorem mean_update (k : Fin n) (f : (Fin n → Bool) → ℝ) :
    mean f = mean fun s => (f (Function.update s k true) + f (Function.update s k false)) / 2 := by
  unfold mean
  congr 1
  rw [← sum_div, eq_div_iff two_ne_zero, sum_add_distrib]
  -- flipping the sign at `k` permutes the choices
  let flip : (Fin n → Bool) → (Fin n → Bool) := fun s => Function.update s k (!s k)
  have hflip : Function.Involutive flip := by
    intro s
    simp [flip]
  have e : ∑ s, f (flip s) = ∑ s, f s := Equiv.sum_comp hflip.toPerm f
  rw [mul_two]
  nth_rewrite 2 [← e]
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  cases h : s k
  · have h1 : Function.update s k false = s := by rw [← h, Function.update_eq_self]
    simp only [flip, h, h1, Bool.not_false]
    ring
  · have h1 : Function.update s k true = s := by rw [← h, Function.update_eq_self]
    simp only [flip, h, h1, Bool.not_true]

variable (L : ℝ) (φ : Fin n → ℝ → ℝ)

/-- The number `σ_i L a_i` for `i < k` and `σ_i φ_i (a_i)` for the other `i`. -/
def term (k : ℕ) (a : Fin n → ℝ) (i : Fin n) : ℝ := if (i : ℕ) < k then L * a i else φ i (a i)

/-- The average `R_k` of the second step: the first `k` coordinates are replaced. -/
noncomputable def R (A : Set (Fin n → ℝ)) (k : ℕ) : ℝ :=
  mean fun s => ⨆ a : A, 1 / (n : ℝ) * ∑ i, sign (s i) * term L φ k (a : Fin n → ℝ) i

variable {L φ}

/-- Step 2: replacing one coordinate does not lower the average. -/
theorem R_le_succ {A : Set (Fin n → ℝ)} (hne : A.Nonempty) (hA : Bornology.IsBounded A)
    (hL : 0 ≤ L) (hφ : ∀ i s t, |φ i s - φ i t| ≤ L * |s - t|) (k : Fin n) :
    R L φ A k ≤ R L φ A (k + 1) := by
  have : Nonempty A := hne.to_subtype
  obtain ⟨M, hM⟩ := hA.exists_norm_le
  have hMi : ∀ a : A, ∀ i, |(a : Fin n → ℝ) i| ≤ M := fun a i =>
    (norm_le_pi_norm (a : Fin n → ℝ) i).trans (hM a a.2)
  have hn : (0 : ℝ) ≤ 1 / n := by positivity
  unfold R
  rw [mean_update k, mean_update k (fun s => ⨆ a : A, _)]
  unfold mean
  refine div_le_div_of_nonneg_right (sum_le_sum fun s _ => ?_) (by positivity)
  refine div_le_div_of_nonneg_right ?_ two_pos.le
  -- `u` is the sum of the terms with `i ≠ k`
  let u : A → ℝ := fun a => ∑ i ∈ univ.erase k, sign (s i) * term L φ k (a : Fin n → ℝ) i
  let v : A → ℝ := fun a => (a : Fin n → ℝ) k
  have split : ∀ (b : Bool) (a : A),
      (∑ i, sign (Function.update s k b i) * term L φ k (a : Fin n → ℝ) i =
        u a + sign b * φ k (v a)) ∧
      ∑ i, sign (Function.update s k b i) * term L φ (k + 1) (a : Fin n → ℝ) i =
        u a + sign b * (L * v a) := by
    intro b a
    constructor
    · rw [← sum_erase_add _ _ (mem_univ k)]
      congr 1
      · refine sum_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (ne_of_mem_erase hi)]
      · simp [term, v]
    · rw [← sum_erase_add _ _ (mem_univ k)]
      congr 1
      · refine sum_congr rfl fun i hi => ?_
        have hik : (i : ℕ) ≠ k := fun h => ne_of_mem_erase hi (Fin.ext h)
        rw [Function.update_of_ne (ne_of_mem_erase hi)]
        have : (i : ℕ) < k + 1 ↔ (i : ℕ) < k := by omega
        simp only [term, this]
      · simp [term, v]
  -- the pairs `(u, v)` are bounded
  obtain ⟨C, hC⟩ : ∃ C, ∀ a, |u a| ≤ C := by
    refine ⟨∑ i ∈ univ.erase k, (|φ i 0| + L * M), fun a => ?_⟩
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_sign, one_mul]
    have h1 := mul_le_mul_of_nonneg_left (hMi a i) hL
    unfold term
    split_ifs
    · rw [abs_mul, abs_of_nonneg hL]
      exact h1.trans (le_add_of_nonneg_left (abs_nonneg _))
    · have h2 := hφ i ((a : Fin n → ℝ) i) 0
      rw [sub_zero] at h2
      have h3 := abs_sub_abs_le_abs_sub (φ i ((a : Fin n → ℝ) i)) (φ i 0)
      linarith
  have step := one_sign u v (M := max C M) (fun a => (hC a).trans (le_max_left _ _))
    (fun a => (hMi a k).trans (le_max_right _ _)) hL (φ k) (hφ k)
  simp only [fun b a => (split b a).1, fun b a => (split b a).2]
  rw [← Real.mul_iSup_of_nonneg hn, ← Real.mul_iSup_of_nonneg hn, ← Real.mul_iSup_of_nonneg hn,
    ← Real.mul_iSup_of_nonneg hn, ← mul_add, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hn
  simpa [sign, sub_eq_add_neg] using step

/-- `prob.learning.contraction.proof`. Let `A` be a nonempty bounded set of vectors, possibly
infinite, and let the `φ i` have the Lipschitz constant `L ≥ 0`. Then the Rademacher average of
the set of all `(φ_1 (a_1), …, φ_n (a_n))` is at most `L` times that of `A`. -/
theorem contraction (A : Set (Fin n → ℝ)) (hne : A.Nonempty) (hA : Bornology.IsBounded A)
    (L : ℝ) (hL : 0 ≤ L) (φ : Fin n → ℝ → ℝ) (hφ : ∀ i s t, |φ i s - φ i t| ≤ L * |s - t|) :
    average ((fun a i => φ i (a i)) '' A) ≤ L * average A := by
  have : Nonempty A := hne.to_subtype
  have h0 : average ((fun a i => φ i (a i)) '' A) = R L φ A 0 := by
    unfold average R
    congr 1
    funext s
    simp only [term, Nat.not_lt_zero, ite_false]
    exact (Set.imageFactorization_surjective (f := fun (a : Fin n → ℝ) i => φ i (a i))
      (s := A)).iSup_comp
      (g := fun a : ↥((fun (a : Fin n → ℝ) i => φ i (a i)) '' A) =>
        1 / (n : ℝ) * ∑ i, sign (s i) * (a : Fin n → ℝ) i) |>.symm
  have h1 : R L φ A n = L * average A := by
    unfold average R mean
    rw [← mul_div_assoc, mul_sum]
    congr 1
    refine sum_congr rfl fun s _ => ?_
    rw [Real.mul_iSup_of_nonneg hL]
    refine iSup_congr fun a => ?_
    simp only [term, Fin.is_lt, ite_true]
    have : ∑ i, sign (s i) * (L * (a : Fin n → ℝ) i) = L * ∑ i, sign (s i) * (a : Fin n → ℝ) i := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [this]
    ring
  have h2 : ∀ k ≤ n, R L φ A 0 ≤ R L φ A k := by
    intro k
    induction k with
    | zero => exact fun _ => le_rfl
    | succ k ih => exact fun hk => (ih (by omega)).trans (R_le_succ hne hA hL hφ ⟨k, hk⟩)
  rw [h0, ← h1]
  exact h2 n le_rfl

/-- The remark in the statement: the Rademacher average is at least `0`. -/
theorem average_nonneg (A : Set (Fin n → ℝ)) (hne : A.Nonempty) (hA : Bornology.IsBounded A) :
    0 ≤ average A := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨M, hM⟩ := hA.exists_norm_le
  have zero : mean (fun s : Fin n → Bool => 1 / (n : ℝ) * ∑ i, sign (s i) * a i) = 0 := by
    unfold mean
    rw [← mul_sum, sum_comm]
    have : ∀ i, ∑ s : Fin n → Bool, sign (s i) * a i = 0 := by
      intro i
      let flip : (Fin n → Bool) → (Fin n → Bool) := fun s => Function.update s i (!s i)
      have hflip : Function.Involutive flip := by
        intro s
        simp [flip]
      have e : ∑ s, sign (flip s i) * a i = ∑ s : Fin n → Bool, sign (s i) * a i :=
        Equiv.sum_comp hflip.toPerm fun s : Fin n → Bool => sign (s i) * a i
      have e2 : ∑ s, sign (flip s i) * a i = -∑ s : Fin n → Bool, sign (s i) * a i := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun s _ => ?_
        cases h : s i <;> simp [flip, h, sign]
      linarith
    simp [this]
  rw [← zero]
  unfold average mean
  refine div_le_div_of_nonneg_right (sum_le_sum fun s _ => ?_) (by positivity)
  refine le_ciSup (f := fun a : A => 1 / (n : ℝ) * ∑ i, sign (s i) * (a : Fin n → ℝ) i) ?_ ⟨a, ha⟩
  refine ⟨1 / (n : ℝ) * ∑ _i : Fin n, M, ?_⟩
  rintro _ ⟨b, rfl⟩
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by positivity)
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_sign, one_mul]
  exact (norm_le_pi_norm (b : Fin n → ℝ) i).trans (hM b b.2)

end Arche.Lessons.Learning.Contraction
