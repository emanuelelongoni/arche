import Arche.Lessons.FiniteChance.Deviations

open Finset Filter Topology
open Arche.Lessons.FiniteChance.Space Arche.Lessons.FiniteChance.Expectation
noncomputable section
namespace Arche.Lessons.Cooperation.Jury

/-- The probability of one decision: `true` is the correct one. -/
def weight (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

lemma weight_sum (p : ℝ) : ∑ b, weight p b = 1 := by simp [weight]

/-- The number of correct decisions. -/
def votes {n : ℕ} (s : Fin n → Bool) : ℕ := #{i | s i = true}

/-- `n` jurors with decisions `X i` on a finite probability space: each is right with the
probability `p`, and the decisions are independent. -/
structure Jurors {Ω : Type} [Fintype Ω] (μ : Law Ω) (p : ℝ) {n : ℕ} (X : Fin n → Ω → Bool) :
    Prop where
  right : ∀ i, P μ (fun ω => X i ω = true) = p
  indep : ∀ s : Fin n → Bool, P μ (fun ω => ∀ i, X i ω = s i) = ∏ i, P μ (fun ω => X i ω = s i)

/-- `P_m`: the total weight of the outcomes in which more than half of `2m+1` jurors are right. -/
def majority (p : ℝ) (m : ℕ) : ℝ :=
  ∑ s : Fin (2 * m + 1) → Bool with 2 * m + 1 < 2 * votes s, ∏ i, weight p (s i)

section model
variable {Ω : Type} [Fintype Ω] {μ : Law Ω} {p : ℝ} {n : ℕ} {X : Fin n → Ω → Bool}

lemma Jurors.single (h : Jurors μ p X) (i : Fin n) (b : Bool) :
    P μ (fun ω => X i ω = b) = weight p b := by
  cases b
  · have t : P μ (fun ω => X i ω = false) + P μ (fun ω => X i ω = true) = 1 := by
      rw [← μ.total]
      unfold P E
      rw [← sum_add_distrib]
      refine sum_congr rfl fun ω _ => ?_
      cases e : X i ω <;> simp [e]
    rw [h.right] at t
    simp only [weight]
    norm_num
    linarith
  · simpa [weight] using h.right i

/-- An event about the decisions of independent jurors has the probability given by `weight`. -/
lemma Jurors.event (h : Jurors μ p X) (A : (Fin n → Bool) → Prop) [DecidablePred A] :
    P μ (fun ω => A fun i => X i ω) = ∑ s with A s, ∏ i, weight p (s i) := by
  have pattern (s : Fin n → Bool) :
      ∏ i, weight p (s i) = ∑ ω, if (fun i => X i ω) = s then μ.w ω else 0 := by
    rw [prod_congr rfl fun i _ => (h.single i (s i)).symm, ← h.indep]
    simp [P, E, funext_iff]
  simp_rw [pattern]
  rw [sum_comm]
  unfold P E
  refine sum_congr rfl fun ω _ => ?_
  simp [sum_ite_eq]

end model

/-- The product law on the outcomes of `n` jurors. -/
def outcomes {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) : Law (Fin n → Bool) where
  w s := ∏ i, weight p (s i)
  pos s := prod_nonneg fun i _ => by unfold weight; split <;> linarith
  total := by
    rw [← Fintype.prod_sum (fun (_ : Fin n) b => weight p b)]
    simp only [weight_sum, prod_const_one]

section moments
variable {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {n : ℕ}

-- The mean of a function of one decision, and of a product for two different jurors.
lemma mean_one (i : Fin n) (f : Bool → ℝ) :
    E (outcomes h0 h1 n) (fun s => f (s i)) = ∑ b, f b * weight p b := by
  have e (s : Fin n → Bool) : f (s i) * ∏ k, weight p (s k) =
      ∏ k, (if k = i then f (s k) else 1) * weight p (s k) := by
    rw [prod_mul_distrib, prod_ite_eq' univ i, ite_eq_left (mem_univ i)]
  simp only [E, outcomes, e]
  rw [← Fintype.prod_sum (fun k b => (if k = i then f b else 1) * weight p b)]
  rw [prod_eq_single i]
  · simp
  · intro k _ ne
    simp only [ite_eq_right ne, one_mul, weight_sum]
  · simp

lemma mean_two {i j : Fin n} (ne : i ≠ j) (f g : Bool → ℝ) :
    E (outcomes h0 h1 n) (fun s => f (s i) * g (s j)) =
      E (outcomes h0 h1 n) (fun s => f (s i)) * E (outcomes h0 h1 n) (fun s => g (s j)) := by
  have e (s : Fin n → Bool) : f (s i) * g (s j) * ∏ k, weight p (s k) =
      ∏ k, (if k = i then f (s k) else 1) * (if k = j then g (s k) else 1) * weight p (s k) := by
    rw [prod_mul_distrib, prod_mul_distrib, prod_ite_eq' univ i, prod_ite_eq' univ j,
      ite_eq_left (mem_univ i), ite_eq_left (mem_univ j)]
  rw [mean_one, mean_one]
  simp only [E, outcomes, e]
  rw [← Fintype.prod_sum (fun k b =>
    (if k = i then f b else 1) * (if k = j then g b else 1) * weight p b)]
  rw [prod_eq_mul i j ne]
  · simp [ne, ne.symm]
  · rintro k _ ⟨a, b⟩
    simp only [ite_eq_right a, ite_eq_right b, one_mul, weight_sum]
  · simp
  · simp

/-- The coordinates of the product law are such jurors. -/
lemma outcomes_jurors : Jurors (outcomes h0 h1 n) p (fun i s => s i) := by
  classical
  have one (i : Fin n) (b : Bool) : P (outcomes h0 h1 n) (fun s => s i = b) = weight p b := by
    have t := mean_one h0 h1 i (fun c => if c = b then 1 else 0)
    simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true] at t
    rw [← t]
    unfold P
    congr!
  refine ⟨fun i => by simp [one, weight], fun s => ?_⟩
  simp_rw [one]
  simp [P, E, outcomes, ← funext_iff]

/-- The decision of juror `i` as a number. -/
def right (i : Fin n) (s : Fin n → Bool) : ℝ := if s i then 1 else 0

lemma right_mean (i : Fin n) : E (outcomes h0 h1 n) (right i) = p :=
  (mean_one h0 h1 i fun b => if b then 1 else 0).trans (by simp [weight])

lemma right_variance (i : Fin n) : variance (outcomes h0 h1 n) (right i) = p * (1 - p) := by
  unfold variance
  rw [right_mean]
  refine (mean_one h0 h1 i fun b => ((if b then 1 else 0) - p) ^ 2).trans ?_
  simp [weight]
  ring

lemma right_indep : Pairwise fun i j : Fin n =>
    indep (outcomes h0 h1 n) (right i) (right j) := by
  classical
  intro i j ne x y
  have t := mean_two h0 h1 ne (fun b => if (if b then (1 : ℝ) else 0) = x then 1 else 0)
    (fun b => if (if b then (1 : ℝ) else 0) = y then 1 else 0)
  unfold P right
  convert t using 2
  ext s
  by_cases a : (if s i = true then (1 : ℝ) else 0) = x <;>
    by_cases b : (if s j = true then (1 : ℝ) else 0) = y <;> simp only [a, b] <;> simp

lemma votes_sum (s : Fin n → Bool) : (votes s : ℝ) = ∑ i, right i s := by
  simp [votes, right]

end moments

-- Step 1. The number of correct decisions is `k` with the binomial probability.
def exactly (p : ℝ) (n k : ℕ) : ℝ := ∑ s : Fin n → Bool with votes s = k, ∏ i, weight p (s i)

lemma outcomes_card (n k : ℕ) : #{s : Fin n → Bool | votes s = k} = n.choose k := by
  rw [← Fintype.card_fin n, ← card_univ, ← card_powersetCard, card_univ, Fintype.card_fin]
  refine card_nbij' (fun s => univ.filter fun i => s i = true) (fun T i => decide (i ∈ T)) ?_ ?_ ?_ ?_
  · intro s hs
    exact mem_coe.mpr (mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hs).2⟩)
  · intro T hT
    exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, by
      simpa [votes] using (mem_powersetCard.mp (mem_coe.mp hT)).2⟩)
  · intro s _
    ext i
    simp
  · intro T _
    ext i
    simp

lemma exactly_eq (p : ℝ) (n k : ℕ) :
    exactly p n k = n.choose k * p ^ k * (1 - p) ^ (n - k) := by
  have each (s : Fin n → Bool) (h : votes s = k) :
      ∏ i, weight p (s i) = p ^ k * (1 - p) ^ (n - k) := by
    have c := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => s i = true)
    rw [card_univ, Fintype.card_fin] at c
    have c' : #{i | ¬ s i = true} = n - k := by unfold votes at h; omega
    simp only [weight]
    rw [prod_ite, prod_const, prod_const, c', ← h]
    rfl
  unfold exactly
  rw [sum_congr rfl fun s hs => each s (mem_filter.mp hs).2, sum_const, outcomes_card, nsmul_eq_mul]
  ring

lemma votes_cons {n : ℕ} (b : Bool) (s : Fin n → Bool) :
    votes (Fin.cons b s : Fin (n + 1) → Bool) = (if b then 1 else 0) + votes s := by
  simp only [votes, card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

lemma sum_cons {n : ℕ} (F : (Fin (n + 1) → Bool) → ℝ) :
    ∑ s, F s = ∑ b, ∑ s : Fin n → Bool, F (Fin.cons b s) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type]
  rfl

-- With two more jurors a wrong majority is rescued or a correct one is lost.
lemma two_more (p : ℝ) (n m : ℕ) :
    (∑ s : Fin (n + 2) → Bool with m + 1 < votes s, ∏ i, weight p (s i)) -
      ∑ s : Fin n → Bool with m < votes s, ∏ i, weight p (s i) =
    exactly p n m * p ^ 2 - exactly p n (m + 1) * (1 - p) ^ 2 := by
  unfold exactly
  simp only [sum_filter]
  rw [sum_cons]
  simp_rw [sum_cons (n := n)]
  simp only [Fintype.sum_bool, votes_cons, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  generalize ∏ i, weight p (s i) = w
  have cases : votes s < m ∨ votes s = m ∨ votes s = m + 1 ∨ m + 1 < votes s := by omega
  rcases cases with h | h | h | h
  · simp [show ¬ m < votes s by omega, show ¬ m + 1 < 1 + (1 + votes s) by omega,
      show ¬ m + 1 < 1 + votes s by omega, show ¬ m + 1 < votes s by omega,
      show votes s ≠ m by omega, show votes s ≠ m + 1 by omega]
  · simp [weight, h, show m + 1 < 1 + (1 + m) by omega, show ¬ m + 1 < 1 + m by omega]
    ring
  · simp [weight, h, show m + 1 < 1 + (1 + (m + 1)) by omega, show m + 1 < 1 + (m + 1) by omega]
    ring
  · simp [weight, h, show m < votes s by omega, show m + 1 < 1 + (1 + votes s) by omega,
      show m + 1 < 1 + votes s by omega, show votes s ≠ m by omega, show votes s ≠ m + 1 by omega]
    ring

lemma majority_eq (p : ℝ) (m : ℕ) : majority p m =
    ∑ s : Fin (2 * m + 1) → Bool with m < votes s, ∏ i, weight p (s i) := by
  unfold majority
  rw [filter_congr fun s _ => show 2 * m + 1 < 2 * votes s ↔ m < votes s by omega]

lemma step (p : ℝ) (m : ℕ) : majority p (m + 1) - majority p m =
    (2 * m + 1).choose m * (p * (1 - p)) ^ (m + 1) * (p - (1 - p)) := by
  rw [majority_eq, majority_eq]
  refine (two_more p (2 * m + 1) m).trans ?_
  rw [exactly_eq, exactly_eq, Nat.choose_symm_half, show 2 * m + 1 - m = m + 1 by omega,
    show 2 * m + 1 - (m + 1) = m by omega, mul_pow]
  ring

lemma one_juror (p : ℝ) : majority p 0 = p := by
  have e : majority p 0 = exactly p 1 1 := by
    unfold majority exactly
    refine sum_congr (filter_congr fun s _ => ?_) fun _ _ => rfl
    have : votes s ≤ 1 := (card_le_univ _).trans_eq (by simp)
    omega
  rw [e, exactly_eq]
  simp

lemma increasing {p : ℝ} (hp : 1 / 2 < p) (h1 : p < 1) : StrictMono (majority p) := by
  refine strictMono_nat_of_lt_succ fun m => sub_pos.mp ?_
  rw [step]
  have a : 0 < p * (1 - p) := mul_pos (by linarith) (by linarith)
  have b : 0 < p - (1 - p) := by linarith
  have c : 0 < (2 * m + 1).choose m := Nat.choose_pos (by omega)
  positivity

-- Step 2. Chebyshev's inequality for the number of correct decisions.
lemma wrong_le {p : ℝ} (hp : 1 / 2 < p) (h1 : p ≤ 1) (m : ℕ) :
    1 - majority p m ≤ 1 / (4 * (2 * m + 1 : ℕ) * (p - 1 / 2) ^ 2) := by
  have h0 : 0 ≤ p := by linarith
  let n := 2 * m + 1
  let μ := outcomes h0 h1 n
  let S := fun s : Fin n → Bool => ∑ i, right i s
  have npos : (0 : ℝ) < n := by exact_mod_cast Nat.succ_pos _
  have mean : E μ S = n * p := by
    rw [show E μ S = _ from sums μ univ right]
    simp [μ, right_mean]
  have var : variance μ S = n * (p * (1 - p)) := by
    rw [show variance μ S = _ from addVariance μ right (right_indep h0 h1)]
    simp [μ, right_variance]
  have small : variance μ S ≤ n / 4 := by
    rw [var]
    nlinarith [mul_nonneg npos.le (sq_nonneg (p - 1 / 2))]
  have gap : 0 < n * (p - 1 / 2) := mul_pos npos (by linarith)
  have good : P μ (fun s => n < 2 * votes s) = majority p m :=
    (outcomes_jurors h0 h1).event (fun s => n < 2 * votes s)
  have split : 1 - majority p m = P μ (fun s => ¬ n < 2 * votes s) := by
    rw [← good, sub_eq_iff_eq_add, ← μ.total]
    unfold P E
    rw [← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    by_cases h : n < 2 * votes s <;> simp [h]
  rw [split]
  calc
    _ ≤ P μ (fun s => n * (p - 1 / 2) ≤ |S s - E μ S|) := by
      refine eventMono μ fun s h => ?_
      have h' : 2 * (votes s : ℝ) ≤ n := by exact_mod_cast not_lt.mp h
      rw [votes_sum] at h'
      rw [mean, abs_sub_comm]
      refine le_trans ?_ (le_abs_self _)
      change 2 * S s ≤ n at h'
      linarith
    _ ≤ variance μ S / (n * (p - 1 / 2)) ^ 2 := FiniteChance.Deviations.chebyshev μ S gap
    _ ≤ (n / 4) / (n * (p - 1 / 2)) ^ 2 := div_le_div_of_nonneg_right small (sq_nonneg _)
    _ = _ := by
      have : p - 1 / 2 ≠ 0 := by linarith
      change _ = 1 / (4 * (n : ℝ) * (p - 1 / 2) ^ 2)
      field_simp

lemma limit {p : ℝ} (hp : 1 / 2 < p) (h1 : p ≤ 1) : Tendsto (majority p) atTop (𝓝 1) := by
  have up (m : ℕ) : majority p m ≤ 1 := by
    have h0 : 0 ≤ p := by linarith
    rw [← (outcomes h0 h1 (2 * m + 1)).total]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun s _ _ => (outcomes h0 h1 _).pos s
  have zero : Tendsto (fun m : ℕ => 1 / (4 * ((2 * m + 1 : ℕ) : ℝ) * (p - 1 / 2) ^ 2)) atTop
      (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    refine Tendsto.atTop_mul_const (by have : 0 < p - 1 / 2 := by linarith
                                       positivity) ?_
    refine Tendsto.const_mul_atTop (by norm_num) (tendsto_natCast_atTop_atTop.comp ?_)
    exact tendsto_atTop_mono (fun m => show m ≤ 2 * m + 1 by omega) tendsto_id
  have low : Tendsto (fun m : ℕ => 1 - 1 / (4 * ((2 * m + 1 : ℕ) : ℝ) * (p - 1 / 2) ^ 2)) atTop
      (𝓝 1) := by simpa using tendsto_const_nhds.sub zero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds
    (fun m => by linarith [wrong_le hp h1 m]) up

/-- comb.cooperation.jury.proof (Condorcet). The first part says that `majority p m` is the
probability `P_m` of the statement, for all independent jurors on any finite probability space,
and that such jurors exist. Then come parts (a) and (b). -/
theorem condorcet {p : ℝ} (hp : 1 / 2 < p) (h1 : p ≤ 1) :
    (∀ m, (∀ (Ω : Type) [Fintype Ω] (μ : Law Ω) (X : Fin (2 * m + 1) → Ω → Bool), Jurors μ p X →
        P μ (fun ω => 2 * m + 1 < 2 * #{i | X i ω = true}) = majority p m) ∧
      ∃ (Ω : Type) (_ : Fintype Ω) (μ : Law Ω) (X : Fin (2 * m + 1) → Ω → Bool), Jurors μ p X) ∧
    (∀ m, majority p (m + 1) - majority p m =
      (2 * m + 1).choose m * (p * (1 - p)) ^ (m + 1) * (p - (1 - p))) ∧
    majority p 0 = p ∧ (p < 1 → StrictMono (majority p)) ∧
    Tendsto (majority p) atTop (𝓝 1) :=
  ⟨fun m => ⟨fun _ _ _ _ h => h.event fun s => 2 * m + 1 < 2 * votes s,
      _, _, _, _, outcomes_jurors (by linarith) h1⟩,
    step p, one_juror p, increasing hp, limit hp h1⟩

end Arche.Lessons.Cooperation.Jury
