import Mathlib
import Arche.Lessons.RandomGraphs.Pairs
import Arche.Lessons.RandomGraphs.Logs

/-! The number of isolated points of `G(n, (ln n + c) / n)` tends to a Poisson distribution. -/

noncomputable section
open Finset SimpleGraph Filter
open scoped Classical Topology
namespace Arche.Lessons.RandomGraphs.Isolated
open Arche.Lessons.FiniteChance Arche.Lessons.RandomGraphs.Shared
open Arche.Lessons.RandomGraphs.Pairs Arche.Lessons.RandomGraphs.Logs

/-- The number of the vertices on which no edge lies. -/
def count {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := #(univ.filter fun v => ∀ w, ¬ G.Adj v w)

/-! ### Step 1 -/

/-- The probability that all vertices in `K` are isolated. -/
lemma prob_isolated {n : ℕ} (p : ℝ) (K : Finset (Fin n)) :
    prob p (fun G : SimpleGraph (Fin n) => ∀ v ∈ K, ∀ w, ¬ G.Adj v w) =
      (1 - p) ^ (#K * (n - #K) + (#K).choose 2) := by
  have e := card_touching K
  rw [Fintype.card_fin] at e
  rw [← e, ← avoids p (touching K) not_isDiag_of_mem_touching]
  congr 1
  funext G
  refine propext ⟨fun h e => ?_, fun h v hv w a =>
    h s(v, w) (mem_touching.mpr ⟨a.ne, .inl hv⟩) a⟩
  induction e with
  | _ u v =>
    intro he a
    rcases (mem_touching.mp he).2 with hu | hv
    · exact h u hu v a
    · exact h v hv u a.symm

/-- The binomial coefficient counts the sets of `k` isolated vertices. -/
lemma mean_choose (n k : ℕ) (p : ℝ) :
    mean p (fun G : SimpleGraph (Fin n) => ((count G).choose k : ℝ)) =
      n.choose k * (1 - p) ^ (k * (n - k) + k.choose 2) := by
  have c : ∀ G : SimpleGraph (Fin n), (count G).choose k =
      #((univ.powersetCard k).filter fun K : Finset (Fin n) => ∀ v ∈ K, ∀ w, ¬ G.Adj v w) := by
    intro G
    rw [count, ← card_powersetCard]
    congr 1
    ext K
    simp only [mem_powersetCard, mem_filter, subset_iff, mem_univ, true_and]
    tauto
  have e := mean_card p ((univ : Finset (Fin n)).powersetCard k)
    fun K G => ∀ v ∈ K, ∀ w, ¬ G.Adj v w
  simp_rw [c]
  refine e.trans ?_
  rw [sum_congr rfl fun K hK => by rw [prob_isolated, (mem_powersetCard.mp hK).2]]
  simp

/-- Step 1: the limit of the expected number of sets of `k` isolated vertices. -/
lemma sets (c : ℝ) (k : ℕ) :
    Tendsto (fun n => mean (critical c n) fun G : SimpleGraph (Fin n) => ((count G).choose k : ℝ))
      atTop (𝓝 (Real.exp (-c) ^ k / k.factorial)) := by
  have a := ProbabilityTheory.tendsto_choose_mul_pow_atTop k (pow_critical c)
  have one : Tendsto (fun n => 1 - critical c n) atTop (𝓝 1) := by
    simpa using (critical_zero c).const_sub 1
  have b := (a.mul (one.pow (k.choose 2))).div (one.pow (k * k)) (by simp)
  simp only [one_pow, mul_one, div_one] at b
  refine b.congr' ?_
  filter_upwards [critical_half c, eventually_ge_atTop k] with n h hn
  have pos : 0 < 1 - critical c n := by linarith
  rw [mean_choose, Pi.div_apply, div_eq_iff (by positivity), ← pow_mul, mul_assoc, mul_assoc,
    ← pow_add, ← pow_add]
  congr 2
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left]
  ring

/-! ### Step 2 -/

/-- The alternating sum for one value `x`. -/
lemma alternating (j m x : ℕ) :
    ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * (j + i).choose j * x.choose (j + i) =
      if x = j then 1 else if x < j then 0 else
        (-1 : ℝ) ^ m * (x.choose j * (x - j - 1).choose m) := by
  have e : ∀ i, (-1 : ℝ) ^ i * (j + i).choose j * x.choose (j + i) =
      x.choose j * ((-1) ^ i * (x - j).choose i) := fun i => by
    have h := Nat.choose_mul (n := x) (Nat.le_add_right j i)
    rw [Nat.add_sub_cancel_left] at h
    have h : (x.choose (j + i) : ℝ) * (j + i).choose j = x.choose j * (x - j).choose i := by
      exact_mod_cast h
    linear_combination (-1 : ℝ) ^ i * h
  rw [sum_congr rfl fun i _ => e i, ← mul_sum]
  split_ifs with h1 h2
  · subst h1
    rw [sum_range_succ']
    simp
  · simp [Nat.choose_eq_zero_of_lt h2]
  · obtain ⟨y, rfl⟩ : ∃ y, x = j + (y + 1) := ⟨x - j - 1, by omega⟩
    have h : (∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * (y + 1).choose i) = (-1) ^ m * y.choose m := by
      exact_mod_cast Int.alternating_sum_range_choose_eq_choose (n := y) (m := m)
    rw [Nat.add_sub_cancel_left, h, Nat.add_sub_cancel]
    ring

/-- The alternating sum `S_m` of Step 2, with `k = j + i`. -/
def S {Ω : Type} [Fintype Ω] (P : Space.Law Ω) (X : Ω → ℕ) (j m : ℕ) : ℝ :=
  ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * (j + i).choose j *
    Space.E P fun ω => ((X ω).choose (j + i) : ℝ)

/-- Step 2: for even `m` the sum is an upper bound for `P(X = j)`, for odd `m` a lower bound. So
the probability lies between two consecutive sums. -/
lemma between {Ω : Type} [Fintype Ω] (P : Space.Law Ω) (X : Ω → ℕ) (j m : ℕ) :
    (Even m → Space.P P (fun ω => X ω = j) ≤ S P X j m) ∧
    (Odd m → S P X j m ≤ Space.P P fun ω => X ω = j) := by
  have e : S P X j m = Space.E P fun ω => if X ω = j then 1 else if X ω < j then 0 else
      (-1 : ℝ) ^ m * ((X ω).choose j * (X ω - j - 1).choose m) := by
    simp_rw [← alternating]
    rw [Space.sums]
    refine sum_congr rfl fun i _ => ?_
    simp only [Space.E, mul_sum, mul_assoc]
  rw [e]
  constructor <;> intro hm <;> refine Space.mono P fun ω => ?_
  · rw [hm.neg_one_pow]
    split_ifs <;> first | exact le_rfl | positivity
  · rw [hm.neg_one_pow]
    split_ifs
    · exact le_rfl
    · exact le_rfl
    · rw [neg_one_mul, neg_nonpos]; positivity

/-- Step 2 for a function of the random graph. -/
lemma betweenGraphs {V : Type} [Fintype V] {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (X : SimpleGraph V → ℕ) (j m : ℕ) :
    let s := ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * (j + i).choose j *
      mean p fun G => ((X G).choose (j + i) : ℝ)
    (Even m → prob p (fun G => X G = j) ≤ s) ∧ (Odd m → s ≤ prob p fun G => X G = j) := by
  have h := between (law (V := V) h0 h1) X j m
  simpa only [S, E_law, P_law] using h

/-! ### Step 3 -/

/-- prob.graphs.isolated.proof. For `p = (ln n + c) / n` the number of isolated vertices is `j`
with a probability that tends to `exp (-λ) λ ^ j / j!`, where `λ = exp (-c)`. -/
theorem isolated (c : ℝ) (j : ℕ) :
    Tendsto (fun n : ℕ => prob ((Real.log n + c) / n) fun G : SimpleGraph (Fin n) =>
        #(univ.filter fun v => ∀ w, ¬ G.Adj v w) = j) atTop
      (𝓝 (Real.exp (-Real.exp (-c)) * (Real.exp (-c) ^ j / j.factorial))) := by
  set l := Real.exp (-c) with hl
  -- the limits of the sums for fixed `m`
  let s (m n : ℕ) : ℝ := ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * (j + i).choose j *
    mean (critical c n) fun G : SimpleGraph (Fin n) => ((count G).choose (j + i) : ℝ)
  have fixed : ∀ m, Tendsto (s m) atTop
      (𝓝 (l ^ j / j.factorial * ∑ i ∈ range (m + 1), (-l) ^ i / i.factorial)) := by
    intro m
    have h := tendsto_finsetSum (range (m + 1)) fun i _ =>
      (sets c (j + i)).const_mul ((-1 : ℝ) ^ i * (j + i).choose j)
    rw [← hl] at h
    convert h using 2
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have f := Nat.add_choose_mul_factorial_mul_factorial j i
    rw [← Nat.choose_symm_add] at f
    have f : ((j + i).choose j : ℝ) * j.factorial * i.factorial = (j + i).factorial := by
      exact_mod_cast f
    have p1 : (j.factorial : ℝ) ≠ 0 := by positivity
    have p2 : (i.factorial : ℝ) ≠ 0 := by positivity
    rw [← f, neg_pow, pow_add]
    have p3 : ((j + i).choose j : ℝ) ≠ 0 := by
      have := Nat.choose_pos (Nat.le_add_right j i); positivity
    field_simp
  -- the limit for large `m`
  have large : Tendsto (fun m => l ^ j / j.factorial * ∑ i ∈ range (m + 1), (-l) ^ i / i.factorial)
      atTop (𝓝 (Real.exp (-l) * (l ^ j / j.factorial))) := by
    have h := (NormedSpace.expSeries_div_hasSum_exp (-l)).tendsto_sum_nat
    rw [← Real.exp_eq_exp_ℝ] at h
    rw [mul_comm]
    exact ((tendsto_add_atTop_iff_nat 1).mpr h).const_mul _
  -- the bounds of Step 2
  have step : ∀ᶠ n : ℕ in atTop, ∀ m, (Even m → prob (critical c n)
      (fun G : SimpleGraph (Fin n) => count G = j) ≤ s m n) ∧ (Odd m → s m n ≤ prob (critical c n)
      fun G : SimpleGraph (Fin n) => count G = j) := by
    filter_upwards [critical_pos c, critical_half c] with n h0 h1 m
    exact betweenGraphs h0.le (by linarith) count j m
  change Tendsto (fun n : ℕ => prob (critical c n) fun G : SimpleGraph (Fin n) => count G = j) atTop _
  rw [Metric.tendsto_atTop'] at large
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨M, hM⟩ := large _ (sub_pos.mpr ha)
    have h := hM (2 * M + 1) (by omega)
    rw [Real.dist_eq, abs_lt] at h
    filter_upwards [(fixed (2 * M + 1)).eventually_const_lt (by linarith : a < _), step]
      with n h1 h2
    exact h1.trans_le ((h2 _).2 ⟨M, rfl⟩)
  · intro a ha
    obtain ⟨M, hM⟩ := large _ (sub_pos.mpr ha)
    have h := hM (2 * (M + 1)) (by omega)
    rw [Real.dist_eq, abs_lt] at h
    filter_upwards [(fixed (2 * (M + 1))).eventually_lt_const (by linarith : _ < a), step]
      with n h1 h2
    exact ((h2 _).1 ⟨M + 1, by ring⟩).trans_lt h1

end Arche.Lessons.RandomGraphs.Isolated
