import Mathlib
import Arche.Lessons.RandomGraphs.SmallComponents
import Arche.Lessons.RandomGraphs.GiantFamilies

/-! Auxiliary for `Giant`, Step 4: for a fixed `k` the first `k` steps of the exploration from one
vertex tend to the family with Poisson numbers of children. -/

noncomputable section
open Finset SimpleGraph Filter
open scoped Classical Topology
namespace Arche.Lessons.RandomGraphs.GiantLimit
open Arche.Lessons.FiniteChance Arche.Lessons.RandomGraphs.Shared
open Arche.Lessons.RandomGraphs.Trials Arche.Lessons.RandomGraphs.Exploration
open Arche.Lessons.RandomGraphs.Transfer Arche.Lessons.RandomGraphs.SmallComponents
open Arche.Lessons.RandomGraphs.GiantFamilies

/-- The probability that `u` trials have `j` successes. -/
def binomial (p : ℝ) (u j : ℕ) : ℝ := u.choose j * p ^ j * (1 - p) ^ (u - j)

/-- The probability that there is an active vertex before each of the first `k` steps, if `a` vertices
are active and `u` vertices are unfound. The number of the new vertices in a step is the number of the
successes in `u` trials. -/
def stay (p : ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 1
  | _ + 1, 0, _ => 0
  | k + 1, a + 1, u => ∑ j ∈ range (u + 1), binomial p u j * stay p k (a + j) (u - j)

lemma trial_eq {V : Type} [Fintype V] [Nonempty V] {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (k : ℕ) :
    ∀ σ : State V, Disjoint σ.1 σ.2 → trial h0 h1 Active σ k = stay p k #σ.1 #σ.2 := by
  induction k with
  | zero =>
    intro σ _
    have : ∀ R, Holds Active R σ 0 = True := fun R => by simp [Holds]
    simp only [trial, P_eq, this, ind_true, Space.const, stay]
  | succ k ih =>
    intro σ dis
    rw [trial_succ]
    by_cases act : σ.1.Nonempty
    · have mem := next_mem act
      have nm : next σ ∉ σ.2 := Finset.disjoint_left.mp dis mem
      obtain ⟨a, ha⟩ : ∃ a, #σ.1 = a + 1 := ⟨#σ.1 - 1, by have := card_pos.mpr act; omega⟩
      rw [ind_pos (show Active 0 σ from act), one_mul, erase_eq_of_notMem nm, ha, stay]
      have e : ∀ N ∈ σ.2.powerset, p ^ #N * (1 - p) ^ (#σ.2 - #N) *
          trial h0 h1 (fun t => Active (t + 1)) (after σ N) k =
          p ^ #N * (1 - p) ^ (#σ.2 - #N) * stay p k (a + #N) (#σ.2 - #N) := by
        intro N hN
        have hN := mem_powerset.mp hN
        have d1 : Disjoint (σ.1.erase (next σ)) N :=
          (dis.mono_left (erase_subset _ _)).mono_right hN
        have d : Disjoint (after σ N).1 (after σ N).2 := by
          simp only [after, erase_eq_of_notMem nm]
          exact disjoint_union_left.mpr ⟨(dis.mono_left (erase_subset _ _)).mono_right sdiff_subset,
            disjoint_sdiff⟩
        have c1 : #(after σ N).1 = a + #N := by
          simp only [after]
          rw [card_union_of_disjoint d1, card_erase_of_mem mem, ha, Nat.add_sub_cancel]
        have c2 : #(after σ N).2 = #σ.2 - #N := by
          simp only [after, erase_eq_of_notMem nm]
          exact card_sdiff_of_subset hN
        rw [← c1, ← c2, ← ih _ d, c2]
        rfl
      rw [sum_congr rfl e, sum_powerset_apply_card
        (fun j => p ^ j * (1 - p) ^ (#σ.2 - j) * stay p k (a + j) (#σ.2 - j))]
      exact sum_congr rfl fun j _ => by rw [nsmul_eq_mul, binomial]; ring
    · rw [ind_neg (show ¬ Active 0 σ from act), zero_mul, not_nonempty_iff_eq_empty.mp act, card_empty, stay]

lemma binomial_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (u j : ℕ) : 0 ≤ binomial p u j := by
  have := sub_nonneg.mpr h1
  unfold binomial; positivity

lemma binomial_sum (p : ℝ) (u : ℕ) : ∑ j ∈ range (u + 1), binomial p u j = 1 := by
  have h := add_pow p (1 - p) u
  rw [add_sub_cancel, one_pow] at h
  rw [h]
  exact sum_congr rfl fun j _ => by unfold binomial; ring

lemma stay_mem {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (k : ℕ) : ∀ a u, stay p k a u ∈ Set.Icc (0 : ℝ) 1 := by
  induction k with
  | zero => intro a u; simp [stay]
  | succ k ih =>
    intro a u
    cases a with
    | zero => simp [stay]
    | succ a =>
      refine ⟨sum_nonneg fun j _ => mul_nonneg (binomial_nonneg h0 h1 u j) (ih _ _).1, ?_⟩
      rw [← binomial_sum p u]
      exact sum_le_sum fun j _ => mul_le_of_le_one_right (binomial_nonneg h0 h1 u j) (ih _ _).2

lemma stay_tsum (p : ℝ) (k a u : ℕ) :
    stay p (k + 1) (a + 1) u = ∑' j, binomial p u j * stay p k (a + j) (u - j) := by
  rw [tsum_eq_sum (s := range (u + 1))]
  · rfl
  · intro j hj
    rw [mem_range, not_lt] at hj
    rw [binomial, Nat.choose_eq_zero_of_lt (by omega)]; simp

/-- For `m` found vertices and `n = N + m → ∞` the number of new vertices has in the limit the Poisson
distribution. -/
lemma binomial_tendsto (c : ℝ) (m j : ℕ) :
    Tendsto (fun N : ℕ => binomial (c / (N + m : ℕ)) N j) atTop
      (𝓝 (Arche.Lessons.LimitTheorems.PoissonCoupling.q c j)) := by
  have h : Tendsto (fun N : ℕ => (N : ℝ) * (c / (N + m : ℕ))) atTop (𝓝 c) := by
    have := (tendsto_natCast_div_add_atTop (𝕜 := ℝ) (m : ℝ)).const_mul c
    rw [mul_one] at this
    refine this.congr fun N => ?_
    push_cast; ring
  exact ProbabilityTheory.tendsto_choose_mul_pow_of_tendsto_mul_atTop j h

lemma binomial_le {c : ℝ} (hc : 0 ≤ c) {m N : ℕ} (hN : 1 ≤ N) (h1 : c / (N + m : ℕ) ≤ 1) (j : ℕ) :
    binomial (c / (N + m : ℕ)) N j ≤ c ^ j / j.factorial := by
  have h0 : 0 ≤ c / (N + m : ℕ) := by positivity
  have n0 : (0 : ℝ) < N := by exact_mod_cast hN
  calc binomial (c / (N + m : ℕ)) N j ≤ N.choose j * (c / (N + m : ℕ)) ^ j :=
        mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by linarith) (by linarith))
    _ ≤ (N : ℝ) ^ j / j.factorial * (c / N) ^ j := by
        refine mul_le_mul (Nat.choose_le_pow_div j N) (pow_le_pow_left₀ h0 ?_ j) (by positivity)
          (by positivity)
        exact div_le_div_of_nonneg_left hc n0 (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m])
    _ = c ^ j / j.factorial := by rw [div_pow]; field_simp

/-- For a fixed `k` the probability tends to the one of the family. -/
lemma stay_tendsto {c : ℝ} (hc : 0 ≤ c) (k : ℕ) : ∀ a m : ℕ,
    Tendsto (fun N : ℕ => stay (c / (N + m : ℕ)) k a N) atTop (𝓝 (survive c k a)) := by
  induction k with
  | zero => intro a m; simp only [stay, survive]; exact tendsto_const_nhds
  | succ k ih =>
    intro a m
    cases a with
    | zero => simp only [stay, survive]; exact tendsto_const_nhds
    | succ a =>
      simp only [stay_tsum, survive]
      refine tendsto_tsum_of_dominated_convergence (Real.summable_pow_div_factorial c)
        (fun j => (binomial_tendsto c m j).mul ?_) ?_
      · refine ((ih (a + j) (m + j)).comp (tendsto_sub_atTop_nat j)).congr' ?_
        filter_upwards [eventually_ge_atTop j] with N hN
        simp only [Function.comp_apply]
        rw [show N - j + (m + j) = N + m by omega]
      · have small : ∀ᶠ N : ℕ in atTop, c / (N + m : ℕ) ≤ 1 :=
          ((tendsto_const_div_atTop_nhds_zero_nat c).comp
            (tendsto_add_atTop_nat m)).eventually_le_const one_pos
        filter_upwards [small, eventually_ge_atTop 1] with N h1 hN j
        have h0 : 0 ≤ c / (N + m : ℕ) := by positivity
        have s := stay_mem h0 h1 k (a + j) (N - j)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (binomial_nonneg h0 h1 N j) s.1)]
        exact (mul_le_of_le_one_right (binomial_nonneg h0 h1 N j) s.2).trans (binomial_le hc hN h1 j)

/-- The number of the vertices in components with at least `k` vertices. -/
def Y {n : ℕ} (k : ℕ) (G : SimpleGraph (Fin n)) : ℕ := #(univ.filter fun v => k ≤ size G v)

/-- Step 4. For each `η > 0` there is a `k` such that the expected number of the vertices in components
with at least `k` vertices is at most `(β + η) n` for all large `n`. -/
theorem expected {c β η : ℝ} (hc : 1 < c)
    (hβ : 0 < β ∧ β < 1 ∧ 1 - β = Real.exp (-(c * β))) (hη : 0 < η) :
    ∃ k, 1 ≤ k ∧ ∀ᶠ n : ℕ in atTop,
      mean (c / n) (fun G : SimpleGraph (Fin n) => (Y k G : ℝ)) ≤ (β + η) * n := by
  have c0 : 0 ≤ c := by linarith
  obtain ⟨k, hk, h⟩ := survive_le hc hβ hη
  refine ⟨k, hk, ?_⟩
  have lim := (stay_tendsto c0 k 1 1).comp (tendsto_sub_atTop_nat 1)
  filter_upwards [lim.eventually_lt_const h, eventually_ge_atTop 1,
    (tendsto_const_div_atTop_nhds_zero_nat c).eventually_le_const one_pos] with n hn n1 h1
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have h0 : 0 ≤ c / n := by positivity
  simp only [Function.comp_apply, Nat.sub_add_cancel n1] at hn
  have each : ∀ v : Fin n, prob (c / n) (fun G : SimpleGraph (Fin n) => k ≤ size G v) ≤ β + η := by
    intro v
    refine (prob_size_le h0 h1 v k).trans ?_
    rw [trial_eq h0 h1 k _ (start_disjoint v)]
    have e1 : #(start v).1 = 1 := by simp [start]
    have e2 : #(start v).2 = n - 1 := by simp [start]
    rw [e1, e2]
    exact hn.le
  unfold Y
  rw [mean_card]
  refine (sum_le_sum fun v _ => each v).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

end Arche.Lessons.RandomGraphs.GiantLimit
