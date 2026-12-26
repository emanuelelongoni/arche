import Mathlib
import Arche.Lessons.Statistics.CramerRao


namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsRaoBlackwellLargestTicket2.Apply

open Set MeasureTheory Filter Topology
open scoped ENNReal
open Arche.Lessons.Statistics.Defs Arche.Lessons.Statistics.CramerRao
noncomputable section

variable {n : ℕ}

def law (p : ℝ → Fin n → ℝ) (t : ℝ) : Measure (Fin n) :=
  Measure.count.withDensity fun x => ENNReal.ofReal (p t x)

def applies (p : ℝ → Fin n → ℝ) :=
  (∀ S : Fin n → ℝ, Smooth Measure.count (Ioo 0 1) (law p) p S) ∧
  ∀ t ∈ Ioo (0:ℝ) 1, 0 < info (law p) p t ∧ info (law p) p t < ∞

lemma finite_model (p : ℝ → Fin n → ℝ)
    (cd : ∀ i, ContDiff ℝ 1 fun t => p t i)
    (pos : ∀ t ∈ Ioo (0:ℝ) 1, ∀ i, 0 < p t i)
    (total : ∀ t, ∑ i, p t i = 1)
    (varies : ∀ t ∈ Ioo (0:ℝ) 1, ∃ i, dp p t i ≠ 0) : applies p := by
  have dens (t) (ht : t ∈ Ioo (0:ℝ) 1) : HasDensity Measure.count (law p t) (p t) :=
    ⟨fun i => (pos t ht i).le, .of_discrete, fun _ h => withDensity_apply _ h⟩
  have prob (t) (ht : t ∈ Ioo (0:ℝ) 1) : IsProbabilityMeasure (law p t) := by
    constructor
    rw [(dens t ht).law _ .univ, Measure.restrict_univ, lintegral_count, tsum_fintype,
      ← ENNReal.ofReal_sum_of_nonneg (fun i _ => (pos t ht i).le), total]
    simp
  constructor
  · intro S
    refine ⟨isOpen_Ioo, ordConnected_Ioo, prob, dens, fun t ht u hu => ?_,
      fun i t _ => (cd i).differentiable one_ne_zero t, fun t ht => ?_⟩
    · ext i
      simp [pos t ht, pos u hu]
    · have ev : ∀ᶠ u in 𝓝 t, ∀ i, |dp p u i| < |dp p t i| + 1 :=
        eventually_all.mpr fun i => (((cd i).continuous_deriv le_rfl).abs.tendsto t).eventually_lt_const
          (lt_add_one _)
      obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff_ball.mp ev
      exact ⟨Ioo 0 1 ∩ Metric.ball t ε, inter_subset_left, isOpen_Ioo.inter Metric.isOpen_ball,
        ordConnected_Ioo.inter (convex_ball t ε).ordConnected, ⟨ht, Metric.mem_ball_self hε⟩,
        fun i => |dp p t i| + 1, .of_discrete, fun i => by positivity,
        fun u hu i => (h u hu.2 i).le, .of_finite⟩
  · intro t ht
    have := prob t ht
    rw [info, ← ofReal_integral_eq_lintegral_ofReal .of_finite (.of_forall fun i => sq_nonneg _),
      (dens t ht).integral_eq, integral_count]
    refine ⟨ENNReal.ofReal_pos.mpr ?_, ENNReal.ofReal_lt_top⟩
    obtain ⟨i,hi⟩ := varies t ht
    refine Finset.sum_pos' (fun j _ => mul_nonneg (sq_nonneg _) (pos t ht j).le)
      ⟨i, Finset.mem_univ _, ?_⟩
    have h := pos t ht i
    rw [score, ite_eq_left h]
    positivity

def heads (t : ℝ) (k : Fin 8) := (Nat.choose 7 k : ℝ) * t^k.val * (1-t)^(7-k.val)
def die (t : ℝ) (k : Fin 6) := if k = 5 then t else (1-t)/5

def interval (t x : ℝ) : ℝ := if x ∈ Icc t (t+1) then 1 else 0
def ticket (n k : ℕ) : ℝ := if 1 ≤ k ∧ k ≤ n then 1/(n:ℝ) else 0

theorem does_the_limit_apply :
    applies heads ∧
    {x | 0 < interval 0 x} ≠ {x | 0 < interval 1 x} ∧
    (¬ OrdConnected {x : ℝ | ∃ n : ℕ, 0 < n ∧ x = n}) ∧
    {k | 0 < ticket 1 k} ≠ {k | 0 < ticket 2 k} ∧ applies die := by
  refine ⟨finite_model heads ?_ ?_ ?_ ?_, ?_, ?_, ?_, finite_model die ?_ ?_ ?_ ?_⟩
  · intro i
    unfold heads
    fun_prop
  · intro t ht k
    have h := Nat.choose_pos (show k.val ≤ 7 by omega)
    have h0 := ht.1
    have h1 := sub_pos.mpr ht.2
    unfold heads
    positivity
  · intro t
    norm_num [heads, Fin.sum_univ_succ, Nat.choose]
    ring
  · intro t ht
    refine ⟨7, ?_⟩
    have h0 := ht.1
    norm_num [dp, heads, Nat.choose, deriv_pow]
    <;> positivity
  · intro h
    have hh := Set.ext_iff.mp h (1/2)
    norm_num [interval] at hh
  · intro h
    obtain ⟨n,_,e⟩ := h.out (x := 1) (y := 2) ⟨1,by norm_num⟩ ⟨2,by norm_num⟩
      (show (3/2 : ℝ) ∈ Icc 1 2 by norm_num)
    have : (1:ℝ) < n ∧ (n:ℝ) < 2 := by rw [← e]; norm_num
    have : 1 < n ∧ n < 2 := by exact_mod_cast this
    omega
  · intro h
    have hh := Set.ext_iff.mp h 2
    norm_num [ticket] at hh
  · intro i
    by_cases h : i = 5 <;> simp [die,h] <;> fun_prop
  · intro t ht k
    unfold die
    split
    · exact ht.1
    · exact div_pos (sub_pos.mpr ht.2) (by norm_num)
  · intro t
    norm_num [die, Fin.sum_univ_succ]
    ring
  · intro t _
    exact ⟨5, by simp [dp,die]⟩

end

end Arche.Lessons.Astra.ClaimsDevProbStatisticsRaoBlackwellLargestTicket2.Apply
