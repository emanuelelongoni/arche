import Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps2.Shared

/-! Two increasing sequences, indexed from one, with successive differences tending to zero. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps2.Sequences

open Filter Topology Finset

def up (n : ℕ) := Real.sqrt n
def below (n : ℕ) : ℝ := 1 - 1/(n:ℝ)
def diff (a : ℕ → ℝ) (n : ℕ) := a (n+1) - a n

def SmallSteps (a : ℕ → ℝ) := (∀ n : ℕ, 1 ≤ n → a n < a (n+1)) ∧
  Tendsto (diff a) atTop (𝓝 0)

lemma rises : Tendsto up atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

lemma rationalize (n : ℕ) : diff up n = 1 / (up (n+1) + up n) := by
  have pos : 0 < up (n+1) + up n := by unfold up; positivity
  rw [diff, eq_div_iff pos.ne', up, up, Nat.cast_succ]
  nlinarith only [Real.sq_sqrt (show 0 ≤ (n:ℝ)+1 by positivity),
    Real.sq_sqrt (show 0 ≤ (n:ℝ) by positivity)]

lemma root_steps : SmallSteps up := by
  constructor
  · intro n _
    exact Real.sqrt_lt_sqrt (by positivity) (by exact_mod_cast Nat.lt_succ_self n)
  · have t : Tendsto (fun n => up (n+1) + up n) atTop atTop :=
      (rises.comp (tendsto_add_atTop_nat 1)).atTop_add_atTop rises
    exact (t.const_div_atTop 1).congr' (Eventually.of_forall fun n => (rationalize n).symm)

lemma below_one (n : ℕ) (hn : 1 ≤ n) : below n < 1 := by
  have : 0 < n := hn
  exact sub_lt_self _ (by positivity)

lemma bounded_steps : SmallSteps below := by
  constructor
  · intro n hn
    have pos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
    exact sub_lt_sub_left (one_div_lt_one_div_of_lt pos
      (by exact_mod_cast Nat.lt_succ_self n)) _
  · have h : Tendsto below atTop (𝓝 1) := by
      simpa only [sub_zero] using!
        (tendsto_const_nhds (x := (1:ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat
    simpa only [sub_self] using! (h.comp (tendsto_add_atTop_nat 1)).sub h

end Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps2.Sequences
