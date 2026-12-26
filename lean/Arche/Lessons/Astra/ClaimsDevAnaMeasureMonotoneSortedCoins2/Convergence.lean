import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureMonotoneSortedCoins2.Convergence

open MeasureTheory Set Filter Topology
open scoped ENNReal

/-- The example is indexed from n=0 for the first term. -/
noncomputable def exampleFn (n : ℕ) (_ : Unit) : ℝ≥0∞ :=
  ENNReal.ofReal (1 - 1 / ((n : ℝ) + 1))

theorem without_the_factor :
    (∀ {X : Type*} (f : ℕ → X → ℝ≥0∞) (s : X → ℝ≥0∞), Monotone f →
      Monotone (fun n => {x | s x ≤ f n x})) ∧
    (∀ n, Measurable (exampleFn n)) ∧ Monotone exampleFn ∧
    (∀ x, Tendsto (fun n => exampleFn n x) atTop (𝓝 1)) ∧
    (∀ n, {x | 1 ≤ exampleFn n x} = ∅) ∧ (⋃ n, {x | 1 ≤ exampleFn n x}) ≠ univ ∧
    (∀ {X : Type*} (f : ℕ → X → ℝ≥0∞) (g : X → ℝ≥0∞) (s : X → ℝ), (∀ x, 0 ≤ s x) →
      (∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) →
      (∀ x, ENNReal.ofReal (s x) ≤ g x) →
      ∀ c : ℝ, c < 1 → (⋃ n, {x | ENNReal.ofReal (c * s x) ≤ f n x}) = univ) := by
  have empty (n : ℕ) : {x | 1 ≤ exampleFn n x} = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x
    have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have lt := ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1) |>.mpr
      (show 1 - 1 / ((n : ℝ) + 1) < 1 by linarith)
    rw [ENNReal.ofReal_one] at lt
    exact lt.not_ge
  refine ⟨?_,fun _ => measurable_const,?_,?_,empty,by simp [empty],?_⟩
  · intro X f s h i j hij x hx
    exact le_trans hx (h hij x)
  · intro i j hij x
    apply ENNReal.ofReal_le_ofReal
    exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.succ_le_succ hij)) _
  · intro x
    simpa [exampleFn] using ENNReal.tendsto_ofReal
      ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat)
  · intro X f g s hs ht hle c hc
    apply eq_univ_of_forall
    intro x
    rcases (hs x).eq_or_lt with e | e
    · exact mem_iUnion.mpr ⟨0, by simp [← e]⟩
    have lt : ENNReal.ofReal (c * s x) < g x :=
      lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff e).mpr (mul_lt_of_lt_one_left e hc)) (hle x)
    obtain ⟨n,hn⟩ := ((ht x).eventually (lt_mem_nhds lt)).exists
    exact mem_iUnion.mpr ⟨n,hn.le⟩

end Arche.Lessons.Astra.ClaimsDevAnaMeasureMonotoneSortedCoins2.Convergence
