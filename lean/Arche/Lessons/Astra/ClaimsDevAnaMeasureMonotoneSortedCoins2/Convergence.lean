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

/-- The third function is f 2. Integrals are extended, so the first two may be infinite. -/
theorem falling_functions {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : ℕ → X → ℝ)
    (hf : ∀ n, Measurable (f n)) (nn : ∀ n x, 0 ≤ f n x) (anti : Antitone f)
    (lim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 0))
    (fin : (∫⁻ x, ENNReal.ofReal (f 2 x) ∂μ) ≠ ∞) :
    (∀ n ≥ 2, (∫⁻ x, ENNReal.ofReal (f n x) ∂μ) ≠ ∞) ∧
    Monotone (fun n x => f 2 x - f (n+2) x) ∧
    (∀ n x, 0 ≤ f 2 x - f (n+2) x) ∧
    (∀ x, Tendsto (fun n => f 2 x - f (n+2) x) atTop (𝓝 (f 2 x))) ∧
    Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (f n x) ∂μ) atTop (𝓝 0) := by
  have bound (n : ℕ) (hn : 2 ≤ n) (x : X) :
      ENNReal.ofReal (f n x) ≤ ENNReal.ofReal (f 2 x) := ENNReal.ofReal_le_ofReal (anti hn x)
  refine ⟨fun n hn => ne_top_of_le_ne_top fin (lintegral_mono (bound n hn)),
    fun i j h x => sub_le_sub_left (anti (Nat.add_le_add_right h 2) x) _,
    fun n x => sub_nonneg.mpr (anti (by omega : 2 ≤ n+2) x), ?_, ?_⟩
  · intro x
    have t := (lim x).comp (tendsto_add_atTop_nat 2)
    simpa [Function.comp_def] using (tendsto_const_nhds (x := f 2 x)).sub t
  · let G (n : ℕ) (x : X) := ENNReal.ofReal (f 2 x - f (n+2) x)
    let I (n : ℕ) := ∫⁻ x, ENNReal.ofReal (f n x) ∂μ
    have grow : Tendsto (fun n => ∫⁻ x, G n x ∂μ) atTop (𝓝 (I 2)) := by
      refine lintegral_tendsto_of_tendsto_of_monotone
        (f := G) (F := fun x => ENNReal.ofReal (f 2 x))
        (fun n => ((hf 2).sub (hf (n+2))).ennreal_ofReal.aemeasurable)
        (ae_of_all _ fun x i j hij => ENNReal.ofReal_le_ofReal
          (sub_le_sub_left (anti (Nat.add_le_add_right hij 2) x) _))
        (ae_of_all _ fun x => ?_)
      have t := (lim x).comp (tendsto_add_atTop_nat 2)
      simpa [G,Function.comp_def] using ENNReal.tendsto_ofReal
        ((tendsto_const_nhds (x := f 2 x)).sub t)
    have recover (n : ℕ) : I 2 - (∫⁻ x, G n x ∂μ) = I (n+2) := by
      have b := bound (n+2) (by omega)
      have hi := lintegral_mono (μ := μ) b
      simp only [G,ENNReal.ofReal_sub _ (nn _ _)]
      rw [lintegral_sub (hf _).ennreal_ofReal (ne_top_of_le_ne_top fin hi) (ae_of_all _ b)]
      exact ENNReal.sub_sub_cancel fin hi
    have d := ENNReal.Tendsto.sub (tendsto_const_nhds (x := I 2)) grow (Or.inl fin)
    simp only [recover,tsub_self] at d
    exact (tendsto_add_atTop_iff_nat (f := I) 2).mp d

end Arche.Lessons.Astra.ClaimsDevAnaMeasureMonotoneSortedCoins2.Convergence
