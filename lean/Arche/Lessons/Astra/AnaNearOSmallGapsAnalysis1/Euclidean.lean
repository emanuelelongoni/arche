import Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1.Four

noncomputable section
namespace Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1.Euclidean
open Set Filter Topology
open scoped Real
open Arche.Lessons.First.W5Near.NormMetric (IsNorm)
open Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1.Shared

def usual (z : ℂ) := ‖z‖

lemma isNorm : IsNorm ℝ usual where
  nonneg := norm_nonneg
  eq_zero _ := norm_eq_zero.mp
  smul := norm_smul
  add_le := norm_add_le

lemma unit_eq : Shared.unit usual = dir := by
  ext1 t
  simp [Shared.unit,usual]

lemma chord (s t : ℝ) : usual (dir t-dir s) = 2*|Real.sin ((t-s)/2)| := by
  unfold usual dir
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_circleMap_sub_circleMap_sq,mul_pow,sq_abs,Real.sin_sq_eq_half_sub,
    mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)]
  ring

lemma upper : circumference usual ≤ 2*π := by
  apply csSup_le (Lists.nonempty isNorm)
  rintro L ⟨n,t,ord,rfl⟩
  rw [unit_eq]
  refine Chains.sum_le ?_ ord
  intro a
  refine ⟨id,?_,by simp⟩
  intro s t _ st _
  simp only [id_eq,chord]
  have e := Real.abs_sin_le_abs (x := (t-s)/2)
  rw [abs_of_nonneg (by linarith : 0 ≤ (t-s)/2)] at e
  linarith

/-- Equal angular steps give the inscribed regular polygons. -/
lemma regular (n : ℕ) (hn : 1 ≤ n) : 2*π * Real.sinc (π/n) ∈ lengths usual := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have p : 0 < (n:ℝ) := lt_of_lt_of_le zero_lt_one hn'
  let t (i : ℕ) : ℝ := i * (2*π/n)
  refine ⟨n,t,⟨?_,?_⟩,?_⟩
  · intro i _ j _ ij
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ij : (i:ℝ) ≤ j) (by positivity)
  · simp only [t,Nat.cast_zero,zero_mul,zero_add]
    field_simp
  · have eq (i : ℕ) : (t (i+1)-t i)/2 = π/n := by
      simp only [t,Nat.cast_add,Nat.cast_one]
      ring
    have nonneg := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity : 0 ≤ π/n)
      (div_le_self Real.pi_pos.le hn')
    rw [unit_eq]
    simp only [travel,Function.comp_apply,chord,eq,abs_of_nonneg nonneg,Finset.sum_const,
      Finset.card_range,nsmul_eq_mul,Real.sinc_of_ne_zero (show π/(n:ℝ) ≠ 0 by positivity)]
    field_simp

theorem length : circumference usual = 2*π := by
  apply le_antisymm upper
  have a : Tendsto (fun n : ℕ => π/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have b : Tendsto (fun n : ℕ => 2*π*Real.sinc (π/n)) atTop (𝓝 (2*π)) := by
    simpa only [Real.sinc_zero,mul_one,Function.comp_def] using
      (Real.continuous_sinc.continuousAt.tendsto.comp a).const_mul (2*π)
  apply le_of_tendsto b
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  exact le_csSup (s := lengths usual) ⟨8,fun _ => Four.every isNorm⟩ (regular n hn)

end Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1.Euclidean
