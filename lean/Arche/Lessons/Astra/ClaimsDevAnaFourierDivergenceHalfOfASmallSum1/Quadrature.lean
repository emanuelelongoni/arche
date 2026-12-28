import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierDivergenceHalfOfASmallSum1.Quadrature

open MeasureTheory Set Filter Topology
open scoped unitInterval

noncomputable section

def Q {ι : Type*} [Fintype ι] (x : ι → I) (w : ι → ℝ) : C(I, ℝ) →L[ℝ] ℝ :=
  ∑ i, w i • ContinuousMap.evalCLM ℝ (x i)

lemma value {ι : Type*} [Fintype ι] (x : ι → I) (w : ι → ℝ) (f : C(I, ℝ)) :
    Q x w f = ∑ i, w i * f (x i) := by
  simp [Q]

lemma size {ι : Type*} [Fintype ι] (x : ι → I) (w : ι → ℝ) (hx : Function.Injective x) :
    ‖Q x w‖ = ∑ i, |w i| := by
  have h : 0 ≤ ∑ i, |w i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ h
    intro f
    rw [value, Finset.sum_mul]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [norm_mul,Real.norm_eq_abs (w i)]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (abs_nonneg _)
  let a := {i | w i < 0}
  let b := {i | 0 ≤ w i}
  have hd : Disjoint (x '' a) (x '' b) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨i,hi,rfl⟩ ⟨j,hj,e⟩
    obtain rfl := hx e
    exact (not_lt.mpr (show 0 ≤ w j from hj)) (show w j < 0 from hi)
  obtain ⟨u,hu,hv,hw⟩ := exists_continuous_zero_one_of_isClosed
    ((Set.toFinite _).image x).isClosed ((Set.toFinite _).image x).isClosed hd
  let f : C(I,ℝ) := ⟨fun t => 2 * u t - 1, by fun_prop⟩
  have hf : ‖f‖ ≤ 1 := by
    apply (f.norm_le zero_le_one).mpr
    intro t
    rw [Real.norm_eq_abs]
    change |2 * u t - 1| ≤ 1
    exact abs_le.mpr ⟨by linarith [(hw t).1], by linarith [(hw t).2]⟩
  have he : Q x w f = ∑ i, |w i| := by
    rw [value]
    apply Finset.sum_congr rfl
    intro i _
    change w i * (2 * u (x i) - 1) = |w i|
    rcases lt_or_ge (w i) 0 with hi | hi
    · rw [hu (show x i ∈ x '' a from ⟨i,hi,rfl⟩), abs_of_neg hi]
      simp
    · rw [hv (show x i ∈ x '' b from ⟨i,hi,rfl⟩), abs_of_nonneg hi]
      simp
      ring
  have le := (Q x w).le_opNorm f
  rw [he, Real.norm_eq_abs, abs_of_nonneg h] at le
  exact le.trans (mul_le_of_le_one_right (norm_nonneg _) hf)

lemma int_diff (f g : C(I, ℝ)) :
    ‖(∫ x : I, f x) - ∫ x : I, g x‖ ≤ ‖f - g‖ := by
  rw [← integral_sub (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    (g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))]
  simpa using norm_integral_le_of_norm_le_const (μ := volume)
    (f := fun x : I => f x - g x) (C := ‖f-g‖)
    (Eventually.of_forall fun t => (f-g).norm_coe_le_norm t)

/-- Real weights and continuous real-valued functions on the unit interval,
with its ordinary Lebesgue measure. The node count may vary with n. -/
theorem certificate {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (x : ∀ n, ι n → I) (w : ∀ n, ι n → ℝ) (hx : ∀ n, Function.Injective (x n))
    (hex : ∀ n (p : Polynomial ℝ), p.natDegree ≤ n →
      (∑ i, w n i * p.eval (x n i : ℝ)) = ∫ t : I, p.eval (t : ℝ)) :
    (∀ n, ‖Q (x n) (w n)‖ = ∑ i, |w n i|) ∧
    ((∃ M : ℝ, ∀ n, ∑ i, |w n i| ≤ M) →
      ∀ f : C(I,ℝ), Tendsto (fun n => ∑ i, w n i * f (x n i)) atTop (𝓝 (∫ t : I, f t))) ∧
    (¬ (∃ M : ℝ, ∀ n, ∑ i, |w n i| ≤ M) →
      ∃ f : C(I,ℝ), ∀ M : ℝ, ∃ n, M < |∑ i, w n i * f (x n i)|) ∧
    ((∀ n i, 0 ≤ w n i) → ∀ n, ∑ i, |w n i| = 1) := by
  have hs := fun n => size (x n) (w n) (hx n)
  refine ⟨hs, ?_, ?_, ?_⟩
  · rintro ⟨M,hM⟩ f
    have hm : 0 ≤ M := (norm_nonneg (Q (x 0) (w 0))).trans ((hs 0).le.trans (hM 0))
    apply Metric.tendsto_atTop.mpr
    intro ε he
    obtain ⟨p,hp⟩ := exists_polynomial_near_continuousMap 0 1 f (ε / (M+1)) (by positivity)
    let g : C(I,ℝ) := p.toContinuousMapOn I
    have he' : (M+1) * ‖g-f‖ < ε := (lt_div_iff₀' (by positivity : 0 < M+1)).mp hp
    refine ⟨p.natDegree, fun n hn => ?_⟩
    let L := Q (x n) (w n)
    have e : L g = ∫ t : I, g t := by unfold L; rw [value]; exact hex n p hn
    rw [← value]
    apply (dist_triangle (L f) (L g) _).trans_lt
    rw [dist_eq_norm,dist_eq_norm, ← map_sub, e]
    have le := L.le_of_opNorm_le ((hs n).le.trans (hM n)) (f-g)
    rw [norm_sub_rev f g] at le
    linarith [int_diff g f]
  · intro h
    by_contra! hb
    obtain ⟨M,hM⟩ := banach_steinhaus (g := fun n => Q (x n) (w n))
      (fun f => by simpa only [value, Real.norm_eq_abs] using hb f)
    exact h ⟨M, fun n => (hs n).symm.le.trans (hM n)⟩
  · intro hw n
    simp only [abs_of_nonneg (hw n _)]
    simpa using hex n 1 (by simp)

end
end Arche.Lessons.Astra.ClaimsDevAnaFourierDivergenceHalfOfASmallSum1.Quadrature
