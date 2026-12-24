import Mathlib
import Arche.Lessons.FourierSeries.Smooth
open MeasureTheory Filter Topology ComplexConjugate
open scoped Real
noncomputable section
namespace Arche.Lessons.FourierSeries.Pointwise
open Arche.Lessons.FourierSeries.Smooth

def shift (f : F) (x : T) : F := ⟨fun y => f (y+x) - f x, by fun_prop⟩

lemma translate (f : F) (x : T) (n : ℤ) :
    a (shift f x) n = a f n * e n x - (Pi.single 0 (f x) : ℤ → ℂ) n := by
  rw [← AddCircle.fourierCoeff_const (T := 1)]
  simp only [a, AddCircle.fourierCoeff, smul_eq_mul, shift, ContinuousMap.coe_mk, mul_sub]
  rw [integral_sub (Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.of_compactSpace _))
    (Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)),
    ← integral_mul_const, ← integral_add_right_eq_self
      (μ := μ) (fun y => AddCircle.fourier (-n) y * f y * e n x) x]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  have add : e (-n) (y+x) = e (-n) y * e (-n) x := by
    simp [e, smul_add, AddCircle.toCircle_add]
  have cancel : e (-n) x * e n x = 1 := by
    rw [e, e, ← AddCircle.fourier_add, neg_add_cancel, AddCircle.fourier_zero]
  change e (-n) y * f (y+x) = e (-n) (y+x) * f (y+x) * e n x
  rw [add, mul_right_comm _ (f _), mul_assoc _ (e (-n) x), cancel, mul_one]

lemma factor (f : F) (x : ℝ) (d : ℂ)
    (hd : HasDerivAt (fun t : ℝ => f (t : T)) d x) :
    ∃ g : F, ∀ y, shift f x y = (e 1 y - 1) * g y := by
  classical
  let u := shift f x
  let v (y : T) := e 1 y - 1
  have zero : u 0 = 0 := by simp [u,shift]
  have vz : v 0 = 0 := by simp [v,e]
  have nz (y : T) (hy : y ≠ 0) : v y ≠ 0 := by
    intro he
    apply hy
    apply AddCircle.injective_toCircle one_ne_zero
    apply Subtype.ext
    simpa [v,e] using sub_eq_zero.mp he
  let G (y : T) := if y = 0 then d / w else u y / v y
  have lim : ContinuousAt (fun t : ℝ => G (t : T)) 0 := by
    rw [continuousAt_iff_punctured_nhds]
    have top : Tendsto (fun t : ℝ => t⁻¹ • u (t : T)) (𝓝[≠] 0) (𝓝 d) := by
      simpa [u, shift, add_comm, AddCircle.coe_add] using hd.tendsto_slope_zero
    have bot : Tendsto (fun t : ℝ => t⁻¹ • v (t : T)) (𝓝[≠] 0) (𝓝 w) := by
      simpa [v,e,w] using (AddCircle.hasDerivAt_fourier 1 1 0).tendsto_slope_zero
    rw [show G ((0 : ℝ) : T) = d / w by simp [G]]
    apply (top.div bot wn).congr'
    filter_upwards [self_mem_nhdsWithin, bot.eventually (isOpen_ne.mem_nhds wn)] with t ht ht'
    have ht0 : t ≠ 0 := ht
    have ht1 : (t : T) ≠ 0 := by
      intro he
      simp [he,vz] at ht'
    simp [G,ht1,Complex.real_smul]
    exact mul_div_mul_left _ _ (by simp [ht0])
  have cont : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y = 0
    · subst y
      have hm : map (fun t : ℝ => (t : T)) (𝓝 0) = 𝓝 (0 : T) := by
        simpa using (QuotientAddGroup.isOpenQuotientMap_mk (N := AddSubgroup.zmultiples (1 : ℝ))).map_nhds_eq 0
      unfold ContinuousAt
      rw [← hm, tendsto_map'_iff]
      simpa [Function.comp_def] using lim.tendsto
    have cv : Continuous v := by unfold v; fun_prop
    apply (u.continuous.continuousAt.div cv.continuousAt (nz y hy)).congr_of_eventuallyEq
    filter_upwards [isOpen_ne.mem_nhds hy] with z hz
    simp [G,hz]
  refine ⟨⟨G,cont⟩, fun y => ?_⟩
  change u y = v y * G y
  by_cases hy : y = 0
  · simp [hy,zero,vz]
  simp [G,hy,mul_div_cancel₀ _ (nz y hy)]

lemma diff (u g : F) (h : ∀ y, u y = (e 1 y - 1) * g y) (n : ℤ) :
    a u n = a g (n-1) - a g n := by
  simp only [a, AddCircle.fourierCoeff, smul_eq_mul]
  rw [← integral_sub (Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.of_compactSpace _))
    (Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _))]
  apply integral_congr_ae
  filter_upwards with y
  rw [h, show -(n-1) = -n+1 by ring, AddCircle.fourier_add, e]
  ring

lemma telescope (b : ℤ → ℂ) (N : ℕ) :
    ∑ i ∈ Finset.Icc (-(N : ℤ)) N, (b (i-1) - b i) = b (-N-1) - b N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [show Finset.Icc (-(↑(n+1) : ℤ)) (n+1 : ℕ) =
      insert (-(n : ℤ)-1) (insert ((n : ℤ)+1) (Finset.Icc (-n : ℤ) n)) by
        ext; simp; omega, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ih]
    simp [show -(↑n + 1 : ℤ) = -↑n-1 by ring]

/-- ana.fourier.pointwise.proof. Translate, divide by the first wave minus one, telescope. -/
theorem pointwise (f : F) (x : ℝ) (hd : DifferentiableAt ℝ (fun t : ℝ => f (t : T)) x) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc (-(N : ℤ)) N, a f n * e n x)
      atTop (𝓝 (f x)) := by
  obtain ⟨g,hg⟩ := factor f x _ hd.hasDerivAt
  have left : Tendsto (fun N : ℕ => -(N : ℤ)-1) atTop cofinite := by
    apply Tendsto.mono_right _ atBot_le_cofinite
    refine tendsto_atBot.2 fun b => ?_
    filter_upwards [eventually_ge_atTop b.natAbs] with n hn
    omega
  have right : Tendsto (fun N : ℕ => (N : ℤ)) atTop cofinite :=
    tendsto_natCast_atTop_atTop.mono_right atTop_le_cofinite
  have t := ((decay g).comp left).sub ((decay g).comp right)
  rw [sub_zero] at t
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_zero_iff_norm_tendsto_zero.mp
  apply t.congr
  intro N
  simp only [Function.comp_apply, ← telescope, ← diff _ _ hg, translate, Finset.sum_sub_distrib]
  simp [Pi.single_apply]
