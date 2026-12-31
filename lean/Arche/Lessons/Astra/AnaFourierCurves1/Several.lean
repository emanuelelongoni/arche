import Arche.Lessons.Astra.AnaFourierCurves1.OnCube
import Arche.Lessons.Astra.AnaFourierCurves1.Absolute

namespace Arche.Lessons.Astra.AnaFourierCurves1.Several
noncomputable section
open _root_.MeasureTheory Set Filter Topology UnitAddTorus ComplexConjugate
open scoped Real ENNReal
open Arche.Lessons.Astra.AnaFourierCurves1.Shared
open Arche.Lessons.FourierSeries
open Arche.Lessons.Astra.AnaFourierCurves1.Cube
variable {d : ℕ}

/-- Step 1 in the displayed coordinates of the proof. A change of the
fundamental cube only changes boundary representatives on a null set. -/
lemma centered {f : X d → ℂ} (pf : periodic f) (c : Continuous f) (N : ℕ) (x : X d) :
    sigma f N x =
      ∫ t in Icc (fun _ : Fin d => -(1/2:ℝ)) (fun _ => 1/2),
        f (x-t) * ↑(∏ i, Fejer.W N (t i : UnitAddCircle)) := by
  let g : CSpace d := ⟨f ∘ rep,continuous_rep pf c⟩
  let lo : X d := fun _ => -(1/2)
  let hi : X d := fun _ => 1/2
  have limits : {t : X d | ∀ i, t i ∈ Ioc (lo i) (lo i+1)} =
      univ.pi (fun i => Ioc (lo i) (hi i)) := by
    ext t
    simp only [Set.mem_pi,mem_univ,forall_const,mem_ofPred_eq,lo,hi]
    norm_num
  have e : univ.pi (fun i => Ioc (lo i) (hi i)) =ᵐ[volume] Icc lo hi :=
    Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ => volume)
  rw [avg_eq,coeff_eq pf]
  change avg (mFourierCoeff g) N (project x) = _
  rw [← Kernel.convolution,integral_preimage _ lo,limits,setIntegral_congr_set e]
  apply integral_congr_ae
  filter_upwards with t
  have eq : project x - project t = project (x-t) := by
    ext1 i
    exact (AddCircle.coe_sub 1 _ _).symm
  have ev : g (project (x-t)) = f (x-t) := congrFun (factor pf) _
  change (Kernel.K N (project t) : ℂ) * g (project x - project t) = _
  rw [eq,ev,mul_comm]
  rfl

lemma uniform {f : X d → ℂ} (pf : periodic f) (c : Continuous f) :
    TendstoUniformly (sigma f) f atTop := by
  let g : CSpace d := ⟨f ∘ rep,continuous_rep pf c⟩
  have t := (ContinuousMap.tendsto_iff_tendstoUniformly.mp (Kernel.uniform g)).comp project
  have e : (g : T d → ℂ) ∘ project = f := factor pf
  have v : (fun N => (avg (mFourierCoeff g) N : T d → ℂ) ∘ project) = sigma f := by
    funext N x
    rw [Function.comp_apply,avg_eq,coeff_eq pf]
    rfl
  rwa [v,e] at t

lemma recover {f : X d → ℂ} (pf : periodic f) (c : Continuous f)
    (h : Summable (fun n => ‖coeff f n‖)) :
    HasSumUniformly (fun n x => coeff f n * wave n x) f ∧
    HasSumUniformly (fun n x => ‖coeff f n * wave n x‖) (fun _ => ∑' n, ‖coeff f n‖) := by
  let g : CSpace d := ⟨f ∘ rep,continuous_rep pf c⟩
  have b : coeff f = mFourierCoeff g := coeff_eq pf
  constructor
  · have a : HasSum (fun n => coeff f n • mFourier n) g :=
      b.symm ▸ Absolute.recover g (by rwa [← b])
    have u : Tendsto (fun s : Finset (Z d) => poly s (coeff f)) atTop (𝓝 g) := a
    have t := (ContinuousMap.tendsto_iff_tendstoUniformly.mp u).comp project
    have e : (g : T d → ℂ) ∘ project = f := factor pf
    rw [e] at t
    rw [hasSumUniformly_iff_tendstoUniformly]
    simpa only [Function.comp_def,poly_apply,wave_eq] using t
  rw [hasSumUniformly_iff_tendstoUniformly,Metric.tendstoUniformly_iff]
  intro ε p
  have t : Tendsto (fun s : Finset (Z d) => ∑ n ∈ s, ‖coeff f n‖) atTop
      (𝓝 (∑' n, ‖coeff f n‖)) := h.hasSum
  filter_upwards [Metric.tendsto_nhds.mp t ε p] with s hs x
  simpa only [norm_mul,wave_norm,mul_one,dist_comm] using hs

/-- All four parts of ana.fourier.several. The cube is closed. The
square-integrability assumptions include measurability on that cube
up to null sets. HasSum uses arbitrary finite subsets of ℤ^d. -/
theorem certificate (d : ℕ) (_hd : 1 ≤ d) :
    (∀ f : X d → ℂ, periodic f → Continuous f → TendstoUniformly (sigma f) f atTop) ∧
    (∀ f g : X d → ℂ, periodic f → periodic g →
      MemLp f 2 (volume.restrict (Q d)) → MemLp g 2 (volume.restrict (Q d)) →
      Tendsto (fun N => ∫ x in Q d, ‖f x - S f N x‖^2) atTop (𝓝 0) ∧
      Tendsto (fun N => ∫ x in Q d, ‖f x - sigma f N x‖^2) atTop (𝓝 0) ∧
      HasSum (fun n => ‖coeff f n‖^2) (∫ x in Q d, ‖f x‖^2) ∧
      HasSum (fun n => coeff f n * conj (coeff g n)) (∫ x in Q d, f x * conj (g x)) ∧
      Summable (fun n => ‖coeff f n * conj (coeff g n)‖)) ∧
    (∀ A : Set (X d), A ⊆ Q d → NullMeasurableSet A volume → ∀ ε > 0,
      ∃ (s : Finset (Z d)) (b : Z d → ℂ),
        (∀ x, (∑ n ∈ s, b n * wave n x).im = 0) ∧
        (∫ x in Q d, ‖A.indicator (fun _ => (1:ℂ)) x - ∑ n ∈ s, b n * wave n x‖^2) < ε) ∧
    (∀ f : X d → ℂ, periodic f → Continuous f → Summable (fun n => ‖coeff f n‖) →
      HasSumUniformly (fun n x => coeff f n * wave n x) f ∧
      HasSumUniformly (fun n x => ‖coeff f n * wave n x‖) (fun _ => ∑' n, ‖coeff f n‖)) :=
  ⟨fun _ => uniform,fun _ _ => OnCube.square_mean,fun _ u h _ p => OnCube.indicator u h p,
    fun _ => recover⟩
end
end Arche.Lessons.Astra.AnaFourierCurves1.Several

