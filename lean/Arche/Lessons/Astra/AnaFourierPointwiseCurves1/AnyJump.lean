import Arche.Lessons.Astra.AnaFourierPointwiseCurves1.Location
import Arche.Lessons.FourierPointwise.FejerPolynomials

/-! # The same overshoot at every jump -/

noncomputable section
namespace Arche.Lessons.Astra.AnaFourierPointwiseCurves1.AnyJump

open Set Filter Topology _root_.MeasureTheory
open scoped Real
open Arche.Lessons.FourierPointwise Arche.Lessons.FourierPointwise.Shared Arche.Lessons.Astra.AnaFourierPointwiseCurves1.Shared Residual Peaks Location

variable {f : Fn} {c δ L : ℝ}

lemma derivative_example
    (d : ∀ x ∈ Ioo (c-δ) c ∪ Ioo c (c+δ), DifferentiableAt ℝ f x)
    (b : ∀ x ∈ Ioo (c-δ) c ∪ Ioo c (c+δ), ‖deriv f x‖ ≤ L) : Sides f c δ L := by
  constructor
  · intro x hx y hy
    simpa only [Real.norm_eq_abs] using (convex_Ioo (𝕜 := ℝ) (c-δ) c).norm_image_sub_le_of_norm_deriv_le
      (fun z hz ↦ d z (.inl hz)) (fun z hz ↦ b z (.inl hz)) hy hx
  intro x hx y hy
  simpa only [Real.norm_eq_abs] using (convex_Ioo (𝕜 := ℝ) c (c+δ)).norm_image_sub_le_of_norm_deriv_le
    (fun z hz ↦ d z (.inr hz)) (fun z hz ↦ b z (.inr hz)) hy hx

theorem continuity_alone : ∃ f : Fn, Per f ∧ Continuous f ∧
    ∀ z, ¬ Tendsto (fun n ↦ S f n 0) atTop (𝓝 z) := by
  obtain ⟨f,h,p,_,d⟩ := FejerPolynomials.divergence
  exact ⟨f,per_cont p h,h,d⟩

lemma real_limit {a : Filter ℝ} [a.NeBot] {l : ℂ}
    (h : ∀ x, (f x).im = 0) (t : Tendsto f a (𝓝 l)) : l.im = 0 := by
  apply tendsto_nhds_unique ((Complex.continuous_im.tendsto l).comp t)
  simpa only [Function.comp_def,h] using (tendsto_const_nhds (x := (0:ℝ)) (f := a))

/-- The jump can be complex. For a real function the partial sums and
both limits are real, and their real parts are used to order the values.
The two extrema here are attained, including when a tie occurs. -/
theorem certificate (hf : Per f) (p : 0 < δ) (q : δ ≤ 1/2) (u : 0 ≤ L)
    (side : Sides f c δ L) :
    0.08 < Gibbs.G - 1/2 ∧ Gibbs.G - 1/2 < 0.09 ∧
    ∃ l r : ℂ, Tendsto f (𝓝[<] c) (𝓝 l) ∧ Tendsto f (𝓝[>] c) (𝓝 r) ∧
      (∀ v : ℝ, Tendsto (fun n : ℕ ↦ S f n (c + v / (2*n+1))) atTop
        (𝓝 ((l+r)/2 + (r-l) / π * ↑(∫ t in (0:ℝ)..(π*v), Real.sin t/t)))) ∧
      Tendsto (fun n : ℕ ↦ S f n (c + 1 / (2*n+1))) atTop
        (𝓝 (r + (↑Gibbs.G-1/2)*(r-l))) ∧
      ((∀ x, (f x).im = 0) → 0 < (r-l).re →
        l.im = 0 ∧ r.im = 0 ∧ (∀ n x, (S f n x).im = 0) ∧
        (∀ ε > 0, ∃ η₀ ∈ Ioo (0:ℝ) δ, ∀ η ∈ Ioc (0:ℝ) η₀, ∀ᶠ n in atTop,
          ∃ a b, IsGreatest (values f n '' Icc (c-η) (c+η)) a ∧
            IsLeast (values f n '' Icc (c-η) (c+η)) b ∧
            |a - (r.re + (Gibbs.G-1/2)*(r-l).re)| ≤ ε ∧
            |b - (l.re - (Gibbs.G-1/2)*(r-l).re)| ≤ ε) ∧
        Fixed f c δ l r) ∧
      ∀ η : ℝ, 0 < η → η < δ/2 →
        TendstoUniformlyOn (S f) f atTop {x : ℝ | η ≤ |x-c| ∧ |x-c| ≤ δ-η} := by
  have t := half_lt_self p
  have a := half_pos p
  obtain ⟨l,r,g,M,tl,tr,d⟩ := construct hf a (t.trans_le q) u (reduced side t.le)
  refine ⟨Profile.share.1,Profile.share.2,l,r,tl,tr,?_,?_,?_,
    fun _ e h ↦ annulus hf q u side e h⟩
  · intro v
    have e : middle l r + (r-l) * (Profile.profile v : ℂ) =
        (l+r)/2 + (r-l) / π * ↑(∫ t in (0:ℝ)..(π*v), Real.sin t/t) := by
      unfold middle Profile.profile
      push_cast
      ring
    rw [← e]
    exact scaled d a v
  · have h := scaled d a 1
    rw [Profile.profile_one,show middle l r + (r-l) * (Gibbs.G:ℂ) =
        r + (↑Gibbs.G-1/2)*(r-l) by unfold middle;ring] at h
    exact h
  intro real j
  refine ⟨real_limit real tl,real_limit real tr,realS hf real,?_,?_⟩
  · intro ε e
    obtain ⟨b,hb,h⟩ := extrema d a j e
    exact ⟨b,⟨hb.1,hb.2.trans t⟩,h⟩
  obtain ⟨b,hb,h⟩ := fixed d a j
  exact ⟨b,⟨hb.1,hb.2.trans t⟩,h⟩


/-- Small case for the local decomposition. Adding one to the sawtooth
leaves its jump unchanged. The residual is exactly one at every order. -/
theorem shifted_saw (n : ℕ) (x : ℝ) :
    S (fun t ↦ 1 + (Gibbs.w t : ℂ)) n x - (Gibbs.s n x : ℂ) = 1 := by
  let f : Fn := fun _ ↦ 1
  let g : Fn := fun t ↦ Gibbs.w t
  have a : Per f := per_const 1
  have b : Per g := Gibbs.w_good
  have h : Per (f+g) := ⟨a.periodic.add b.periodic,a.integrable.add b.integrable⟩
  have one : S f n x = 1 := by
    have e (k : ℤ) : coeff f k = if k = 0 then 1 else 0 := by
      simp only [coeff,f,one_mul,wave_mean,neg_eq_zero]
    rw [S, Finset.sum_eq_single 0]
    · simp [e]
    · intro k _ hk
      simp [e,hk]
    simp
  change S (f+g) n x - _ = _
  have K {v : Fn} (t : Per v) : S v n x = Localize.R 0 v n x := Kernel.formula t n x
  rw [K h,Localize.R_add a b,← K a,← K b,one,show S g n x = _ from Gibbs.partialSum n x,
    add_sub_cancel_right]

end Arche.Lessons.Astra.AnaFourierPointwiseCurves1.AnyJump
