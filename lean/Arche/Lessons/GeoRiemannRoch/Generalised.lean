import Arche.Lessons.GeoRiemannRoch.Bound

import Arche.Lessons.HilbertSpaces.LaxMilgram

/-! `geo.riemann-roch.poisson.proof`, Step 2: a generalised solution in Hilbert space. -/

open MeasureTheory Set Topology Filter Complex Laplacian InnerProductSpace
open scoped ContDiff Manifold ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.GeoRiemannRoch.Generalised
open Shared Integral Energy _root_.Arche.Lessons.GeoRiemannRoch.Bound

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (c : Cutoff X)

/-- The space `V` of the smooth real functions with mean zero. -/
structure V where
  f : X → ℝ
  smooth : Smooth f
  mean : ∫ x, f x ∂(μ c) = 0

namespace V
variable {c}
@[ext] lemma ext' {u v : V c} (h : ∀ x, u.f x = v.f x) : u = v := by
  cases u; cases v; congr; exact funext h

lemma smul_smooth {u : X → ℝ} (hu : Smooth u) (a : ℝ) : Smooth fun x => a * u x :=
  fun e => contDiffOn_const.mul (hu e)

instance : Zero (V c) := ⟨⟨fun _ => 0, smooth_const 0, by simp⟩⟩
instance : Add (V c) := ⟨fun u v => ⟨fun x => u.f x + v.f x, Smooth.add u.smooth v.smooth, by
  rw [integral_add (integrable c u.smooth.continuous) (integrable c v.smooth.continuous), u.mean,
    v.mean, add_zero]⟩⟩
instance : SMul ℝ (V c) := ⟨fun a u => ⟨fun x => a * u.f x, smul_smooth u.smooth a, by
  rw [integral_const_mul, u.mean, mul_zero]⟩⟩
instance : Neg (V c) := ⟨fun u => (-1 : ℝ) • u⟩
@[simp] lemma zero_f (x : X) : (0 : V c).f x = 0 := rfl
@[simp] lemma add_f (u v : V c) (x : X) : (u + v).f x = u.f x + v.f x := rfl
@[simp] lemma smul_f (a : ℝ) (u : V c) (x : X) : (a • u).f x = a * u.f x := rfl
@[simp] lemma neg_f (u : V c) (x : X) : (-u).f x = - u.f x := by
  change (-1:ℝ) * u.f x = _; ring

instance : AddCommGroup (V c) where
  add_assoc u v w := by ext; simp [add_assoc]
  zero_add u := by ext; simp
  add_zero u := by ext; simp
  add_comm u v := by ext; simp [add_comm]
  neg_add_cancel u := by ext; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
instance : Module ℝ (V c) where
  one_smul u := by ext; simp
  mul_smul a b u := by ext; simp [mul_assoc]
  smul_zero a := by ext; simp
  smul_add a u v := by ext; simp [mul_add]
  add_smul a b u := by ext; simp [add_mul]
  zero_smul u := by ext; simp

lemma D_lin {u v w : X → ℝ} (hu : Smooth u) (hv : Smooth v) (hw : Smooth w) (a b : ℝ)
    (h : Smooth fun x => a * u x + b * v x) : D c h hw = a * D c hu hw + b * D c hv hw := by
  have i : ∀ {u : X → ℝ} (hu : Smooth u), Integrable (gr c hu hw) (μ c) := fun hu =>
    integrable c (quot_smooth c _).continuous
  simp only [D]
  simp_rw [gr_lin c hu hv hw a b h]
  rw [integral_add ((i hu).const_mul _) ((i hv).const_mul _), integral_const_mul,
    integral_const_mul]

variable [ConnectedSpace X]

/-- `D` is an inner product on `V`, by Step 1. -/
@[instance_reducible] def core : InnerProductSpace.Core ℝ (V c) where
  inner u v := D c u.smooth v.smooth
  conj_inner_symm u v := by simp [D, gr_comm c u.smooth v.smooth]
  re_inner_nonneg u := by simpa using D_nonneg c u.smooth
  add_left u v w := by
    have h := D_lin (c := c) u.smooth v.smooth w.smooth 1 1 (by simpa using Smooth.add u.smooth v.smooth)
    simp only [one_mul] at h
    exact h
  smul_left u v a := by
    have h := D_lin (c := c) u.smooth u.smooth v.smooth a 0 (by simpa using smul_smooth u.smooth a)
    simp only [zero_mul, add_zero] at h
    simpa using h
  definite u h := by
    obtain ⟨C, -, hC⟩ := bound c
    have b := hC u.f u.smooth u.mean
    change D c u.smooth u.smooth = 0 at h
    rw [h, mul_zero] at b
    have c2 : Continuous fun x => u.f x ^2 := u.smooth.continuous.pow 2
    have z := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (u.f x)) (integrable c c2)).1
      (le_antisymm b (integral_nonneg fun x => sq_nonneg _))
    have := Continuous.ae_eq_iff_eq (μ c) (g := fun _ => (0:ℝ)) c2 continuous_const |>.1 z
    ext x
    exact pow_eq_zero_iff two_ne_zero |>.1 (congrFun this x)

instance : NormedAddCommGroup (V c) := (core (c := c)).toNormedAddCommGroup
instance : InnerProductSpace ℝ (V c) := InnerProductSpace.ofCore (core (c := c)).toCore

lemma inner_eq (u v : V c) : inner ℝ u v = D c u.smooth v.smooth := rfl

lemma memLp {u : X → ℝ} (hu : Continuous u) : MemLp u 2 (μ c) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuousOn
  exact MemLp.of_bound hu.aestronglyMeasurable C (ae_of_all _ fun x => hC x (mem_univ x))

lemma norm_L2 {u : X → ℝ} (hu : MemLp u 2 (μ c)) : ‖hu.toLp u‖^2 = ∫ x, u x ^2 ∂(μ c) := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu.coeFn_toLp] with x hx
  rw [hx]; simp [sq]

/-- The square mean is controlled by the energy: `V → L²` is continuous. -/
lemma exists_J : ∃ J : V c →L[ℝ] Lp ℝ 2 (μ c), ∀ u : V c, J u = (memLp u.smooth.continuous).toLp u.f := by
  obtain ⟨C, C0, hC⟩ := bound c
  let L : V c →ₗ[ℝ] Lp ℝ 2 (μ c) :=
    { toFun := fun u => (memLp u.smooth.continuous).toLp u.f
      map_add' := fun u v => rfl
      map_smul' := fun a u => rfl }
  refine ⟨L.mkContinuous (√C) fun u => ?_, fun u => rfl⟩
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt C0]
  change ‖(memLp u.smooth.continuous).toLp u.f‖^2 ≤ _
  rw [norm_L2, ← real_inner_self_eq_norm_sq, inner_eq]
  exact hC u.f u.smooth u.mean

end V

variable [ConnectedSpace X]

/-- Subtract the mean. -/
lemma center {v : X → ℝ} (hv : Smooth v) : ∃ (a : ℝ) (v0 : V c), ∀ x, v0.f x = v x - a := by
  have pos : 0 < (μ c).real univ :=
    ENNReal.toReal_pos (isOpen_univ.measure_pos _ univ_nonempty).ne' (measure_ne_top _ _)
  let a := (∫ x, v x ∂(μ c)) / (μ c).real univ
  refine ⟨a, ⟨fun x => v x + -a, Smooth.add hv (smooth_const _), ?_⟩, fun x => rfl⟩
  rw [integral_add (integrable c hv.continuous) (integrable_const _)]
  simp only [integral_const, smul_eq_mul, a]
  field_simp; ring

/-- **Step 2.** A generalised solution, the limit in the square mean of functions of `V`. -/
theorem generalised {r : X → ℝ} (cr : Continuous r) (hr : ∫ x, r x ∂(μ c) = 0) :
    ∃ (un : ℕ → V c) (u : X → ℝ), MemLp u 2 (μ c) ∧
      Tendsto (fun n => ∫ x, ((un n).f x - u x)^2 ∂(μ c)) atTop (𝓝 0) ∧
      ∀ v : X → ℝ, ∀ hv : Smooth v, ∫ x, u x * la c hv x ∂(μ c) = ∫ x, v x * r x ∂(μ c) := by
  obtain ⟨J, hJ⟩ := V.exists_J (c := c)
  have mr : MemLp r 2 (μ c) := V.memLp cr
  -- the linear function `v ↦ -∫ v ρ` on `V`
  let l : V c →L[ℝ] ℝ := -((innerSL ℝ (mr.toLp r)).comp J)
  have L2 : ∀ {a b : X → ℝ} (ha : MemLp a 2 (μ c)) (hb : MemLp b 2 (μ c)),
      inner ℝ (ha.toLp a) (hb.toLp b) = ∫ x, b x * a x ∂(μ c) := by
    intro a b ha hb
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with x h1 h2
    rw [h1, h2]; simp
  have hl : ∀ v : V c, l v = - ∫ x, v.f x * r x ∂(μ c) := fun v => by
    change -(inner ℝ (mr.toLp r) (J v)) = _
    rw [hJ, L2]
  -- the completion `H` and the vector that represents the function
  let H := UniformSpace.Completion (V c)
  let ι : V c →L[ℝ] H := UniformSpace.Completion.toComplL
  let lH : H →L[ℝ] ℝ := l.extend ι
  have hlH : ∀ v : V c, lH ((v : H)) = l v := fun v =>
    l.extend_eq (UniformSpace.Completion.denseRange_coe)
      (UniformSpace.Completion.isUniformInducing_coe _) v
  obtain ⟨h, hh, -, -⟩ := HilbertSpaces.LaxMilgram.solve (H := H) (innerₛₗ ℝ) lH
    one_pos one_pos (fun x y => by
      rw [one_mul]; exact abs_real_inner_le_norm x y) (fun x => by
      rw [one_mul, ← real_inner_self_eq_norm_sq]; exact le_rfl)
  obtain ⟨un, lim⟩ : ∃ un : ℕ → V c, Tendsto (fun n => (un n : H)) atTop (𝓝 h) := by
    have : h ∈ closure (range ((↑) : V c → H)) := UniformSpace.Completion.denseRange_coe h
    obtain ⟨s, hs, ls⟩ := mem_closure_iff_seq_limit.1 this
    choose un e using hs
    exact ⟨un, by simpa [e] using ls⟩
  have weak : ∀ v : V c, Tendsto (fun n => D c (un n).smooth v.smooth) atTop
      (𝓝 (- ∫ x, v.f x * r x ∂(μ c))) := by
    intro v
    have t : Tendsto (fun n => inner ℝ (un n : H) (v : H)) atTop (𝓝 (inner ℝ h (v : H))) :=
      lim.inner tendsto_const_nhds
    have e := hh (v : H)
    rw [hlH, hl] at e
    change inner ℝ h (v : H) = _ at e
    rw [e] at t
    exact t.congr fun n => UniformSpace.Completion.inner_coe _ _
  -- the sequence converges in the square mean
  have cau : CauchySeq un :=
    (UniformSpace.Completion.isUniformInducing_coe (V c)).cauchy_map_iff.1 (by
      rw [map_map]; exact lim.cauchySeq)
  obtain ⟨U, hU⟩ := cauchySeq_tendsto_of_complete (J.uniformContinuous.comp_cauchySeq cau)
  have mU : MemLp U 2 (μ c) := Lp.memLp U
  refine ⟨un, U, mU, ?_, ?_⟩
  · have t : Tendsto (fun n => ‖J (un n) - U‖^2) atTop (𝓝 0) := by
      simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 hU).pow 2)
    refine t.congr fun n => ?_
    rw [hJ, ← Lp.toLp_coeFn U mU, ← MemLp.toLp_sub, V.norm_L2]
    refine integral_congr_ae ?_
    filter_upwards [mU.coeFn_toLp] with x hx
    simp 
  -- first for functions of mean zero
  have key : ∀ v : V c, ∫ x, U x * la c v.smooth x ∂(μ c) = ∫ x, v.f x * r x ∂(μ c) := by
    intro v
    have ml : MemLp (la c v.smooth) 2 (μ c) := V.memLp (quot_smooth c _).continuous
    have t : Tendsto (fun n => inner ℝ (ml.toLp _) (J (un n))) atTop (𝓝 (inner ℝ (ml.toLp _) U)) :=
      tendsto_const_nhds.inner hU
    have e1 : ∀ n, inner ℝ (ml.toLp _) (J (un n)) = - D c (un n).smooth v.smooth := fun n => by
      rw [hJ, L2, D, green c (un n).smooth v.smooth]
    simp_rw [e1] at t
    have t2 := (weak v).neg
    rw [neg_neg] at t2
    have := tendsto_nhds_unique t t2
    rw [← this]
    conv_rhs => rw [← Lp.toLp_coeFn U mU]
    rw [L2]
  intro v hv
  obtain ⟨a, v0, h0⟩ := center c hv
  have e1 : la c hv = la c v0.smooth := by
    ext x
    obtain ⟨e, z, hz, rfl⟩ := chart_of x
    refine cancel c hz ?_
    rw [← quot_spec c _ e hz, ← quot_spec c _ e hz]
    have : v0.f ∘ e.1.symm = (v ∘ e.1.symm) - fun _ => a := by ext y; simp [h0]
    simp only [lapF, this]
    rw [((hv.at e hz).of_le (by simp)).laplacian_sub contDiffAt_const]
    simp
  rw [e1, key v0]
  have : ∀ x, v0.f x * r x = v x * r x - a * r x := fun x => by rw [h0]; ring
  simp_rw [this]
  have i1 : Integrable (fun x => v x * r x) (μ c) := integrable c (hv.continuous.mul cr)
  rw [integral_sub i1 ((integrable c cr).const_mul _),
    integral_const_mul, hr, mul_zero, sub_zero]

end Arche.Lessons.GeoRiemannRoch.Generalised
