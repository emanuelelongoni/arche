import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-!
Sobolev spaces by weak derivatives, for the lessons in `ana-sobolev`.

All functions are real functions on `E n`, the Euclidean space of dimension `n`. A function in
`W^{1,p}(U)` is given as `HasGrad U p f g`: `f` and `g` are in `L^p(U)` and the components of the
vector `g x` are the weak derivatives of `f`. The norm of `W^{1,p}(U)` is
`eLpNorm f p (volume.restrict U) + eLpNorm g p (volume.restrict U)`, and the vector `g x` carries
the Euclidean length. `Sob U p` is the same space as a normed space of classes of functions.
-/

namespace Arche.Lessons.SobolevSpaces.Basic
open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff Gradient

/-- `ℝⁿ` with the Euclidean length. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {U : Set (E n)} {p : ℝ≥0∞}

/-- The `i`-th unit vector. -/
noncomputable abbrev unit (i : Fin n) : E n := EuclideanSpace.single i 1

/-- The partial derivative in the direction of the `i`-th axis. -/
noncomputable def partial' (i : Fin n) (φ : E n → ℝ) (x : E n) : ℝ := fderiv ℝ φ x (unit i)

/-- `φ ∈ 𝒟(U)`: a smooth function with compact support inside `U`. -/
structure IsTest (U : Set (E n)) (φ : E n → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  compact : HasCompactSupport φ
  supp : tsupport φ ⊆ U

/-- `g` is the weak derivative `∂ᵢf` on `U`. -/
def WeakDeriv (U : Set (E n)) (i : Fin n) (f g : E n → ℝ) : Prop :=
  ∀ φ, IsTest U φ → ∫ x in U, f x * partial' i φ x = - ∫ x in U, g x * φ x

/-- `f ∈ W^{1,p}(U)`, and `g` is its weak gradient. -/
structure HasGrad (U : Set (E n)) (p : ℝ≥0∞) (f : E n → ℝ) (g : E n → E n) : Prop where
  fun_mem : MemLp f p (volume.restrict U)
  grad_mem : MemLp g p (volume.restrict U)
  weak : ∀ i, WeakDeriv U i f (fun x => g x i)

/-- The norm of `W^{1,p}(U)`, for a function `f` with the weak gradient `g`. -/
noncomputable def sobNorm (U : Set (E n)) (p : ℝ≥0∞) (f : E n → ℝ) (g : E n → E n) : ℝ≥0∞ :=
  eLpNorm f p (volume.restrict U) + eLpNorm g p (volume.restrict U)

/-- `(f j, g j)` tends to `(f, g)` in the norm of `W^{1,p}(U)`. -/
def SobTendsto (U : Set (E n)) (p : ℝ≥0∞) (f' : ℕ → E n → ℝ) (g' : ℕ → E n → E n)
    (f : E n → ℝ) (g : E n → E n) : Prop :=
  Tendsto (fun j => sobNorm U p (f' j - f) (g' j - g)) atTop (𝓝 0)

/-- `f ∈ W^{1,p}_0(U)` with the weak gradient `g`: a limit in `W^{1,p}(U)` of test functions. -/
structure HasGrad0 (U : Set (E n)) (p : ℝ≥0∞) (f : E n → ℝ) (g : E n → E n) : Prop
    extends HasGrad U p f g where
  limit : ∃ φ : ℕ → E n → ℝ, (∀ j, IsTest U (φ j)) ∧ SobTendsto U p φ (fun j => ∇ (φ j)) f g

lemma grad_apply (φ : E n → ℝ) (x : E n) (i : Fin n) : ∇ φ x i = partial' i φ x := by
  have h := inner_gradient_left (𝕜 := ℝ) (f := φ) (x := x) (y := unit i)
  rw [partial', ← h, EuclideanSpace.inner_single_right]
  simp

lemma norm_grad (φ : E n → ℝ) (x : E n) : ‖∇ φ x‖ = ‖fderiv ℝ φ x‖ := by
  rw [← toDual_gradient, LinearIsometryEquiv.norm_map]

lemma IsTest.mono {V : Set (E n)} (h : U ⊆ V) {φ : E n → ℝ} (hφ : IsTest U φ) : IsTest V φ :=
  ⟨hφ.smooth, hφ.compact, hφ.supp.trans h⟩

lemma contDiff_partial {φ : E n → ℝ} (h : ContDiff ℝ ∞ φ) (i : Fin n) :
    ContDiff ℝ ∞ (partial' i φ) :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma tsupport_partial (φ : E n → ℝ) (i : Fin n) : tsupport (partial' i φ) ⊆ tsupport φ := by
  refine (closure_mono ?_).trans (tsupport_fderiv_subset ℝ (f := φ))
  intro x hx h
  exact hx (by simp [partial', h])

lemma IsTest.pderiv {φ : E n → ℝ} (h : IsTest U φ) (i : Fin n) : IsTest U (partial' i φ) :=
  ⟨contDiff_partial h.smooth i, h.compact.of_isClosed_subset (isClosed_tsupport _) (tsupport_partial φ i),
    (tsupport_partial φ i).trans h.supp⟩

lemma continuous_grad {φ : E n → ℝ} (h : ContDiff ℝ 1 φ) : Continuous (∇ φ) :=
  (InnerProductSpace.toDual ℝ (E n)).symm.continuous.comp (h.continuous_fderiv one_ne_zero)

lemma compact_grad {φ : E n → ℝ} (h : HasCompactSupport φ) : HasCompactSupport (∇ φ) := by
  refine (h.fderiv ℝ).mono fun x hx h0 => hx ?_
  simp [gradient, h0]

lemma IsTest.memLp {φ : E n → ℝ} (h : IsTest U φ) (μ : Measure (E n)) [IsFiniteMeasureOnCompacts μ] :
    MemLp φ p μ := h.smooth.continuous.memLp_of_hasCompactSupport h.compact

lemma IsTest.grad_memLp {φ : E n → ℝ} (h : IsTest U φ) (μ : Measure (E n))
    [IsFiniteMeasureOnCompacts μ] : MemLp (∇ φ) p μ :=
  (continuous_grad (h.smooth.of_le (by simp))).memLp_of_hasCompactSupport (compact_grad h.compact)

/-- Outside of `U` a test function is zero, so integrals over `U` are integrals over the space. -/
lemma IsTest.setIntegral {φ : E n → ℝ} (h : IsTest U φ) (f : E n → ℝ) :
    ∫ x in U, f x * φ x = ∫ x, f x * φ x := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport fun k => hx (h.supp k), mul_zero]

/-- Integration by parts: for a continuously differentiable function the ordinary derivative
is the weak derivative. -/
lemma parts {f : E n → ℝ} (hf : ContDiff ℝ 1 f) {φ : E n → ℝ} (hφ : IsTest U φ) (i : Fin n) :
    ∫ x, f x * partial' i φ x = - ∫ x, partial' i f x * φ x := by
  have c1 : Continuous (partial' i f) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have k := hφ.pderiv i
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact (c1.mul hφ.smooth.continuous).integrable_of_hasCompactSupport hφ.compact.mul_left
  · exact (hf.continuous.mul k.smooth.continuous).integrable_of_hasCompactSupport k.compact.mul_left
  · exact (hf.continuous.mul hφ.smooth.continuous).integrable_of_hasCompactSupport hφ.compact.mul_left
  · exact fun x _ => hf.differentiable one_ne_zero x
  · exact fun x _ => hφ.smooth.differentiable (by simp) x

lemma weakDeriv_of_contDiff {f : E n → ℝ} (hf : ContDiff ℝ 1 f) (i : Fin n) :
    WeakDeriv U i f (fun x => ∇ f x i) := by
  intro φ hφ
  simp only [grad_apply]
  rw [(hφ.pderiv i).setIntegral, hφ.setIntegral, parts hf hφ]

/-- A test function on the whole space lies in `W^{1,p}(U)`. -/
lemma IsTest.hasGrad {V : Set (E n)} {φ : E n → ℝ} (h : IsTest V φ) : HasGrad U p φ (∇ φ) :=
  ⟨h.memLp _, h.grad_memLp _, weakDeriv_of_contDiff (h.smooth.of_le (by simp))⟩

/-- By Hölder's inequality one may pass to the limit in an integral against a test function. -/
lemma tendsto_integral_mul {α : Type*} [MeasurableSpace α] {μ : Measure α} [Fact (1 ≤ p)]
    {f' : ℕ → α → ℝ} {f ψ : α → ℝ} (hf' : ∀ j, MemLp (f' j) p μ) (hf : MemLp f p μ)
    (hψ : ∀ q, MemLp ψ q μ) (h : Tendsto (fun j => eLpNorm (f' j - f) p μ) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, f' j x * ψ x ∂μ) atTop (𝓝 (∫ x, f x * ψ x ∂μ)) := by
  let q := ENNReal.conjExponent p
  have : ENNReal.HolderConjugate p q := .conjExponent Fact.out
  have int {u : α → ℝ} (hu : MemLp u p μ) : Integrable (fun x => u x * ψ x) μ :=
    hu.integrable_mul (hψ q)
  refine tendsto_integral_of_L1' _ (Eventually.of_forall fun j => int (hf' j)) ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun j => eLpNorm (f' j - f) p μ * eLpNorm ψ q μ) ?_ (fun _ => zero_le) fun j => ?_
  · simpa using ENNReal.Tendsto.mul_const h (.inr (hψ q).eLpNorm_ne_top)
  · have e : ((fun x => f' j x * ψ x) - fun x => f x * ψ x) = (f' j - f) • ψ := by
      ext x; simp [sub_mul]
    simp only [e]
    exact eLpNorm_smul_le_mul_eLpNorm ((hf' j).sub hf).aestronglyMeasurable (hψ q).aestronglyMeasurable

lemma memLp_apply {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → E n}
    (h : MemLp g p μ) (i : Fin n) : MemLp (fun x => g x i) p μ :=
  (EuclideanSpace.proj i : E n →L[ℝ] ℝ).comp_memLp' h

lemma eLpNorm_apply_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → E n}
    (h : AEStronglyMeasurable g μ) (i : Fin n) :
    eLpNorm (fun x => g x i) p μ ≤ eLpNorm g p μ :=
  eLpNorm_mono ((EuclideanSpace.proj i : E n →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable h)
    fun x => PiLp.norm_apply_le (g x) i

lemma SobTendsto.fst {f' : ℕ → E n → ℝ} {g' : ℕ → E n → E n} {f : E n → ℝ} {g : E n → E n}
    (h : SobTendsto U p f' g' f g) :
    Tendsto (fun j => eLpNorm (f' j - f) p (volume.restrict U)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun _ => le_self_add

lemma SobTendsto.snd {f' : ℕ → E n → ℝ} {g' : ℕ → E n → E n} {f : E n → ℝ} {g : E n → E n}
    (h : SobTendsto U p f' g' f g) :
    Tendsto (fun j => eLpNorm (g' j - g) p (volume.restrict U)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun _ => le_add_self

lemma sobTendsto_iff {f' : ℕ → E n → ℝ} {g' : ℕ → E n → E n} {f : E n → ℝ} {g : E n → E n} :
    SobTendsto U p f' g' f g ↔
      Tendsto (fun j => eLpNorm (f' j - f) p (volume.restrict U)) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (g' j - g) p (volume.restrict U)) atTop (𝓝 0) :=
  ⟨fun h => ⟨h.fst, h.snd⟩, fun h => by simpa [SobTendsto, sobNorm] using h.1.add h.2⟩

/-- The definition of the weak derivative survives limits in `L^p`. -/
lemma HasGrad.of_limit [Fact (1 ≤ p)] {f' : ℕ → E n → ℝ} {g' : ℕ → E n → E n} {f : E n → ℝ}
    {g : E n → E n} (h : ∀ j, HasGrad U p (f' j) (g' j)) (hf : MemLp f p (volume.restrict U))
    (hg : MemLp g p (volume.restrict U)) (lim : SobTendsto U p f' g' f g) : HasGrad U p f g := by
  refine ⟨hf, hg, fun i φ hφ => ?_⟩
  have l := tendsto_integral_mul (fun j => (h j).fun_mem) hf
    (fun q => (hφ.pderiv i).memLp (volume.restrict U)) lim.fst
  have r := tendsto_integral_mul (fun j => memLp_apply (h j).grad_mem i) (memLp_apply hg i)
    (fun q => hφ.memLp (volume.restrict U)) (ψ := φ) <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim.snd (fun _ => zero_le)
        fun j => eLpNorm_apply_le ((h j).grad_mem.sub hg).aestronglyMeasurable i
  exact tendsto_nhds_unique l (r.neg.congr fun j => ((h j).weak i φ hφ).symm)

/-- The weak gradient is unique almost everywhere. -/
lemma HasGrad.unique [Fact (1 ≤ p)] (hU : IsOpen U) {f : E n → ℝ} {g g' : E n → E n}
    (h : HasGrad U p f g) (h' : HasGrad U p f g') : g =ᵐ[volume.restrict U] g' := by
  have c (i : Fin n) : ∀ᵐ x, x ∈ U → g x i - g' x i = 0 := by
    have li {u : E n → E n} (hu : MemLp u p (volume.restrict U)) :
        LocallyIntegrable (fun x => u x i) (volume.restrict U) :=
      (memLp_apply hu i).locallyIntegrable Fact.out
    refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (locallyIntegrableOn_of_locallyIntegrable_restrict
        ((li h.grad_mem).sub (li h'.grad_mem))) fun φ s k t => ?_
    have hφ : IsTest U φ := ⟨s, k, t⟩
    have e := (h.weak i φ hφ).symm.trans (h'.weak i φ hφ)
    have int {u : E n → E n} (hu : MemLp u p (volume.restrict U)) :
        Integrable (fun x => u x i * φ x) (volume.restrict U) := by
      have : ENNReal.HolderConjugate p (ENNReal.conjExponent p) := .conjExponent Fact.out
      exact (memLp_apply hu i).integrable_mul (hφ.memLp (p := ENNReal.conjExponent p) _)
    have z : ∫ x in U, (g x i - g' x i) * φ x = 0 := by
      simp only [sub_mul]
      rw [integral_sub (int h.grad_mem) (int h'.grad_mem)]
      linarith
    rw [hφ.setIntegral] at z
    simpa [mul_comm] using z
  rw [Filter.EventuallyEq, ae_restrict_iff' hU.measurableSet]
  filter_upwards [ae_all_iff.mpr c] with x hx m
  ext i
  exact sub_eq_zero.mp (hx i m)

lemma HasGrad.congr {f f' : E n → ℝ} {g g' : E n → E n} (h : HasGrad U p f g)
    (e : f =ᵐ[volume.restrict U] f') (e' : g =ᵐ[volume.restrict U] g') : HasGrad U p f' g' := by
  refine ⟨h.fun_mem.ae_eq e, h.grad_mem.ae_eq e', fun i φ hφ => ?_⟩
  rw [← integral_congr_ae (f := fun x => f x * partial' i φ x) (e.mono fun x hx => by simp only [hx]),
    h.weak i φ hφ]
  exact congrArg Neg.neg (integral_congr_ae (e'.mono fun x hx => by simp only [hx]))

lemma WeakDeriv.lin {i : Fin n} {f f' g g' : E n → ℝ} [Fact (1 ≤ p)]
    (hf : MemLp f p (volume.restrict U)) (hf' : MemLp f' p (volume.restrict U))
    (hg : MemLp g p (volume.restrict U)) (hg' : MemLp g' p (volume.restrict U))
    (h : WeakDeriv U i f g) (h' : WeakDeriv U i f' g') (c : ℝ) :
    WeakDeriv U i (fun x => f x + c * f' x) (fun x => g x + c * g' x) := by
  intro φ hφ
  have int {u ψ : E n → ℝ} (hu : MemLp u p (volume.restrict U)) (hψ : IsTest U ψ) :
      Integrable (fun x => u x * ψ x) (volume.restrict U) := by
    have : ENNReal.HolderConjugate p (ENNReal.conjExponent p) := .conjExponent Fact.out
    exact hu.integrable_mul (hψ.memLp (p := ENNReal.conjExponent p) _)
  have a := h φ hφ
  have b := h' φ hφ
  simp only [add_mul, mul_assoc]
  rw [integral_add (int hf (hφ.pderiv i)) ((int hf' (hφ.pderiv i)).const_mul c),
    integral_add (int hg hφ) ((int hg' hφ).const_mul c), integral_const_mul, integral_const_mul,
    a, b]
  ring

lemma HasGrad.add_smul [Fact (1 ≤ p)] {f f' : E n → ℝ} {g g' : E n → E n}
    (h : HasGrad U p f g) (h' : HasGrad U p f' g') (c : ℝ) :
    HasGrad U p (f + c • f') (g + c • g') :=
  ⟨h.fun_mem.add (h'.fun_mem.const_smul c), h.grad_mem.add (h'.grad_mem.const_smul c),
    fun i => (h.weak i).lin h.fun_mem h'.fun_mem (memLp_apply h.grad_mem i)
      (memLp_apply h'.grad_mem i) (h'.weak i) c⟩

lemma HasGrad.sub [Fact (1 ≤ p)] {f f' : E n → ℝ} {g g' : E n → E n}
    (h : HasGrad U p f g) (h' : HasGrad U p f' g') : HasGrad U p (f - f') (g - g') := by
  simpa [sub_eq_add_neg] using h.add_smul h' (-1)

/-- `W^{1,p}(U)` as a normed space: all pairs `(f, ∇f)` of classes of functions, with the norm
`‖f‖_p + ‖∇f‖_p`. The second entry is determined by the first (`HasGrad.unique`). -/
noncomputable def Sob (U : Set (E n)) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Submodule ℝ (WithLp 1 (Lp ℝ p (volume.restrict U) × Lp (E n) p (volume.restrict U))) where
  carrier := {u | HasGrad U p u.fst u.snd}
  zero_mem' := by
    have h : HasGrad U p (0 : E n → ℝ) (0 : E n → E n) :=
      ⟨.zero, .zero, fun i φ _ => by simp⟩
    exact h.congr (Lp.coeFn_zero _ _ _).symm (Lp.coeFn_zero _ _ _).symm
  add_mem' {u v} hu hv := by
    have h := HasGrad.add_smul hu hv 1
    rw [one_smul, one_smul] at h
    exact h.congr (Lp.coeFn_add _ _).symm (Lp.coeFn_add _ _).symm
  smul_mem' c u hu := by
    have z : HasGrad U p (0 : E n → ℝ) (0 : E n → E n) :=
      ⟨.zero, .zero, fun i φ _ => by simp⟩
    have h := z.add_smul hu c
    rw [zero_add, zero_add] at h
    exact h.congr (Lp.coeFn_smul _ _).symm (Lp.coeFn_smul _ _).symm

/-- The element of `W^{1,p}(U)` that a function with its weak gradient defines. -/
noncomputable def HasGrad.toSob [Fact (1 ≤ p)] {f : E n → ℝ} {g : E n → E n}
    (h : HasGrad U p f g) : Sob U p :=
  ⟨WithLp.toLp 1 (h.fun_mem.toLp f, h.grad_mem.toLp g),
    h.congr h.fun_mem.coeFn_toLp.symm h.grad_mem.coeFn_toLp.symm⟩

lemma Sob.norm_eq [Fact (1 ≤ p)] (u : Sob U p) :
    ‖u‖ = ‖u.1.fst‖ + ‖u.1.snd‖ :=
  WithLp.prod_norm_eq_of_L1 _

lemma Sob.hasGrad [Fact (1 ≤ p)] (u : Sob U p) :
    HasGrad U p u.1.fst u.1.snd := u.2

end Arche.Lessons.SobolevSpaces.Basic
