import Arche.Lessons.SobolevSpaces.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi

/-!
Auxiliary lemmas for several files of this folder: a point of `ℝⁿ` with one coordinate singled
out, integration first over this coordinate, and the behaviour of the norms under scaling.
-/

namespace Arche.Lessons.SobolevSpaces.Shared
open MeasureTheory Filter Topology Set Arche.Lessons.SobolevSpaces.Basic
open scoped ENNReal ContDiff Gradient

variable {m n : ℕ}

/-- The point whose `i`-th coordinate is `t` and whose other coordinates are those of `y`. -/
noncomputable def place (i : Fin (m + 1)) (y : Fin m → ℝ) (t : ℝ) : E (m + 1) :=
  WithLp.toLp 2 (i.insertNth (α := fun _ => ℝ) t y)

@[simp] lemma place_same (i : Fin (m + 1)) (y : Fin m → ℝ) (t : ℝ) : place i y t i = t := by
  simp [place]

@[simp] lemma place_succAbove (i : Fin (m + 1)) (y : Fin m → ℝ) (t : ℝ) (j : Fin m) :
    place i y t (i.succAbove j) = y j := by
  simp [place]

lemma place_remove (i : Fin (m + 1)) (x : E (m + 1)) : place i (fun j => x (i.succAbove j)) (x i) = x := by
  ext j
  refine Fin.succAboveCases i ?_ (fun j => ?_) j <;> simp

lemma place_eq (i : Fin (m + 1)) (y : Fin m → ℝ) (t : ℝ) : place i y t = place i y 0 + t • unit i := by
  ext j
  refine Fin.succAboveCases i ?_ (fun j => ?_) j <;> simp

lemma continuous_place (i : Fin (m + 1)) : Continuous fun z : (Fin m → ℝ) × ℝ => place i z.1 z.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  refine Fin.succAboveCases i ?_ (fun j => ?_) j
  · simpa using continuous_snd
  · simpa [Function.comp_def] using (continuous_apply j).comp (continuous_fst (X := Fin m → ℝ) (Y := ℝ))

lemma place_hasDerivAt (i : Fin (m + 1)) (y : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (place i y) (unit i) t := by
  rw [show place i y = fun t => place i y 0 + t • unit i from funext (place_eq i y)]
  simpa using ((hasDerivAt_id t).smul_const (unit i)).const_add (place i y 0)

/-- The coordinates can be put into the order `(y, t)` without a change of the measure. -/
lemma place_preserving (i : Fin (m + 1)) :
    MeasurePreserving (fun z : (Fin m → ℝ) × ℝ => place i z.1 z.2) (volume.prod volume) volume := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm e
  exact (PiLp.volume_preserving_toLp (Fin (m + 1))).comp (h.comp Measure.measurePreserving_swap)

lemma place_embedding (i : Fin (m + 1)) :
    MeasurableEmbedding (fun z : (Fin m → ℝ) × ℝ => place i z.1 z.2) :=
  (MeasurableEquiv.toLp 2 _).measurableEmbedding.comp
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm.measurableEmbedding.comp
      MeasurableEquiv.prodComm.measurableEmbedding)

/-- Integrate first over the `i`-th coordinate, and then over the others. -/
lemma lintegral_place (i : Fin (m + 1)) {F : E (m + 1) → ℝ≥0∞} (hF : AEMeasurable F volume) :
    ∫⁻ x, F x = ∫⁻ y, ∫⁻ t, F (place i y t) := by
  rw [← (place_preserving i).lintegral_comp_emb (place_embedding i)]
  exact lintegral_prod _ (hF.comp_quasiMeasurePreserving (place_preserving i).quasiMeasurePreserving)

/-- The derivative of a function along a line parallel to the `i`-th axis. -/
lemma line_hasDerivAt (i : Fin (m + 1)) {f : E (m + 1) → ℝ} (hf : ContDiff ℝ 1 f)
    (y : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (fun t => f (place i y t)) (partial' i f (place i y t)) t :=
  (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t (place_hasDerivAt i y t)

lemma continuous_partial {f : E n → ℝ} (hf : ContDiff ℝ 1 f) (i : Fin n) :
    Continuous (partial' i f) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma abs_partial_le (f : E n → ℝ) (i : Fin n) (x : E n) : |partial' i f x| ≤ ‖∇ f x‖ := by
  rw [← grad_apply, ← Real.norm_eq_abs]
  exact PiLp.norm_apply_le _ _

/-- A continuously differentiable function with compact support, on a line parallel to an axis. -/
lemma line_smooth (i : Fin (m + 1)) {f : E (m + 1) → ℝ} (hf : ContDiff ℝ 1 f) (y : Fin m → ℝ) :
    ContDiff ℝ 1 fun t => f (place i y t) := by
  refine hf.comp ?_
  rw [show place i y = fun t => place i y 0 + t • unit i from funext (place_eq i y)]
  fun_prop

lemma line_compact (i : Fin (m + 1)) {f : E (m + 1) → ℝ} (hf : HasCompactSupport f)
    (y : Fin m → ℝ) : HasCompactSupport fun t => f (place i y t) := by
  let π : E (m + 1) → ℝ := fun x => x i
  have hπ : Continuous π := by fun_prop
  refine HasCompactSupport.intro (hf.isCompact.image hπ) fun t ht => ?_
  exact image_eq_zero_of_notMem_tsupport fun k => ht ⟨_, k, by simp [π]⟩

lemma IsTest.sub {U : Set (E n)} {f g : E n → ℝ} (hf : IsTest U f) (hg : IsTest U g) :
    IsTest U (f - g) :=
  ⟨hf.smooth.sub hg.smooth, hf.compact.sub hg.compact,
    (tsupport_sub f g).trans (union_subset hf.supp hg.supp)⟩

lemma grad_sub {f g : E n → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    ∇ (f - g) = ∇ f - ∇ g := by
  ext x i
  rw [Pi.sub_apply, PiLp.sub_apply]
  simp only [grad_apply, partial']
  rw [fderiv_sub (hf x) (hg x)]
  rfl

lemma IsTest.add_smul {U : Set (E n)} {φ ψ : E n → ℝ} (h : IsTest U φ) (k : IsTest U ψ) (c : ℝ) :
    IsTest U (φ + c • ψ) ∧ ∇ (φ + c • ψ) = ∇ φ + c • ∇ ψ := by
  refine ⟨⟨h.smooth.add (contDiff_const.smul k.smooth), h.compact.add k.compact.smul_left, ?_⟩, ?_⟩
  · exact (tsupport_add _ _).trans
      (union_subset h.supp ((closure_mono (Function.support_const_smul_subset c ψ)).trans k.supp))
  · ext x i
    have a := h.smooth.differentiable (by simp) x
    have b := k.smooth.differentiable (by simp) x
    rw [Pi.add_apply, PiLp.add_apply, Pi.smul_apply, PiLp.smul_apply]
    simp only [grad_apply, partial']
    rw [fderiv_add a (b.const_smul c), fderiv_const_smul b c]
    rfl

lemma isTest_zero {U : Set (E n)} : IsTest U (0 : E n → ℝ) ∧ ∇ (0 : E n → ℝ) = 0 :=
  ⟨⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport]⟩, by ext x : 1; simp [gradient]⟩

/-- The norm of `x ↦ f (t (x - a))` is a power of `t` times the norm of `f`. For `q = ∞` the
exponent `n / q.toReal` is zero. -/
lemma eLpNorm_rescale {Y : Type*} [NormedAddCommGroup Y] {f : E n → Y} (hf : Continuous f)
    {t : ℝ} (ht : 0 < t) (a : E n) (q : ℝ≥0∞) :
    eLpNorm (fun x => f (t • (x - a))) q volume =
      ENNReal.ofReal (t ^ (-(n / q.toReal))) * eLpNorm f q volume := by
  have mp : MeasurePreserving (fun x : E n => x - a) := measurePreserving_sub_right volume a
  have c : Continuous fun x : E n => f (t • x) := by fun_prop
  have ms : AEMeasurable (fun x : E n => t • x) volume := by fun_prop
  have h1 : eLpNorm (fun x => f (t • (x - a))) q volume = eLpNorm (fun x => f (t • x)) q volume :=
    eLpNorm_comp_measurePreserving c.aestronglyMeasurable mp
  have h2 := eLpNorm_map_measure (p := q) (g := f) hf.aestronglyMeasurable ms
  have k : (0 : ℝ) < (t ^ n)⁻¹ := by positivity
  rw [Measure.map_addHaar_smul volume ht.ne', finrank_euclideanSpace_fin, abs_of_pos k,
    eLpNorm_smul_measure_of_ne_zero (by simpa using by positivity)] at h2
  rw [h1, show (fun x => f (t • x)) = f ∘ fun x => t • x from rfl, ← h2, smul_eq_mul]
  congr 1
  rw [ENNReal.ofReal_rpow_of_pos k]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_neg ht.le, ← Real.rpow_mul ht.le]
  rw [one_div, ENNReal.toReal_inv, div_eq_mul_inv]
  ring_nf

lemma grad_rescale {f : E n → ℝ} (hf : Differentiable ℝ f) (c t : ℝ) (a : E n) (x : E n) :
    ∇ (fun x => c * f (t • (x - a))) x = (c * t) • ∇ f (t • (x - a)) := by
  ext i
  have h1 : HasFDerivAt (fun x : E n => t • (x - a)) (t • ContinuousLinearMap.id ℝ (E n)) x :=
    ((hasFDerivAt_id x).sub_const a).const_smul t
  have h2 := ((hf (t • (x - a))).hasFDerivAt.comp x h1).const_mul c
  have h3 : fderiv ℝ (fun x => c * f (t • (x - a))) x = _ := h2.fderiv
  rw [PiLp.smul_apply, grad_apply, grad_apply, partial', h3]
  simp [partial', mul_assoc]

end Arche.Lessons.SobolevSpaces.Shared
