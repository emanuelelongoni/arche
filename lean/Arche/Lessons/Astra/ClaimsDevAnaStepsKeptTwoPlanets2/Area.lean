import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic

open MeasureTheory Module Set
namespace Arche.Lessons.Astra.ClaimsDevAnaStepsKeptTwoPlanets2.Area

def Keeps (f : ℝ × ℝ → ℝ × ℝ) : Prop := ∀ s : Set (ℝ × ℝ), volume (f '' s) = volume s

private lemma linear (a b c d : ℝ) (s : Set (ℝ × ℝ)) :
    volume ((fun x : ℝ × ℝ => (a*x.1 + b*x.2, c*x.1 + d*x.2)) '' s) =
      ENNReal.ofReal |a*d - b*c| * volume s := by
  let e := Basis.finTwoProd ℝ
  let f := Matrix.toLin e e !![a,b;c,d]
  have hf : (fun x : ℝ × ℝ => (a*x.1 + b*x.2, c*x.1 + d*x.2)) = ⇑f :=
    funext fun x => (Matrix.toLin_finTwoProd_apply a b c d x).symm
  have hv : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  rw [hf, Measure.addHaar_image_linearMap, ← LinearMap.det_toMatrix e]
  simp [f, Matrix.det_fin_two]

private lemma vertical (g : ℝ → ℝ) (hg : Continuous g) :
    Keeps (fun x => (x.1, x.2 + g x.1)) := by
  let f : ℝ × ℝ → ℝ × ℝ := fun x => (x.1, x.2 + g x.1)
  have hp : MeasurePreserving f volume volume := by
    rw [Measure.volume_eq_prod]
    apply (MeasurePreserving.id volume).skew_product (g := fun a b => b + g a)
    · exact (continuous_snd.add (hg.comp continuous_fst)).measurable
    · exact Filter.Eventually.of_forall fun a => (measurePreserving_add_right volume (g a)).map_eq
  have hi : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    simp [f] at h
    obtain ⟨rfl,h⟩ := h
    rw [add_right_cancel h]
  intro s
  change volume (f '' s) = _
  calc
    _ = (volume.map f) (f '' s) := by rw [hp.map_eq]
    _ = _ := by rw [(hp.measurable.measurableEmbedding hi).map_apply, preimage_image_eq s hi]

theorem which_keep_area {h : ℝ} (hh : 0 < h) :
    Keeps (fun x => (x.1 + h*x.2, x.2)) ∧
    ¬ Keeps (fun x => (x.1 + h*x.2, x.2 - h*x.1)) ∧
    (∀ s : Set (ℝ × ℝ), volume ((fun x => (x.1 + h*x.2, x.2 - h*x.1)) '' s) =
      ENNReal.ofReal (1 + h^2) * volume s) ∧
    Keeps (fun x => (x.1 + h*(x.2 - h*x.1^3), x.2 - h*x.1^3)) ∧
    Keeps (fun x => ((1+h)*x.1, x.2/(1+h))) := by
  have first : Keeps (fun x => (x.1 + h*x.2, x.2)) := by
    intro s
    simpa using linear 1 h 0 1 s
  have second (s : Set (ℝ × ℝ)) :
      volume ((fun x => (x.1 + h*x.2, x.2 - h*x.1)) '' s) =
      ENNReal.ofReal (1 + h^2) * volume s := by
    have he : 1 - h * (-h) = 1 + h^2 := by ring
    simpa only [he, abs_of_pos (by positivity : 0 < 1 + h^2), one_mul, neg_mul,
      neg_add_eq_sub] using linear 1 h (-h) 1 s
  refine ⟨first, ?_, second, ?_, ?_⟩
  · intro hbad
    let s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
    have hvol : volume s = 1 := by
      unfold s
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      simp
    have hb := hbad s
    rw [second, hvol, mul_one] at hb
    have he := congrArg ENNReal.toReal hb
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_one] at he
    nlinarith
  · intro s
    have hv := vertical (fun q => -(h*q^3)) (by fun_prop) s
    have hc := (first _).trans hv
    rw [image_image] at hc
    simpa [sub_eq_add_neg] using hc
  · intro s
    have hne : 1+h ≠ 0 := by positivity
    simpa [hne, div_eq_mul_inv, mul_comm] using linear (1+h) 0 0 (1+h)⁻¹ s

end Arche.Lessons.Astra.ClaimsDevAnaStepsKeptTwoPlanets2.Area
