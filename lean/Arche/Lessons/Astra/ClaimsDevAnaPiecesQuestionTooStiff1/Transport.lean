import Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Nodes
import Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Energy
namespace Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Transport
open Set
noncomputable section
open MeasureTheory Nodes
open Arche.Lessons.Astra.AnaPiecesComputation1.Shared
  Arche.Lessons.Astra.AnaPiecesComputation1.Geometry
  Arche.Lessons.Astra.AnaPiecesComputation1.Energy
  Arche.Lessons.GeoPlane.Shared
open scoped RealInnerProductSpace

open Shared
def coord : P ≃ᵐ (ℝ × ℝ) := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans
  MeasurableEquiv.finTwoArrow

lemma pres : MeasurePreserving coord (volume.restrict square) μ := by
  have h : MeasurePreserving coord volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  unfold μ
  rw [← restrict_Ioo_eq_restrict_Icc, Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact h.restrict_preimage (measurableSet_Ioo.prod measurableSet_Ioo)


def pull (f : P → ℝ) : Energy.Field := f ∘ coord.symm

lemma int (f : P → ℝ) (hf : IntegrableOn f square) :
    Integrable (pull f) μ :=
  ((pres.symm coord).integrable_comp hf.aestronglyMeasurable).mpr hf

lemma ip (f g : P → ℝ) :
    Energy.ip (pull f) (pull g) = ∫ z in square, f z * g z :=
  (pres.symm coord).integral_comp' (fun z => f z * g z)

lemma vol (f : P → ℝ) : Energy.load (pull f) = ∫ z in square, f z :=
  (pres.symm coord).integral_comp' f

def evalP (p : Poly) (x : P) := ev p (x 0,x 1)
lemma ev_eq (p : Poly) : ev p = pull (evalP p) := by
  funext x
  change ev p x = ev p (coord (coord.symm x))
  rw [MeasurableEquiv.apply_symm_apply]

lemma bounds (b : Bornology.IsBounded square) {u : P → ℝ} {g : P → P}
    (hu : Rep square u g) (he : Weak square (fun _ => 1) g)
    (ct : ∀ p, Continuous (evalP p))
    (ix : ∀ p, (∫ z in square, g z 0 * evalP p z) = -(∫ z in square, u z * evalP (dx p) z))
    (iy : ∀ p, (∫ z in square, g z 1 * evalP p z) = -(∫ z in square, u z * evalP (dy p) z))
    (test : ∀ p, zeroTrace p →
      Rep square (evalP p) (fun z => !₂[evalP (dx p) z,evalP (dy p) z])) :
    35142/1000000 ≤ (∫ z in square, u z) ∧ (∫ z in square, u z) < 35145/1000000 := by

  let f (i : Fin 2) := fun z => g z i
  have h (i : Fin 2) : MemLp (f i) 2 (volume.restrict square) := by
    obtain ⟨U,_,_,hg⟩ := hu
    exact Arche.Lessons.SobolevSpaces.Basic.memLp_apply ((Lp.memLp U.2).ae_eq hg) i
  have k (p) : MemLp (evalP p) 2 (volume.restrict square) := by
    rw [memLp_two_iff_integrable_sq (ct p).aestronglyMeasurable]
    exact (((ct p).pow 2).continuousOn.integrableOn_compact b.isCompact_closure).mono_set subset_closure
  have mul {a d : P → ℝ} (ha : MemLp a 2 (volume.restrict square))
      (hd : MemLp d 2 (volume.restrict square)) :
      IntegrableOn (fun z => a z * d z) square := ha.integrable_mul hd
  rw [← vol]
  apply Energy.bounds (x := pull (f 0)) (y := pull (f 1))
  refine ⟨int _ (mul (h 0) (h 0)),int _ (mul (h 1) (h 1)),?_,?_,?_,?_,?_,?_⟩
  · intro p
    rw [ev_eq]
    exact int _ (mul (h 0) (k p))
  · intro p
    rw [ev_eq]
    exact int _ (mul (h 1) (k p))
  · intro p
    rw [ev_eq,ev_eq (dx p),ip,ip]
    exact ix p
  · intro p
    rw [ev_eq,ev_eq (dy p),ip,ip]
    exact iy p
  · rw [ip,ip,vol,← integral_add (mul (h 0) (h 0)) (mul (h 1) (h 1))]
    simpa only [Arche.Lessons.Astra.AnaPiecesComputation1.Geometry.dot,one_mul] using he u g hu
  · intro p hp
    rw [ev_eq (dx p),ev_eq (dy p),ev_eq p,ip,ip,vol,
      ← integral_add (mul (h 0) (k _)) (mul (h 1) (k _))]
    simpa [Arche.Lessons.Astra.AnaPiecesComputation1.Geometry.dot,f] using he _ _ (test p hp)

end
end Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Transport
