import Arche.Lessons.Astra.ClaimsDevAnaFluxLightTwoMeasurements1.Shared

namespace Arche.Lessons.Astra.ClaimsDevAnaFluxLightTwoMeasurements1.Charge

open Shared Filter Topology
noncomputable section

variable {x : X} {f g : X → ℝ}

lemma diff (h : ContDiffAt ℝ 2 f x) (i : Fin 4) : DifferentiableAt ℝ (D i f) x :=
  ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).clm_apply
    (differentiableAt_const _)

lemma mixed (h : ContDiffAt ℝ 2 f x) (i j : Fin 4) :
    D i (D j f) x = D j (D i f) x := by
  have d := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have e (k l : Fin 4) : D k (D l f) x =
      fderiv ℝ (fderiv ℝ f) x (Pi.single k 1) (Pi.single l 1) := by
    unfold D
    rw [fderiv_clm_apply d (differentiableAt_const _)]
    simp
  rw [e,e]
  exact (h.isSymmSndFDerivAt (by simp)).eq _ _

lemma sub (i : Fin 4) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    D i (f - g) x = D i f x - D i g x := by
  unfold D
  rw [fderiv_sub hf hg]
  rfl

lemma divCurl (B : Shared.Field) (h : ∀ i, ContDiffAt ℝ 2 (B i) x) :
    div (curl B) x = 0 := by
  change D 0 (D 1 (B 2) - D 2 (B 1)) x + D 1 (D 2 (B 0) - D 0 (B 2)) x +
    D 2 (D 0 (B 1) - D 1 (B 0)) x = 0
  rw [sub _ (diff (h 2) _) (diff (h 1) _),sub _ (diff (h 0) _) (diff (h 2) _),
    sub _ (diff (h 1) _) (diff (h 0) _),mixed (h 2) 0 1,mixed (h 1) 0 2,mixed (h 0) 1 2]
  ring

lemma timeDiv (E : Shared.Field) (h : ∀ i, ContDiffAt ℝ 2 (E i) x) :
    D 3 (div E) x = div (fun i => D 3 (E i)) x := by
  have d := diff (h 0) 0
  have e := diff (h 1) 1
  have f := diff (h 2) 2
  change D 3 (div E) x = D 0 (D 3 (E 0)) x + D 1 (D 3 (E 1)) x + D 2 (D 3 (E 2)) x
  rw [mixed (h 0) 0 3,mixed (h 1) 1 3,mixed (h 2) 2 3]
  unfold div
  unfold D
  rw [fderiv_add (d.add e) f,fderiv_add d e]
  rfl
