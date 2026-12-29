import Arche.Lessons.Astra.AnaPiecesComputation1.Energy

namespace Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Identity

open MeasureTheory Arche.Lessons.GeoPlane.Shared
  Arche.Lessons.Astra.AnaPiecesComputation1.Shared
  Arche.Lessons.Astra.AnaPiecesComputation1.Geometry
  Arche.Lessons.Astra.AnaPiecesComputation1.Energy

variable {Ω : Set P} {ι : Type} [Fintype ι] {h σ : ℝ} (M : Mesh ι Ω h σ)

theorem error {u v : P → ℝ} {g : P → P} (hu : Rep Ω u g)
    (he : Weak Ω (fun _ => 1) g) (hv : Gal M (fun _ => 1) v) :
    (∫ x in Ω, ‖g x - gradient v x‖^2) = (∫ x in Ω, u x) - ∫ x in Ω, v x := by
  have eu := he u g hu
  have ev := he v _ (conform M hv.1)
  obtain ⟨U,_,_,hg⟩ := hu
  obtain ⟨X,_,_,hx⟩ := conform M hv.1
  rw [norm_sq hg hx, ← real_inner_self_eq_norm_sq, inner_sub_right,
    orthog M he hv hv.1 hg hx hx, sub_zero, inner_sub_left,
    real_inner_comm U.2 X.2, ← pairing hg hg, ← pairing hg hx, eu, ev]
  simp only [one_mul]

theorem same {v w : P → ℝ} (hv : Gal M (fun _ => 1) v) (hw : Gal M (fun _ => 1) w) :
    (∫ x in Ω, v x) = ∫ x in Ω, w x := by
  have a := hw.2 v hv.1
  have b := hv.2 w hw.1
  simp only [one_mul] at a b
  rw [← a, ← b]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => real_inner_comm _ _)

end Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Identity
