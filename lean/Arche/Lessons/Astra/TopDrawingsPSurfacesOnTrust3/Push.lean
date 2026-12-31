import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust3.Zeros
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust3.Push
noncomputable section
open Set Shared Zeros

/-- No individual diffeomorphism works simultaneously for every pair:
choose the first arc to be the image of the second. -/
theorem obstruction {M : Type} (arcs : Set (Set M))
    (h : ∃ a ∈ arcs, a.Infinite) (f : M → M) (hi : Function.Injective f)
    (smooth : ∀ a ∈ arcs, f '' a ∈ arcs) :
    ¬ ∀ a ∈ arcs, ∀ b ∈ arcs, (a ∩ f '' b).Finite := by
  obtain ⟨a,ha,hinf⟩ := h
  intro good
  have bad := good _ (smooth a ha) a ha
  rw [inter_self] at bad
  exact (hinf.image hi.injOn) bad

theorem translations (c : ℝ) :
    RegularArc (line c) ∧ RegularArc (line 0) ∧
    (line c ∩ (fun p : ℝ × ℝ => (p.1,p.2+c)) '' line 0).Infinite := by
  have e : (fun p : ℝ × ℝ => (p.1,p.2+c)) '' line 0 = line c := by
    simp [line,arc,graph,image_image]
    rfl
  rw [e,inter_self]
  exact ⟨regular _ contDiff_const, regular _ contDiff_const,
    (Icc_infinite (by norm_num : (-1:ℝ) < 1)).image
      (show Function.Injective (graph (fun _ => c)) from
        fun _ _ h => congrArg Prod.fst h).injOn⟩
end
end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust3.Push
