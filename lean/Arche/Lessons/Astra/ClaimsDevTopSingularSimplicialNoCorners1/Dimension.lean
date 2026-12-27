import Arche.Lessons.Singular.Local
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevTopSingularSimplicialNoCorners1.Dimension
open Arche.Lessons.Singular.Excision Arche.Lessons.Singular.Local
open scoped ContinuousMap
noncomputable section

abbrev P (n : ℕ) := ↥({0}ᶜ : Set (Eu n))

-- The retraction in Excision.radial runs the parameter in the reverse
-- direction. Give the forward deformation and record its formula here.
def movie (n : ℕ) :
    ContinuousMap.Homotopy (ContinuousMap.id (P n))
      ((radial n).invFun.comp (radial n).toFun) where
  toFun p := ⟨(1 - (p.1:ℝ)) • p.2.val + (p.1:ℝ) • (‖p.2.val‖⁻¹ • p.2.val),by
    rw [smul_smul, ← add_smul]
    refine smul_ne_zero ?_ p.2.property
    have hx : 0 < ‖p.2.val‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr p.2.property)
    obtain h|h := p.1.property.1.eq_or_lt
    · simp [← h]
    exact (add_pos_of_nonneg_of_pos (sub_nonneg.mpr p.1.property.2)
      (mul_pos h hx)).ne'⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hi : Continuous (fun p : unitInterval × P n => ‖p.2.val‖⁻¹) :=
      (continuous_norm.comp (continuous_subtypeVal.comp continuous_snd)).inv₀
        fun p => norm_ne_zero_iff.mpr p.2.property
    fun_prop
  map_zero_left x := by apply Subtype.ext; simp
  map_one_left x := by apply Subtype.ext; simp; rfl

theorem certificate :
    (∀ n : ℕ, 1 ≤ n → ∃ e : P n ≃ₕ Sph n,
      ∃ H : ContinuousMap.Homotopy (ContinuousMap.id (P n)) (e.invFun.comp e.toFun),
      ∀ (s : unitInterval) (x : P n),
        (H (s,x)).val = (1 - (s:ℝ)) • x.val + (s:ℝ) • (‖x.val‖⁻¹ • x.val)) ∧
    ∀ m n : ℕ, m ≠ n → IsEmpty (Eu m ≃ₜ Eu n) := by
  refine ⟨fun n _ => ⟨radial n,movie n,fun _ _ => rfl⟩,?_⟩
  intro m n h
  refine ⟨fun e => ?_⟩
  have hn : Manifold (Eu m) n := fun x =>
    ⟨Set.univ,isOpen_univ,Set.mem_univ x,⟨(Homeomorph.Set.univ _).trans e⟩⟩
  haveI := (near (R := ℤ) hn 0).2 m h
  obtain ⟨u⟩ := (space_pair (R := ℤ) m).1
  exact zero_ne_one (u.symm.injective (Subsingleton.elim _ _) : (0 : ℤ) = 1)

end
end Arche.Lessons.Astra.ClaimsDevTopSingularSimplicialNoCorners1.Dimension
