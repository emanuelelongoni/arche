import Arche.Lessons.CertFour.LinBasics.Centre

namespace Arche.Lessons.Astra.LinearCentresAndProjectiveGroups1.Point

open Matrix Module
open Arche.Lessons.CertFour.LinBasics

noncomputable section

variable {F : Type*} [Field F] {n : ℕ}

/-- Write the shear in a basis beginning with the two independent vectors. -/
lemma shear (hn : 2 ≤ n) (u v : Fin n → F) (ind : LinearIndependent F ![u,v]) :
    ∃ s : SpecialLinearGroup (Fin n) F, s.val *ᵥ u = u ∧ s.val *ᵥ v = v + u := by
  obtain ⟨b,hb⟩ := RegularAction.extends_to_basis hn
    (⟨![u,v],ind⟩ : Shared.Tuples F n 2)
  let i := Fin.castLE hn (0 : Fin 2)
  let j := Fin.castLE hn (1 : Fin 2)
  have ij : i ≠ j := by intro h; exact absurd (congrArg Fin.val h) (by change (0 : ℕ) ≠ 1; decide)
  let P := RegularAction.M b
  let T := SpecialLinearGroup.transvection ij (1 : F)
  have hu : P.val *ᵥ Pi.single i 1 = u :=
    (congrFun (congrArg Subtype.val (RegularAction.M_e b)) i).trans (hb 0)
  have hv : P.val *ᵥ Pi.single j 1 = v :=
    (congrFun (congrArg Subtype.val (RegularAction.M_e b)) j).trans (hb 1)
  have det : (P.val * T.val * (P⁻¹).val).det = 1 := by
    rw [det_mul,det_mul,T.property,mul_one,← det_mul,P.mul_inv,det_one]
  have pre (x : Fin n → F) :
      (P.val * T.val * (P⁻¹).val) *ᵥ (P.val *ᵥ x) = P.val *ᵥ (T.val *ᵥ x) := by
    rw [mulVec_mulVec,Matrix.mul_assoc,P.inv_mul,Matrix.mul_one,mulVec_mulVec]
  refine ⟨⟨_,det⟩,?_,?_⟩
  · change (P.val * T.val * (P⁻¹).val) *ᵥ u = u
    rw [← hu,pre,show T.val *ᵥ Pi.single i 1 = Pi.single i 1 from
      SpecialLinearGroup.transvection_smul_single_fst ij 1]
  · change (P.val * T.val * (P⁻¹).val) *ᵥ v = v + u
    rw [← hv,pre,show T.val *ᵥ Pi.single j 1 = Pi.single j 1 + (1:F) • Pi.single i 1 from
      SpecialLinearGroup.transvection_smul_single_snd ij 1,one_smul,mulVec_add,hu]

lemma star (hn : 2 ≤ n) (g : GL (Fin n) F)
    (h : ∀ s : SpecialLinearGroup (Fin n) F,
      ∃ c : Fˣ, g.val * s.val = c.val • (s.val * g.val)) : ∃ c : Fˣ, g.val = c.val • 1 := by
  have lines (u : Fin n → F) (hu : u ≠ 0) : ∃ c : F, g.val *ᵥ u = c • u := by
    by_contra! no
    let v := g.val *ᵥ u
    have ind : LinearIndependent F ![u,v] :=
      (LinearIndependent.pair_iff' hu).mpr (fun c => (no c).symm)
    obtain ⟨s,su,sv⟩ := shear hn u v ind
    obtain ⟨c,hc⟩ := h s
    have ev : v = c.val • (v + u) := by
      calc
        v = g.val *ᵥ (s.val *ᵥ u) := by rw [su]
        _ = c.val • (s.val *ᵥ v) := by rw [mulVec_mulVec,hc,smul_mulVec,← mulVec_mulVec]
        _ = _ := by rw [sv]
    have eq : c.val • u + (c.val - 1) • v = 0 := by
      rw [sub_smul,one_smul,← add_sub_assoc,add_comm,← smul_add,← ev,sub_self]
    exact c.ne_zero (LinearIndependent.pair_iff.mp ind _ _ eq).1
  obtain ⟨c,hc⟩ := LinesFixed.scalar_of_lines (by omega : 1 ≤ n) g.val.mulVecLin lines
  have ne : c ≠ 0 := by
    intro z
    have hz : (1 : Fin n → F) = 0 := Shared.mulVec_injective g (by
      change g.val *ᵥ 1 = g.val *ᵥ 0
      simpa [z] using hc 1)
    exact one_ne_zero (congrFun hz ⟨0,by omega⟩)
  refine ⟨Units.mk0 c ne,Matrix.ext fun i j => ?_⟩
  have e := congrFun (hc (Pi.single j 1)) i
  rw [mulVecLin_apply,mulVec_single_one] at e
  exact e.trans (congrArg (c * ·) ((Pi.single_apply j (1 : F) i).trans Matrix.one_apply.symm))


end
end Arche.Lessons.Astra.LinearCentresAndProjectiveGroups1.Point
