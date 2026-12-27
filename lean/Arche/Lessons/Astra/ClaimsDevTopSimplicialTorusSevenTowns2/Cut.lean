import Arche.Lessons.Simplicial.Torus

open Arche.Lessons.Simplicial.Torus

namespace Arche.Lessons.Astra.ClaimsDevTopSimplicialTorusSevenTowns2.Cut

noncomputable section

abbrev I := Fin 7 ⊕ Fin 7
abbrev Cycles := LinearMap.ker d₁
abbrev Z2 := ℤ × ℤ

/-- Orient the two types of triangles oppositely, so the full surface
has coefficient one everywhere. -/
def coeff : I → Triangles →ₗ[ℤ] ℤ
  | .inl i => (LinearMap.proj i).comp (LinearMap.fst ℤ V V)
  | .inr i => -((LinearMap.proj i).comp (LinearMap.snd ℤ V V))

def whole (r : ℤ) : Triangles := (fun _ => r, fun _ => -r)

lemma coeff_whole (i : I) (r : ℤ) : coeff i (whole r) = r := by
  cases i <;> simp [coeff,whole]

lemma zero_whole (r : ℤ) : d₂ (whole r) = 0 := by
  apply Subtype.ext
  change faces (whole r) = 0
  ext i <;> simp [faces,whole,S]

lemma relation (x : Triangles) (h : d₂ x = 0) : ∀ i j, coeff i x = coeff j x := by
  have he : faces x = 0 := congrArg Subtype.val h
  have hz : -x.1 - x.2 = 0 := congrArg (fun z : Edges => z.2.2) he
  have hy : S x.1 + x.2 = 0 := congrArg (fun z : Edges => z.2.1) he
  have hb := (sub_eq_zero.mp hz).symm
  rw [hb, ← sub_eq_add_neg] at hy
  have ha := (constant _).mp (sub_eq_zero.mp hy)
  intro i j
  have h' (k : I) : coeff k x = x.1 0 := by
    cases k with
    | inl k => exact congrFun ha k
    | inr k =>
      change -x.2 k = _
      rw [hb,Pi.neg_apply,neg_neg]
      exact congrFun ha k
  exact (h' i).trans (h' j).symm

#check LinearMap.exists_rightInverse_of_surjective
#check LinearMap.exists_rightInverse_of_surjective_of_free
#check Module.projective_lifting_property
#check Module.Projective.factorThru
#check Submodule.mkQ_surjective
#check Submodule.Quotient.mk_eq_zero
#check LinearEquiv.ofBijective
#check LinearMap.ker_eq_bot'
#check Submodule.mem_iInf
#check LinearMap.ker_eq_bot
#check LinearMap.prod
#check LinearMap.coprod
#check LinearMap.lsmul
#check LinearMap.smulRight
#check LinearEquiv.quotientBot

