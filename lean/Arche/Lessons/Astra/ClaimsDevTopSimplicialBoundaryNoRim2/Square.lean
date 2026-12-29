import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevTopSimplicialBoundaryNoRim2.Square
noncomputable section

/-- Coordinates in the order 12,23,34,41 and then 13 if present.
In vertex coordinates the boundary records incoming minus outgoing. -/
abbrev Four := ℤ × ℤ × ℤ × ℤ
abbrev Five := Four × ℤ

def boundary : Five →ₗ[ℤ] Four where
  toFun v :=
    let (a,b,c,d) := v.1
    let e := v.2
    (d-a-e,a-b,b-c+e,c-d)
  map_add' := by
    rintro ⟨⟨a,b,c,d⟩,e⟩ ⟨⟨u,v,w,x⟩,y⟩
    simp [Prod.ext_iff]; omega
  map_smul' := by
    rintro r ⟨⟨a,b,c,d⟩,e⟩
    simp [mul_add, mul_sub]

def rim : Four →ₗ[ℤ] Four := boundary.comp (LinearMap.inl ℤ Four ℤ)
abbrev Z₄ := LinearMap.ker rim
abbrev Z₅ := LinearMap.ker boundary

def loop : ℤ →ₗ[ℤ] Z₄ where
  toFun a := ⟨(a,a,a,a), by simp [rim,boundary]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma rim_free : Function.Bijective loop := by
  constructor
  · intro a b h
    exact congrArg (fun z : Z₄ => z.val.1) h
  · rintro ⟨⟨a,b,c,d⟩,h⟩
    change (d-a-0,a-b,b-c+0,c-d) = ((0,0,0,0) : Four) at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h₁,h₂,h₃,h₄⟩ := h
    exact ⟨a, Subtype.ext (show (a,a,a,a) = (a,b,c,d) by simp; omega)⟩

/-- Coefficients of the two oriented borders 12+23-13 and 13+34+41.
The cycles exist already when no triangles have been included. -/
def both : (ℤ × ℤ) →ₗ[ℤ] Z₅ where
  toFun p := ⟨((p.1,p.1,p.2,p.2),p.2-p.1), by
    simp [boundary]⟩
  map_add' := by
    rintro ⟨a,b⟩ ⟨c,d⟩
    apply Subtype.ext
    change ((a+c,a+c,b+d,b+d),(b+d)-(a+c)) = ((a+c,a+c,b+d,b+d),b-a+(d-c))
    rw [add_sub_add_comm]
  map_smul' := by
    rintro r ⟨a,b⟩
    apply Subtype.ext
    change ((r*a,r*a,r*b,r*b),r*b-r*a) = ((r*a,r*a,r*b,r*b),r*(b-a))
    rw [mul_sub]

def first : ℤ →ₗ[ℤ] Z₅ := both.comp (LinearMap.inl ℤ ℤ ℤ)

lemma both_free : Function.Bijective both := by
  constructor
  · intro p q h
    exact Prod.ext (congrArg (fun z : Z₅ => z.val.1.1) h)
      (congrArg (fun z : Z₅ => z.val.1.2.2.1) h)
  · rintro ⟨⟨⟨a,b,c,d⟩,e⟩,h⟩
    change (d-a-e,a-b,b-c+e,c-d) = ((0,0,0,0) : Four) at h
    simp only [Prod.mk.injEq] at h
    refine ⟨(a,c), Subtype.ext ?_⟩
    obtain ⟨h₁,h₂,h₃,h₄⟩ := h
    change ((a,a,c,c),c-a) = ((a,b,c,d),e)
    simp
    omega

abbrev H₀₀ := Z₄ ⧸ (⊥ : Submodule ℤ Z₄)
abbrev H₁₀ := Z₅ ⧸ (⊥ : Submodule ℤ Z₅)
abbrev H₁₁ := Z₅ ⧸ LinearMap.range first
abbrev H₁₂ := Z₅ ⧸ LinearMap.range both

lemma one_face : Nonempty (H₁₁ ≃ₗ[ℤ] ℤ) := by
  let p := (LinearMap.snd ℤ ℤ ℤ).comp (LinearEquiv.ofBijective both both_free).symm.toLinearMap
  have proj (a b : ℤ) : p (both (a,b)) = b := by simp [p]
  have sur : Function.Surjective p := fun b => ⟨both (0,b),proj 0 b⟩
  have eq : LinearMap.range first = LinearMap.ker p := by
    ext z
    constructor
    · rintro ⟨a,rfl⟩
      exact proj a 0
    · intro h
      obtain ⟨⟨a,b⟩,rfl⟩ := both_free.2 z
      rw [LinearMap.mem_ker,proj] at h
      subst b
      exact ⟨a,rfl⟩
  exact ⟨(Submodule.quotEquivOfEq _ _ eq).trans (p.quotKerEquivOfSurjective sur)⟩

lemma two_faces : Subsingleton H₁₂ := by
  suffices ∀ x : H₁₂, x = 0 from ⟨fun x y => (this x).trans (this y).symm⟩
  intro x
  induction x using Submodule.Quotient.induction_on with
  | _ z => exact (Submodule.Quotient.mk_eq_zero _).mpr (both_free.2 z)

/-- The subscript pair records presence of the diagonal and the number of faces. -/
theorem rim_of_a_square :
    Function.Bijective loop ∧ Function.Bijective both ∧
    Nonempty (H₀₀ ≃ₗ[ℤ] ℤ) ∧ Nonempty (H₁₀ ≃ₗ[ℤ] (ℤ × ℤ)) ∧
    Nonempty (H₁₁ ≃ₗ[ℤ] ℤ) ∧ Subsingleton H₁₂ ∧
    Module.finrank ℤ H₀₀ = 1 ∧ Module.finrank ℤ H₁₀ = 2 ∧
    Module.finrank ℤ H₁₁ = 1 ∧ Module.finrank ℤ H₁₂ = 0 := by
  let a : H₀₀ ≃ₗ[ℤ] ℤ := (Submodule.quotEquivOfEqBot _ rfl).trans
    (LinearEquiv.ofBijective loop rim_free).symm
  let b : H₁₀ ≃ₗ[ℤ] (ℤ × ℤ) := (Submodule.quotEquivOfEqBot _ rfl).trans
    (LinearEquiv.ofBijective both both_free).symm
  obtain ⟨c⟩ := one_face
  have : Subsingleton H₁₂ := two_faces
  refine ⟨rim_free,both_free,⟨a⟩,⟨b⟩,⟨c⟩,two_faces,?_⟩
  rw [a.finrank_eq,b.finrank_eq,c.finrank_eq]
  simp [Module.finrank_prod, Module.finrank_zero_of_subsingleton]

end
end Arche.Lessons.Astra.ClaimsDevTopSimplicialBoundaryNoRim2.Square
