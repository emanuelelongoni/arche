import Mathlib

namespace Arche.Lessons.Astra.GeoManifoldsLTopologyCategories1.Descent

noncomputable section

section Quotients

variable {A₀ A A₁ B₀ B B₁ : Type*}
  [AddCommGroup A₀] [Module ℝ A₀] [AddCommGroup A] [Module ℝ A] [AddCommGroup A₁] [Module ℝ A₁]
  [AddCommGroup B₀] [Module ℝ B₀] [AddCommGroup B] [Module ℝ B] [AddCommGroup B₁] [Module ℝ B₁]

/-- Cycles modulo those in the image of the preceding map. The same
definition applies to the complex of forms in ascending degree. -/
abbrev H (d : A₀ →ₗ[ℝ] A) (e : A →ₗ[ℝ] A₁) :=
  (LinearMap.ker e) ⧸ (LinearMap.range d).comap (LinearMap.ker e).subtype

/-- Stokes in the two adjacent degrees makes the pairing descend in both
variables. No finiteness hypothesis is needed. -/
theorem descent (d₀ : A₀ →ₗ[ℝ] A) (d₁ : A →ₗ[ℝ] A₁)
    (b₁ : B₁ →ₗ[ℝ] B) (b₀ : B →ₗ[ℝ] B₀)
    (I₀ : A₀ →ₗ[ℝ] B₀ →ₗ[ℝ] ℝ) (I : A →ₗ[ℝ] B →ₗ[ℝ] ℝ) (I₁ : A₁ →ₗ[ℝ] B₁ →ₗ[ℝ] ℝ)
    (lower : ∀ α c, I (d₀ α) c = I₀ α (b₀ c))
    (upper : ∀ ω c, I₁ (d₁ ω) c = I ω (b₁ c)) :
    (∀ ω, d₁ ω = 0 → ∀ c, I ω (b₁ c) = 0) ∧
    (∀ z, b₀ z = 0 → ∀ α, I (d₀ α) z = 0) ∧
    ∃! J : H d₀ d₁ →ₗ[ℝ] H b₁ b₀ →ₗ[ℝ] ℝ,
      ∀ (ω : d₁.ker) (z : b₀.ker), J (Submodule.Quotient.mk ω) (Submodule.Quotient.mk z) =
        I ω.val z.val := by
  have closed (ω : A) (h : d₁ ω = 0) (c : B₁) : I ω (b₁ c) = 0 := by
    rw [← upper,h,map_zero,LinearMap.zero_apply]
  have cycle (z : B) (h : b₀ z = 0) (α : A₀) : I (d₀ α) z = 0 := by
    rw [lower,h,map_zero]
  let P := I.compl₁₂ d₁.ker.subtype b₀.ker.subtype
  have left : d₀.range.comap d₁.ker.subtype ≤ P.ker := by
    intro ω h
    obtain ⟨α,e⟩ : ∃ α, d₀ α = ω.val := h
    apply LinearMap.ext
    intro z
    change I ω.val z.val = 0
    rw [← e]
    exact cycle z.val z.property α
  have right : b₁.range.comap b₀.ker.subtype ≤ P.flip.ker := by
    intro z h
    obtain ⟨c,e⟩ : ∃ c, b₁ c = z.val := h
    apply LinearMap.ext
    intro ω
    change I ω.val z.val = 0
    rw [← e]
    exact closed ω.val ω.property c
  refine ⟨closed,cycle,P.liftQ₂ _ _ left right,fun _ _ => rfl,?_⟩
  intro J hj
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  intro b
  induction a using Submodule.Quotient.induction_on with
  | _ ω =>
    induction b using Submodule.Quotient.induction_on with
    | _ z => exact hj ω z
end Quotients

section Connecting
variable {A B U V U' V' C D C' D' W Z : Type*}
  [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
  [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
  [AddCommGroup U'] [Module ℝ U'] [AddCommGroup V'] [Module ℝ V']
  [AddCommGroup C] [Module ℝ C] [AddCommGroup D] [Module ℝ D]
  [AddCommGroup C'] [Module ℝ C'] [AddCommGroup D'] [Module ℝ D']
  [AddCommGroup W] [Module ℝ W] [AddCommGroup Z] [Module ℝ Z]

/-- A is the global space of forms in degree k+1, W the intersection's
forms in degree k. The corresponding chain spaces are B and Z. The local
lifts α, β represent ρ_V ω and ρ_U ω respectively. -/
theorem connecting
    (I : A →ₗ[ℝ] B →ₗ[ℝ] ℝ) (J : W →ₗ[ℝ] Z →ₗ[ℝ] ℝ)
    (IU : U →ₗ[ℝ] C →ₗ[ℝ] ℝ) (IV : V →ₗ[ℝ] D →ₗ[ℝ] ℝ)
    (IU' : U' →ₗ[ℝ] C' →ₗ[ℝ] ℝ) (IV' : V' →ₗ[ℝ] D' →ₗ[ℝ] ℝ)
    (dU : U →ₗ[ℝ] U') (dV : V →ₗ[ℝ] V') (bU : C' →ₗ[ℝ] C) (bV : D' →ₗ[ℝ] D)
    (stokesU : ∀ α c, IU' (dU α) c = IU α (bU c))
    (stokesV : ∀ β c, IV' (dV β) c = IV β (bV c))
    (rU : A →ₗ[ℝ] U') (rV : A →ₗ[ℝ] V') (sU : U →ₗ[ℝ] W) (sV : V →ₗ[ℝ] W)
    (iU : C' →ₗ[ℝ] B) (iV : D' →ₗ[ℝ] B) (jU : Z →ₗ[ℝ] C) (jV : Z →ₗ[ℝ] D)
    (natU : ∀ η c, I η (iU c) = IU' (rU η) c) (natV : ∀ η c, I η (iV c) = IV' (rV η) c)
    (overU : ∀ α z, IU α (jU z) = J (sU α) z) (overV : ∀ β z, IV β (jV z) = J (sV β) z)
    (ω : W) (η : A) (α : U) (β : V)
    (unity : sU α + sV β = ω) (hu : rU η = dU α) (hv : rV η = -dV β)
    (z : B) (w : Z) (cU : C') (cV : D')
    (splitZ : z = iU cU + iV cV) (cu : bU cU = jU w) (cv : bV cV = -jV w) :
    I η z = J ω w := by
  rw [splitZ,map_add,natU,natV,hu,hv,map_neg,LinearMap.neg_apply,stokesU,stokesV,
    cu,cv,map_neg,neg_neg,overU,overV,← unity,map_add,LinearMap.add_apply]
end Connecting

end
end Arche.Lessons.Astra.GeoManifoldsLTopologyCategories1.Descent
