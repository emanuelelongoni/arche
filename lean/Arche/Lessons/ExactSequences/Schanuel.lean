import Mathlib

namespace Arche.Lessons.ExactSequences.Schanuel

open Function
variable {R : Type*} [Ring R]
variable {K : Type*} [AddCommGroup K] [Module R K]
variable {L : Type*} [AddCommGroup L] [Module R L]
variable {P : Type*} [AddCommGroup P] [Module R P]
variable {Q : Type*} [AddCommGroup Q] [Module R Q]
variable {M : Type*} [AddCommGroup M] [Module R M]

private theorem splitProjection {X : Type*} [AddCommGroup X] [Module R X]
    [Module.Projective R Q] (a : K →ₗ[R] X) (b : X →ₗ[R] Q)
    (i : Injective a) (e : Exact a b) (s : Surjective b) :
    Nonempty (X ≃ₗ[R] K × Q) := by
  obtain ⟨t,ht⟩ := Module.projective_lifting_property b LinearMap.id s
  exact ⟨(e.splitSurjectiveEquiv i ⟨t,ht⟩).val⟩

/-- mod.exact.schanuel.proof. Split both projections of the same pullback. -/
theorem certificate [Module.Projective R P] [Module.Projective R Q]
    (k : K →ₗ[R] P) (l : L →ₗ[R] Q) (p : P →ₗ[R] M) (q : Q →ₗ[R] M)
    (ik : Injective k) (il : Injective l) (ep : Exact k p) (eq : Exact l q)
    (sp : Surjective p) (sq : Surjective q) : Nonempty ((K × Q) ≃ₗ[R] L × P) := by
  let X := (p.coprod (-q)).ker
  have mem (x : P × Q) : x ∈ X ↔ p x.1 = q x.2 := by
    simp [X, ← sub_eq_add_neg, sub_eq_zero]
  let a := (LinearMap.fst R P Q).comp X.subtype
  let b := (LinearMap.snd R P Q).comp X.subtype
  have sa : Surjective a := by
    intro x
    obtain ⟨y,h⟩ := sq (p x)
    exact ⟨⟨(x,y),(mem _).mpr h.symm⟩,rfl⟩
  let u := ((LinearMap.inr R P Q).comp l).codRestrict X
    (fun z => (mem _).mpr ((map_zero p).trans (eq.apply_apply_eq_zero z).symm))
  have iu : Injective u := fun _ _ h => il (congrArg b h)
  have ea : Exact u a := by
    intro x
    constructor
    · intro h
      obtain ⟨z,hz⟩ := (eq _).mp (((mem _).mp x.property).symm.trans
        ((congrArg p h).trans (map_zero p)))
      exact ⟨z,Subtype.ext (Prod.ext h.symm hz)⟩
    · rintro ⟨z,rfl⟩
      rfl
  have sb : Surjective b := by
    intro y
    obtain ⟨x,h⟩ := sp (q y)
    exact ⟨⟨(x,y),(mem _).mpr h⟩,rfl⟩
  let v := ((LinearMap.inl R P Q).comp k).codRestrict X
    (fun z => (mem _).mpr ((ep.apply_apply_eq_zero z).trans (map_zero q).symm))
  have iv : Injective v := fun _ _ h => ik (congrArg a h)
  have eb : Exact v b := by
    intro x
    constructor
    · intro h
      obtain ⟨z,hz⟩ := (ep _).mp (((mem _).mp x.property).trans
        ((congrArg q h).trans (map_zero q)))
      exact ⟨z,Subtype.ext (Prod.ext hz h.symm)⟩
    · rintro ⟨z,rfl⟩
      rfl
  obtain ⟨r⟩ := splitProjection u a iu ea sa
  obtain ⟨s⟩ := splitProjection v b iv eb sb
  exact ⟨s.symm.trans r⟩
end Arche.Lessons.ExactSequences.Schanuel
