import Arche.Lessons.Astra.FreePresentations1.Shared
import Mathlib

namespace Arche.Lessons.Astra.FreePresentations1.Rank
open Module Multiplicative

variable {X I : Type*} [Fintype X] [Fintype I]

lemma mod_two {k : ℕ} (u : (I → ℤ) →ₗ[ℤ] (Fin k → ℤ)) (hu : Function.Surjective u) :
    k ≤ Fintype.card I := by
  classical
  let e := Pi.basisFun ℤ I
  let red : (I → ZMod 2) → (Fin k → ZMod 2) :=
    fun a j => ∑ i, a i * (u (e i) j : ZMod 2)
  have onto : Function.Surjective red := by
    intro y
    obtain ⟨v,hv⟩ := hu (fun j => (y j).val)
    refine ⟨fun i => (v i : ZMod 2), ?_⟩
    funext j
    have he := congrFun (congrArg u (e.sum_repr v)) j
    rw [map_sum] at he
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, hv] at he
    have h := congrArg (fun z : ℤ => (z : ZMod 2)) he
    simpa [red,e] using h
  have card := Fintype.card_le_of_surjective red onto
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,ZMod.card] at card
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp card

/-- Smith bases and the coordinate outside the image of the smaller index set. -/
lemma free_coordinate (u : (I → ℤ) →ₗ[ℤ] (X → ℤ)) (h : Fintype.card I < Fintype.card X) :
    ∃ f : ((X → ℤ) ⧸ LinearMap.range u) →ₗ[ℤ] ℤ, Function.Surjective f := by
  classical
  let L := LinearMap.range u
  obtain ⟨k,D⟩ := L.smithNormalForm (Pi.basisFun ℤ X)
  have onto : Function.Surjective u.rangeRestrict := by
    rintro ⟨x, v, rfl⟩
    exact ⟨v, rfl⟩
  have bound := mod_two (D.bN.equivFun.toLinearMap.comp u.rangeRestrict)
    (D.bN.equivFun.surjective.comp onto)
  obtain ⟨j,hj⟩ : ∃ j, ∀ i, D.f i ≠ j := by
    by_contra! no
    have c := Fintype.card_le_of_surjective D.f no
    rw [Fintype.card_fin] at c
    omega
  have vanish : L ≤ LinearMap.ker (D.bM.coord j) := by
    intro x hx
    let v : L := ⟨x,hx⟩
    have e : (D.bM.coord j).comp L.subtype = 0 := by
      apply D.bN.ext
      intro i
      change D.bM.coord j (D.bN i : X → ℤ) = 0
      rw [D.snf i, map_smul]
      simp [Basis.coord_apply, (hj i).symm]
    exact DFunLike.congr_fun e v
  refine ⟨L.liftQ _ vanish, fun z => ⟨Submodule.Quotient.mk (z • D.bM j), ?_⟩⟩
  rw [Submodule.liftQ_apply, map_smul]
  simp [Basis.coord_apply]

theorem rank (r : I → FreeGroup X) (h : Fintype.card I < Fintype.card X) :
    ∃ f : PresentedGroup (Set.range r) →* Multiplicative ℤ, Function.Surjective f := by
  classical
  let e := Pi.basisFun ℤ X
  let exp := FreeGroup.lift (fun x => ofAdd (e x))
  let v := fun i => (exp (r i)).toAdd
  let u := (Pi.basisFun ℤ I).constr ℤ v
  let L := LinearMap.range u
  let A := (X → ℤ) ⧸ L
  let g : X → Multiplicative A := fun x => ofAdd (L.mkQ (e x))
  have rel : ∀ w ∈ Set.range r, FreeGroup.lift g w = 1 := by
    rintro _ ⟨i, rfl⟩
    have hv : v i ∈ L := ⟨Pi.basisFun ℤ I i, Basis.constr_basis _ _ _ _⟩
    rw [← FreeGroup.lift_unique (L.mkQ.toAddMonoidHom.toMultiplicative.comp exp)
      (fun x => by simp [exp,g])]
    change ofAdd (L.mkQ (v i)) = 1
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero L).mpr hv]
    rfl
  let π := PresentedGroup.toGroup rel
  have onto : Function.Surjective π := by
    intro y
    obtain ⟨w,hw⟩ := L.mkQ_surjective y.toAdd
    change y ∈ π.range
    rw [← ofAdd_toAdd y, ← hw, ← e.sum_repr w, map_sum, ofAdd_sum]
    apply Subgroup.prod_mem
    intro x _
    rw [map_smul, ofAdd_zsmul]
    exact π.range.zpow_mem (show g x ∈ π.range from
      ⟨PresentedGroup.of x, PresentedGroup.toGroup.of rel⟩) _
  obtain ⟨p,hp⟩ := free_coordinate u h
  refine ⟨p.toAddMonoidHom.toMultiplicative.comp π, ?_⟩
  intro z
  obtain ⟨w,hw⟩ := hp z.toAdd
  obtain ⟨a,ha⟩ := onto (ofAdd w)
  exact ⟨a, by rw [MonoidHom.comp_apply, ha]; exact congrArg ofAdd hw⟩

open Arche.Lessons.GroupProofs.FreePresentations2.Shared

theorem certificate {Y : Type*} [Finite Y] (R : Set (Word Y)) (fin : R.Finite)
    (size : R.ncard < Nat.card Y) (G : Type*) [Group G] :
    (∃ f : Pres R →* Multiplicative ℤ, Function.Surjective f) ∧
    Infinite (Pres R) ∧ (Nonempty (G ≃* Pres R) → Infinite G) :=
  Shared.raw R fin size fun r h => rank r h

end Arche.Lessons.Astra.FreePresentations1.Rank
