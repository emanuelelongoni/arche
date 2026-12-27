import Arche.Lessons.Simplicial.MayerVietoris
import Arche.Lessons.Simplicial.Euler

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevTopSimplicialMayerVietorisTwoTubes1.Euler
open Arche.Lessons.Simplicial.Chains Arche.Lessons.Simplicial.Boundary
open Arche.Lessons.Simplicial.MayerVietoris Arche.Lessons.Simplicial.Euler
open Module LinearMap

variable {V : Type} [Finite V] [LinearOrder V]

variable {R : Type} [CommRing R] [IsDomain R]

private lemma exactRank {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C] [Module.Finite R B]
    {f : A →ₗ[R] B} {g : B →ₗ[R] C} (e : Function.Exact f g) :
    finrank R (LinearMap.range g) + finrank R (LinearMap.range f) = finrank R B := by
  have a := (LinearMap.ker g).finrank_quotient_add_finrank
  rw [g.quotKerEquivRange.finrank_eq,e.linearMap_ker_eq] at a
  exact a

private lemma prodRank (A B : Type) [AddCommGroup A] [AddCommGroup B]
    [Module R A] [Module R B] [Module.Finite R A] [Module.Finite R B] :
    finrank R (A × B) = finrank R A + finrank R B := by
  have a := (LinearMap.ker (snd R A B)).finrank_quotient_add_finrank
  rw [(snd R A B).quotKerEquivRange.finrank_eq,ker_snd,range_eq_top.mpr (show Function.Surjective (snd R A B) from fun y => ⟨(0,y),rfl⟩),finrank_top,
    finrank_range_of_inj inl_injective] at a
  exact a.symm.trans (add_comm _ _)

local instance finiteE : Module.Finite R (E R V) := Module.Finite.of_basis (basis R)

variable (R) [IsNoetherianRing R]

def betti (K : Complex V) (i : ℕ) : ℤ := finrank R (H R K false (i+1))

def euler (K : Complex V) := alt (Nat.card V) (betti R K)

def defect (A D : Complex V) (i : ℕ) : ℤ :=
  betti R (union A D) i - finrank R (LinearMap.range (sumMap R A D false (i+1)))

set_option maxHeartbeats 800000 in
lemma step (A D : Complex V) (i : ℕ) :
    betti R (union A D) i = defect R A D (i+1) +
      (betti R A i + betti R D i - betti R (meet A D) i) + defect R A D i := by
  obtain ⟨δ,h₁,h₂,h₃⟩ := longExact R A D false (i+1)
  have a := exactRank h₁
  have b := exactRank h₂
  have c := exactRank h₃
  rw [prodRank] at a
  simp only [defect,betti]
  omega

omit [IsDomain R] [IsNoetherianRing R] in
lemma high (K : Complex V) : Subsingleton (H R K false (Nat.card V+1)) := by
  have empty : IsEmpty (Face K (Nat.card V+1)) := by
    refine ⟨fun t => ?_⟩
    have hh := Nat.card_le_card_of_injective (fun a : ↥t.val => (a.val : V)) Subtype.val_injective
    rw [Nat.card_eq_fintype_card,Fintype.card_coe] at hh
    have ht := t.property.2
    omega
  have z (x : Z R K false (Nat.card V+1)) : x = 0 := by
    have hx := x.property.1
    rw [← span_faces,Set.range_eq_empty,Submodule.span_empty] at hx
    exact Subtype.ext hx
  have : Subsingleton (Z R K false (Nat.card V+1)) := ⟨fun x y => (z x).trans (z y).symm⟩
  infer_instance

theorem certificate (A D : Complex V) :
    euler R (union A D) = euler R A + euler R D - euler R (meet A D) := by
  have lo : defect R A D 0 = 0 := by
    unfold defect betti
    rw [range_eq_top.mpr (endpoint R A D false 1 (.inr ⟨rfl,rfl⟩)),finrank_top,sub_self]
  have hi : defect R A D (Nat.card V) = 0 := by
    have := high R (union A D)
    unfold defect betti
    rw [finrank_zero_of_subsingleton,finrank_zero_of_subsingleton,sub_self]
  unfold euler
  rw [cancel _ _ _ _ (step R A D) lo hi]
  simp only [alt,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]

end Arche.Lessons.Astra.ClaimsDevTopSimplicialMayerVietorisTwoTubes1.Euler
