import Mathlib
import Arche.Drills.Items.TwentyAndTwentyEight

namespace Arche.Lessons.Astra.ClassificationListUpTo1.Powers

open Arche.Drills.Items.TwentyAndTwentyEight
open Equiv

def solutions (G : Type*) [CommGroup G] (d : ℕ) : Subgroup G where
  carrier := {x | x^d = 1}
  one_mem' := one_pow _
  mul_mem' {x y} hx hy := by
    change x^d = 1 at hx
    change y^d = 1 at hy
    change (x*y)^d = 1
    rw [mul_pow,hx,hy,one_mul]
  inv_mem' {x} hx := by
    change x^d = 1 at hx
    change (x⁻¹)^d = 1
    rw [inv_pow,hx,inv_one]

theorem divides {G : Type*} [CommGroup G] [Finite G] (d : ℕ) (hd : 0 < d) :
    Nat.card {x : G // x^d = 1} ∣ Nat.card G := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  exact (solutions G (k+1)).card_subgroup_dvd_card

/-- Split the solutions into fibres of the element order. This also covers d = 0. -/
noncomputable def split (G : Type*) [Group G] (d : ℕ) :
    {x : G // x^d = 1} ≃ Σ n : {n : ℕ // n ∣ d}, {x : G // orderOf x = n.val} where
  toFun x := ⟨⟨orderOf x.val,orderOf_dvd_iff_pow_eq_one.mpr x.property⟩,x.val,rfl⟩
  invFun y := ⟨y.2.val,orderOf_dvd_iff_pow_eq_one.mp (y.2.property.symm ▸ y.1.property)⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨n,h⟩,⟨x,e⟩⟩
    change orderOf x = n at e
    subst n
    rfl

theorem same {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (eq : ∀ n, count G n = count H n) (d : ℕ) :
    Nat.card {x : G // x^d = 1} = Nat.card {x : H // x^d = 1} := by
  classical
  let := Fintype.ofFinite G
  let := Fintype.ofFinite H
  have e (n : ℕ) : {x : G // orderOf x = n} ≃ {x : H // orderOf x = n} :=
    Fintype.equivOfCardEq (by rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card]; exact eq n)
  exact Nat.card_congr ((split G d).trans
    ((Equiv.sigmaCongrRight (fun n : {n : ℕ // n ∣ d} => e n.val)).trans (split H d).symm))

theorem certificate (G : Type*) [CommGroup G] [Finite G] (d : ℕ) (hd : 0 < d) :
    (∃ S : Subgroup G, (S : Set G) = {x : G | x^d = 1} ∧ S = (powMonoidHom d).ker) ∧
    Nat.card {x : G // x^d = 1} ∣ Nat.card G ∧
    (∀ σ : Perm (Fin 3), σ^2 = 1 ↔ σ = 1 ∨ σ = swap 0 1 ∨ σ = swap 0 2 ∨ σ = swap 1 2) ∧
    Nat.card {σ : Perm (Fin 3) // σ^2 = 1} = 4 ∧
    Nat.card (Perm (Fin 3)) = 6 ∧ ¬ (4 : ℕ) ∣ 6 ∧
    ¬ ∃ S : Subgroup (Perm (Fin 3)), (S : Set (Perm (Fin 3))) = {σ | σ^2 = 1} := by
  have s : Nat.card {σ : Perm (Fin 3) // σ^2 = 1} = 4 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    decide +kernel
  have g : Nat.card (Perm (Fin 3)) = 6 := by rw [Nat.card_perm,Nat.card_fin]; decide
  refine ⟨⟨solutions G d,rfl,rfl⟩,divides d hd,by decide +kernel,s,g,by decide,?_⟩
  rintro ⟨S,hS⟩
  have sz : Nat.card S = 4 := by
    change Nat.card ↥(S : Set (Perm (Fin 3))) = 4
    rw [hS]
    exact s
  have h := S.card_subgroup_dvd_card
  rw [sz,g] at h
  contradiction

end Arche.Lessons.Astra.ClassificationListUpTo1.Powers
