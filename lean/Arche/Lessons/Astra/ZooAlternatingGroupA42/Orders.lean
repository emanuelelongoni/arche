import Arche.Lessons.Astra.ZooAlternatingGroupA41.Subgroups
import Arche.Lessons.Astra.ZooAlternatingGroupA41.Classes
namespace Arche.Lessons.Astra.ZooAlternatingGroupA42.Orders
open Equiv Equiv.Perm
open Arche.Drills.Claims.AlternatingFour (A4 card_a4 class_sizes)
open Arche.Lessons.Astra.ZooAlternatingGroupA41
open Classes

theorem noSix (H : Subgroup A4) : Nat.card H ≠ 6 := by
  intro h
  have size := H.card_mul_index
  rw [h,card_a4] at size
  have normal := Subgroup.normal_of_index_eq_two (H := H) (by omega)
  have possible := class_sizes.2.2 H normal
  rw [h] at possible
  exact (by decide : 6 ∉ ({1,4,5,8,9,12} : Finset ℕ)) possible

theorem unique (H : Subgroup (Perm (Fin 4))) (h : Nat.card H = 12) : H = A4 := by
  have size := H.card_mul_index
  rw [h,Nat.card_perm,Nat.card_fin,show Nat.factorial 4 = 24 by decide] at size
  have sq := Subgroups.squares H (by omega)
  apply Eq.symm
  apply Subgroup.eq_of_le_of_card_ge _ (by rw [card_a4,h])
  intro g hg
  let t : A4 := ⟨g,hg⟩
  have cycle (ht : t ∈ K ∨ t ∈ K') : g ∈ H := by
    have ord := (byCentralizers.2.2.2.1 t).2.2.1 ((cover t).2.mpr ht)
    have e : g ^ 3 = 1 := congrArg Subtype.val (ord ▸ pow_orderOf_eq_one t : t ^ 3 = 1)
    have a := sq (g^2)
    rwa [← pow_mul,show 2*2 = 3+1 by decide,pow_succ,e,one_mul] at a
  rcases (cover t).1 with he|hd|hk|hk
  · exact (show g = 1 from congrArg Subtype.val he).symm ▸ H.one_mem
  · have three : ∀ z ∈ D, z.val = [0,1,2,3].formPerm ^ 2 ∨
        z.val = [0,1,3,2].formPerm ^ 2 ∨ z.val = [0,2,1,3].formPerm ^ 2 := by decide +kernel
    change t.val ∈ H
    rcases three t hd with e|e|e <;> rw [e] <;> exact sq _
  · exact cycle (.inl hk)
  · exact cycle (.inr hk)
end Arche.Lessons.Astra.ZooAlternatingGroupA42.Orders
