import Mathlib

namespace Arche.Lessons.Astra.ClaimsGrpHomsCorrespondence2.Integers
noncomputable section
open AddSubgroup
abbrev D := ZMod 10
def five : AddSubgroup D where
  carrier := ↑({0,5} : Finset D)
  zero_mem' := by decide
  add_mem' := by decide
  neg_mem' := by decide

def even : AddSubgroup D where
  carrier := ↑({0,2,4,6,8} : Finset D)
  zero_mem' := by decide
  add_mem' := by decide
  neg_mem' := by decide


theorem embed :
    Nonempty ((ℤ ⧸ zmultiples (2:ℤ)) ≃+ ZMod 2) ∧
    ∀ H : AddSubgroup ℤ, ¬ Nonempty (ZMod 2 ≃+ H) := by
  refine ⟨⟨Int.quotientZMultiplesNatEquivZMod 2⟩,?_⟩
  rintro H ⟨e⟩
  have h : e 1 + e 1 = 0 := by rw [← map_add,show (1:ZMod 2)+1=0 by decide,map_zero]
  have a : (e 1).val + (e 1).val = 0 := congrArg Subtype.val h
  have b : e 1 = 0 := Subtype.ext (show (e 1).val = 0 by omega)
  exact one_ne_zero (e.injective (b.trans (map_zero e).symm))
theorem digits :
    (∀ d m : ℤ, 1 ≤ d → 1 ≤ m →
      ((∀ a b : ℤ, a ≡ b [ZMOD m] → (d ∣ a ↔ d ∣ b)) ↔ d ∣ m)) ∧
    (∀ H : AddSubgroup D, H = ⊥ ∨ H = five ∨ H = even ∨ H = ⊤) ∧
    Nat.card five = 2 ∧ Nat.card even = 5 ∧ (Nat.divisors 100).card = 9 := by
  have f : Nat.card five = 2 := by
    change Nat.card ↥({0,5} : Finset D) = 2
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    decide
  have e : Nat.card even = 5 := by
    change Nat.card ↥({0,2,4,6,8} : Finset D) = 5
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    decide
  refine ⟨?_,?_,f,e,by decide⟩
  · intro d m _ _
    constructor
    · intro h
      exact (h 0 m (by simp [Int.ModEq])).mp (dvd_zero _)
    exact fun hd _ _ h => (h.of_dvd hd).dvd_iff
  intro H
  have h := H.card_addSubgroup_dvd_card
  have size : Nat.card D = 10 := Nat.card_zmod _
  rw [size] at h
  have c : ∀ n : Fin 11, n.val ∣ 10 → n.val=1 ∨ n.val=2 ∨ n.val=5 ∨ n.val=10 := by decide
  rw [eq_bot_iff_card,IsAddCyclic.addSubgroup_eq_iff_card_eq (K:=five),
    IsAddCyclic.addSubgroup_eq_iff_card_eq (K:=even),← card_eq_iff_eq_top,size,f,e]
  exact c ⟨_,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) h)⟩ h

theorem bench :
    (¬ ∃ H : AddSubgroup ℤ, (H : Set ℤ) =
      Equiv.swap (1:ℤ) 2 '' (zmultiples (2:ℤ) : Set ℤ)) ∧
    (let p := (Int.castRingHom D).toAddMonoidHom
     (zmultiples (3:ℤ)).map p = (⊤ : AddSubgroup ℤ).map p) ∧
    (let z : Unit →+ ZMod 2 := 0
     Nat.card {H : AddSubgroup Unit // z.ker ≤ H} = 1 ∧
     Nat.card (AddSubgroup (ZMod 2)) = 2) := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨H,h⟩
    have a : (1:ℤ) ∈ H := by
      change (1:ℤ) ∈ (H : Set ℤ)
      rw [h]
      exact ⟨2,by simp,by simp⟩
    have b : (2:ℤ) ∈ (H : Set ℤ) := by simpa using H.add_mem a a
    rw [h] at b
    obtain ⟨x,hx,he⟩ := b
    have eq : x = 1 := (Equiv.swap (1:ℤ) 2).injective (by simp [he])
    subst x
    norm_num [Int.mem_zmultiples_iff] at hx
  · intro p
    apply le_antisymm (map_mono le_top)
    rintro _ ⟨x,_,rfl⟩
    refine ⟨21*x,Int.mem_zmultiples_iff.mpr (dvd_mul_of_dvd_left (by decide) _),?_⟩
    change ((21*x:ℤ):D) = (x:D)
    push_cast
    rw [show (21:D) = 1 by decide,one_mul]
  · intro z
    constructor
    · have : Nonempty {H : AddSubgroup Unit // z.ker ≤ H} := ⟨⟨⊤,le_top⟩⟩
      exact Nat.card_unique
    apply Nat.card_eq_two_iff.mpr
    refine ⟨⊥,⊤,bot_ne_top,?_⟩
    ext H
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_univ,iff_true]
    have h := H.card_addSubgroup_dvd_card
    rw [eq_bot_iff_card,← card_eq_iff_eq_top,Nat.card_zmod]
    rw [Nat.card_zmod] at h
    exact Nat.dvd_prime Nat.prime_two |>.mp h
end
end Arche.Lessons.Astra.ClaimsGrpHomsCorrespondence2.Integers
