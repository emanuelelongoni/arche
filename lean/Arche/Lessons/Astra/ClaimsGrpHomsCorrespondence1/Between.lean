import Mathlib
namespace Arche.Lessons.Astra.ClaimsGrpHomsCorrespondence1.Between
open Subgroup QuotientGroup
noncomputable section

variable {G : Type*} [Group G] (N : Subgroup G) [N.Normal]

/-- Restrict the correspondence to the open interval by dropping both endpoints. -/
def strict : Set.Ioo (⊥ : Subgroup (G ⧸ N)) ⊤ ≃ Set.Ioo N ⊤ where
  toFun H := ⟨(comapMk'OrderIso N H.val).val,by
    have lo := (comapMk'OrderIso N).strictMono H.property.1
    have hi := (comapMk'OrderIso N).strictMono H.property.2
    rw [OrderIso.map_bot] at lo
    rw [OrderIso.map_top] at hi
    exact ⟨lo,hi⟩⟩
  invFun K := ⟨(comapMk'OrderIso N).symm ⟨K.val,K.property.1.le⟩,by
    let L : Set.Ici N := ⟨K.val,K.property.1.le⟩
    have lo := (comapMk'OrderIso N).symm.strictMono (show ⊥ < L from K.property.1)
    have hi := (comapMk'OrderIso N).symm.strictMono (show L < ⊤ from K.property.2)
    rw [OrderIso.map_bot] at lo
    rw [OrderIso.map_top] at hi
    exact ⟨lo,hi⟩⟩
  left_inv H := Subtype.ext ((comapMk'OrderIso N).symm_apply_apply H.val)
  right_inv K := Subtype.ext (congrArg (fun L : Set.Ici N => L.val)
    ((comapMk'OrderIso N).apply_symm_apply ⟨K.val,K.property.1.le⟩))

lemma interior {Q : Type*} [Group Q] [Finite Q] (H : Subgroup Q) :
    H ∈ Set.Ioo (⊥ : Subgroup Q) ⊤ ↔ Nat.card H ≠ 1 ∧ Nat.card H ≠ Nat.card Q := by
  rw [Set.mem_Ioo,bot_lt_iff_ne_bot,lt_top_iff_ne_top,ne_eq,ne_eq,eq_bot_iff_card,
    ← card_eq_iff_eq_top]

theorem cyclic_eight [IsCyclic (G ⧸ N)] (h : Nat.card (G ⧸ N) = 8) :
    Nat.card (Set.Ioo N ⊤) = 2 := by
  have : Finite (G ⧸ N) := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨g,hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp
    (inferInstance : IsCyclic (G ⧸ N))
  rw [h] at hg
  have h₂ : Nat.card (zpowers (g^4)) = 2 := by rw [Nat.card_zpowers,orderOf_pow,hg]; decide
  have h₄ : Nat.card (zpowers (g^2)) = 4 := by rw [Nat.card_zpowers,orderOf_pow,hg]; decide
  let X := Set.Ioo (⊥ : Subgroup (G ⧸ N)) ⊤
  let A : X := ⟨zpowers (g^4),by rw [interior,h₂,h]; decide⟩
  let B : X := ⟨zpowers (g^2),by rw [interior,h₄,h]; decide⟩
  have ne : A ≠ B := by
    intro e
    have he : zpowers (g^4) = zpowers (g^2) := congrArg Subtype.val e
    rw [he,h₄] at h₂
    contradiction
  have all (H : X) : H = A ∨ H = B := by
    have d := H.val.card_subgroup_dvd_card
    have b := (interior H.val).mp H.property
    rw [h] at d b
    have possibles : ∀ i : Fin 9, i.val ∣ 8 → i.val ≠ 1 → i.val ≠ 8 → i.val = 2 ∨ i.val = 4 :=
      by decide
    rcases possibles ⟨_,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide : 0 < 8) d)⟩ d b.1 b.2 with a|a
    · exact Or.inl (Subtype.ext (IsCyclic.subgroup_eq_iff_card_eq.mpr (a.trans h₂.symm)))
    · exact Or.inr (Subtype.ext (IsCyclic.subgroup_eq_iff_card_eq.mpr (a.trans h₄.symm)))
  let f : Bool → X := fun b => if b then A else B
  have bij : Function.Bijective f := by
    constructor
    · intro a b
      cases a <;> cases b <;> simp [f,ne,ne.symm]
    · intro H
      rcases all H with e|e
      · exact ⟨true,e.symm⟩
      · exact ⟨false,e.symm⟩
  rw [← Nat.card_congr (strict N),← Nat.card_congr (Equiv.ofBijective f bij)]
  simp

theorem six_below (h : Nat.card (G ⧸ N) = 6) :
    ∃ H : Subgroup G, N < H ∧ H < ⊤ ∧ Nat.card (H.map (mk' N)) = 2 := by
  have : Finite (G ⧸ N) := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' (G := G ⧸ N) 2 (by rw [h]; decide)
  have hc : Nat.card (zpowers g) = 2 := (Nat.card_zpowers _).trans hg
  let K : Set.Ioo (⊥ : Subgroup (G ⧸ N)) ⊤ := ⟨zpowers g,by rw [interior,hc,h]; decide⟩
  let H := strict N K
  refine ⟨H.val,H.property.1,H.property.2,?_⟩
  have e : H.val.map (mk' N) = zpowers g := congrArg Subtype.val ((strict N).symm_apply_apply K)
  rw [e,hc]

end
end Arche.Lessons.Astra.ClaimsGrpHomsCorrespondence1.Between
