import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsArrowsFirst1.Kelly

open SimpleGraph

variable {U V : Type*}

abbrev Faithful (T : SimpleGraph U) (G : SimpleGraph V) :=
  {f : T →g G // Function.Injective f}

abbrev cardAt (G : SimpleGraph V) (v : V) := G.induce {w | w ≠ v}

/-- A faithful map into a card is precisely a faithful map together with
a choice of omitted vertex outside its range. -/
private def cards (T : SimpleGraph U) (G : SimpleGraph V) :
    (Σ v, Faithful T (cardAt G v)) ≃
      (Σ f : Faithful T G, {v : V // v ∉ Set.range f.val}) where
  toFun
    | ⟨v,f⟩ =>
      ⟨⟨⟨fun x => (f.val x).val, fun h => f.val.map_rel' h⟩,
        fun _ _ h => f.property (Subtype.ext h)⟩,
        ⟨v, by rintro ⟨x,h⟩; exact (f.val x).property h⟩⟩
  invFun
    | ⟨f,v⟩ =>
      ⟨v.val, ⟨⟨fun x => ⟨f.val x, fun h => v.property ⟨x,h⟩⟩,fun h => f.val.map_rel' h⟩,
        fun _ _ e => f.property (congrArg Subtype.val e)⟩⟩
  left_inv := by rintro ⟨v,f⟩; rfl
  right_inv := by rintro ⟨f,v⟩; rfl

theorem certificate [Fintype U] [Fintype V] (T : SimpleGraph U) (G : SimpleGraph V) :
    (∑ v, Nat.card (Faithful T (cardAt G v))) =
      (Fintype.card V - Fintype.card U) * Nat.card (Faithful T G) := by
  classical
  let _ : Fintype (Faithful T G) := Fintype.ofFinite _
  have copies (f : Faithful T G) :
      Nat.card {v : V // v ∉ Set.range f.val} = Fintype.card V - Fintype.card U := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
    congr 1
    convert Nat.card_range_of_injective f.property using 1 <;> rw [Nat.card_eq_fintype_card]
  rw [← Nat.card_sigma, Nat.card_congr (cards T G), Nat.card_sigma]
  simp only [copies,Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card]
  rw [mul_comm]

end Arche.Lessons.Astra.ClaimsArrowsFirst1.Kelly

