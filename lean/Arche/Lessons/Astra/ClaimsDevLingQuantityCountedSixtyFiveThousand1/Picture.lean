import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLingQuantityCountedSixtyFiveThousand1.Picture
open Set

-- Entries of sixteen.svg, by column from left to right, then top to bottom:
-- true is the filled circle (class a), false is the open circle (class c).
def picture : Fin 16 → Fin 4 → Bool :=
  ![![false, false, false, false],
    ![false, false, true, true],
    ![false, true, false, false],
    ![false, true, true, true],
    ![true, false, false, false],
    ![true, false, true, true],
    ![true, true, false, false],
    ![true, true, true, true],
    ![false, false, false, true],
    ![false, false, true, false],
    ![false, true, false, true],
    ![false, true, true, false],
    ![true, false, false, true],
    ![true, false, true, false],
    ![true, true, false, true],
    ![true, true, true, false]]

lemma columns : Function.Bijective picture ∧
    ∀ i : Fin 16, (picture i 2 = picture i 3 ↔ i.val < 8) := by
  refine ⟨(Fintype.bijective_iff_injective_and_card picture).mpr ⟨?_,?_⟩,?_⟩
  · unfold Function.Injective
    decide
  · simp
  · decide

variable {α : Type*} [Unique α]

abbrev Pair (α : Type*) := Set α × Set α
abbrev Word (α : Type*) := Pair α → Bool
def conservative (Q : Word α) := ∀ A B, Q (A,B) = Q (A,A ∩ B)
def row : Fin 4 → Pair α := ![(univ,∅),(univ,univ),(∅,univ),(∅,∅)]
def column (Q : Word α) : Fin 4 → Bool := Q ∘ row

lemma casesSet (A : Set α) : A = ∅ ∨ A = univ := by
  rcases A.eq_empty_or_nonempty with h|⟨x,hx⟩
  · exact .inl h
  · exact .inr (eq_univ_of_forall (fun y => Subsingleton.elim x y ▸ hx))

lemma rows : Function.Bijective (row (α := α)) := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [row]
  · rintro ⟨A,B⟩
    rcases casesSet A with rfl|rfl <;> rcases casesSet B with rfl|rfl
    · exact ⟨3,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩

lemma test (Q : Word α) : conservative Q ↔ Q (∅,univ) = Q (∅,∅) := by
  constructor
  · intro h; simpa using h ∅ univ
  · intro h A B
    rcases casesSet A with rfl|rfl <;> rcases casesSet B with rfl|rfl <;> simp [h]

noncomputable def index : Word α ≃ Fin 16 :=
  ((Equiv.ofBijective row rows).symm.arrowCongr (Equiv.refl Bool)).trans
    (Equiv.ofBijective picture columns.1).symm

lemma lookup (Q : Word α) (i : Fin 16) : column Q = picture i ↔ index Q = i := by
  rw [← (Equiv.ofBijective picture columns.1).injective.eq_iff]
  simp only [index,Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

theorem certificate (α : Type*) [Unique α] :
    Nat.card (Pair α) = 4 ∧ Nat.card (Word α) = 16 ∧
    (∀ Q : Word α, conservative Q ↔ Q (∅,univ) = Q (∅,∅)) ∧
    Nat.card {Q : Word α // conservative Q} = 8 ∧
    (∀ Q : Word α, ∃! i, column Q = picture i) ∧
    (∀ i, ∃! Q : Word α, column Q = picture i) ∧
    (∀ (Q : Word α) i, column Q = picture i → (conservative Q ↔ i.val < 8)) := by
  have shade (Q : Word α) (i : Fin 16) (e : column Q = picture i) :
      conservative Q ↔ i.val < 8 := by
    rw [test,← (columns.2 i),← e]
    rfl
  have E := (index (α := α)).subtypeEquiv (p := conservative) (q := fun i => i.val < 8)
    (fun Q => shade Q _ ((lookup _ _).mpr rfl))
  refine ⟨?_,?_,test,?_,?_,?_,shade⟩
  · rw [← Nat.card_congr (Equiv.ofBijective row rows),Nat.card_fin]
  · rw [Nat.card_congr index,Nat.card_fin]
  · rw [Nat.card_congr E,Nat.card_eq_fintype_card]
    decide
  · exact fun Q => ⟨_,(lookup Q _).mpr rfl,fun i h => ((lookup _ _).mp h).symm⟩
  · intro i
    obtain ⟨Q,h⟩ := (index (α := α)).surjective i
    exact ⟨Q,(lookup _ _).mpr h,fun R e => index.injective (((lookup _ _).mp e).trans h.symm)⟩

end Arche.Lessons.Astra.ClaimsDevLingQuantityCountedSixtyFiveThousand1.Picture
