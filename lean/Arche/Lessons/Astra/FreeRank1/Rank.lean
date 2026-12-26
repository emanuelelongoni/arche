import Arche.Lessons.Astra.FreeRank1.Words
import Arche.Lessons.GroupProofs.FreeUniversal2.Unique
namespace Arche.Lessons.Astra.FreeRank1.Rank
open Cardinal
open Arche.Lessons.GroupProofs.FreeUniversal2.Unique
noncomputable section
universe u v

abbrev Two := Multiplicative (ZMod 2)

variable {X : Type u} {Y : Type v}

def precompose (e : FreeGroup X ≃* FreeGroup Y) :
    (FreeGroup Y →* Two) ≃ (FreeGroup X →* Two) where
  toFun f := f.comp e.toMonoidHom
  invFun f := f.comp e.symm.toMonoidHom
  left_inv f := by ext x; simp
  right_inv f := by ext x; simp

def assignments (e : FreeGroup X ≃* FreeGroup Y) : (Y → Two) ≃ (X → Two) :=
  FreeGroup.lift.trans ((precompose e).trans FreeGroup.lift.symm)

lemma finiteOfIso [Finite X] (e : FreeGroup X ≃* FreeGroup Y) : Finite Y := by
  classical
  have : Finite (Y → Two) := Finite.of_equiv _ (assignments e).symm
  let mark : Y → Y → Two := fun y z => if y = z then Multiplicative.ofAdd 1 else 1
  apply Finite.of_injective mark
  intro i j h
  by_contra ne
  have eq := congrFun h i
  simp only [mark,ite_eq_left rfl,ite_eq_right (Ne.symm ne)] at eq
  exact (by decide : (Multiplicative.ofAdd 1 : Two) ≠ 1) eq

lemma finiteCount [Finite X] :
    Nat.card (FreeGroup X →* Two) = 2 ^ Nat.card X := by
  rw [← Nat.card_congr (FreeGroup.lift : (X → Two) ≃ (FreeGroup X →* Two)),Nat.card_fun]
  rw [show Nat.card Two = 2 by rw [Nat.card_eq_fintype_card]; decide]

lemma finiteEquiv [Finite X] (e : FreeGroup X ≃* FreeGroup Y) : Nonempty (X ≃ Y) := by
  have := finiteOfIso e
  have eq := Nat.card_congr (precompose e)
  rw [finiteCount,finiteCount] at eq
  exact Finite.card_eq.mp (Nat.pow_right_injective (by decide : 2 ≤ 2) eq.symm)

theorem rankTheorem (X : Type u) (Y : Type v) :
    Nonempty (FreeGroup X ≃* FreeGroup Y) ↔ Cardinal.lift.{v} #X = Cardinal.lift.{u} #Y := by
  constructor
  · rintro ⟨e⟩
    cases finite_or_infinite X with
    | inl hx => exact lift_mk_eq'.mpr (finiteEquiv e)
    | inr hx =>
      cases finite_or_infinite Y with
      | inl hy => exact lift_mk_eq'.mpr ((finiteEquiv e.symm).map Equiv.symm)
      | inr hy =>
        rw [←Words.infiniteLetters X,←Words.infiniteLetters Y]
        exact lift_mk_eq'.mpr ⟨e.toEquiv⟩
  · intro h
    obtain ⟨f⟩ := lift_mk_eq'.mp h
    exact ⟨FreeGroup.freeGroupCongr f⟩

variable {G : Type v} [Group G]

def Basis (B : Set G) := IsFreeOn G (Subtype.val : B → G)

lemma basisOfMap {i : X → G} (h : IsFreeOn G i) :
    Function.Injective i ∧ Basis (Set.range i) := by
  refine ⟨injective_of_extends h.extends,?_⟩
  intro H _ φ
  obtain ⟨f,hf⟩ := h.extends H (fun x => φ ⟨i x,x,rfl⟩)
  refine ⟨f,?_,fun g hg => ?_⟩
  · rintro ⟨_,x,rfl⟩
    exact hf x
  · exact h.unique fun x => (hg ⟨_,x,rfl⟩).trans (hf x).symm

def basisIso {B : Set G} (h : Basis B) : FreeGroup B ≃* G :=
  MulEquiv.ofBijective (FreeGroup.lift (Subtype.val : B → G))
    (comparison_bijective (freeGroup_isFreeOn B) h _ (fun _ => FreeGroup.lift_apply_of))

theorem basisCard {B D : Set G} (h : Basis B) (k : Basis D) : #B = #D := by
  have eq := (rankTheorem B D).mp ⟨(basisIso h).trans (basisIso k).symm⟩
  exact Cardinal.eq.mpr (lift_mk_eq'.mp eq)

open Classical in
def rank (G : Type v) [Group G] : Cardinal.{v} :=
  if h : ∃ B : Set G, Basis B then #(h.choose) else 0

lemma rankBasis {B : Set G} (h : Basis B) : rank G = #B := by
  have ex : ∃ B : Set G, Basis B := ⟨B,h⟩
  rw [rank,dite_eq_left ex]
  exact basisCard ex.choose_spec h

lemma freeRank (X : Type u) : rank (FreeGroup X) = #X := by
  obtain ⟨inj,basis⟩ := basisOfMap (freeGroup_isFreeOn X)
  rw [rankBasis basis]
  exact (mk_congr (Equiv.ofInjective _ inj)).symm

lemma finiteRank (n : ℕ) : rank (FreeGroup (Fin n)) = n := by
  rw [freeRank,mk_fin]

theorem certificate :
    (∀ (X : Type u) (Y : Type v), Nonempty (FreeGroup X ≃* FreeGroup Y) ↔
      Cardinal.lift.{v} #X = Cardinal.lift.{u} #Y) ∧
    (∀ (G : Type v) [Group G] (B D : Set G), Basis B → Basis D → #B = #D) ∧
    (∀ (G : Type v) [Group G] (X : Type u) (i : X → G), IsFreeOn G i →
      Function.Injective i ∧ Basis (Set.range i) ∧ rank G = #(Set.range i)) ∧
    (∀ X : Type u, rank (FreeGroup X) = #X) ∧
    (∀ n : ℕ, rank (FreeGroup (Fin n)) = n) := by
  refine ⟨rankTheorem,fun _ _ _ _ => basisCard,?_,freeRank,finiteRank⟩
  intro G _ X i h
  obtain ⟨hi,hb⟩ := basisOfMap h
  exact ⟨hi,hb,rankBasis hb⟩

end
end Arche.Lessons.Astra.FreeRank1.Rank
