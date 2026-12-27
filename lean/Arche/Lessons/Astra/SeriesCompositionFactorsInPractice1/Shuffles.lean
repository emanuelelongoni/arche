import Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.Peel
import Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.Positions
import Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.FlagBridge
import Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.Flags

namespace Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.Shuffles

open Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1 Recursion Positions
open Arche.Lessons.Catalogue.Sylow.SharedS08Flags
open Arche.Lessons.GroupSeries.JordanHolder

universe u v

def swap {X Y Z : Type*} : X × Y × Z ≃ Y × X × Z where
  toFun p := (p.2.1,p.1,p.2.2)
  invFun p := (p.2.1,p.1,p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def pack (A : Type*) [Group A] [Nontrivial A] (X Y : Type*) :
    (Σ M : MN A, X × CS M.val × Y) ≃ X × CS A × Y :=
  (Equiv.sigmaCongrRight fun M : MN A => (swap (X := X) (Y := CS M.val) (Z := Y))).trans <|
  (Equiv.sigmaProdDistrib (fun M : MN A => CS M.val) (X × Y)).symm.trans <|
  (Equiv.prodCongr (Recursion.split A).symm (Equiv.refl _)).trans swap

@[instance_reducible] noncomputable def uniq (X : Type*) (h : Nat.card X = 1) : Unique X :=
  let h' := Nat.card_eq_one_iff_unique.mp h
  { default := h'.2.some, uniq := fun _ => h'.1.elim _ _ }

/-- Encode each step by which coordinate moved, deleting that step from
the other series. The inverse interleaves according to the chosen positions. -/
theorem encode (A : Type u) (B : Type v) [Group A] [Group B] [Finite A] [Finite B]
    (cp : Nat.Coprime (Nat.card A) (Nat.card B)) :
    Nonempty (CS (A × B) ≃ Shuffle (len A) (len B) × CS A × CS B) := by
  induction h : len A + len B using Nat.strong_induction_on generalizing A B with
  | ind n ih =>
    subst n
    rcases subsingleton_or_nontrivial A with a | a
    · let e : A × B ≃* B := MulEquiv.ofBijective (MonoidHom.snd A B)
        ⟨fun _ _ eq => Prod.ext (a.elim _ _) eq,fun b => ⟨(1,b),rfl⟩⟩
      have h : len A = 0 := length_eq_zero (chosen A).property
      rw [h]
      let : Unique (CS A) := uniq _ (Recursion.trivial A)
      exact ⟨(Transport.transport e).trans <| (Equiv.uniqueProd _ (CS A)).symm.trans <|
        (Equiv.uniqueProd _ Unit).symm.trans
          (Equiv.prodCongr (singleLeft _).symm (Equiv.refl _))⟩
    rcases subsingleton_or_nontrivial B with b | b
    · let e : A × B ≃* A := MulEquiv.ofBijective (MonoidHom.fst A B)
        ⟨fun _ _ eq => Prod.ext eq (b.elim _ _),fun x => ⟨(x,1),rfl⟩⟩
      have h : len B = 0 := length_eq_zero (chosen B).property
      rw [h]
      let : Unique (CS B) := uniq _ (Recursion.trivial B)
      exact ⟨(Transport.transport e).trans <| (Equiv.prodUnique _ (CS B)).symm.trans <|
        (Equiv.uniqueProd _ Unit).symm.trans
          (Equiv.prodCongr (singleRight _).symm (Equiv.refl _))⟩
    obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (show len A ≠ 0 by
      rw [step ((Recursion.split A) (chosen A)).1]; omega)
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show len B ≠ 0 by
      rw [step ((Recursion.split B) (chosen B)).1]; omega)
    rw [Nat.succ_eq_add_one] at hi hj
    have l (M : MN A) :
        Nonempty (CS (M.val × B) ≃ Shuffle i (j+1) × CS M.val × CS B) := by
      have hm := step M
      rw [show i = len M.val by omega, ← hj]
      exact ih (len M.val + len B) (by omega) M.val B (cp.of_dvd_left M.val.card_subgroup_dvd_card) rfl
    have r (N : MN B) :
        Nonempty (CS (A × N.val) ≃ Shuffle (i+1) j × CS N.val × CS A) := by
      have hn := step N
      rw [show j = len N.val by omega, ← hi]
      obtain ⟨e⟩ := ih (len A + len N.val) (by omega) A N.val
        (cp.of_dvd_right N.val.card_subgroup_dvd_card) rfl
      exact ⟨e.trans (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _))⟩
    rw [hi,hj]
    exact ⟨(Peel.peel A B cp).trans <|
      (Equiv.sumCongr
        ((Equiv.sigmaCongrRight fun M => (l M).some).trans (pack A _ _))
        (((Equiv.sigmaCongrRight fun N => (r N).some).trans (pack B _ _)).trans
          (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)))).trans <|
      (Equiv.sumProdDistrib _ _ _).symm.trans <|
      Equiv.prodCongr (Positions.split i j).symm (Equiv.refl _)⟩

theorem count :
    (∀ p n : ℕ, ∀ [Fact p.Prime],
      Nat.card (CS (FlagBridge.G p n)) = Nat.card (CompleteFlag (ZMod p) (Fin n → ZMod p) n) ∧
      Nat.card (CS (FlagBridge.G p n)) = ∏ i ∈ Finset.range n, ((p^(i+1)-1)/(p-1))) ∧
    (∀ (A : Type u) (B : Type v) [Group A] [Group B] [Finite A] [Finite B],
      Nat.Coprime (Nat.card A) (Nat.card B) →
      Nonempty (CS (A × B) ≃ Shuffle (len A) (len B) × CS A × CS B) ∧
      Nat.card (CS (A × B)) = (len A + len B).choose (len A) * Nat.card (CS A) * Nat.card (CS B)) := by
  refine ⟨fun p n _ => ⟨FlagBridge.bridge p n,(FlagBridge.bridge p n).trans (Flags.count p n)⟩,
    fun A B _ _ _ _ cp => ⟨encode A B cp,?_⟩⟩
  rw [Nat.card_congr (encode A B cp).some,Nat.card_prod,Nat.card_prod,Positions.count,mul_assoc]

end Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.Shuffles
