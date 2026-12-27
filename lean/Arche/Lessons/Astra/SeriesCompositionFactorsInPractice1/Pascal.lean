import Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.Recursion
import Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.MaxProduct
import Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.Transport

namespace Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.Pascal

open Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.Recursion
open Arche.Lessons.GroupSeries.JordanHolder

universe u v

private lemma len_zero (A : Type*) [Group A] [Finite A] [Subsingleton A] : len A = 0 :=
  length_eq_zero (chosen A).property

private lemma len_positive (A : Type*) [Group A] [Finite A] [Nontrivial A] : 0 < len A := by
  rw [step ((Recursion.split A) (chosen A)).1]
  exact Nat.succ_pos _

private lemma pascal (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (a-1+b).choose (a-1) + (a+(b-1)).choose a = (a+b).choose a := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  rw [Nat.succ_sub_one, Nat.succ_sub_one, Nat.add_succ i j, Nat.succ_add i j,
    Nat.add_succ (i+1) j, Nat.succ_add i j, Nat.choose_succ_succ (i+j+1) i]

theorem count
    (peel : ∀ (A : Type u) (B : Type v) [Group A] [Group B] [Finite A] [Finite B]
      [Nontrivial A] [Nontrivial B], Nat.Coprime (Nat.card A) (Nat.card B) →
      Nonempty (CS (A × B) ≃ ((Σ M : MN A, CS (M.val × B)) ⊕ (Σ N : MN B, CS (A × N.val)))))
    (A : Type u) (B : Type v) [Group A] [Group B] [Finite A] [Finite B]
    (cp : Nat.Coprime (Nat.card A) (Nat.card B)) :
    Nat.card (CS (A × B)) = (len A + len B).choose (len A) * Nat.card (CS A) * Nat.card (CS B) := by
  induction h : len A + len B using Nat.strong_induction_on generalizing A B with
  | ind n ih =>
    subst n
    rcases subsingleton_or_nontrivial A with a | a
    · let e : A × B ≃* B := MulEquiv.ofBijective (MonoidHom.snd A B)
        ⟨fun _ _ eq => Prod.ext (a.elim _ _) eq,fun b => ⟨(1,b),rfl⟩⟩
      rw [Nat.card_congr (Transport.transport e), len_zero A, Recursion.trivial A]
      simp
    rcases subsingleton_or_nontrivial B with b | b
    · let e : A × B ≃* A := MulEquiv.ofBijective (MonoidHom.fst A B)
        ⟨fun _ _ eq => Prod.ext eq (b.elim _ _),fun x => ⟨(x,1),rfl⟩⟩
      rw [Nat.card_congr (Transport.transport e), len_zero B, Recursion.trivial B]
      simp
    have left : (∑ M : MN A, Nat.card (CS (M.val × B))) =
        (len A-1+len B).choose (len A-1) * Nat.card (CS A) * Nat.card (CS B) := by
      rw [Recursion.sum A, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro M _
      have hm := step M
      rw [ih (len M.val + len B) (by omega) M.val B
        (cp.of_dvd_left M.val.card_subgroup_dvd_card) rfl, hm, Nat.add_sub_cancel]
    have right : (∑ N : MN B, Nat.card (CS (A × N.val))) =
        (len A+(len B-1)).choose (len A) * Nat.card (CS A) * Nat.card (CS B) := by
      rw [Recursion.sum B, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro N _
      have hn := step N
      rw [ih (len A + len N.val) (by omega) A N.val
        (cp.of_dvd_right N.val.card_subgroup_dvd_card) rfl, hn, Nat.add_sub_cancel]
    obtain ⟨e⟩ := peel A B cp
    rw [Nat.card_congr e,Nat.card_sum,Nat.card_sigma,Nat.card_sigma,left,right,
      ← add_mul,← add_mul,pascal _ _ (len_positive A) (len_positive B)]

end Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.Pascal
