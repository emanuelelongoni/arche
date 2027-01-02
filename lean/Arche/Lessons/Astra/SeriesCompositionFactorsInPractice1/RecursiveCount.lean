import Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.Peel
import Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.Pascal
import Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.FlagBridge
import Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.Hyperplanes

namespace Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.RecursiveCount

open Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1 Recursion
open Arche.Lessons.Catalogue.Sylow.SharedS08Flags
open scoped Classical
universe u v

abbrev E := FlagBridge.G
def formula (p n : ℕ) := ∏ i ∈ Finset.range n, ((p^(i+1)-1)/(p-1))

lemma elementary (p n : ℕ) [Fact p.Prime] :
    Nat.card (CS (E p n)) = formula p n :=
  (FlagBridge.bridge p n).trans (Hyperplanes.count p n)

lemma plane (p : ℕ) [Fact p.Prime] :
    Nat.card (CS (E p 2)) = p+1 := by
  have hp := (Fact.out : p.Prime).two_le
  rw [elementary,formula,Finset.prod_range_succ,Finset.prod_range_succ,Finset.range_zero]
  simp only [Finset.prod_empty,one_mul,zero_add,pow_one,Nat.div_self (show 0 < p-1 by omega)]
  have h : p^2 - 1 = (p+1)*(p-1) := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
    rw [hk,Nat.succ_eq_add_one,Nat.add_sub_cancel]
    rw [show (k+1)^2 = (k+1+1)*k+1 by ring,Nat.add_sub_cancel]
  rw [h,Nat.mul_div_cancel _ (by omega)]

lemma failure : Nat.card (CS (E 2 1 × E 2 1)) = 3 ∧
    (len (E 2 1) + len (E 2 1)).choose (len (E 2 1)) * Nat.card (CS (E 2 1)) *
      Nat.card (CS (E 2 1)) = 2 := by
  let e : E 2 1 × E 2 1 ≃* E 2 2 := {
    toFun := fun z => Multiplicative.ofAdd ![z.1.toAdd 0,z.2.toAdd 0]
    invFun := fun z => (Multiplicative.ofAdd (fun _ => z.toAdd 0),
      Multiplicative.ofAdd (fun _ => z.toAdd 1))
    left_inv := by
      rintro ⟨a,b⟩
      apply Prod.ext <;> apply Multiplicative.toAdd.injective <;> funext i <;> fin_cases i <;> rfl
    right_inv := by
      intro z
      apply Multiplicative.toAdd.injective
      funext i
      fin_cases i <;> rfl
    map_mul' := by
      intro x y
      apply Multiplicative.toAdd.injective
      funext i
      fin_cases i <;> rfl }
  have h : len (E 2 1) = 1 := FlagBridge.length (chosen (E 2 1))
  rw [Nat.card_congr (Transport.transport e),plane,h,elementary]
  decide

theorem count :
    (∀ (G : Type u) [Group G] [Subsingleton G], Nat.card (CS G) = 1) ∧
    (∀ (G : Type u) [Group G] [Finite G] [Nontrivial G],
      Nat.card (CS G) = ∑ M : MN G, Nat.card (CS M.val)) ∧
    (∀ (G : Type u) [Group G] [Finite G] (M : MN G), Nat.card M.val < Nat.card G) ∧
    (∀ p n : ℕ, ∀ [Fact p.Prime],
      Nat.card (CS (E p n)) = Nat.card (CompleteFlag (ZMod p) (Fin n → ZMod p) n) ∧
      Nat.card (CS (E p n)) = formula p n) ∧
    (∀ p : ℕ, ∀ [Fact p.Prime], Nat.card (CS (E p 2)) = p+1) ∧
    [formula 2 1,formula 2 2,formula 2 3,formula 2 4,formula 2 5] = [1,3,21,315,9765] ∧
    (∀ (A : Type u) (B : Type v) [Group A] [Group B] [Finite A] [Finite B],
      Nat.Coprime (Nat.card A) (Nat.card B) →
      Nat.card (CS (A × B)) = (len A + len B).choose (len A) * Nat.card (CS A) * Nat.card (CS B)) ∧
    Nat.card (CS (E 2 1 × E 2 1)) = 3 ∧
      (len (E 2 1) + len (E 2 1)).choose (len (E 2 1)) * Nat.card (CS (E 2 1)) *
        Nat.card (CS (E 2 1)) = 2 :=
  ⟨Recursion.trivial,Recursion.sum,fun _ _ _ => smaller,
    fun p n _ => ⟨FlagBridge.bridge p n,elementary p n⟩,plane,by decide +kernel,
    Pascal.count (fun A B _ _ _ _ _ _ cp => ⟨Peel.peel A B cp⟩),failure⟩

end Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.RecursiveCount
