import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.Algebra.GroupWithZero.Units.Fintype

namespace Arche.Developments.ProductsComplementsCountAndConjugacy.Check05
set_option maxHeartbeats 4000000
open Equiv Equiv.Perm Subgroup
variable {n : ℕ}
-- Conjugate subgroups as the pairs {1,h} for conjugates h of g.
def pairOf (g : Perm (Fin n)) (h : {h : Perm (Fin n) | IsConj g h}) :
    Set (Perm (Fin n)) := {1,h.val}
lemma inj (g : Perm (Fin n)) : Function.Injective (pairOf g) := by
  intro x y e
  have a : x.val ∈ pairOf g y := by rw [← e]; simp [pairOf]
  have b : y.val ∈ pairOf g x := by rw [e]; simp [pairOf]
  simp only [pairOf,Set.mem_insert_iff,Set.mem_singleton_iff] at a b
  apply Subtype.ext
  exact a.elim (fun h => b.elim (fun k => h.trans k.symm) Eq.symm) id

noncomputable def counts (g : Perm (Fin n)) :=
  (Nat.card (sign.comp (centralizer ({g} : Set (Perm (Fin n)))).subtype).ker,
   Nat.card (Set.range (pairOf g)))

lemma formula (g : Perm (Fin n)) (hg : sign g = -1) :
    counts g = (Nat.card (centralizer ({g} : Set (Perm (Fin n)))) / 2,
      Nat.card {h : Perm (Fin n) | IsConj g h}) := by
  let f := sign.comp (centralizer ({g} : Set (Perm (Fin n)))).subtype
  have hf : Function.Surjective f := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1,map_one f⟩
    · exact ⟨⟨g,by simp [Subgroup.mem_centralizer_iff]⟩,hg⟩
  have e := Subgroup.card_ker_mul_card_of_surjective hf
  rw [Nat.card_eq_fintype_card (α := ℤˣ), Fintype.card_units_int] at e
  unfold counts
  rw [← Nat.card_congr (Equiv.ofInjective _ (inj g)), ← e, Nat.mul_div_cancel _ (by decide : 0 < 2)]

def triple : Perm (Fin 6) := swap 0 1 * swap 2 3 * swap 4 5

theorem certificate :
    counts (swap (0 : Fin 4) 1) = (2,6) ∧ counts (swap (0 : Fin 5) 1) = (6,10) ∧
    counts triple = (24,15) := by
  have a : (swap (0 : Fin 4) 1).cycleType = {2} :=
    isSwap_iff_cycleType.mp ⟨_,_,by decide,rfl⟩
  have b : (swap (0 : Fin 5) 1).cycleType = {2} :=
    isSwap_iff_cycleType.mp ⟨_,_,by decide,rfl⟩
  have c : triple.cycleType = {2,2,2} := by
    have d : Perm.Disjoint (swap (0 : Fin 6) 1 * swap 2 3) (swap 4 5) := by
      unfold Perm.Disjoint
      decide
    rw [triple,d.cycleType_mul,cycleType_swap_mul_swap_of_nodup (by decide),
      isSwap_iff_cycleType.mp (show (swap (4 : Fin 6) 5).IsSwap from ⟨_,_,by decide,rfl⟩)]
    decide
  have ht : sign triple = -1 := by simp [triple,sign_swap',show (0:Fin 6) ≠ 1 by decide,
    show (2:Fin 6) ≠ 3 by decide,show (4:Fin 6) ≠ 5 by decide]
  refine ⟨?_,?_,?_⟩
  · rw [formula _ (sign_swap (by decide)),nat_card_centralizer,card_isConj_eq,a]
    decide
  · rw [formula _ (sign_swap (by decide)),nat_card_centralizer,card_isConj_eq,b]
    decide
  · rw [formula _ ht,nat_card_centralizer,card_isConj_eq,c]
    decide
#print axioms certificate
end Arche.Developments.ProductsComplementsCountAndConjugacy.Check05
