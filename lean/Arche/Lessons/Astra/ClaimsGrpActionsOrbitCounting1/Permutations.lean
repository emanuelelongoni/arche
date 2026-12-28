import Mathlib
namespace Arche.Lessons.Astra.ClaimsGrpActionsOrbitCounting1.Permutations
open Equiv MulAction Finset

def fixes {n : ℕ} (p : Perm (Fin n)) : ℕ := #{i | p i = i}

lemma transitive_total (n : ℕ) [NeZero n] :
    Nat.card (orbitRel.Quotient (Perm (Fin n)) (Fin n)) = 1 ∧
    ∑ p : Perm (Fin n), fixes p = Fintype.card (Perm (Fin n)) := by
  classical
  have := (pretransitive_iff_subsingleton_quotient (Perm (Fin n)) (Fin n)).mp inferInstance
  have : Nonempty (orbitRel.Quotient (Perm (Fin n)) (Fin n)) := ⟨Quotient.mk'' 0⟩
  have card : Nat.card (orbitRel.Quotient (Perm (Fin n)) (Fin n)) = 1 := Nat.card_unique
  refine ⟨card,?_⟩
  have e := sum_card_fixedBy_eq_card_orbits_mul_card_group (Perm (Fin n)) (Fin n)
  rw [← Nat.card_eq_fintype_card,card,one_mul] at e
  refine Eq.trans (sum_congr rfl fun p _ => ?_) e
  change _ = Fintype.card {i : Fin n // p i = i}
  rw [Fintype.card_subtype]
  rfl

theorem all_arrangements :
    Fintype.card (Perm (Fin 5)) = 120 ∧
    Nat.card (orbitRel.Quotient (Perm (Fin 5)) (Fin 5)) = 1 ∧
    ∑ p : Perm (Fin 5), fixes p = 120 := by
  have hc : Fintype.card (Perm (Fin 5)) = 120 := by rw [Fintype.card_perm,Fintype.card_fin]; rfl
  exact ⟨hc,(transitive_total 5).1,(transitive_total 5).2.trans hc⟩

abbrev S := Perm (Fin 3)

lemma classify : ∀ p q : S, IsConj p q ↔ fixes p = fixes q := by
  simp only [isConj_iff]
  decide

lemma class_count : Nat.card (ConjClasses S) = 3 := by
  let r : Fin 3 → S := ![1,swap 0 1,swap 0 1 * swap 1 2]
  let c := fun i => ConjClasses.mk (r i)
  have unique : ∀ i j, fixes (r i) = fixes (r j) → i = j := by decide
  have covers : ∀ g : S, ∃ i, fixes (r i) = fixes g := by decide
  have bij : Function.Bijective c := by
    constructor
    · exact fun i j h => unique i j ((classify _ _).mp
        (ConjClasses.mk_eq_mk_iff_isConj.mp h))
    · intro a
      obtain ⟨g,rfl⟩ := ConjClasses.exists_rep a
      obtain ⟨i,hi⟩ := covers g
      exact ⟨i,ConjClasses.mk_eq_mk_iff_isConj.mpr ((classify _ _).mpr hi)⟩
  exact (Nat.card_congr (Equiv.ofBijective c bij)).symm.trans (Nat.card_fin 3)

/-- On S₃ fixed counts distinguish the classes exactly. Their multiplicities
are unequal, so the unweighted class average fails at the fourth line. -/
theorem kinds :
    Nat.card (orbitRel.Quotient S (Fin 3)) = 1 ∧
    (∀ p q : S, IsConj p q ↔ fixes p = fixes q) ∧
    Nat.card (ConjClasses S) = 3 ∧
    (univ : Finset S).image fixes = {3,1,0} ∧
    #{p : S | fixes p = 3} = 1 ∧ #{p : S | fixes p = 1} = 3 ∧ #{p : S | fixes p = 0} = 2 ∧
    Fintype.card S = 6 ∧
    ((∑ p : S, fixes p : ℕ) : ℚ) / Fintype.card S = (1*3 + 3*1 + 2*0 : ℚ) / 6 ∧
    (1*3 + 3*1 + 2*0 : ℚ) / 6 = 1 ∧
    (3+1+0 : ℚ) / 3 = 4/3 ∧
    ((∑ p : S, fixes p : ℕ) : ℚ) / Fintype.card S ≠ 4/3 := by
  have hc : Fintype.card S = 6 := by decide
  refine ⟨(transitive_total 3).1,classify,class_count,by decide,by decide,by decide,by decide,hc,?_⟩
  rw [(transitive_total 3).2,hc]
  norm_num

end Arche.Lessons.Astra.ClaimsGrpActionsOrbitCounting1.Permutations
