import Arche.Lessons.Astra.ClaimsGrpSylowCounting2.Table
import Arche.Lessons.Astra.ClaimsGrpSylowCounting2.Actions

namespace Arche.Lessons.Astra.ClaimsGrpSylowCounting2.Threes

open MulAction
abbrev X := Sylow 3 (Equiv.Perm (Fin 5))

/-- The orbits for the conjugation action of any one of the ten subgroups. -/
theorem three_threes (S : X) :
    Nat.card X = 10 ∧ fixedPoints S X = {S} ∧
    (∀ R : X, R ≠ S → Nat.card (orbit S R) = 3) ∧
    Nat.card {q : orbitRel.Quotient S X // q ≠ Quotient.mk'' S} = 3 := by
  classical
  have total : Nat.card X = 10 := Table.five_three
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let := Fintype.ofFinite X
  let := Fintype.ofFinite S
  have hs : Nat.card S = 3 := by
    exact Elements.size 3 (by rw [Nat.card_perm, Nat.card_fin]; decide) (by rw [Nat.card_perm, Nat.card_fin]; decide) S
  have fixed (R : X) : R ∈ fixedPoints S X ↔ R = S := by
    refine ⟨fun h => Actions.only_one_stays S R h, ?_⟩
    rintro rfl
    exact R.isPGroup.sylow_mem_fixedPoints_iff.mpr le_rfl
  have sizes (R : X) : Nat.card (orbit S R) = if R = S then 1 else 3 := by
    have d : Fintype.card (orbit S R) ∣ 3 := by
      exact dvd_of_mul_right_eq _ ((card_orbit_mul_card_stabilizer_eq_card_group S R).trans
        (Nat.card_eq_fintype_card.symm.trans hs))
    rw [Nat.card_eq_fintype_card]
    have e := (mem_fixedPoints_iff_card_orbit_eq_one (M := ↥S) (a := R)).symm.trans (fixed R)
    split
    · exact e.mpr ‹_›
    · exact ((by decide : Nat.Prime 3).eq_one_or_self_of_dvd _ d).resolve_left (mt e.mp ‹_›)
  refine ⟨total, Set.ext fixed, fun R h => (sizes R).trans (ite_eq_right h), ?_⟩
  let Q := orbitRel.Quotient S X
  let q₀ : Q := Quotient.mk'' S
  let := Fintype.ofFinite Q
  have weight (q : Q) : Nat.card q.orbit + (if q = q₀ then 2 else 0) = 3 := by
    induction q using Quotient.inductionOn with
    | _ R =>
      rw [orbitRel.Quotient.orbit_mk, sizes]
      have eq : (Quotient.mk'' R : Q) = q₀ ↔ R = S := by
        refine ⟨fun h => ?_, by rintro rfl; rfl⟩
        obtain ⟨g,hg⟩ := Quotient.exact h
        exact hg.symm.trans ((fixed S).mpr rfl g)
      simp only [eq]
      split <;> decide
  have sum := Finset.sum_congr (rfl : (Finset.univ : Finset Q) = Finset.univ) (fun q _ => weight q)
  have card : (∑ q : Q, Nat.card q.orbit) = 10 :=
    (Nat.card_sigma.symm.trans (Nat.card_congr (selfEquivSigmaOrbits' S X)).symm).trans total
  rw [Finset.sum_add_distrib, card] at sum
  simp at sum
  change Nat.card {q : Q // q ≠ q₀} = 3
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (fun q => q = q₀),
    Fintype.card_subtype_eq]
  omega

end Arche.Lessons.Astra.ClaimsGrpSylowCounting2.Threes
