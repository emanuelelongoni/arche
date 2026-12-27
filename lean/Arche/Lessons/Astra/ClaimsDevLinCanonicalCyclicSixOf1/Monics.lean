import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalCyclicSixOf1.Monics

open Polynomial

def polys (K : Type*) [Field K] (d : ℕ) (u : Bool) : Set K[X] :=
  {p | p.Monic ∧ p.natDegree = d ∧ (u = true → p.eval 0 ≠ 0)}

private noncomputable def lower (K : Type*) [Field K] (d : ℕ) :
    {p : K[X] // p.Monic ∧ p.natDegree = d} ≃ (Fin d → K) :=
  (monicEquivDegreeLT d).trans (degreeLTEquiv K d).toEquiv

lemma fin (K : Type*) [Field K] [Fintype K] (d : ℕ) (u : Bool) : (polys K d u).Finite := by
  have all : {p : K[X] | p.Monic ∧ p.natDegree = d}.Finite :=
    Set.finite_coe_iff.mp (Finite.of_injective _ (lower K d).injective)
  exact all.subset (fun _ h => ⟨h.1, h.2.1⟩)

/-- Separate the constant term from the other free coefficients. -/
private noncomputable def split (K : Type*) [Field K] (n : ℕ) (u : Bool) :
    (polys K (n + 1) u) ≃ {c : K // u = true → c ≠ 0} × (Fin n → K) := by
  let e := (lower K (n + 1)).trans (Fin.consEquiv (fun _ : Fin (n + 1) => K)).symm
  let a := fun p : K[X] => p.Monic ∧ p.natDegree = n + 1
  let b := fun p : K[X] => u = true → p.eval 0 ≠ 0
  refine (Equiv.subtypeEquivRight (p := fun p => p ∈ polys K (n + 1) u)
    (q := fun p => a p ∧ b p) (by intro p; exact and_assoc.symm)).trans ?_
  refine (Equiv.subtypeSubtypeEquivSubtypeInter a b).symm.trans ?_
  refine (e.subtypeEquiv (q := fun c => u = true → c.1 ≠ 0) ?_).trans
    (Equiv.prodSubtypeFstEquivSubtypeProd (α := K) (β := Fin n → K) (p := fun c => u = true → c ≠ 0))
  intro p
  change (u = true → p.val.eval 0 ≠ 0) ↔ (u = true → p.val.eraseLead.coeff 0 ≠ 0)
  rw [eraseLead_coeff_of_ne (f := p.val) 0 (by rw [p.property.2]; omega), coeff_zero_eq_eval_zero]

lemma count (K : Type*) [Field K] [Fintype K] (d : ℕ) (hd : 0 < d) (u : Bool) :
    (polys K d u).ncard = Fintype.card K ^ (d-1) *
      (if u then Fintype.card K - 1 else Fintype.card K) := by
  classical
  obtain _ | n := d
  · omega
  have c : Nat.card {c : K // u = true → c ≠ 0} =
      if u then Fintype.card K - 1 else Fintype.card K := by
    cases u
    · simp [Nat.card_eq_fintype_card]
    · simp only [true_implies, ite_true]
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (fun c : K => c = 0)]
      simp
  change Nat.card (polys K (n+1) u) = _
  rw [Nat.card_congr (split K n u), Nat.card_prod, c, mul_comm, Nat.card_eq_fintype_card]
  simp

end Arche.Lessons.Astra.ClaimsDevLinCanonicalCyclicSixOf1.Monics
