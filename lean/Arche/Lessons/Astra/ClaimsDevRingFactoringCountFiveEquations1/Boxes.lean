import Arche.Lessons.Next.N1Factoring.Count
import Mathlib.FieldTheory.Finiteness

namespace Arche.Lessons.Astra.ClaimsDevRingFactoringCountFiveEquations1.Boxes
open Polynomial Arche.Lessons.Next.N1Factoring.Count

theorem boxes {p : ℕ} [Fact p.Prime] {f : (ZMod p)[X]} {r : ℕ}
    (hs : NoSquare f) (hn : (factors f).ncard = r) (hr : 1 ≤ r) :
    (∃ V : Submodule (ZMod p) (AdjoinRoot f),
      (∀ a, a ∈ V ↔ a ^ p = a) ∧ Module.finrank (ZMod p) V = r) ∧
    Nat.card {a : AdjoinRoot f // a ^ p = a} = p^r := by
  have h0 : f ≠ 0 := by
    rintro rfl
    exact hs X (by simp) (dvd_zero _)
  have dim := (finrank_fixed h0 hs).trans hn
  have mem (a) : a ∈ fixed f ↔ a ^ p = a := by rw [mem_fixed, ZMod.card]
  have : FiniteDimensional (ZMod p) (fixed f) :=
    FiniteDimensional.of_finrank_pos (dim.symm ▸ hr)
  refine ⟨⟨fixed f,mem,dim⟩,?_⟩
  let e : (fixed f) ≃ {a : AdjoinRoot f // a ^ p = a} := Equiv.subtypeEquivRight mem
  rw [← Nat.card_congr e, Module.natCard_eq_pow_finrank (K := ZMod p),dim,
    Nat.card_eq_fintype_card,ZMod.card]

end Arche.Lessons.Astra.ClaimsDevRingFactoringCountFiveEquations1.Boxes
