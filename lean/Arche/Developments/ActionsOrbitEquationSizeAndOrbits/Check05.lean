import Mathlib.GroupTheory.Index

namespace Arche.Developments.ActionsOrbitEquationSizeAndOrbits.Check05
open MulAction
open scoped Classical

variable (G X : Type*) [Group G] [MulAction G X] [Fintype X]
local notation "Ω" => orbitRel.Quotient G X

-- A family of points names each orbit exactly once.
def reps {I : Type*} (f : I → X) :=
  Function.Bijective (fun i => (⟦f i⟧ : Ω))

theorem partition : Nat.card X = ∑ w : Ω, Nat.card w.orbit :=
  (Nat.card_congr (selfEquivSigmaOrbits' G X)).trans Nat.card_sigma

theorem rename {I : Type*} [Fintype I] (f : I → X) (h : reps G X f) :
    (∑ w : Ω, Nat.card w.orbit) = ∑ i, Nat.card (orbit G (f i)) := by
  symm
  apply Fintype.sum_equiv (Equiv.ofBijective _ h)
  intro i
  exact congrArg Nat.card (congrArg Set.Elem (orbitRel.Quotient.orbit_mk (G := G) (f i)).symm)

omit [Fintype X] in
theorem indexSize (x : X) : (stabilizer G x).index = Nat.card (orbit G x) := by
  rw [index_stabilizer, Set.ncard_def]
  rfl

theorem fixedSize (x : X) : x ∈ fixedPoints G X ↔ Nat.card (orbit G x) = 1 := by
  rw [Nat.card_eq_fintype_card, mem_fixedPoints_iff_card_orbit_eq_one]

-- R' represents just the nonsingletons iff it misses fixed points and
-- becomes a complete system on adjoining them, once each.
theorem certificate (R S : Set X) (hr : reps G X (Subtype.val : R → X))
    (hs : reps G X (Sum.elim (Subtype.val : fixedPoints G X → X) (Subtype.val : S → X)))
    (hn : ∀ x : S, x.val ∉ fixedPoints G X) :
    Nat.card X = (∑ w : Ω, Nat.card w.orbit) ∧
    Nat.card X = (∑ x : R, Nat.card (orbit G x.val)) ∧
    Nat.card X = (∑ x : R, (stabilizer G x.val).index) ∧
    (∀ x : X, x ∈ fixedPoints G X ↔ Nat.card (orbit G x) = 1) ∧
    Nat.card X = Nat.card (fixedPoints G X) + (∑ x : S, (stabilizer G x.val).index) ∧
    (∀ x : S, 2 ≤ (stabilizer G x.val).index) ∧
    (Finite G → ∀ x : X, (stabilizer G x).index ∣ Nat.card G) := by
  have count := partition G X
  have first := count.trans (rename G X _ hr)
  refine ⟨count, first, ?_, fixedSize G X, ?_, ?_, fun _ x => (stabilizer G x).index_dvd_card⟩
  · simp_rw [indexSize]
    exact first
  · have split := count.trans (rename G X _ hs)
    rw [Fintype.sum_sum_type] at split
    have one (x : fixedPoints G X) := (fixedSize G X x.val).mp x.property
    simp only [Sum.elim_inl, Sum.elim_inr, one, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_one] at split
    simp_rw [indexSize]
    rw [Nat.card_eq_fintype_card (α := fixedPoints G X)]
    exact split
  · intro x
    rw [indexSize]
    have ne := mt (fixedSize G X x.val).mpr (hn x)
    have : Nonempty (orbit G x.val) := ⟨⟨_, mem_orbit_self _⟩⟩
    have pos : 0 < Nat.card (orbit G x.val) := Nat.card_pos
    omega

#print axioms certificate
end Arche.Developments.ActionsOrbitEquationSizeAndOrbits.Check05
