import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Rat
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.SetTheory.Cardinal.Finite

/-! The two elementary proofs in the orbit-counting study. -/

namespace Arche.OrbitCounting
open MulAction
open scoped Classical

variable (G X : Type*) [Group G] [MulAction G X] [Fintype G] [Fintype X]

-- grp.actions.fixing-pairs-count.proof-sort-the-pairs
abbrev Pairs := {p : G × X // p.1 • p.2 = p.2}

theorem rows :
    Nat.card (Pairs G X) = ∑ g : G, Nat.card (fixedBy X g) := by
  let sort : Pairs G X ≃ Σ g : G, fixedBy X g :=
    Equiv.subtypeProdEquivSigmaSubtype (fun g x => g • x = x)
  exact (Nat.card_congr sort).trans Nat.card_sigma

theorem columns :
    Nat.card (Pairs G X) = ∑ x : X, Nat.card (stabilizer G x) := by
  let sort : Pairs G X ≃ Σ x : X, stabilizer G x :=
    calc
      Pairs G X ≃ {p : X × G // p.2 • p.1 = p.1} :=
        (Equiv.prodComm G X).subtypeEquiv (fun _ => Iff.rfl)
      _ ≃ Σ x : X, stabilizer G x :=
        Equiv.subtypeProdEquivSigmaSubtype (fun x g => g ∈ stabilizer G x)
  exact (Nat.card_congr sort).trans Nat.card_sigma

-- The only group-order input is the quoted finite orbit–stabiliser equation.
theorem columnSize (x : X) :
    (Nat.card (stabilizer G x) : ℚ) = Nat.card G / (Nat.card (orbit G x) : ℚ) := by
  have : Nonempty (orbit G x) := ⟨⟨x, mem_orbit_self x⟩⟩
  apply (eq_div_iff (Nat.cast_ne_zero.mpr Nat.card_pos.ne')).mpr
  rw [mul_comm, ← Nat.cast_mul]
  simp only [Nat.card_eq_fintype_card, card_orbit_mul_card_stabilizer_eq_card_group]

theorem fixingPairs :
    Nat.card (Pairs G X) = ∑ g : G, Nat.card (fixedBy X g) ∧
    Nat.card (Pairs G X) = ∑ x : X, Nat.card (stabilizer G x) ∧
    (Nat.card (Pairs G X) : ℚ) = Nat.card G * ∑ x : X, (1 : ℚ) / Nat.card (orbit G x) := by
  refine ⟨rows G X, columns G X, ?_⟩
  rw [columns G X, Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [columnSize, ← mul_div_assoc, mul_one]

-- grp.actions.orbit-counting.proof-count-pairs-two-ways
local notation "Ω" => orbitRel.Quotient G X

omit [Fintype G] in
theorem orbitWeight (ω : Ω) :
    (∑ x : ω.orbit, (1 : ℚ) / Nat.card (orbit G (x : X))) = 1 := by
  have same (x : ω.orbit) : orbit G (x : X) = ω.orbit := by
    rw [← orbitRel.Quotient.orbit_mk, orbitRel.Quotient.mem_orbit.mp x.property]
  have : Nonempty ω.orbit := ω.nonempty_orbit.to_subtype
  simp_rw [same]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    ← mul_div_assoc, mul_one, div_self (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]

omit [Fintype G] in
theorem totalWeight :
    (∑ x : X, (1 : ℚ) / Nat.card (orbit G x)) = Nat.card Ω := by
  calc
    _ = ∑ p : Σ ω : Ω, ω.orbit, (1 : ℚ) / Nat.card (orbit G (p.2 : X)) :=
      Fintype.sum_equiv (selfEquivSigmaOrbits' G X) _ _ (fun _ => rfl)
    _ = Nat.card Ω := by
      rw [Fintype.sum_sigma]
      simp_rw [orbitWeight G X]
      simp [Nat.card_eq_fintype_card]

theorem countFirst :
    (Nat.card Ω : ℚ) = (1 / (Nat.card G : ℚ)) * ∑ g : G, (Nat.card (fixedBy X g) : ℚ) := by
  obtain ⟨byRow, _, byWeight⟩ := fixingPairs G X
  rw [totalWeight G X] at byWeight
  rw [← Nat.cast_sum, ← byRow, byWeight, ← mul_assoc, one_div,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), one_mul]

-- grp.actions.orbit-counting.proof-reduce-to-one-orbit
-- Split Fix(g) by the orbit of its point. The action on each part is the restriction.
omit [Fintype G] in
theorem splitRow (g : G) :
    Nat.card (fixedBy X g) = ∑ ω : Ω, Nat.card (fixedBy ω.orbit g) := by
  let label := fun x : fixedBy X g => (⟦(x : X)⟧ : Ω)
  let split : fixedBy X g ≃ Σ ω : Ω, fixedBy ω.orbit g :=
    (Equiv.sigmaFiberEquiv label).symm.trans <| Equiv.sigmaCongrRight fun _ =>
      { toFun := fun x =>
          ⟨⟨x.val.val, orbitRel.Quotient.mem_orbit.mpr x.property⟩, Subtype.ext x.val.property⟩
        invFun := fun y =>
          ⟨⟨y.val.val, congrArg Subtype.val y.property⟩, orbitRel.Quotient.mem_orbit.mp y.val.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  exact (Nat.card_congr split).trans Nat.card_sigma

theorem splitRows :
    (∑ g : G, (Nat.card (fixedBy X g) : ℚ)) =
      ∑ ω : Ω, ∑ g : G, (Nat.card (fixedBy ω.orbit g) : ℚ) := by
  rw [Finset.sum_comm (s := Finset.univ (α := Ω))]
  exact Finset.sum_congr rfl fun g _ => by rw [splitRow G X g, Nat.cast_sum]

-- On a nonempty transitive piece sort its pairs by move and then by point.
theorem oneOrbitTotal [Nonempty X] [IsPretransitive G X] :
    (∑ g : G, (Nat.card (fixedBy X g) : ℚ)) = Nat.card G := by
  have uniform (x : X) : (Nat.card (stabilizer G x) : ℚ) = Nat.card G / (Nat.card X : ℚ) := by
    rw [columnSize, orbit_eq_univ, Nat.card_univ]
  rw [← Nat.cast_sum, ← rows G X, columns G X, Nat.cast_sum]
  simp_rw [uniform]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]

theorem splitFirst :
    (Nat.card Ω : ℚ) = (1 / (Nat.card G : ℚ)) * ∑ g : G, (Nat.card (fixedBy X g) : ℚ) := by
  rw [splitRows G X]
  have piece (ω : Ω) : (∑ g : G, (Nat.card (fixedBy ω.orbit g) : ℚ)) = Nat.card G := by
    have : Nonempty ω.orbit := ω.nonempty_orbit.to_subtype
    exact oneOrbitTotal G ω.orbit
  simp_rw [piece]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    mul_comm (Nat.cast (Nat.card Ω) : ℚ), ← mul_assoc, one_div,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), one_mul]

end Arche.OrbitCounting
