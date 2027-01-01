import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.PGroup
import Mathlib.Tactic.Choose

namespace Arche.Lessons.Astra.ClaimsDevSetChoiceSymmetryFinitelyManyNames1.Orbit

open MulAction

universe u v

/-- For the action of the turns fixing a support of the family, one choice
on the entire family commutes with every such turn. The ambient choice of
representatives is made outside the symmetric world. -/
theorem equivariant_choice {K : Type u} {X : Type v} [Group K] [MulAction K X]
    (hK : ∀ k : K, k ^ 3 = 1) (A : Set X) (B : X → Set X)
    (ha : ∀ k : K, ∀ x ∈ A, k • x ∈ A)
    (hb : ∀ (k : K) (x y : X), k • y ∈ B (k • x) ↔ y ∈ B x)
    (h4 : ∀ x ∈ A, (B x).ncard = 4) :
    ∃ f : X → X, (∀ x ∈ A, f x ∈ B x) ∧ ∀ k : K, ∀ x ∈ A, f (k • x) = k • f x := by
  have h3 : IsPGroup 3 K := fun k => ⟨1, by rw [pow_one, hK]⟩
  -- The stabilizer of each set fixes at least one of its four members.
  have fixed (x : X) : ∃ y : X, x ∈ A → y ∈ B x ∧ ∀ g : K, g • x = x → g • y = y := by
    by_cases hx : x ∈ A
    · have stay (g : stabilizer K x) (y : B x) : g.val • y.val ∈ B x := by
        have hy := (hb g.val x y.val).2 y.property
        rwa [mem_stabilizer_iff.mp g.property] at hy
      let act : MulAction (stabilizer K x) (B x) :=
        { smul g y := ⟨g.val • y.val, stay g y⟩
          one_smul y := Subtype.ext (one_smul K y.val)
          mul_smul g h y := Subtype.ext (mul_smul g.val h.val y.val) }
      have nd : ¬ 3 ∣ Nat.card (B x) := by
        rw [Nat.card_coe_set_eq, h4 x hx]
        decide
      obtain ⟨y, hy⟩ := (h3.to_subgroup (stabilizer K x)).nonempty_fixed_point_of_prime_not_dvd_card
        (B x) nd
      exact ⟨y.val, fun _ => ⟨y.property, fun g hg =>
        congrArg Subtype.val (mem_fixedPoints.mp hy ⟨g, mem_stabilizer_iff.mpr hg⟩)⟩⟩
    · exact ⟨x, fun h => (hx h).elim⟩
  choose pick hpick using fixed
  -- One representative per orbit and a turn carrying it to each given set.
  let rep (x : X) := (Quotient.mk (orbitRel K X) x).out
  have same (k : K) (x : X) : rep (k • x) = rep x :=
    congrArg Quotient.out (orbitRel.Quotient.quotient_smul_eq (g := k) (a := x))
  have reach (x : X) : ∃ g : K, g • rep x = x :=
    orbitRel_apply.mp (Quotient.exact (Quotient.out_eq (Quotient.mk (orbitRel K X) x)).symm)
  choose carry hcarry using reach
  have inside (x : X) (hx : x ∈ A) : rep x ∈ A := by
    have h := ha (carry x)⁻¹ x hx
    rwa [inv_smul_eq_iff.mpr (hcarry x).symm] at h
  refine ⟨fun x => carry x • pick (rep x), ?_, ?_⟩
  · intro x hx
    have h := (hb (carry x) (rep x) _).2 (hpick _ (inside x hx)).1
    rwa [hcarry x] at h
  · intro k x hx
    -- The two ways to reach k • x differ by an element of the stabilizer.
    have eq : ((carry (k • x))⁻¹ * (k * carry x)) • rep x = rep x := by
      rw [mul_smul, inv_smul_eq_iff, mul_smul, hcarry x, ← same k x, hcarry (k • x)]
    have h := (hpick _ (inside x hx)).2 _ eq
    rw [mul_smul, inv_smul_eq_iff, mul_smul] at h
    simpa only [same k x] using h.symm

end Arche.Lessons.Astra.ClaimsDevSetChoiceSymmetryFinitelyManyNames1.Orbit
