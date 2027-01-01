import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.GroupTheory.PGroup
import Mathlib.Tactic.Choose

namespace Arche.Lessons.Astra.ClaimsDevSetChoiceSymmetryFinitelyManyNames2.Sections

open MulAction

/-- In the action of the turns fixing a support of the family, the fibres
can all be given choices which are carried along by the turns. -/
theorem equivariant_section {K X Y : Type*} [Group K] [MulAction K X] [MulAction K Y]
    (hp : IsPGroup 5 K) (R : X → Set Y)
    (stable : ∀ (k : K) (x : X) (y : Y), y ∈ R x → k • y ∈ R (k • x))
    (hcard : ∀ x, ¬ 5 ∣ (R x).ncard) :
    ∃ f : X → Y, (∀ x, f x ∈ R x) ∧ ∀ (k : K) (x : X), f (k • x) = k • f x := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  -- Restrict the action on the values to the stabilizer of each index.
  let fibre (x : X) : SubMulAction (stabilizer K x) Y :=
    { carrier := R x
      smul_mem' := by
        intro k y hy
        have h := stable k.val x y hy
        rwa [mem_stabilizer_iff.mp k.property] at h }
  -- At one index per orbit the fixed-point count is nonzero modulo five.
  have fixed (q : orbitRel.Quotient K X) :
      ∃ y ∈ R q.out, stabilizer K q.out ≤ stabilizer K y := by
    have nd : ¬ 5 ∣ Nat.card (fibre q.out) := by
      change ¬ 5 ∣ Nat.card (R q.out)
      rw [Nat.card_coe_set_eq]
      exact hcard _
    obtain ⟨y, hy⟩ := (hp.to_subgroup (stabilizer K q.out)).nonempty_fixed_point_of_prime_not_dvd_card
      (fibre q.out) nd
    exact ⟨y.val, y.property, fun g hg => mem_stabilizer_iff.mpr
      (congrArg Subtype.val (mem_fixedPoints.mp hy ⟨g, hg⟩))⟩
  choose mark hmark hfix using fixed
  let cls := Quotient.mk (orbitRel K X)
  have reach (x : X) : ∃ g : K, g • (cls x).out = x :=
    orbitRel_apply.mp (Quotient.exact (Quotient.out_eq (cls x)).symm)
  -- Any two turns reaching x differ by a turn which fixes the chosen mark.
  have transport (x : X) :
      ∃ y ∈ R x, ∀ g : K, g • (cls x).out = x → g • mark (cls x) = y := by
    obtain ⟨g, hg⟩ := reach x
    have hy := stable g _ _ (hmark (cls x))
    rw [hg] at hy
    refine ⟨g • mark (cls x), hy, fun k hk => ?_⟩
    have h : g⁻¹ * k ∈ stabilizer K (cls x).out := by
      rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, hg, hk]
    have hm := mem_stabilizer_iff.mp (hfix (cls x) h)
    rwa [mul_smul, inv_smul_eq_iff] at hm
  choose f hf htrans using transport
  refine ⟨f, hf, fun k x => ?_⟩
  obtain ⟨g, hg⟩ := reach x
  have same : cls (k • x) = cls x := orbitRel.Quotient.quotient_smul_eq
  rw [← htrans (k • x) (k * g) (by rw [same, mul_smul, hg]), same, mul_smul, htrans x g hg]

end Arche.Lessons.Astra.ClaimsDevSetChoiceSymmetryFinitelyManyNames2.Sections
