import Mathlib

namespace Arche.Lessons.Actions.OrbitFibres
open MulAction
open scoped Classical
variable {G X : Type*} [Group G] [MulAction G X]

-- W37. The point type need not be finite.
noncomputable local instance orbitFintype [Finite G] (x : X) : Fintype (orbit G x) :=
  (Finite.finite_mulAction_orbit x).fintype

theorem oneOrbit (G : Type*) [Group G] [MulAction G X] [Fintype G] (x : X) :
    (orbit G x).Finite ∧ (orbit G x).Nonempty ∧
    ∑ y : orbit G x, Nat.card (stabilizer G y.val) = Nat.card G := by
  refine ⟨Finite.finite_mulAction_orbit x, ⟨x, mem_orbit_self x⟩, ?_⟩
  have hn : Nonempty (orbit G x) := ⟨⟨x, mem_orbit_self x⟩⟩
  have hp : 0 < Nat.card (orbit G x) := Nat.card_pos
  have os (y : orbit G x) : Nat.card (orbit G x) * Nat.card (stabilizer G y.val) = Nat.card G := by
    have same : Nat.card (orbit G y.val) = Nat.card (orbit G x) := congrArg (fun S : Set X => Nat.card S) (orbit_eq_iff.mpr y.property)
    rw [← same]
    simp only [Nat.card_eq_fintype_card, card_orbit_mul_card_stabilizer_eq_card_group]
  have size (y : orbit G x) : Nat.card (stabilizer G y.val) = Nat.card G / Nat.card (orbit G x) := by
    rw [← os y, Nat.mul_div_cancel_left _ hp]
  simp_rw [size]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
    ← size ⟨x, mem_orbit_self x⟩, os]

abbrev Pairs (G X : Type*) [Group G] [MulAction G X] := {p : G × X // p.1 • p.2 = p.2}
local notation "Ω" => orbitRel.Quotient G X
def label (p : Pairs G X) : Ω := ⟦p.val.2⟧

-- W38. No choice or finiteness is needed for supplied transporters.
def overOrbit (o : Ω) (x : o.orbit) (t : o.orbit → G) (ht : ∀ y, t y • x.val = y.val) :
    {p : Pairs G X // label p = o} ≃ G where
  toFun p := p.val.val.1 * t ⟨p.val.val.2, orbitRel.Quotient.mem_orbit.mpr p.property⟩
  invFun a := by
    have mem : a • x.val ∈ o.orbit := by
      apply orbitRel.Quotient.mem_orbit.mpr
      exact (Quotient.sound (orbitRel_apply.mpr (mem_orbit_iff.mpr ⟨a, rfl⟩))).trans (orbitRel.Quotient.mem_orbit.mp x.property)
    let y : o.orbit := ⟨a • x.val, mem⟩
    have back : (t y)⁻¹ • y.val = x.val := inv_smul_eq_iff.mpr (ht y).symm
    exact ⟨⟨(a * (t y)⁻¹, y.val), by
      change (a * (t y)⁻¹) • y.val = y.val
      rw [mul_smul, back]⟩, orbitRel.Quotient.mem_orbit.mp mem⟩
  left_inv := by
    rintro ⟨⟨⟨g,y⟩, hg⟩, ho⟩
    let z : o.orbit := ⟨y, orbitRel.Quotient.mem_orbit.mpr ho⟩
    have hy : (g * t z) • x.val = y := by rw [mul_smul, ht]; exact hg
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext ?_ hy
    dsimp only
    have same : ∀ h : (g * t z) • x.val ∈ o.orbit, (⟨_,h⟩ : o.orbit) = z :=
      fun _ => Subtype.ext hy
    change g * t z * (t ⟨(g * t z) • x.val, _⟩)⁻¹ = g
    rw [same, mul_inv_cancel_right]
  right_inv a := inv_mul_cancel_right _ _

noncomputable def chosen (o : Ω) : {p : Pairs G X // label p = o} ≃ G := by
  let x := o.nonempty_orbit.to_subtype.some
  have move (y : o.orbit) : ∃ a : G, a • x.val = y.val := by
    have same : orbit G x.val = o.orbit := by
      rw [← orbitRel.Quotient.orbit_mk, orbitRel.Quotient.mem_orbit.mp x.property]
    exact mem_orbit_iff.mp (same.symm ▸ y.property : y.val ∈ orbit G x.val)
  exact overOrbit o x (fun y => (move y).choose) (fun y => (move y).choose_spec)

theorem count [Finite G] [Finite X] :
    Nat.card (Pairs G X) = Nat.card G * Nat.card Ω := by
  let e : Pairs G X ≃ Ω × G :=
    (Equiv.sigmaFiberEquiv label).symm.trans
      ((Equiv.sigmaCongrRight chosen).trans (Equiv.sigmaEquivProd Ω G))
  rw [Nat.card_congr e, Nat.card_prod, mul_comm]

end Arche.Lessons.Actions.OrbitFibres
