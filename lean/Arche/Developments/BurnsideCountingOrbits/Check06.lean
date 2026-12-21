import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.SetTheory.Cardinal.Finite
import Arche.Lessons.Actions.OrbitCounting

set_option autoImplicit false

namespace Arche.Developments.BurnsideCountingOrbits.Check06

open scoped Classical

/-!
Certificate for the check `dev.grp.actions.burnside.counting-orbits.check-06`.

`G = {e, (1 2), (3 4), (1 2)(3 4)}` acts on the points `1, ..., 5` (zero-based `Fin 5`, with
`(1 2) = Equiv.swap 0 1` and `(3 4) = Equiv.swap 2 3`). `F` is the set of the `12` pairs `(g, x)`
with `g x = x`. Three maps out of `F` are considered: `(g, x) ↦ g`, `(g, x) ↦ x` and
`(g, x) ↦ orbit of x`. The certificate states:

1. `G4` is a subgroup of `Perm (Fin 5)` (it contains `1`, is closed under `*` and `⁻¹`) and
   `F.card = 12`.
2. The fibres of `(g, x) ↦ g` over `1, (1 2), (3 4), (1 2)(3 4)` have `5, 3, 3, 1` elements, so
   two fibres differ in size.
3. The fibres of `(g, x) ↦ x` over `x = 0, ..., 4` have `2, 2, 2, 2, 4` elements, so two
   fibres differ in size.
4. There are `3` orbits, every fibre of `(g, x) ↦ orbit of x` has `4 = |G4|` elements.
5. General fact: for every finite group `G` acting on a finite type `X` and every orbit `ω`,
   the pairs `(g, x)` with `g • x = x` and `x ∈ ω` number `Nat.card G`, equivalently
   `∑ x ∈ ω, |Stab x| = |G|`; and for fixed `x` the pairs `(g, x)` with `g • x = x` number
   `|Stab x|`.
-/

/-! ### The concrete model -/

/-- `G = {e, (1 2), (3 4), (1 2)(3 4)}` in `Perm (Fin 5)`. -/
def G4 : Finset (Equiv.Perm (Fin 5)) :=
  {1, Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 2 3}

/-- The pairs `(g, x)` with `g x = x`. -/
def F : Finset (Equiv.Perm (Fin 5) × Fin 5) :=
  (G4 ×ˢ Finset.univ).filter (fun p => p.1 p.2 = p.2)

/-- The orbit of `x` under `G4`. -/
def orbit (x : Fin 5) : Finset (Fin 5) :=
  G4.image (fun g => g x)

set_option maxRecDepth 100000 in
theorem G4_subgroup :
    (1 : Equiv.Perm (Fin 5)) ∈ G4 ∧ (∀ a ∈ G4, ∀ b ∈ G4, a * b ∈ G4) ∧ (∀ a ∈ G4, a⁻¹ ∈ G4) := by
  decide

theorem F_card : F.card = 12 := by
  decide

theorem fibres_g :
    (F.filter (fun p => p.1 = 1)).card = 5 ∧
    (F.filter (fun p => p.1 = Equiv.swap 0 1)).card = 3 ∧
    (F.filter (fun p => p.1 = Equiv.swap 2 3)).card = 3 ∧
    (F.filter (fun p => p.1 = Equiv.swap 0 1 * Equiv.swap 2 3)).card = 1 := by
  decide

theorem fibres_x :
    (F.filter (fun p => p.2 = 0)).card = 2 ∧
    (F.filter (fun p => p.2 = 1)).card = 2 ∧
    (F.filter (fun p => p.2 = 2)).card = 2 ∧
    (F.filter (fun p => p.2 = 3)).card = 2 ∧
    (F.filter (fun p => p.2 = 4)).card = 4 := by
  decide

theorem orbits_card : (Finset.univ.image orbit).card = 3 := by
  decide

theorem fibres_orbit :
    ∀ O ∈ Finset.univ.image orbit, (F.filter (fun p => orbit p.2 = O)).card = 4 := by
  decide

theorem G4_card : G4.card = 4 := by
  decide

/-! ### The general fact -/

section General

universe u v

variable (G : Type u) (X : Type v) [Group G] [MulAction G X] [Fintype G] [Fintype X]

omit [Fintype G] [Fintype X] in
/-- For fixed `x`, the pairs `(g, x)` with `g • x = x` are counted by the stabiliser. -/
theorem pairs_at_point (x : X) :
    Nat.card {p : G × X // p.1 • p.2 = p.2 ∧ p.2 = x} = Nat.card (MulAction.stabilizer G x) := by
  refine Nat.card_congr
    { toFun := fun p => ⟨p.val.1, by
        obtain ⟨⟨g, y⟩, h1, h2⟩ := p
        have h2' : y = x := h2
        subst h2'
        exact h1⟩
      invFun := fun g => ⟨(g.val, x), g.property, rfl⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨⟨g, y⟩, h1, h2⟩
    have h2' : y = x := h2
    subst h2'
    rfl
  · intro g
    rfl

/-- Over an orbit `ω`, the pairs `(g, x)` with `g • x = x` and `x ∈ ω` are `|G|` in number. -/
theorem pairs_in_orbit (ω : MulAction.orbitRel.Quotient G X) :
    (∑ x : ω.orbit, Nat.card (MulAction.stabilizer G (x : X))) = Nat.card G := by
  have hk : 0 < Nat.card ω.orbit := by
    have : Nonempty ω.orbit := ω.nonempty_orbit.to_subtype
    exact Nat.card_pos
  have same (x : ω.orbit) : MulAction.orbit G (x : X) = ω.orbit := by
    rw [← MulAction.orbitRel.Quotient.orbit_mk,
      MulAction.orbitRel.Quotient.mem_orbit.mp x.property]
  have term (x : ω.orbit) :
      Nat.card (MulAction.stabilizer G (x : X)) * Nat.card ω.orbit = Nat.card G := by
    have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G (x : X)
    rw [same x] at h
    simp only [Nat.card_eq_fintype_card]
    rw [mul_comm]
    exact h
  have : Nonempty ω.orbit := ω.nonempty_orbit.to_subtype
  obtain ⟨x0⟩ := this
  have const (x : ω.orbit) :
      Nat.card (MulAction.stabilizer G (x : X)) = Nat.card (MulAction.stabilizer G (x0 : X)) :=
    Nat.eq_of_mul_eq_mul_right hk ((term x).trans (term x0).symm)
  simp_rw [const]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, mul_comm]
  exact term x0

theorem pairs_count_in_orbit (ω : MulAction.orbitRel.Quotient G X) :
    Nat.card {p : G × X // p.1 • p.2 = p.2 ∧ p.2 ∈ ω.orbit} = Nat.card G := by
  rw [← pairs_in_orbit G X ω]
  let sort : {p : G × X // p.1 • p.2 = p.2 ∧ p.2 ∈ ω.orbit} ≃
      Σ x : ω.orbit, MulAction.stabilizer G (x : X) :=
    { toFun := fun p => ⟨⟨p.val.2, p.property.2⟩, ⟨p.val.1, p.property.1⟩⟩
      invFun := fun s => ⟨(s.2.val, (s.1 : X)), s.2.property, s.1.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr sort).trans Nat.card_sigma

end General

/-- All claims. -/
theorem certificate.{u, v} :
    -- 1. `G4` is a subgroup, and `F` has `12` elements
    ((1 : Equiv.Perm (Fin 5)) ∈ G4 ∧ (∀ a ∈ G4, ∀ b ∈ G4, a * b ∈ G4) ∧
        (∀ a ∈ G4, a⁻¹ ∈ G4) ∧ F.card = 12) ∧
    -- 2. `(g, x) ↦ g` is not uniform: fibres of sizes `5, 3, 3, 1`
    ((F.filter (fun p => p.1 = 1)).card = 5 ∧
        (F.filter (fun p => p.1 = Equiv.swap 0 1)).card = 3 ∧
        (F.filter (fun p => p.1 = Equiv.swap 2 3)).card = 3 ∧
        (F.filter (fun p => p.1 = Equiv.swap 0 1 * Equiv.swap 2 3)).card = 1 ∧
        ∃ g ∈ G4, ∃ h ∈ G4, (F.filter (fun p => p.1 = g)).card ≠ (F.filter (fun p => p.1 = h)).card) ∧
    -- 3. `(g, x) ↦ x` is not uniform: fibres of sizes `2, 2, 2, 2, 4`
    ((F.filter (fun p => p.2 = 0)).card = 2 ∧
        (F.filter (fun p => p.2 = 1)).card = 2 ∧
        (F.filter (fun p => p.2 = 2)).card = 2 ∧
        (F.filter (fun p => p.2 = 3)).card = 2 ∧
        (F.filter (fun p => p.2 = 4)).card = 4 ∧
        ∃ x : Fin 5, ∃ y : Fin 5, (F.filter (fun p => p.2 = x)).card ≠ (F.filter (fun p => p.2 = y)).card) ∧
    -- 4. `(g, x) ↦ orbit of x` is uniform: three orbits, each fibre of size `4 = |G4|`
    ((Finset.univ.image orbit).card = 3 ∧
        (∀ O ∈ Finset.univ.image orbit, (F.filter (fun p => orbit p.2 = O)).card = 4) ∧
        G4.card = 4) ∧
    -- 5. the general fact, for every finite group acting on a finite type
    (∀ (G : Type u) (X : Type v) [Group G] [MulAction G X] [Fintype G] [Fintype X],
      (∀ x : X, Nat.card {p : G × X // p.1 • p.2 = p.2 ∧ p.2 = x} =
          Nat.card (MulAction.stabilizer G x)) ∧
      (∀ ω : MulAction.orbitRel.Quotient G X,
        Nat.card {p : G × X // p.1 • p.2 = p.2 ∧ p.2 ∈ ω.orbit} = Nat.card G ∧
        ∑ x : ω.orbit, Nat.card (MulAction.stabilizer G (x : X)) = Nat.card G)) := by
  refine ⟨⟨G4_subgroup.1, G4_subgroup.2.1, G4_subgroup.2.2, F_card⟩,
    ⟨fibres_g.1, fibres_g.2.1, fibres_g.2.2.1, fibres_g.2.2.2, ?_⟩,
    ⟨fibres_x.1, fibres_x.2.1, fibres_x.2.2.1, fibres_x.2.2.2.1, fibres_x.2.2.2.2, ?_⟩,
    ⟨orbits_card, fibres_orbit, G4_card⟩, ?_⟩
  · refine ⟨1, by decide, Equiv.swap 0 1, by decide, ?_⟩
    rw [fibres_g.1, fibres_g.2.1]; decide
  · refine ⟨0, 4, ?_⟩
    rw [fibres_x.1, fibres_x.2.2.2.2]; decide
  · intro G X _ _ _ _
    exact ⟨pairs_at_point G X, fun ω => ⟨pairs_count_in_orbit G X ω, pairs_in_orbit G X ω⟩⟩

end Arche.Developments.BurnsideCountingOrbits.Check06
