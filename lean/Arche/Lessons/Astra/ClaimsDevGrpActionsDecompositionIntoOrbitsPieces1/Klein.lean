import Arche.Drills.Items.PiecesOfActions

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevGrpActionsDecompositionIntoOrbitsPieces1.Klein

open Arche.Drills.Items.PiecesOfActions MulAction Subgroup
open scoped Classical

variable {G : Type*} [Group G] {a b c : G}

/-- In an abelian action an element fixes every point or no point in an orbit.
Sum the sizes of the orbits of the types whose stabiliser contains that element. -/
private lemma byType {H : Fin 5 → Subgroup G} (sys : IsSystem H)
    (comm : ∀ x y : G, x * y = y * x) (X : Type*) [MulAction G X] [Finite X] (g : G) :
    fixed X g = ∑ i : Fin 5, if g ∈ H i then orbitsOfType G X (H i) * (H i).index else 0 := by
  obtain ⟨τ, hτ, counts⟩ := exists_type sys X
  have : Finite (Orbits G X) := Quotient.finite _
  let := Fintype.ofFinite (Orbits G X)
  have he (x : X) : g • x = x ↔ g ∈ H (τ (orb G x)) := by
    rw [(conj_iff_eq comm _ _).mp (hτ x), mem_stabilizer_iff]
  simp only [fixed, he]
  rw [card_points (fun ω : Orbits G X => g ∈ H (τ ω)), Finset.sum_filter,
    ← Finset.sum_fiberwise Finset.univ τ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [counts i, Nat.card_eq_fintype_card, Fintype.card_subtype]
  by_cases h : g ∈ H i
  · rw [ite_eq_left h, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun ω hw => ?_
    obtain ⟨x, rfl⟩ := Quotient.exists_rep ω
    have e : τ (orb G x) = i := (Finset.mem_filter.mp hw).2
    rw [e, ite_eq_left h, ← e, (hτ x).index, card_orb]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun ω hw => ?_
    have e : τ ω = i := (Finset.mem_filter.mp hw).2
    simp [e, h]

private lemma sizeUnique {H : Fin 5 → Subgroup G} (sys : IsSystem H)
    (X : Type*) [MulAction G X] {m : ℕ} (i : Fin 5) (unique : ∀ j, (H j).index = m ↔ j = i) :
    orbitsOfType G X (H i) = orbitsOfSize G X m := by
  obtain ⟨τ, hτ, counts⟩ := exists_type sys X
  rw [counts i]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun ω => ?_)
  obtain ⟨x, rfl⟩ := Quotient.exists_rep ω
  rw [card_orb, ← (hτ x).index, unique]

private lemma two (x : G) (hx : x ≠ 1) (hs : x ^ 2 = 1) (y : G) :
    y ∈ zpowers x ↔ y = 1 ∨ y = x := by
  have ho : orderOf x = 2 := orderOf_eq_prime hs hx
  have h : IsOfFinOrder x := orderOf_pos_iff.mp (by omega)
  rw [h.mem_zpowers_iff_mem_range_orderOf, ho]
  rw [show Finset.range 2 = {0, 1} by decide]
  simp

private lemma table (h : IsFour a b c) (X : Type*) [MulAction G X] [Finite X] :
    fixed X (1 : G) = 4 * orbitsOfSize G X 4 + 2 * orbitsOfType G X (zpowers a) +
      2 * orbitsOfType G X (zpowers b) + 2 * orbitsOfType G X (zpowers c) + orbitsOfSize G X 1 ∧
    fixed X a = 2 * orbitsOfType G X (zpowers a) + orbitsOfSize G X 1 ∧
    fixed X b = 2 * orbitsOfType G X (zpowers b) + orbitsOfSize G X 1 ∧
    fixed X c = 2 * orbitsOfType G X (zpowers c) + orbitsOfSize G X 1 := by
  obtain ⟨sys, idx⟩ := four_system h
  have small := sizeUnique sys X (m := 1) 4 (by intro j; rw [idx]; fin_cases j <;> decide)
  have big := sizeUnique sys X (m := 4) 0 (by intro j; rw [idx]; fin_cases j <;> decide)
  change orbitsOfType G X ⊤ = _ at small
  change orbitsOfType G X ⊥ = _ at big
  simp only [byType sys h.comm X, idx, Fin.sum_univ_succ]
  simp [small, big, two a h.ha h.a2, two b h.hb h.b2, two c h.hc h.c2,
    h.ha, h.hb, h.hc, h.hab, h.hac, h.hbc, h.hab.symm, h.hac.symm, h.hbc.symm]
  omega

/-- The V₄ part of m1. The integer differences are taken from X to Y. -/
def claim.{u,v,w} : Prop :=
  ∀ {G : Type u} [Group G] {a b c : G}, IsFour a b c →
    ∀ (X : Type v) (Y : Type w) [MulAction G X] [MulAction G Y] [Finite X] [Finite Y],
    (∀ g : G, fixed X g = fixed Y g) ↔
      ∃ t : ℤ,
        (orbitsOfType G Y (zpowers a) : ℤ) = orbitsOfType G X (zpowers a) - t ∧
        (orbitsOfType G Y (zpowers b) : ℤ) = orbitsOfType G X (zpowers b) - t ∧
        (orbitsOfType G Y (zpowers c) : ℤ) = orbitsOfType G X (zpowers c) - t ∧
        (orbitsOfSize G Y 1 : ℤ) = orbitsOfSize G X 1 + 2*t ∧
        (orbitsOfSize G Y 4 : ℤ) = orbitsOfSize G X 4 + t

theorem certificate : claim := by
  intro G _ a b c h X Y _ _ _ _
  obtain ⟨x₁, xa, xb, xc⟩ := table h X
  obtain ⟨y₁, ya, yb, yc⟩ := table h Y
  constructor
  · intro eq
    have := eq 1
    have := eq a
    have := eq b
    have := eq c
    refine ⟨(orbitsOfSize G Y 4 : ℤ) - orbitsOfSize G X 4, ?_⟩
    omega
  · rintro ⟨t, ha, hb, hc, h₁, h₄⟩ g
    rcases h.all g with rfl | rfl | rfl | rfl <;> omega

end Arche.Lessons.Astra.ClaimsDevGrpActionsDecompositionIntoOrbitsPieces1.Klein
