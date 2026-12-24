import Arche.Lessons.Actions.OrbitCounting

set_option autoImplicit false

namespace Arche.Developments.BurnsideCountingOrbits.Check05
open MulAction Arche.OrbitCounting
open scoped Classical

/-!
Certificate for the check `dev.grp.actions.burnside.counting-orbits.check-05`.

The five sentences of the proof of the orbit-counting theorem, in the order
L1, L2, L3, L4, L5, form a valid chain. For a finite group `G` acting on a finite set `X`,
with `F = Pairs G X` the set of pairs `(g, x)` with `g • x = x`, `Ω` the set of orbits and
`N = Nat.card Ω`:

* line 1: `|F| = ∑_g |Fix g|`;
* line 2: `|F| = ∑_x |G_x|`;
* line 3: from line 2, `|F| = ∑_x |G| / |G·x|` (orbit–stabiliser);
* line 4: from line 3, `|F| = N · |G|`, using that the points of one orbit contribute `|G|`;
* line 5: from line 1 and line 4, `N = (1/|G|) ∑_g |Fix g|`;
* the whole theorem, obtained by chaining the five lines.

This shows that each line follows from the earlier lines in this order. It does not show
that no other order is a proof.
-/

theorem line1 (G X : Type) [Group G] [MulAction G X] [Fintype G] [Fintype X] :
    Nat.card (Pairs G X) = ∑ g : G, Nat.card (fixedBy X g) :=
  rows G X

theorem line2 (G X : Type) [Group G] [MulAction G X] [Fintype G] [Fintype X] :
    Nat.card (Pairs G X) = ∑ x : X, Nat.card (stabilizer G x) :=
  columns G X

theorem line3 (G X : Type) [Group G] [MulAction G X] [Fintype G] [Fintype X]
    (h2 : Nat.card (Pairs G X) = ∑ x : X, Nat.card (stabilizer G x)) :
    (Nat.card (Pairs G X) : ℚ) = ∑ x : X, (Nat.card G : ℚ) / Nat.card (orbit G x) := by
  rw [h2, Nat.cast_sum]
  exact Finset.sum_congr rfl fun x _ => columnSize G X x

theorem orbit_contribution (G X : Type) [Group G] [MulAction G X] [Fintype G] [Fintype X]
    (ω : MulAction.orbitRel.Quotient G X) :
    ∑ x : ω.orbit, (Nat.card G : ℚ) / Nat.card (orbit G (x : X)) = Nat.card G := by
  have h := orbitWeight G X ω
  calc ∑ x : ω.orbit, (Nat.card G : ℚ) / Nat.card (orbit G (x : X))
      = Nat.card G * ∑ x : ω.orbit, (1 : ℚ) / Nat.card (orbit G (x : X)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by rw [← mul_div_assoc, mul_one]
    _ = Nat.card G := by rw [h, mul_one]

theorem line4 (G X : Type) [Group G] [MulAction G X] [Fintype G] [Fintype X]
    (h3 : (Nat.card (Pairs G X) : ℚ) = ∑ x : X, (Nat.card G : ℚ) / Nat.card (orbit G x)) :
    (Nat.card (Pairs G X) : ℚ) =
      Nat.card (MulAction.orbitRel.Quotient G X) * Nat.card G := by
  rw [h3]
  calc ∑ x : X, (Nat.card G : ℚ) / Nat.card (orbit G x)
      = ∑ p : (Σ ω : MulAction.orbitRel.Quotient G X, ω.orbit),
          (Nat.card G : ℚ) / Nat.card (orbit G (p.2 : X)) :=
        Fintype.sum_equiv (selfEquivSigmaOrbits' G X) _ _ (fun _ => rfl)
    _ = ∑ ω : MulAction.orbitRel.Quotient G X, (Nat.card G : ℚ) := by
        rw [Fintype.sum_sigma]
        exact Finset.sum_congr rfl fun ω _ => orbit_contribution G X ω
    _ = Nat.card (MulAction.orbitRel.Quotient G X) * Nat.card G := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]

theorem line5 (G X : Type) [Group G] [MulAction G X] [Fintype G] [Fintype X]
    (h1 : Nat.card (Pairs G X) = ∑ g : G, Nat.card (fixedBy X g))
    (h4 : (Nat.card (Pairs G X) : ℚ) =
      Nat.card (MulAction.orbitRel.Quotient G X) * Nat.card G) :
    (Nat.card (MulAction.orbitRel.Quotient G X) : ℚ) =
      (1 / (Nat.card G : ℚ)) * ∑ g : G, (Nat.card (fixedBy X g) : ℚ) := by
  have hG : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [← Nat.cast_sum, ← h1, h4, one_div, mul_comm _ (Nat.card G : ℚ), ← mul_assoc,
    inv_mul_cancel₀ hG, one_mul]

theorem whole (G X : Type) [Group G] [MulAction G X] [Fintype G] [Fintype X] :
    (Nat.card (MulAction.orbitRel.Quotient G X) : ℚ) =
      (1 / (Nat.card G : ℚ)) * ∑ g : G, (Nat.card (fixedBy X g) : ℚ) :=
  line5 G X (line1 G X) (line4 G X (line3 G X (line2 G X)))

/-- The whole check. -/
theorem certificate :
    (∀ (G X : Type) [Group G] [MulAction G X] [Fintype G] [Fintype X],
      Nat.card (Pairs G X) = ∑ g : G, Nat.card (MulAction.fixedBy X g)) ∧
    (∀ (G X : Type) [Group G] [MulAction G X] [Fintype G] [Fintype X],
      Nat.card (Pairs G X) = ∑ x : X, Nat.card (MulAction.stabilizer G x)) ∧
    (∀ (G X : Type) [Group G] [MulAction G X] [Fintype G] [Fintype X],
      Nat.card (Pairs G X) = ∑ x : X, Nat.card (MulAction.stabilizer G x) →
      (Nat.card (Pairs G X) : ℚ) =
        ∑ x : X, (Nat.card G : ℚ) / Nat.card (MulAction.orbit G x)) ∧
    (∀ (G X : Type) [Group G] [MulAction G X] [Fintype G] [Fintype X],
      (Nat.card (Pairs G X) : ℚ) =
        ∑ x : X, (Nat.card G : ℚ) / Nat.card (MulAction.orbit G x) →
      (Nat.card (Pairs G X) : ℚ) =
        Nat.card (MulAction.orbitRel.Quotient G X) * Nat.card G) ∧
    (∀ (G X : Type) [Group G] [MulAction G X] [Fintype G] [Fintype X]
      (ω : MulAction.orbitRel.Quotient G X),
      ∑ x : ω.orbit, (Nat.card G : ℚ) / Nat.card (MulAction.orbit G (x : X)) = Nat.card G) ∧
    (∀ (G X : Type) [Group G] [MulAction G X] [Fintype G] [Fintype X],
      Nat.card (Pairs G X) = ∑ g : G, Nat.card (MulAction.fixedBy X g) →
      (Nat.card (Pairs G X) : ℚ) =
        Nat.card (MulAction.orbitRel.Quotient G X) * Nat.card G →
      (Nat.card (MulAction.orbitRel.Quotient G X) : ℚ) =
        (1 / (Nat.card G : ℚ)) * ∑ g : G, (Nat.card (MulAction.fixedBy X g) : ℚ)) ∧
    (∀ (G X : Type) [Group G] [MulAction G X] [Fintype G] [Fintype X],
      (Nat.card (MulAction.orbitRel.Quotient G X) : ℚ) =
        (1 / (Nat.card G : ℚ)) * ∑ g : G, (Nat.card (MulAction.fixedBy X g) : ℚ)) :=
  ⟨fun G X _ _ _ _ => line1 G X, fun G X _ _ _ _ => line2 G X,
    fun G X _ _ _ _ h => line3 G X h, fun G X _ _ _ _ h => line4 G X h,
    fun G X _ _ _ _ ω => orbit_contribution G X ω,
    fun G X _ _ _ _ h1 h4 => line5 G X h1 h4, fun G X _ _ _ _ => whole G X⟩

end Arche.Developments.BurnsideCountingOrbits.Check05
