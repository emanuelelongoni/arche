import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false

namespace Arche.Developments.OrbitMapFibres.Check06

/-!
Certificate for the check `dev.grp.actions.orbit-map.fibres-are-cosets.check-06`.

The certificate is about abstract groups, not about the cube itself. It claims:
(a) for every group `G` with `Nat.card G = 24`, every action of `G` on a set `X` and every
`x : X`, `|G · x| * |G_x| = 24`;
(b) for every such `G` acting pretransitively (a single orbit) on `X`, the stabiliser of any
point has order `4` if `|X| = 6`, `3` if `|X| = 8`, `2` if `|X| = 12` and `6` if `|X| = 4`.
-/

/-- Part (a): the orbit-stabiliser count for a group of order 24. -/
theorem orbit_mul_stabilizer {G X : Type} [Group G] [MulAction G X] (hG : Nat.card G = 24)
    (x : X) :
    Nat.card (MulAction.orbit G x) * Nat.card (MulAction.stabilizer G x) = 24 := by
  rw [← Nat.card_prod, Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G x), hG]

/-- With a single orbit, the orbit has as many points as `X`. -/
theorem card_orbit_of_pretransitive {G X : Type} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] (x : X) :
    Nat.card (MulAction.orbit G x) = Nat.card X := by
  rw [MulAction.orbit_eq_univ G x]
  exact Nat.card_univ

/-- Part (b), general form: the stabiliser order is `24 / |X|` when `|X| * n = 24`. -/
theorem stabilizer_card {G X : Type} [Group G] [MulAction G X] [MulAction.IsPretransitive G X]
    (hG : Nat.card G = 24) (x : X) (n m : ℕ) (hX : Nat.card X = n) (h : n * m = 24) :
    Nat.card (MulAction.stabilizer G x) = m := by
  have h1 := orbit_mul_stabilizer hG x
  rw [card_orbit_of_pretransitive, hX] at h1
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at h
    · exact hn
  exact Nat.eq_of_mul_eq_mul_left hn (h1.trans h.symm)

/-- The certificate: part (a) and the four rows of part (b). -/
theorem certificate :
    (∀ (G X : Type) [Group G] [MulAction G X], Nat.card G = 24 → ∀ x : X,
      Nat.card (MulAction.orbit G x) * Nat.card (MulAction.stabilizer G x) = 24) ∧
    (∀ (G X : Type) [Group G] [MulAction G X] [MulAction.IsPretransitive G X],
      Nat.card G = 24 → ∀ x : X,
        (Nat.card X = 6 → Nat.card (MulAction.stabilizer G x) = 4) ∧
        (Nat.card X = 8 → Nat.card (MulAction.stabilizer G x) = 3) ∧
        (Nat.card X = 12 → Nat.card (MulAction.stabilizer G x) = 2) ∧
        (Nat.card X = 4 → Nat.card (MulAction.stabilizer G x) = 6)) := by
  refine ⟨fun G X _ _ hG x => orbit_mul_stabilizer hG x, ?_⟩
  intro G X _ _ _ hG x
  exact ⟨fun h => stabilizer_card hG x 6 4 h (by decide),
    fun h => stabilizer_card hG x 8 3 h (by decide),
    fun h => stabilizer_card hG x 12 2 h (by decide),
    fun h => stabilizer_card hG x 4 6 h (by decide)⟩

end Arche.Developments.OrbitMapFibres.Check06
