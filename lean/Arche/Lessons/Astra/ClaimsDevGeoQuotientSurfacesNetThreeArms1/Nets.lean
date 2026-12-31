import Arche.Lessons.RootSystems.McKay

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevGeoQuotientSurfacesNetThreeArms1.Nets

open Arche.Lessons.RootSystems.Dynkin
open Arche.Lessons.RootSystems.Extended
open Arche.Lessons.RootSystems.McKay (order_eq)

def Balanced (g : Ext) (w : g.V → ℕ) : Prop :=
  (∀ i, 0 < w i) ∧ ∀ i, 2 * w i = ∑ j, g.m i j * w j

/-- The null form forces proportionality. A knot with weight one then fixes the
scale of any positive integral solution to a positive integer. -/
private lemma least (g : Ext) : Balanced g g.δ ∧ ∀ w, Balanced g w → ∀ i, g.δ i ≤ w i := by
  refine ⟨⟨g.δ_pos, g.balance⟩, ?_⟩
  rintro w ⟨pos, bal⟩ i
  have pos' (j : g.V) : (0 : ℝ) < w j := by exact_mod_cast pos j
  have bal' (j : g.V) : 2 * (w j : ℝ) = ∑ k, (g.m j k : ℝ) * w k := by
    exact_mod_cast bal j
  obtain ⟨c, hc⟩ := (form g.symm g.conn pos' bal' (fun j => (g.δ j : ℝ))).2 (Q_ext g)
  obtain ⟨k, hk⟩ := g.exists_one
  have unit := hc k
  rw [hk, Nat.cast_one] at unit
  have eq : w k * g.δ i = w i := by
    have e : (w k : ℝ) * g.δ i = w i := by
      rw [hc i, mul_left_comm, ← mul_assoc, ← unit, one_mul]
    exact_mod_cast e
  exact (Nat.le_mul_of_pos_left _ (pos k)).trans_eq eq

def pair (g : Ext) : ℕ × ℕ := (Fintype.card g.V, ∑ i, g.δ i ^ 2)

/-- A k is the ring with k+2 knots. D 0 is the cross, and D (k+1) the long forks.
The three stars in order have 2,2,2 and 1,3,3 and 1,2,5 knots outside the centre. -/
private def expected : Ext → ℕ × ℕ
  | .A k => (k+2, k+2)
  | .D k => (k+5, 4*(k+4)-8)
  | .E6 => (7, 24)
  | .E7 => (8, 48)
  | .E8 => (9, 120)

private lemma values (g : Ext) : pair g = expected g := by
  rw [pair, order_eq]
  cases g with
  | A k => change (Fintype.card (Fin (k+2)), k+2) = (k+2, k+2); simp
  | D k =>
    change (Fintype.card (Fin (k+1) ⊕ (Fin 2 ⊕ Fin 2)), 4 * (k+4-2)) = (k+5, 4*(k+4)-8)
    simp
    omega
  | E6 | E7 | E8 => decide +kernel

/-- The five rows of m6 and injectivity on the complete list. -/
theorem certificate :
    (∀ g : Ext, Balanced g g.δ ∧ ∀ w, Balanced g w → ∀ i, g.δ i ≤ w i) ∧
    (∀ k, pair (.A k) = (k+2, k+2)) ∧
    (∀ k, pair (.D k) = (k+5, 4*(k+4)-8)) ∧
    pair .E6 = (7, 24) ∧ pair .E7 = (8, 48) ∧ pair .E8 = (9, 120) ∧
    Function.Injective pair := by
  refine ⟨least, fun k => values (.A k), fun k => values (.D k), values .E6, values .E7,
    values .E8, ?_⟩
  intro g h he
  rw [values, values] at he
  cases g <;> cases h <;> simp only [expected, Prod.mk.injEq] at he <;>
    first | rfl | omega | (congr 1; omega)

end Arche.Lessons.Astra.ClaimsDevGeoQuotientSurfacesNetThreeArms1.Nets
