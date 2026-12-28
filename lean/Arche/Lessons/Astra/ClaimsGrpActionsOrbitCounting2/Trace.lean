import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.RepresentationTheory.Character
import Mathlib.Tactic

noncomputable section
namespace Arche.Lessons.Astra.ClaimsGrpActionsOrbitCounting2.Trace
open MulAction
open scoped Classical

variable (G : Type*) [Group G] [Fintype G]

/-- Every complex linear action, with the fixed space described pointwise. -/
theorem fixed_vectors {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) :
    (∀ v, v ∈ Representation.invariants ρ ↔ ∀ g, ρ g v = v) ∧
    (∑ g, LinearMap.trace ℂ V (ρ g)) / (Nat.card G : ℂ) =
      (Module.finrank ℂ (Representation.invariants ρ) : ℂ) := by
  have h : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  refine ⟨fun _ => Iff.rfl, ?_⟩
  let : Invertible (Nat.card G : ℂ) := invertibleOfNonzero h
  rw [div_eq_mul_inv, mul_comm]
  exact ρ.card_inv_mul_sum_char_eq_finrank

variable (X : Type*) [Fintype X] [MulAction G X]

/-- Column x has its sole 1 in row g • x. -/
def permMatrix (g : G) : Matrix X X ℚ :=
  Matrix.of fun y x => if g • x = y then 1 else 0

def P : Matrix X X ℚ := (Nat.card G : ℚ)⁻¹ • ∑ g, permMatrix G X g

theorem diagonal :
    (∀ g : G, (permMatrix G X g).trace = Nat.card (fixedBy X g)) ∧
    (∀ x : X, P G X x x = 1 / (Nat.card (orbit G x) : ℚ)) ∧
    (P G X).trace = (∑ g : G, (Nat.card (fixedBy X g) : ℚ)) / Nat.card G := by
  have htr (g : G) : (permMatrix G X g).trace = Nat.card (fixedBy X g) := by
    simp only [Matrix.trace, Matrix.diag_apply, permMatrix, Matrix.of_apply]
    rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  refine ⟨htr, ?_, ?_⟩
  · intro x
    have hg : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have h : (∑ g : G, permMatrix G X g x x) = (Nat.card (stabilizer G x) : ℚ) := by
      simp only [permMatrix, Matrix.of_apply]
      rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
      rfl
    have ho : Nonempty (orbit G x) := ⟨⟨x, mem_orbit_self x⟩⟩
    have hc : (Nat.card (stabilizer G x) : ℚ) = Nat.card G / (Nat.card (orbit G x) : ℚ) := by
      apply (eq_div_iff (Nat.cast_ne_zero.mpr Nat.card_pos.ne')).mpr
      rw [mul_comm, ← Nat.cast_mul]
      simp only [Nat.card_eq_fintype_card, card_orbit_mul_card_stabilizer_eq_card_group]
    rw [P, Matrix.smul_apply, Matrix.sum_apply, h, smul_eq_mul, mul_comm,
      ← div_eq_mul_inv, hc, div_right_comm, div_self hg]
  · rw [P, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul, mul_comm, div_eq_mul_inv]
    simp_rw [htr]

def onOrbit (w : X → ℚ) (hw : ∀ (g : G) (x : X), w (g • x) = w x) :
    orbitRel.Quotient G X → ℚ :=
  Quotient.lift w fun x y h => by
    obtain ⟨g, rfl⟩ := orbitRel_apply.mp h
    exact hw g y

theorem weights (w : X → ℚ) (hw : ∀ (g : G) (x : X), w (g • x) = w x) :
    (∀ x : X, onOrbit G X w hw (Quotient.mk'' x) = w x) ∧
    (∑ g : G, ∑ x : fixedBy X g, w x) / (Fintype.card G : ℚ) =
      ∑ O : orbitRel.Quotient G X, onOrbit G X w hw O := by
  refine ⟨fun _ => rfl, ?_⟩
  have he : (∑ y : Σ g : G, fixedBy X g, w y.2) =
      ∑ z : orbitRel.Quotient G X × G, onOrbit G X w hw z.1 :=
    Fintype.sum_equiv (sigmaFixedByEquivOrbitsProdGroup G X) _ _ fun _ => rfl
  rw [Fintype.sum_sigma, Fintype.sum_prod_type] at he
  rw [he]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  exact mul_div_cancel_left₀ _ (by positivity)

end Arche.Lessons.Astra.ClaimsGrpActionsOrbitCounting2.Trace

