import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Symmetric

set_option autoImplicit false

namespace Arche.Developments.RowAndColumn.Claim2

/-!
Certificate for the claim `m2` of `dev.lin.spectral.normal.row-and-column`, stated in the section
"A row as long as its column".
-/

/-- The quarter turn `(x, y) ↦ (-y, x)` of the plane with its usual inner product. -/
noncomputable def quarterTurn : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := !₂[-v 1, v 0]
  map_add' v w := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c v := by ext i; fin_cases i <;> simp

/-- The proof of the page: put `v + S v` in the place of `v`. -/
theorem eq_zero {K V : Type*} [RCLike K] [NormedAddCommGroup V] [InnerProductSpace K V]
    (S : V →ₗ[K] V) (hS : ∀ v w, inner K (S v) w = inner K v (S w))
    (h : ∀ v, inner K (S v) v = 0) : S = 0 := by
  ext v
  have h1 := h (v + S v)
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, h v, h (S v), hS (S v) v,
    zero_add, add_zero, ← two_mul] at h1
  exact inner_self_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left two_ne_zero)

/-- The claim `m2`. -/
theorem certificate :
    -- a self-adjoint operator, on a real or complex space of any dimension
    (∀ (K V : Type*) [RCLike K] [NormedAddCommGroup V] [InnerProductSpace K V] (S : V →ₗ[K] V),
      (∀ v w, inner K (S v) w = inner K v (S w)) → (∀ v, inner K (S v) v = 0) → S = 0) ∧
    -- the quarter turn
    ((∀ v, quarterTurn v = !₂[-v 1, v 0]) ∧ (∀ v, inner ℝ (quarterTurn v) v = 0) ∧
      quarterTurn ≠ 0) := by
  refine ⟨fun K V _ _ _ S => eq_zero S, fun v => rfl, fun v => ?_, fun h => ?_⟩
  · simp [quarterTurn, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  · have h1 := congrArg (fun f => f !₂[1, 0] 1) h
    simp [quarterTurn] at h1

end Arche.Developments.RowAndColumn.Claim2
