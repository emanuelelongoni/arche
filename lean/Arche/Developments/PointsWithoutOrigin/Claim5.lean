import Arche.Developments.PointsWithoutOrigin.Claim2

set_option autoImplicit false

namespace Arche.Developments.PointsWithoutOrigin.Claim5

/-!
Certificate for the claim `m5` of `dev.grp.actions.torsor.points-without-origin`, stated in the
section "Maps that respect averages".

An affine space `X` for `V` is Mathlib's `AddTorsor V X`; `v +ᵥ P` is the point `P + v` and `Q -ᵥ P`
is the shift `Q - P`. From the certificate of `m2`:
`average l P O = O + l_1 (P_1 - O) + ... + l_n (P_n - O)`.
-/

open Claim2 (average average_indep)

section
variable (K : Type*) {V W X Y : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]
  [AddCommGroup W] [Module K W] [AddTorsor W Y]

/-- `f` respects all averages: `f(l_1 P_1 + ... + l_n P_n) = l_1 f(P_1) + ... + l_n f(P_n)` for all
finite lists of points and all weights with the sum 1. The average on the left is computed from any
origin `O`, the one on the right from any origin `O'`. -/
def RespectsAverages (f : X → Y) : Prop :=
  ∀ (n : ℕ) (l : Fin n → K) (P : Fin n → X), ∑ i, l i = 1 →
    ∀ (O : X) (O' : Y), f (average l P O) = average l (fun i => f (P i)) O'

end

/-- The claim `m5`. -/
theorem certificate (K V W X Y : Type*) [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]
    [AddCommGroup W] [Module K W] [AddTorsor W Y] (f : X → Y) :
    -- `f` respects all averages iff there is a linear map `L` with `f(P + v) = f(P) + L(v)` for all
    -- `P` and `v`
    (RespectsAverages K f ↔ ∃ L : V →ₗ[K] W, ∀ (P : X) (v : V), f (v +ᵥ P) = L v +ᵥ f P) ∧
    -- then `L(v) = f(O + v) - f(O)` for every point `O`
    (∀ L : V →ₗ[K] W, (∀ (P : X) (v : V), f (v +ᵥ P) = L v +ᵥ f P) →
      ∀ (O : X) (v : V), L v = f (v +ᵥ O) -ᵥ f O) := by
  refine ⟨⟨fun h => ?_, ?_⟩, fun L hL O v => by rw [hL, vadd_vsub]⟩
  · obtain ⟨O⟩ : Nonempty X := inferInstance
    -- `O + (v + w) = (O + v) + (O + w) - O`
    have add : ∀ v w : V, f ((v + w) +ᵥ O) -ᵥ f O = (f (v +ᵥ O) -ᵥ f O) + (f (w +ᵥ O) -ᵥ f O) := by
      intro v w
      have := h 3 ![1, 1, -1] ![v +ᵥ O, w +ᵥ O, O] (by simp [Fin.sum_univ_three]) O (f O)
      simp only [average, Fin.sum_univ_three, Matrix.cons_val, Matrix.cons_val_zero,
        Matrix.cons_val_one, vadd_vsub, vsub_self, smul_zero, add_zero, one_smul] at this
      rw [this, vadd_vsub]
    -- `O + r v = r (O + v) + (1 - r) O`
    have smul : ∀ (r : K) (v : V), f ((r • v) +ᵥ O) -ᵥ f O = r • (f (v +ᵥ O) -ᵥ f O) := by
      intro r v
      have := h 2 ![r, 1 - r] ![v +ᵥ O, O] (by simp [Fin.sum_univ_two]) O (f O)
      simp only [average, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, vadd_vsub, vsub_self, smul_zero, add_zero] at this
      rw [this, vadd_vsub]
    refine ⟨{ toFun := fun v => f (v +ᵥ O) -ᵥ f O, map_add' := add, map_smul' := smul }, ?_⟩
    intro P v
    obtain ⟨u, rfl⟩ := Claim2.exists_shift (V := V) O P
    change f (v +ᵥ (u +ᵥ O)) = (f (v +ᵥ O) -ᵥ f O) +ᵥ f (u +ᵥ O)
    rw [vadd_vadd, ← vsub_vadd (f ((v + u) +ᵥ O)) (f O), add, ← vadd_vadd, vsub_vadd]
  · rintro ⟨L, hL⟩ n l P hl O O'
    rw [average_indep hl _ O' (f O)]
    have hd : ∀ Q : X, f Q -ᵥ f O = L (Q -ᵥ O) := fun Q => by
      conv_lhs => rw [← vsub_vadd Q O, hL, vadd_vsub]
    simp only [average, hL, hd, map_sum, map_smul]

end Arche.Developments.PointsWithoutOrigin.Claim5
