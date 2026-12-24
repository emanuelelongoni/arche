import Mathlib.Algebra.Torsor.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Module

set_option autoImplicit false

namespace Arche.Developments.PointsWithoutOrigin.Claim2

/-!
Certificate for the claim `m2` of `dev.grp.actions.torsor.points-without-origin`, stated in the
sections "Points and shifts" and "Which sums make sense?".

An affine space `X` for the vector space `V` over `K` is Mathlib's `AddTorsor V X`: a non-empty type
`X` on which `V` acts, with exactly one shift between any two points. Mathlib writes the shift on
the left: `v +ᵥ P` is the point `P + v` of the reading, and `Q -ᵥ P` is the shift `Q - P`.
-/

/-- The point `S(O) = O + l_1 (P_1 - O) + ... + l_n (P_n - O)`, computed from the origin `O`. If the
weights add up to 1, this is the average of the points `P_i` with the weights `l_i`. -/
def average {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X] {n : ℕ}
    (l : Fin n → K) (P : Fin n → X) (O : X) : X :=
  (∑ i, l i • (P i -ᵥ O)) +ᵥ O

section
variable {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X] {n : ℕ}

/-- Every point is some shift away from a given one. -/
theorem exists_shift (O P : X) : ∃ v : V, P = v +ᵥ O := ⟨P -ᵥ O, (vsub_vadd P O).symm⟩

/-- Only the shift 0 leaves a point where it is. -/
theorem shift_eq_self {v : V} {P : X} : v +ᵥ P = P ↔ v = 0 := by
  rw [← vsub_eq_zero_iff_eq, vadd_vsub]

theorem shift_move (l : Fin n → K) (P : Fin n → X) (O : X) (c : V) :
    ∑ i, l i • (P i -ᵥ (c +ᵥ O)) = ∑ i, l i • (P i -ᵥ O) - (∑ i, l i) • c := by
  simp only [vsub_vadd_eq_vsub_sub, smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]

theorem average_move (l : Fin n → K) (P : Fin n → X) (O : X) (c : V) :
    average l P (c +ᵥ O) = ((1 - ∑ i, l i) • c) +ᵥ average l P O := by
  unfold average
  rw [shift_move, vadd_vadd, vadd_vadd]
  congr 1
  module

theorem average_indep {l : Fin n → K} (h : ∑ i, l i = 1) (P : Fin n → X) (O O' : X) :
    average l P O = average l P O' := by
  obtain ⟨c, rfl⟩ := exists_shift (V := V) O' O
  rw [average_move, h, sub_self, zero_smul, zero_vadd]

end

/-- The claim `m2`. -/
theorem certificate (K V X : Type*) [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X] :
    -- the setting: `V` acts, there is a point, and for points `P`, `Q` there is exactly one `v` with
    -- `P + v = Q`, and it is the shift written `Q - P`
    ((∀ P : X, (0 : V) +ᵥ P = P) ∧ (∀ (P : X) (v w : V), w +ᵥ (v +ᵥ P) = (v + w) +ᵥ P) ∧
      Nonempty X ∧ (∀ P Q : X, ∃! v : V, v +ᵥ P = Q) ∧ ∀ P Q : X, (Q -ᵥ P : V) +ᵥ P = Q) ∧
    -- `(R - Q) + (Q - P) = R - P`
    (∀ P Q R : X, (R -ᵥ Q : V) + (Q -ᵥ P) = R -ᵥ P) ∧
    -- let `P_1, ..., P_n` be points and `l_1, ..., l_n` numbers with the sum `s`
    ∀ (n : ℕ) (P : Fin n → X) (l : Fin n → K) (s : K), s = ∑ i, l i →
      -- `S(O + c) = S(O) + (1 - s) c`
      (∀ (O : X) (c : V), average l P (c +ᵥ O) = ((1 - s) • c) +ᵥ average l P O) ∧
      -- if `s = 1`, then `S(O)` is the same for every `O`
      (s = 1 → ∀ O O' : X, average l P O = average l P O') ∧
      -- if `S(O)` is the same for every `O` and there are two different points, then `s = 1`
      ((∀ O O' : X, average l P O = average l P O') → (∃ A B : X, A ≠ B) → s = 1) ∧
      -- if `s = 0`, the shift `l_1 (P_1 - O) + ... + l_n (P_n - O)` is the same for every `O`
      (s = 0 → ∀ O O' : X, ∑ i, l i • (P i -ᵥ O) = ∑ i, l i • (P i -ᵥ O')) ∧
      -- if this shift is the same for every `O` and there are two different points, then `s = 0`
      ((∀ O O' : X, ∑ i, l i • (P i -ᵥ O) = ∑ i, l i • (P i -ᵥ O')) → (∃ A B : X, A ≠ B) →
        s = 0) := by
  refine ⟨⟨zero_vadd V, fun P v w => by rw [vadd_vadd, add_comm], inferInstance, fun P Q =>
    ⟨Q -ᵥ P, vsub_vadd Q P, fun v hv => by rw [← hv, vadd_vsub]⟩, fun P Q => vsub_vadd Q P⟩,
    fun P Q R => vsub_add_vsub_cancel R Q P, ?_⟩
  rintro n P l s rfl
  refine ⟨average_move l P, fun h => average_indep h P, ?_, fun h O O' => ?_, ?_⟩
  · rintro h ⟨A, B, hAB⟩
    have h1 := average_move l P B (A -ᵥ B)
    rw [h _ B, eq_comm, shift_eq_self] at h1
    rcases smul_eq_zero.1 h1 with h2 | h2
    · exact (sub_eq_zero.1 h2).symm
    · exact absurd (vsub_eq_zero_iff_eq.1 h2) hAB
  · obtain ⟨c, rfl⟩ := exists_shift (V := V) O' O
    rw [shift_move, h, zero_smul, sub_zero]
  · rintro h ⟨A, B, hAB⟩
    have h1 := shift_move l P B (A -ᵥ B)
    rw [h _ B, eq_comm, sub_eq_self] at h1
    exact (smul_eq_zero.1 h1).resolve_right fun h2 => hAB (vsub_eq_zero_iff_eq.1 h2)

end Arche.Developments.PointsWithoutOrigin.Claim2
