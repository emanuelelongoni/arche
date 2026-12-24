import Arche.Developments.PointsWithoutOrigin.Claim2
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

namespace Arche.Developments.PointsWithoutOrigin.Claim3

/-!
Certificate for the claim `m3` of `dev.grp.actions.torsor.points-without-origin`, stated in the
section "The point where the pulls cancel".

An affine space `X` for `V` is Mathlib's `AddTorsor V X`; `v +ᵥ P` is the point `P + v` and `Q -ᵥ P`
is the shift `Q - P`. From the certificate of `m2`:
`average l P O = O + l_1 (P_1 - O) + ... + l_n (P_n - O)`.
The vector `![a, b, c]` is the list with the entries `a`, `b`, `c`.
-/

open Claim2 (average exists_shift shift_eq_self)

/-- The points `P + t (Q - P)` with `t` in `K`: the line through `P` and `Q` if they are different,
and the single point `P` if they are equal. -/
def line (K : Type*) {V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]
    (P Q : X) : Set X := {R | ∃ t : K, R = (t • (Q -ᵥ P)) +ᵥ P}

/-- The claim `m3`. -/
theorem certificate (K V X : Type*) [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X] :
    -- let `P_1, ..., P_n` be points and `l_1, ..., l_n` weights with the sum 1
    (∀ (n : ℕ) (P : Fin n → X) (l : Fin n → K), ∑ i, l i = 1 →
      -- `S(O)`, from any origin `O`, is the only point `S` with
      -- `l_1 (P_1 - S) + ... + l_n (P_n - S) = 0`
      (∀ O S : X, ∑ i, l i • (P i -ᵥ S) = 0 ↔ S = average l P O) ∧
      -- let the points with `i` in `J` have weights with a sum `t` that is not 0
      (∀ (J : Finset (Fin n)) (t : K), t = ∑ i ∈ J, l i → t ≠ 0 →
        -- let `M` be their average with the weights `l_i / t`, from any origin `O'`
        ∀ O' M : X, M = (∑ i ∈ J, (l i / t) • (P i -ᵥ O')) +ᵥ O' →
          -- these weights have the sum 1, and so have `t` and the weights of the other points
          ∑ i ∈ J, l i / t = 1 ∧ t + ∑ i ∈ Jᶜ, l i = 1 ∧
          -- the average of `M`, with the weight `t`, and the other points is the old average
          ∀ O : X, (t • (M -ᵥ O) + ∑ i ∈ Jᶜ, l i • (P i -ᵥ O)) +ᵥ O = average l P O)) ∧
    -- let 2 and 3 be different from 0 in `K`
    ((2 : K) ≠ 0 → (3 : K) ≠ 0 → ∀ A B C G MA MB MC O : X,
      -- let `G` be the average of `A`, `B`, `C` with equal weights,
      G = average ![1 / 3, 1 / 3, (1 / 3 : K)] ![A, B, C] O →
      -- and `MA`, `MB`, `MC` the midpoints of `BC`, `CA`, `AB`
      MA = average ![1 / 2, (1 / 2 : K)] ![B, C] O →
      MB = average ![1 / 2, (1 / 2 : K)] ![C, A] O →
      MC = average ![1 / 2, (1 / 2 : K)] ![A, B] O →
        -- `G = 1/3 A + 2/3 MA`, and `G` is on the three lines from a corner to the midpoint of the
        -- opposite side
        G = average ![1 / 3, (2 / 3 : K)] ![A, MA] O ∧
        G ∈ line K A MA ∧ G ∈ line K B MB ∧ G ∈ line K C MC) := by
  refine ⟨fun n P l hl => ⟨fun O S => ?_, ?_⟩, ?_⟩
  · have key : average l P S = average l P O := Claim2.average_indep hl P S O
    rw [← key]
    unfold average
    rw [eq_comm (a := S), shift_eq_self]
  · rintro J t ht h0 O' M rfl
    have h1 : ∑ i ∈ J, l i / t = 1 := by rw [← Finset.sum_div, ← ht, div_self h0]
    refine ⟨h1, by rw [ht, Finset.sum_add_sum_compl, hl], fun O => ?_⟩
    obtain ⟨c, rfl⟩ := exists_shift (V := V) O O'
    unfold average
    congr 1
    rw [← Finset.sum_add_sum_compl J fun i => l i • (P i -ᵥ O)]
    congr 1
    simp only [vsub_vadd_eq_vsub_sub, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, h1,
      one_smul, vadd_vadd, vadd_vsub, sub_add_cancel, Finset.smul_sum, smul_smul,
      mul_div_cancel₀ _ h0]
  · rintro h2 h3 A B C G MA MB MC O rfl rfl rfl rfl
    obtain ⟨a, rfl⟩ := exists_shift (V := V) O A
    obtain ⟨b, rfl⟩ := exists_shift (V := V) O B
    obtain ⟨c, rfl⟩ := exists_shift (V := V) O C
    refine ⟨?_, ⟨2 / 3, ?_⟩, ⟨2 / 3, ?_⟩, ⟨2 / 3, ?_⟩⟩ <;>
    · simp only [average, Fin.sum_univ_three, Fin.sum_univ_two, Matrix.cons_val,
        Matrix.cons_val_zero, Matrix.cons_val_one, vadd_vsub, vadd_vsub_vadd_cancel_right, vadd_vadd]
      congr 1
      match_scalars <;> grind

end Arche.Developments.PointsWithoutOrigin.Claim3
