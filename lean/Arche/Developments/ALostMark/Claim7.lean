import Mathlib.Algebra.Field.ZMod

set_option autoImplicit false

namespace Arche.Developments.ALostMark.Claim7

/-!
Certificate for the claim `m7` of `dev.ring.cancel.power-additive.a-lost-mark`, stated in the problem
"Turning instead of calculating".
-/

/-- The set `S` of hours turned by `d` hours. -/
def turn {m : ℕ} (S : Finset (ZMod m)) (d : ZMod m) : Finset (ZMod m) := S.image (· + d)

/-- The claim `m7`. The translates of `S` are the sets `turn S d`. That they are different for
different `d` is the second part, and that there are `p` of them the third. -/
theorem certificate :
    (∀ (p k : ℕ) [Fact p.Prime] (S : Finset (ZMod p)), S.card = k → 0 < k → k < p →
      (∀ d, turn S d = S → d = 0) ∧ Function.Injective (turn S) ∧
      (Finset.univ.image (turn S)).card = p) ∧
    (Finset.univ.image (turn ({0, 2} : Finset (ZMod 4)))).card = 2 ∧
    (Finset.univ.image (turn ({0, 1} : Finset (ZMod 4)))).card = 4 := by
  refine ⟨fun p k _ S hS h0 hk => ?_, by decide, by decide⟩
  -- the sum of the hours in `S` grows by `k * d`
  have fix (d : ZMod p) (h : turn S d = S) : d = 0 := by
    have e : ∑ x ∈ turn S d, x = ∑ x ∈ S, x + k * d := by
      rw [turn, Finset.sum_image fun x _ y _ h => add_right_cancel h, Finset.sum_add_distrib,
        Finset.sum_const, hS, nsmul_eq_mul]
    rw [h, left_eq_add, mul_eq_zero, ZMod.natCast_eq_zero_iff] at e
    exact e.resolve_left fun hd => absurd (Nat.le_of_dvd h0 hd) (by omega)
  have inj : Function.Injective (turn S) := by
    intro c d h
    refine sub_eq_zero.mp (fix (c - d) ?_)
    have h1 := congrArg (Finset.image (· + -d)) h
    simpa [turn, Finset.image_image, Function.comp_def, add_assoc, sub_eq_add_neg] using h1
  exact ⟨fix, inj, by rw [Finset.card_image_of_injective _ inj, Finset.card_univ, ZMod.card]⟩

end Arche.Developments.ALostMark.Claim7
