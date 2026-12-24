import Arche.Lessons.Braids.LinkPolynomial
import Arche.Lessons.Braids.Meridians
import Arche.Lessons.Braids.TwoStrands

/-! # Strands that never meet

Two closed braids are compared as diagrams (`Chain`, the equivalence of diagrams in the certificate of
`top.knots.group`) and by their groups (`Respects`). -/

namespace Arche.Lessons.Braids.SplitLink
open LaurentPolynomial Matrix Burau LinkGroupDef LinkGroup Knots.Diagram Knots.KnotGroup

variable {n m : ℕ}

/-- `P_β` and `P_γ` differ by a sign and a power of `t`. -/
def Same {n m : ℕ} (b : Braid (n + 1)) (c : Braid (m + 1)) : Prop :=
  ∃ k : ℤ, P b = T k * P c ∨ P b = -T k * P c

/-- Two braids whose polynomials differ by more than a sign and a power of `t` have no isomorphism of
their groups that sends each `x_i` to a conjugate of some `x_j`, and for all words for the two braids
the closed braids are not equivalent diagrams. -/
def Different (b : Braid n) (c : Braid m) : Prop :=
  (¬ ∃ f : G b ≃* G c, Respects f) ∧
  ∀ (k l : ℕ) (w : Fin k → Fin (n - 1) × Bool) (w' : Fin l → Fin (m - 1) × Bool)
    (u : Piece k n → ℕ) (u' : Piece l m → ℕ),
    Jones.braid w = b → Jones.braid w' = c → ¬ Chain (closed u w) (closed u' w')

lemma different {b : Braid (n + 1)} {c : Braid (m + 1)} (h : ¬ Same b c) : Different b c := by
  have h1 : ¬ ∃ f : G b ≃* G c, Respects f := fun ⟨f, hf⟩ =>
    h (LinkPolynomial.P_iso b c f fun i => (hf i).imp fun _ => IsConj.symm)
  refine ⟨h1, fun k l w w' u u' hw hw' ch => h1 ?_⟩
  subst hw hw'
  exact Meridians.respects_of_chain ch

/-- The column whose first `k` entries are `1`. -/
noncomputable def step (n k : ℕ) (a : Fin n) : Λ := if a.val < k then 1 else 0

/-- `B(β) f = f` for the products of the generators `σ_j` with `j ≠ k` and their inverses. The
generator `σ_j` of the atom has the number `j - 1` here. -/
lemma B_step {k : ℕ} {b : Braid n}
    (hb : b ∈ Subgroup.closure {g | ∃ j : Fin (n - 1), j.val + 1 ≠ k ∧ g = σ j}) :
    (B n b : Mat n) *ᵥ step n k = step n k := by
  have gen : ∀ j : Fin (n - 1), j.val + 1 ≠ k → mat j *ᵥ step n k = step n k := by
    intro j hj
    have e : step n k (lo j) = step n k (hi j) := by
      simp only [step, lo_val, hi_val]; congr 1; exact propext (by omega)
    funext a
    rw [mat_vec, e]
    split_ifs with h1 h2
    · rw [h1, e]
    · rw [h2]; ring
    · rfl
  induction hb using Subgroup.closure_induction with
  | mem x hx => obtain ⟨j, hj, rfl⟩ := hx; rw [B_σ, gen j hj]
  | one => simp
  | mul a b _ _ ha hb => rw [B_mul, ← mulVec_mulVec, hb, ha]
  | inv a _ ha =>
    conv_lhs => rw [← ha, mulVec_mulVec, ← B_mul, inv_mul_cancel, map_one, Units.val_one,
      one_mulVec]

/-- Part (a). -/
lemma P_zero {k : ℕ} (h1 : 1 ≤ k) (hk : k < m + 1) {b : Braid (m + 1)}
    (hb : b ∈ Subgroup.closure {g | ∃ j : Fin (m + 1 - 1), j.val + 1 ≠ k ∧ g = σ j}) :
    P b = 0 := by
  have N0 : N b *ᵥ step (m + 1) k = 0 := by
    rw [N, sub_mulVec, one_mulVec, B_step hb, sub_self]
  have last : step (m + 1) k (Fin.last m) = 0 := by
    rw [step, ite_eq_right (by rw [Fin.val_last]; omega)]
  -- without the last row and the last column the matrix has the determinant `0`
  have d : ((N b).submatrix (Fin.last m).succAbove (Fin.last m).succAbove).det = 0 := by
    by_contra h
    have := kernel_zero h N0 last
    have := congrFun this 0
    rw [step, ite_eq_left (by rw [Fin.val_zero]; omega)] at this
    exact one_ne_zero this
  have := minors b (Fin.last m) (Fin.last m)
  rw [d] at this
  simpa [← two_mul, pow_mul] using this.symm

/-- The polynomial of the Hopf link is `1 - t`. -/
lemma P_hopf : P (m := 1) (σ (n := 2) 0 ^ 2) = 1 - T 1 := by
  rw [TwoStrands.P_pow, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one,
    sub_eq_add_neg]

/-- `x.grp.braids.split.solution`. -/
theorem split (n k : ℕ) (h1 : 1 ≤ k) (hk : k < n + 1) (b : Braid (n + 1))
    (hb : b ∈ Subgroup.closure {g | ∃ j : Fin (n + 1 - 1), j.val + 1 ≠ k ∧ g = σ j}) :
    -- (a)
    P b = 0 ∧
    -- (b)
    P (m := 1) (σ (n := 2) 0 ^ 2) = 1 - T 1 ∧ Different (σ (n := 2) 0 ^ 2) b := by
  have h := P_zero h1 hk hb
  refine ⟨h, P_hopf, different (n := 1) ?_⟩
  rintro ⟨j, hj⟩
  rw [h, mul_zero, mul_zero, or_self, P_hopf] at hj
  have := congrArg (PolynomialSymmetry.ev (-1)) hj
  rw [map_sub, map_one, PolynomialSymmetry.ev_T, map_zero] at this
  norm_num at this

end Arche.Lessons.Braids.SplitLink
