import Arche.Developments.NameForEveryNumber.Claim8
import Arche.Lessons.Approximation.ContinuedFraction

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevNtApproxConvergentsNameForEveryNumber1.Records
open Arche.Lessons.Approximation.ContinuedFraction
open Arche.Developments.NameForEveryNumber

noncomputable def e (α : ℝ) (r : ℤ) := |r * α - round (r * α)|

variable {α : ℝ} (h : Irrational α)
include h

lemma growth (k : ℕ) : q α (k+2) < q α (k+3) := by
  have ha : 1 ≤ a α (k+2) := Int.le_floor.mpr (by push_cast; exact (large h (k+1)).le)
  have hp := (pos h k).2
  have hm := mul_le_mul_of_nonneg_right ha (pos h (k+1)).2.le
  conv_rhs => rw [q]
  linarith

lemma best (k : ℕ) (r s : ℤ) (hr : 1 ≤ r) (hu : r < q α (k+2)) :
    |q α (k+1) * α - p α (k+1)| ≤ |r * α - s| ∧
    (|r * α - s| = |q α (k+1) * α - p α (k+1)| → r = q α (k+1) ∧ s = p α (k+1)) := by
  have hd := det α (k+1)
  have hp := (pos h k).2
  refine Claim8.strong α (q α (k+1)) (p α (k+1)) (q α (k+2)) (p α (k+2)) (by omega) ?_ ?_ r s hr hu
  · rw [← neg_sub, hd, neg_neg]; exact neg_one_pow_eq_or ℤ (k+1)
  · have D := (show (0:ℝ) < q α (k+3) by exact_mod_cast (pos h (k+2)).2).trans (den h (k+1))
      -- use the next rest
    have V := (eq_div_iff D.ne').mp (value h (k+1))
    have R : q α (k+1) * α - p α (k+1) =
        -(t α (k+2)) * (q α (k+2) * α - p α (k+2)) := by linear_combination V
    have hn : (q α (k+2) : ℝ) * α - p α (k+2) ≠ 0 := by
      intro hz
      have z := R
      rw [hz, mul_zero] at z
      have d := congrArg (Int.cast : ℤ → ℝ) hd
      push_cast at d
      have bad : (-1:ℝ)^(k+1) = 0 := by
        linear_combination d + (q α (k+1) : ℝ) * hz - (q α (k+2) : ℝ) * z
      exact (pow_ne_zero _ (by norm_num : (-1:ℝ) ≠ 0)) bad
    rw [R, mul_assoc, ← sq]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (one_pos.trans (large h _))) (sq_pos_of_ne_zero hn)

lemma bracket (r : ℤ) (hr : 1 ≤ r) : ∃ k, q α (k+1) ≤ r ∧ r < q α (k+2) := by
  have bound (n : ℕ) : (n : ℤ) < q α (n+2) := by
    induction n with
    | zero => simpa using (pos h 1).2
    | succ n ih =>
      rw [Int.natCast_succ]
      exact lt_of_le_of_lt (Int.add_one_le_of_lt ih) (growth h n)
  suffices ∀ n : ℕ, r < q α (n+2) → ∃ k, q α (k+1) ≤ r ∧ r < q α (k+2) from
    this r.toNat (by have := bound r.toNat; omega)
  intro n
  induction n with
  | zero => exact fun u => ⟨0, hr, u⟩
  | succ n ih =>
    intro u
    by_cases v : r < q α (n+2)
    · exact ih v
    exact ⟨n+1, le_of_not_gt v, u⟩

theorem certificate :
    (∀ d : ℤ, 1 ≤ d →
      ((∀ r : ℤ, 1 ≤ r → r < d → e α d < e α r) ↔ ∃ k : ℕ, d = q α (k+1))) ∧
    (∀ k : ℕ, 1 ≤ k → round (q α (k+1) * α) = p α (k+1)) := by
  constructor
  · intro d hd
    constructor
    · intro recd
      obtain ⟨k, l, u⟩ := bracket h d hd
      refine ⟨k, l.eq_or_lt.elim Eq.symm fun lt => ?_⟩
      have hp := (pos h k).2
      have b := (best h k d (round (d * α)) hd u).1
      exact False.elim ((recd _ (by omega : 1 ≤ q α (k+1)) lt).not_ge
        ((round_le _ (p α (k+1))).trans b))
    · rintro ⟨k, rfl⟩ r hr lt
      cases k with
      | zero => change r < 1 at lt; omega
      | succ k =>
        obtain ⟨b, eq⟩ := best h (k+1) r (round (r * α)) hr (lt.trans (growth h k))
        exact lt_of_le_of_lt (round_le _ _) (lt_of_le_of_ne b
          (fun he => lt.ne (eq he.symm).1))
  · rintro (_|k) hk
    · omega
    have hp := (pos h (k+1)).2
    obtain ⟨b, eq⟩ := best h (k+1) _ (round (q α (k+2) * α)) (show 1 ≤ q α (k+1+1) from hp) (growth h k)
    exact (eq (le_antisymm (round_le _ _) b)).2

end Arche.Lessons.Astra.ClaimsDevNtApproxConvergentsNameForEveryNumber1.Records
