import Mathlib

noncomputable section
open Module Module.End Finset ComplexConjugate
open scoped InnerProductSpace

namespace Arche.Lessons.FiniteFourier.Fast

/-- The inverse of the positive primitive root used in the atom. -/
def w (n : ℕ) := (Complex.exp (2 * Real.pi * Complex.I / n))⁻¹

/-- Only indices in the range from zero to n − 1 are read. -/
def dft (n : ℕ) (f : ℕ → ℂ) (k : ℕ) := ∑ j ∈ range n, f j * w n ^ (k*j)

lemma paired (f : ℕ → ℂ) (m : ℕ) :
    ∑ j ∈ range (2*m), f j = ∑ y ∈ range m, (f (2*y) + f (2*y+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, add_assoc]

variable {m : ℕ}

lemma square (_hm : 0 < m) : w (2*m)^2 = w m := by
  unfold w
  rw [inv_pow, ← Complex.exp_natCast_mul]
  push_cast
  congr 2
  field_simp

lemma half (hm : 0 < m) : w (2*m)^m = -1 := by
  have h : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  unfold w
  rw [inv_pow, ← Complex.exp_natCast_mul]
  push_cast
  rw [show (m : ℂ) * (2 * Real.pi * Complex.I / (2*m)) = Real.pi * Complex.I by
    field_simp, Complex.exp_pi_mul_I, inv_neg, inv_one]

lemma periodic (hm : 0 < m) (g : ℕ → ℂ) (k : ℕ) : dft m g (k+m) = dft m g k := by
  have full : w m ^ m = 1 := by
    rw [← square hm, ← pow_mul, mul_comm 2 m, pow_mul, mul_comm m 2, half hm]
    norm_num
  unfold dft
  refine sum_congr rfl fun j _ => ?_
  rw [add_mul, pow_add, pow_mul _ m, full, one_pow, mul_one]

lemma splitSum (hm : 0 < m) (f : ℕ → ℂ) (k : ℕ) :
    dft (2*m) f k = dft m (fun y => f (2*y)) k +
      w (2*m)^k * dft m (fun y => f (2*y+1)) k := by
  unfold dft
  rw [paired, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_add k, mul_one, pow_add, show k*(2*y) = 2*(k*y) by ring, pow_mul, square hm]
  ring

def mults : ℕ → ℕ
  | 0 => 0
  | r+1 => 2 * mults r + 2^r

def adds : ℕ → ℕ
  | 0 => 0
  | r+1 => 2 * adds r + 2^(r+1)

lemma counts (r : ℕ) : mults r = r * 2^(r-1) ∧ adds r = r * 2^r := by
  induction r with
  | zero => simp [mults, adds]
  | succ r ih =>
    rw [mults, adds, ih.1, ih.2, Nat.add_sub_cancel]
    constructor
    · cases r with
      | zero => norm_num
      | succ r => rw [Nat.add_sub_cancel, pow_succ]; ring
    · rw [pow_succ]; ring

/-- ana.finfourier.fast.proof -/
theorem fast (hm : 0 < m) (f : ZMod (2*m) → ℂ) :
    let F : ℕ → ℂ := fun j => f j
    let E := dft m (fun y => F (2*y))
    let O := dft m (fun y => F (2*y+1))
    (∀ k < m, dft (2*m) F k = E k + w (2*m)^k * O k ∧
      dft (2*m) F (k+m) = E k - w (2*m)^k * O k) ∧
    (∀ r, mults r = r * 2^(r-1) ∧ adds r = r * 2^r) := by
  intro F E O
  constructor
  · intro k _
    refine ⟨splitSum hm F k, ?_⟩
    rw [splitSum hm, periodic hm, periodic hm, pow_add, half hm]
    unfold E O
    ring
  · exact counts


end Arche.Lessons.FiniteFourier.Fast
