import Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel1.Shared
import Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel1.Taylor

namespace Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel1.Ball
open Taylor

def horner (a : Ball) (s : ℕ → ℤ) : ℕ → ℕ → Ball
  | 0, _ => int 0
  | n + 1, i => (int (s i)).add ((a.mul (horner a s n (i+1))).shrink (i+1))

private noncomputable def tailSum (x : ℝ) (s : ℕ → ℤ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n + 1, i => s i + x * tailSum x s n (i+1) / (i+1)

variable {a : Ball} {x y : ℝ}

private theorem holds_tail (ha : a.Holds x) (s : ℕ → ℤ) (n i : ℕ) :
    (horner a s n i).Holds (tailSum x s n i) := by
  induction n generalizing i with
  | zero => simp [horner, tailSum, int, Holds]
  | succ n ih =>
    rw [horner, tailSum]
    simpa using (int_ok (s i)).add ((ha.mul (ih (i+1))).div (k := i+1) (by omega))

private theorem tail_eq (x : ℝ) (s : ℕ → ℤ) (c : ℕ → ℚ)
    (hc : ∀ i, c i = (s i : ℚ) / i.factorial) (n i : ℕ) :
    x ^ i / i.factorial * tailSum x s n i =
      ∑ j ∈ Finset.range n, (c (i+j) : ℝ) * x ^ (i+j) := by
  induction n generalizing i with
  | zero => simp [tailSum]
  | succ n ih =>
    rw [tailSum, Finset.sum_range_succ']
    have e : (∑ j ∈ Finset.range n, (c (i+(j+1)) : ℝ) * x ^ (i+(j+1))) =
        x ^ (i+1) / (i+1).factorial * tailSum x s n (i+1) := by
      rw [ih]
      apply Finset.sum_congr rfl
      intro j _
      rw [show i+(j+1) = i+1+j by omega]
    rw [e]
    simp only [Nat.add_zero]
    rw [hc i, Nat.factorial_succ i, pow_succ x i]
    push_cast
    rw [div_mul_eq_div_div]
    ring

private theorem holds_poly (ha : a.Holds x) (s : ℕ → ℤ) (c : ℕ → ℚ)
    (hc : ∀ i, c i = (s i : ℚ) / i.factorial) (n : ℕ) :
    (horner a s n 0).Holds (poly c n x) := by
  have e : tailSum x s n 0 = poly c n x := by
    simpa [poly] using tail_eq x s c hc n 0
  rw [← e]
  exact holds_tail ha _ _ _

def widen (a : Ball) : Ball := ⟨a.m, a.r + 10000⟩

private theorem holds_widen (ha : a.Holds x) (h : |y - x| ≤ 1 / 10^28) :
    a.widen.Holds y := by
  simp only [Holds, widen, Int.cast_add, Int.cast_ofNat]
  rw [show y * S - a.m = (x * S - a.m) + (y-x)*S by ring]
  refine (abs_add_le ..).trans (add_le_add ha ?_)
  rw [abs_mul, abs_of_pos sp]
  grw [h] <;> try exact sp.le
  norm_num [S]

def sinB (a : Ball) : Ball :=
  (horner a (fun i => if i % 2 = 1 then (-1) ^ (i/2) else 0) 64 0).widen

def cosB (a : Ball) : Ball :=
  (horner a (fun i => if i % 2 = 0 then (-1) ^ (i/2) else 0) 64 0).widen

def expB (a : Ball) : Ball := (horner a (fun _ => 1) 40 0).widen

theorem Holds.sin (ha : a.Holds x) (h : |x| ≤ 7) : a.sinB.Holds (Real.sin x) := by
  unfold sinB
  exact holds_widen (holds_poly ha _ sinCoeff (by intro i; simp [sinCoeff]) _) (sin_bound h)

theorem Holds.cos (ha : a.Holds x) (h : |x| ≤ 7) : a.cosB.Holds (Real.cos x) := by
  unfold cosB
  exact holds_widen (holds_poly ha _ cosCoeff (by intro i; simp [cosCoeff]) _) (cos_bound h)

theorem Holds.exp (ha : a.Holds x) (h : |x| ≤ 2) : a.expB.Holds (Real.exp x) := by
  unfold expB
  exact holds_widen (holds_poly ha _ expCoeff (by intro i; simp [expCoeff]) _) (exp_bound h)

end Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel1.Ball
