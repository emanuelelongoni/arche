import Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel1.Approx
import Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel1.Enclose

namespace Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel1.Check
open Ball

def memo {α : Type} (f : ℕ → α) : ℕ → α
  | 0 => f 0
  | k+1 => f (k+1)

@[simp] lemma memo_eq {α : Type} (f : ℕ → α) (k : ℕ) : memo f k = f k := by cases k <;> rfl

def cosine (N k : ℕ) := memo (fun d => memo (fun t => (angle d t).cosB) k) N
def sine (N k : ℕ) := memo (fun d => memo (fun t => (angle d t).sinB) k) N

def coef (N j : ℕ) : Ball :=
  (Ball.sum (fun l => ((angle N l).add piB.neg).mag.mul
    (cosine N (j*l%N))) N).shrink N

def val (n k D : ℕ) : Ball :=
  (coef (2*n+1) 0).add ((int 2).mul (Ball.sum (fun l =>
    (coef (2*n+1) (l+1)).mul (cosine D ((l+1)*k%D))) n))

def slopeB (n k D : ℕ) : Ball :=
  (int 1).add (((int 2).mul (Ball.sum (fun l =>
    ((coef (2*n+1) (l+1)).mul (nat (l+1))).mul (sine D ((l+1)*k%D))) n)).neg)

def remB (n : ℕ) : Ball :=
  Ball.sum (fun l => (coef (2*n+1) (l+1)).mag.mul ((nat (l+1)).mul (nat (l+1)))) n

def err (n k D : ℕ) : Ball :=
  ((val n k D).add (piB.add (angle D k).neg).neg).mag

def bound (n p d : ℕ) : Ball :=
  let k := 2*p+1
  let D := 4*d
  let r := piB.shrink (2*d : ℕ)
  ((err n k D).add ((slopeB n k D).mag.mul r)).add ((remB n).mul (r.mul r))

def ok (n : ℕ) (u : ℤ) (p d : ℕ) : Bool :=
  let b := bound n p d
  decide (b.m + b.r < u)

end Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel1.Check

