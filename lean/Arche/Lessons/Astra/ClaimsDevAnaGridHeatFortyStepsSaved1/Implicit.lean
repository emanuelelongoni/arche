import Arche.Lessons.Astra.ClaimsDevAnaGridHeatFortyStepsSaved1.Maximum

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevAnaGridHeatFortyStepsSaved1.Implicit
noncomputable section

open Maximum
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def D : ℕ := 100000000000
def B : ℕ := 1000000000000

/-- Each column is one base B digit, in increasing order from the left end. -/
def col (a j : ℕ) := a / B^j % B

def init (n : ℕ) : ℕ := match n with
| 0 => 0
| k+1 => init k + (D / 50 * min k (100-k)) * B^k

/-- Approximate tridiagonal sweep. Correctness is checked independently
by the residual test below, so division here may round down. -/
def sweep (s : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
| 0, _, _, _, _ => 0
| k+1, x, a, b, d =>
  let A := x % B * d + s*a
  let C := s*d
  let E := (1+2*s)*d - s*b
  let r := sweep s k (x/B) A C E
  (A+C*(r%B))/E + B*r

def nextRow (s x : ℕ) := B * sweep s 99 (x/B) 0 0 1

def test (s x y j : ℕ) : Bool :=
  let a := (1+2*s)*col y j
  let b := col x j + s*(col y (j-1) + col y (j+1))
  decide (a ≤ b+110) && decide (b ≤ a+110)

def check (s x y : ℕ) :=
  col y 0 == 0 && col y 100 == 0 && (List.range 99).all (fun i => test s x y (i+1))

def run (s : ℕ) : ℕ → ℕ
| 0 => init 101
| n+1 => nextRow s (run s n)

def good (s : ℕ) : ℕ → Bool
| 0 => true
| n+1 => good s n && check s (run s n) (run s (n+1))

#eval (good 50 20, col (run 50 20) 50)
example : good 50 20 = true := by decide +kernel

end
end Arche.Lessons.Astra.ClaimsDevAnaGridHeatFortyStepsSaved1.Implicit
