import Mathlib
set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevAnaGridHeatFortyStepsSaved1.Explicit

def pack (B : ℤ) : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | n + 1, f => f 0 + B * pack B n (fun j => f (j+1))

def init (M j : ℕ) : ℤ := M - |2*(j : ℤ) - M|

def result (M n p : ℕ) (a b : ℤ) : ℤ :=
  let H := M * (2*a+b)^n
  let B := 2*H+1
  let raw := (a*(1+B^2)-b*B)^n * B^p * pack B M (init M)
  ((raw + pack B M (fun _ => H)) % (B^M+1) / B^(M/2)) % B - H

set_option maxRecDepth 8192 in
example : (85*10^28:ℤ)*(100*49^1960) < result 100 1960 40 25 1 := by decide +kernel
