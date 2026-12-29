import Arche.Lessons.Astra.ClaimsDevAnaGridReachNewsTooLate1.Shared
namespace Arche.Lessons.Astra.ClaimsDevAnaGridReachNewsTooLate1.Evolve
open Shared

def stencil (both : Bool) (a b c : ℤ) := if both then 4*b+a-c else 2*(a+b)

def approx (c : ℕ → ℤ) (n : ℕ) (both : Bool) : ℕ → ℤ → ℤ
  | 0 => initial c n
  | s+1 => fun j => stencil both (approx c n both s (j-1))
        (approx c n both s j) (approx c n both s (j+1))

noncomputable def update (both : Bool) (v : ℤ → ℝ) (j : ℤ) :=
  if both then v j - (v (j+1) - v (j-1))/4 else (v j + v (j-1))/2

noncomputable def error (n : ℕ) (both : Bool) (j : ℤ) :=
  |(update both)^[n] (fun i => hump (mesh n i)) j - hump (mesh n j - 1/4)|

end Arche.Lessons.Astra.ClaimsDevAnaGridReachNewsTooLate1.Evolve
