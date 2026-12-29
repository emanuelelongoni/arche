import Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel1.Check
import Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel1.Approx
import Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel1.Enclose
import Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel1.Slope

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel1.Grid
open Ball Slope Real

def sample (n i : ℕ) := (angle (N n) i).sinB.expB

def tangent (n i : ℕ) := (sample n i).mul (angle (N n) i).cosB

def weight (n r : ℕ) :=
  ((int (-2)).shrink (N n)).mul (Ball.sum (fun j =>
    (nat (j+1)).mul (Check.sine (N n) ((j+1)*r % N n))) n)

def spectral (n i : ℕ) :=
  ((Ball.sum (fun l => (sample n l).mul (Check.memo (weight n) ((i+N n-l)%N n))) (N n)).add (tangent n i).neg).mag

def width (n : ℕ) := (int 2).mul (angle (N n) 1)

def centered (n i : ℕ) :=
  (((sample n (i+1)).add (sample n (if i = 0 then N n-1 else i-1)).neg).add
    ((width n).mul (tangent n i)).neg).mag

def threshold (n : ℕ) (k : ℤ) := (width n).mul ⟨k,0⟩

def test (n i : ℕ) (cl ch wl wh : ℤ) : Bool :=
  let c := centered n i
  let s := spectral n i
  let l := threshold n cl
  let u := threshold n ch
  decide ((cl = 0 ∨ l.m + l.r < c.m - c.r) ∧ c.m + c.r < u.m - u.r ∧
    (wl = 0 ∨ wl < s.m - s.r) ∧ s.m + s.r < wh)

end Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel1.Grid
