import Init

namespace Arche.Lessons.Astra.ClaimsDevProbWalksCombLastMeeting1.Shared
noncomputable section

/- The arithmetic for both tables. One base-2^80 digit per live site.
The unit is 2^39. A step at the left endpoint retains a fraction r/Q
of the downward half. Zero gives killing and positive values will
evaluate the generating polynomial for the count of avenue steps. -/

def Q : Nat := 100000000000000
def base : Nat := 1208925819614629174706176
def unit : Nat := 549755813888
def scale : Nat := 18446744073709551616
def ones (l : Nat) := ((1 <<< (l * 80)) - 1) / (base - 1)
def mask (l : Nat) := ones l * 1099511627775

def next (l r p : Nat) : Nat :=
  Nat.land (Nat.shiftRight (Nat.add (Nat.add (Nat.shiftLeft p 80) (Nat.shiftRight p 80))
    (Nat.div (Nat.mul (Nat.mod p base) r) Q)) 1) (mask l)

/-- Multiply each lane a by the i-th place of floor(a/2^14). -/
def part (l p i : Nat) : Nat :=
  Nat.shiftLeft (Nat.land p (Nat.mul (Nat.land (Nat.shiftRight p (Nat.add i 14)) (ones l))
    1099511627775)) i

local infixl:65 " +ₙ " => Nat.add

/-- Add a·(1+floor(a/2^14)) at every site. Unrolled to keep kernel
reduction small. The proof uses the sum over all 26 bit positions. -/
def score (l p : Nat) : Nat :=
  p +ₙ (0 +ₙ part l p 0 +ₙ part l p 1 +ₙ part l p 2 +ₙ part l p 3 +ₙ part l p 4 +ₙ
    part l p 5 +ₙ part l p 6 +ₙ part l p 7 +ₙ part l p 8 +ₙ part l p 9 +ₙ
    part l p 10 +ₙ part l p 11 +ₙ part l p 12 +ₙ part l p 13 +ₙ part l p 14 +ₙ
    part l p 15 +ₙ part l p 16 +ₙ part l p 17 +ₙ part l p 18 +ₙ part l p 19 +ₙ
    part l p 20 +ₙ part l p 21 +ₙ part l p 22 +ₙ part l p 23 +ₙ part l p 24 +ₙ
    part l p 25)

def run (l r : Nat) : Nat → Nat → Nat → Nat
  | 0, _, s => s
  | n+1, p, s => run l r n (next l r p) (Nat.add s (score l p))

def start (j : Nat) : Nat := unit <<< (j*80)
def table (l r j n : Nat) : Nat := run l r n (start j) 0
def digit (p i : Nat) : Nat := (p >>> (i*80)) % base

def bill (s : Nat) (d : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => bill s d i + digit s i / d i

/-- The extra site is a guard. A nonzero value there, even a unit
too small to square exactly, makes the first field nonzero. -/
def readout (l s : Nat) (d e : Nat → Nat) : Nat × Nat × Nat :=
  (s >>> ((l-1)*80), bill s d l, bill s e l)

def one (_ : Nat) : Nat := 1
def invHeight (i : Nat) := i+1
def side (i : Nat) := if i = 0 then 1 else 2
def tooth (i : Nat) := if i = 0 then 1 else 2*i

def killed (h : Nat) := readout 304 (table 304 0 (h-1) (h*h+1)) one invHeight
def sample (r n : Nat) := readout 600 (table 600 r 0 (n+1)) side tooth

end
end Arche.Lessons.Astra.ClaimsDevProbWalksCombLastMeeting1.Shared
