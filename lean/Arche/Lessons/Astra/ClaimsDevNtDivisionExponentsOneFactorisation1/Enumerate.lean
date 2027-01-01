import Arche.Lessons.Astra.ClaimsDevNtDivisionExponentsOneFactorisation1.Shared

namespace Arche.Lessons.Astra.ClaimsDevNtDivisionExponentsOneFactorisation1.Enumerate
open Shared

/-- Possible smaller sides of a proper split in W(m). -/
def trials (m n : ℕ) : List ℕ :=
  (List.range (n.sqrt + 1)).filter fun d =>
    1 < d && d % m == 1 % m && n % d == 0 && 1 < n/d && (n/d) % m == 1 % m

/-- Generate lists in nondecreasing order. Each recursive step at least
halves n. Only the inclusion of every actual product is needed below. -/
def ways (m : ℕ) : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => []
  | fuel + 1, n, lo =>
    if n == 1 then [[]] else
    match trials m n with
    | [] => [[n]]
    | d :: ds => (d :: ds).flatMap fun a =>
      if lo ≤ a && (trials m a).isEmpty then
        (ways m fuel (n/a) a).map (a :: ·)
      else []

def check (m n : ℕ) : Bool :=
  ((List.range n).all fun x => x == 0 || x % m != 1 % m || (ways m 13 x 2).length ≤ 1) &&
  (ways m 13 n 2).length ≤ 2

def casesList : List (ℕ × ℕ) :=
  [(3,100),(4,441),(5,336),(6,3025),(7,792),(8,1089)]

set_option maxHeartbeats 4000000 in
theorem checked : casesList.all (fun p => check p.1 p.2 && p.2 < 2^13) = true := by
  decide +kernel

end Arche.Lessons.Astra.ClaimsDevNtDivisionExponentsOneFactorisation1.Enumerate
