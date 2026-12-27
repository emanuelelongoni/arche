import Arche.Lessons.Rings.GaussianAxes

namespace Arche.Lessons.Astra.ClaimsDevRingGaussHolesWalkToInfinity1.PrimeTest

/-- For k < n < (k+1)², one gcd checks every possible small factor. -/
private lemma sieve {n k : ℕ} (lo : k < n) (hi : n < (k+1)*(k+1)) (hn : 2 ≤ n) :
    Nat.gcd n k.factorial = 1 ↔ n.Prime := by
  change n.Coprime k.factorial ↔ _
  constructor
  · intro h
    refine Nat.prime_def_le_sqrt.mpr ⟨hn,?_⟩
    intro m ht hs hd
    have le := Nat.minFac_le_of_dvd ht hd
    have lt := (Nat.coprime_factorial_iff (by omega : n ≠ 1)).mp h
    have small := Nat.sqrt_lt.mpr hi
    omega
  · exact fun p => p.coprime_factorial_of_lt lo

/-- The two factorials are closed constants. Numbers above the search
window use the general least-factor test. -/
def rationalPrime (n : ℕ) : Bool :=
  if n < 12 then n == 2 || n == 3 || n == 5 || n == 7 || n == 11
  else if n < 142 then Nat.gcd n (Nat.factorial 11) == 1
  else if n < 20164 then Nat.gcd n (Nat.factorial 141) == 1
  else n.minFac == n

theorem rationalPrime_spec (n : ℕ) : rationalPrime n = true ↔ n.Prime := by
  unfold rationalPrime
  split
  · interval_cases n <;> decide
  split
  · rw [beq_iff_eq]
    exact sieve (by omega) (by omega) (by omega)
  split
  · rw [beq_iff_eq]
    exact sieve (by omega) (by omega) (by omega)
  · rw [beq_iff_eq, Nat.prime_def_minFac, and_iff_right (by omega)]

def test (x y : ℤ) : Bool :=
  let a := x.natAbs
  let b := y.natAbs
  if a == 0 || b == 0 then (a+b) % 4 == 3 && rationalPrime (a+b)
  else rationalPrime (a*a+b*b)

private theorem axis (x y : ℤ) (h : x = 0 ∨ y = 0) :
    Associated ((x.natAbs+y.natAbs : ℕ) : GaussianInt) (⟨x,y⟩ : GaussianInt) := by
  rw [Arche.Gauss.onAxis]
  rcases h with rfl|rfl
  · simp only [Int.natAbs_zero,zero_add,Zsqrtd.mk.injEq]
    rcases Int.natAbs_eq y with e|e <;> tauto
  · simp only [Int.natAbs_zero,add_zero,Zsqrtd.mk.injEq]
    rcases Int.natAbs_eq x with e|e <;> tauto

theorem correct (x y : ℤ) : test x y = true ↔ Prime (⟨x,y⟩ : GaussianInt) := by
  simp only [test,Bool.or_eq_true,beq_iff_eq,Int.natAbs_eq_zero]
  split
  · rename_i h
    rw [Bool.and_eq_true,beq_iff_eq,rationalPrime_spec,← (axis x y h).prime_iff,
      Arche.Gauss.castPrime,and_comm]
  · rename_i h
    rw [rationalPrime_spec, Arche.Gauss.offAxis (z := ⟨x,y⟩) h, Arche.Gauss.normFormula]
    simp [sq]

end Arche.Lessons.Astra.ClaimsDevRingGaussHolesWalkToInfinity1.PrimeTest
