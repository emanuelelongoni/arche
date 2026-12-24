import Mathlib
import Arche.Lessons.ArithmeticFunctions.DivisorFunctions

namespace Arche.Lessons.ArithmeticFunctions.Cubes
open Finset ArithmeticFunction
open scoped ArithmeticFunction
open Arche.Lessons.ArithmeticFunctions.Multiplicative

open Arche.Lessons.ArithmeticFunctions.DivisorFunctions

def power (f : ArithmeticFunction ℕ) (k : ℕ) (hk : k ≠ 0) : ArithmeticFunction ℕ :=
  ⟨fun n => f n ^ k, by simp [hk]⟩

lemma pm {f : ArithmeticFunction ℕ} (h : f.IsMultiplicative) (k : ℕ) (hk : k ≠ 0) :
    (power f k hk).IsMultiplicative :=
  ⟨by simp [power,h.1], fun {_ _} hc => by simp [power,h.2 hc,mul_pow]⟩

def L := power (tau*zeta) 2 (by decide)
def U := power tau 3 (by decide) * zeta

lemma both : L.IsMultiplicative ∧ U.IsMultiplicative :=
  ⟨pm (convolution tauMult isMultiplicative_zeta) _ _,
    convolution (pm tauMult _ _) isMultiplicative_zeta⟩

lemma leftVal (n : ℕ) : L n = (∑ d ∈ n.divisors, tau d)^2 := by
  change (tau*zeta) n ^ 2 = _
  rw [mul_zeta_apply]

lemma rightVal (n : ℕ) : U n = ∑ d ∈ n.divisors, tau d ^ 3 := by
  unfold U
  rw [mul_zeta_apply]
  rfl

lemma telescope (m : ℕ) :
    (∑ i ∈ range m, (i+1))^2 = ∑ i ∈ range m, (i+1)^3 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have t := sum_range_id_mul_two (m+1)
    rw [sum_range_succ', Nat.add_sub_cancel, add_zero] at t
    rw [sum_range_succ, sum_range_succ, ← ih]
    nlinarith [congrArg (fun x : ℕ => x * (m+1)) t]

lemma samePower (p : ℕ) (hp : p.Prime) (k : ℕ) (_ : 0 < k) : L (p^k) = U (p^k) := by
  rw [leftVal, rightVal, Nat.divisors_prime_pow hp, sum_map, sum_map]
  simpa only [Function.Embedding.coeFn_mk, fun j => (powers hp j).1] using
    (show (∑ i ∈ range (k+1), tau (p^i))^2 = ∑ i ∈ range (k+1), tau (p^i)^3 by
      simp only [fun j => (powers hp j).1]
      exact telescope _)

/-- nt.functions.cubes.proof, equality from agreement on prime powers. -/
theorem cubes (n : ℕ) : (∑ d ∈ n.divisors, tau d)^2 = ∑ d ∈ n.divisors, tau d^3 := by
  rw [← leftVal, ← rightVal, agree both.1 both.2 samePower]

def ds : List ℕ := [1,2,3,4,6,12]
def row {A : Type} [AddCommMonoid A] (f : ℕ → A) (l : List A) (s : A) :=
  ds.map f = l ∧ ∑ d ∈ Nat.divisors 12, f d = s

set_option maxHeartbeats 800000 in
/-- nt.functions.eg-twelve, five rows and all the computations. -/
theorem twelve :
    Nat.divisors 12 = ds.toFinset ∧
    row moebius [1,-1,-1,0,1,0] 0 ∧ row Nat.totient [1,1,2,2,2,4] 12 ∧
    row liouville [1,-1,-1,1,1,-1] 0 ∧ row tau [1,2,2,3,4,6] 18 ∧
    row (fun d => tau d ^ 3) [1,8,8,27,64,216] 324 ∧
    12 > 1 ∧ ds.map (fun d => moebius d * ((12/d : ℕ) : ℤ)) = [12,-6,-4,0,2,0] ∧
    (∑ d ∈ Nat.divisors 12, moebius d * ((12/d : ℕ) : ℤ)) = (Nat.totient 12 : ℤ) ∧
    ¬IsSquare (12 : ℕ) ∧ IsSquare (4 : ℕ) ∧
    Nat.divisors 4 = {1,2,4} ∧
    [1,2,4].map liouville = [1,-1,1] ∧ (∑ d ∈ Nat.divisors 4, liouville d) = 1 ∧
    18^2 = (324 : ℕ) ∧ DivisorFunctions.sigma 12 = 28 ∧ DivisorFunctions.sigma 4 = 7 ∧ DivisorFunctions.sigma 3 = 4 ∧
    DivisorFunctions.sigma 12 = DivisorFunctions.sigma 4 * DivisorFunctions.sigma 3 := by
  unfold row
  repeat' apply And.intro
  all_goals decide +kernel

end Arche.Lessons.ArithmeticFunctions.Cubes
