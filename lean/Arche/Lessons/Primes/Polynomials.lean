import Mathlib
open Polynomial
namespace Arche.Lessons.Primes.Polynomials

private lemma difference (f : ℤ[X]) (u v : ℤ) :
    u - v ∣ f.eval u - f.eval v := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval_add, eval_add, add_sub_add_comm]
    exact dvd_add hp hq
  | monomial i a =>
    rw [eval_monomial, eval_monomial, ← mul_sub]
    exact ((Commute.all u v).sub_dvd_pow_sub_pow i).mul_left a

/-- nt.primes.no-polynomial.proof -/
theorem failures (f : ℤ[X]) (hf : 0 < f.natDegree) :
    {n : ℕ | ¬ (f.eval (n : ℤ)).natAbs.Prime}.Infinite := by
  intro finite
  obtain ⟨b,hb⟩ := finite.bddAbove
  let a := b+1
  have tail (n : ℕ) (h : a ≤ n) : (f.eval (n : ℤ)).natAbs.Prime := by
    by_contra bad
    have := hb (show n ∈ {m : ℕ | ¬ (f.eval (m : ℤ)).natAbs.Prime} from bad)
    unfold a at h
    omega
  let p := (f.eval (a : ℤ)).natAbs
  have hp : p.Prime := tail a le_rfl
  let t (k : ℕ) := a + k*p
  have step1 (k : ℕ) : (p : ℤ) ∣ f.eval ((t k) : ℤ) := by
    have d : (p : ℤ) ∣ (t k : ℤ) - a := by simp [t]
    have base : (p : ℤ) ∣ f.eval (a : ℤ) := Int.natAbs_dvd_natAbs.mp (by simp [p])
    exact (dvd_sub_left base).mp (d.trans (difference f _ _))
  have step2 (k : ℕ) : f.eval ((t k) : ℤ) = p ∨ f.eval ((t k) : ℤ) = -(p : ℤ) := by
    have e := (Nat.prime_dvd_prime_iff_eq hp (tail (t k) (Nat.le_add_right _ _))).mp
      (by simpa using Int.natAbs_dvd_natAbs.mpr (step1 k))
    omega
  let g := f^2 - C ((p : ℤ)^2)
  have deg : g.natDegree = 2 * f.natDegree := by
    unfold g
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_pow]
    simp [natDegree_pow, hf]
  have nz : g ≠ 0 := by
    intro z
    rw [z, natDegree_zero] at deg
    omega
  have inj : Function.Injective (fun k => (t k : ℤ)) := by
    intro i j h
    exact Nat.eq_of_mul_eq_mul_right hp.pos (Nat.add_left_cancel (Nat.cast_injective h))
  have roots : Set.range (fun k => (t k : ℤ)) ⊆ (↑g.roots.toFinset : Set ℤ) := by
    rintro _ ⟨k,rfl⟩
    simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots nz, IsRoot.def,
      g, eval_sub, eval_pow, eval_C]
    rcases step2 k with h|h <;> rw [h] <;> ring
  exact (Set.infinite_range_of_injective inj) (g.roots.toFinset.finite_toSet.subset roots)

def euler (n : ℕ) := n^2+n+41

set_option maxHeartbeats 800000 in
private lemma trial : ∀ i : Fin 40, ∀ q : Fin 38, q.val.Prime → ¬ q.val ∣ euler i.val := by
  decide +kernel

/-- nt.primes.eg-forty-one -/
theorem fortyOne :
    [0,1,2,3,4,5].map euler = [41,43,47,53,61,71] ∧
    euler 39 = 1601 ∧ euler 39 < 41^2 ∧
    (∀ n ≤ 39, euler n ≤ euler 39 ∧ (euler n).Prime) ∧
    euler 40 = 41*41 ∧ euler 40 = 1681 ∧ ¬(euler 40).Prime ∧
    euler 41 = 41*43 ∧ euler 41 = 1763 ∧ ¬(euler 41).Prime ∧
    (∀ k, 41 ∣ euler (41*k) ∧ (1 ≤ k → 41 < euler (41*k))) := by
  have forty (n : ℕ) (hn : n ≤ 39) : euler n ≤ euler 39 ∧ (euler n).Prime := by
    have le : euler n ≤ euler 39 := by unfold euler; gcongr
    refine ⟨le, ?_⟩
    by_contra bad
    let q := (euler n).minFac
    have prime : q.Prime := Nat.minFac_prime (by unfold euler; omega)
    have sq : q^2 ≤ euler 39 := (Nat.minFac_sq_le_self (by unfold euler; omega) bad).trans le
    have lt : q < 41 := by norm_num [euler] at sq; nlinarith
    have small : q < 38 := by
      by_contra! h
      interval_cases q <;> norm_num at prime
    exact trial ⟨n,by omega⟩ ⟨q,small⟩ prime (Nat.minFac_dvd _)
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, forty, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k
  constructor
  · unfold euler
    exact dvd_add (dvd_add (dvd_pow (dvd_mul_right _ _) (by decide : 2 ≠ 0))
      (dvd_mul_right _ _)) (dvd_refl _)
  · unfold euler
    omega

end Arche.Lessons.Primes.Polynomials

