import Mathlib
import Arche.Lessons.SecondProofs.Rearrangement

set_option autoImplicit false
namespace Arche.Lessons.Astra.NtProgressions2.Arrange
noncomputable section

open Filter Finset Nat
open scoped Topology Classical
open Arche.Lessons.SecondProofs.Rearrangement

/-- Starting with the primes in increasing order makes each pick in
the rearrangement the least unused prime of its sign class. -/
def increasing : ℕ ≃ Nat.Primes where
  toFun n := ⟨nth Nat.Prime n, prime_nth_prime n⟩
  invFun p := count Nat.Prime p
  left_inv n := count_nth_of_infinite infinite_setOfPred_prime n
  right_inv p := Subtype.ext (nth_count p.property)

/-- The two supplies come directly from the separate divergence
hypotheses, without an assumption about the natural-order sum. -/
lemma supplies {a : ℕ → ℝ}
    (h1 : ¬ Summable fun n => max (a n) 0) (h2 : ¬ Summable fun n => max (-a n) 0) :
    (Set.ofPred (Pos a)).Infinite ∧ (Set.ofPred (Neg a)).Infinite ∧
      Tendsto (A a) atTop atTop ∧ Tendsto (B a) atTop atBot := by
  obtain ⟨p1,p2⟩ := supply (fun _ => le_max_right _ _) (Pos a)
    (fun n hn => max_eq_right (not_le.mp hn).le) h1
  obtain ⟨n1,n2⟩ := supply (fun _ => le_max_right _ _) (Neg a)
    (fun n hn => max_eq_right (by have : 0 ≤ a n := not_not.mp hn; linarith)) h2
  refine ⟨p1,n1,p2.congr (fun i => sum_congr rfl fun k _ => ?_),
    (tendsto_neg_atTop_atBot.comp n2).congr (fun i => ?_)⟩
  · exact max_eq_left (nth_mem_of_infinite p1 k)
  · simp only [Function.comp,B,← sum_neg_distrib]
    refine sum_congr rfl fun k _ => ?_
    have : a (nth (Neg a) k) < 0 := not_le.mp (nth_mem_of_infinite n1 k)
    rw [max_eq_left (by linarith),neg_neg]

theorem arrange (a : Nat.Primes → ℝ) (small : Tendsto a cofinite (𝓝 0))
    (hp : ¬ Summable (fun p => max (a p) 0)) (hn : ¬ Summable (fun p => max (-a p) 0)) :
    (∃ e : ℕ ≃ Nat.Primes, Tendsto (fun n => ∑ i ∈ Finset.range n, a (e i)) atTop atTop) ∧
    (∀ S : ℝ, ∃ e : ℕ ≃ Nat.Primes, Tendsto (fun n => ∑ i ∈ Finset.range n, a (e i)) atTop (𝓝 S)) := by
  let b := a ∘ increasing
  obtain ⟨ip,in',hA,hB⟩ := supplies (a := b)
    (fun h => hp (increasing.summable_iff.mp h)) (fun h => hn (increasing.summable_iff.mp h))
  have vanish (g : ℕ ≃ Nat.Primes) : Tendsto (fun n => a (g n)) atTop (𝓝 0) := by
    have h := g.injective.tendsto_cofinite
    rw [Nat.cofinite_eq_atTop] at h
    exact small.comp h
  constructor
  · -- Each round passes the next integer before one negative term.
    have inf := rounds_often hA
    let σ := perm ip in' (often inf.1) (often inf.2)
    refine ⟨σ.trans increasing,?_⟩
    obtain ⟨M,hM⟩ := (vanish increasing).abs.bddAbove_range
    have bound (n : ℕ) : |b n| ≤ M := hM ⟨n,rfl⟩
    have jt : Tendsto (J b Rounds) atTop atTop := by
      rw [tendsto_atTop_atTop]
      refine fun K => ⟨nth (e b Rounds) K, fun n h => ?_⟩
      rw [J_count, ← count_nth_of_infinite (often (p := e b Rounds) inf.2) K]
      exact count_monotone (e b Rounds) h
    have low : Tendsto (fun n => (J b Rounds n : ℝ) - M) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp jt)
    exact (tendsto_atTop_mono (lower bound ip) low).congr (fun n => (s_sum n).symm)
  · -- Crossing S in alternation, with overshoots tending to zero.
    intro S
    have inf := step2 hA hB S
    let σ := perm ip in' (often inf.1) (often inf.2)
    refine ⟨σ.trans increasing,?_⟩
    have h : Tendsto (fun n => b (pick b (Below S) n)) atTop (𝓝 0) :=
      vanish (σ.trans increasing)
    exact (step3 h inf ip in').congr (fun n => (s_sum n).symm)

end
end Arche.Lessons.Astra.NtProgressions2.Arrange
