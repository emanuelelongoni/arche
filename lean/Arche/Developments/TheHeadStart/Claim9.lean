import Arche.Lessons.SecondProofs.SignedHarmonic

set_option autoImplicit false

namespace Arche.Developments.TheHeadStart.Claim9

open Filter Finset Real Topology
open Arche.Lessons.SecondProofs.SignedHarmonic (a place place_eq place_bijective rounds step2
  a_even a_odd)

/-!
Certificate for the claim `m9` of `dev.ana.series.rearrangement.the-head-start`, stated in the
problem "One forward, four back".

`a n = (-1)^n / (n+1)` is the term number `n` of `1 - 1/2 + 1/3 - ...`, counted from zero, and
`place p q n` is the number of the term that stands at the place `n` of the new order, also counted
from zero. Both come from the certificate of `x.ana.second-proofs.p-and-q-signs`. `harmonic n` is
`H_n`.
-/

/-- With `p = q = 1` nothing is moved. -/
lemma place_one (n : ℕ) : place 1 1 n = n := by
  unfold place
  split_ifs <;> omega

/-- `S_(2n) = H_(2n) - H_n`. -/
lemma double (n : ℕ) : ∑ i ∈ range (2*n), a i = (harmonic (2*n) : ℝ) - harmonic n := by
  have h := rounds 1 1 n
  simp only [place_one, mul_one] at h
  rw [show 2*n = n*(1+1) by ring, h, show n*(1+1) = 2*n by ring]
  ring

/-- The claim `m9`. -/
theorem certificate :
    -- the terms: the positive ones `1/(2k+1)` and the negative ones `-1/(2k+2)`
    (∀ k : ℕ, a (2*k) = 1 / (2*(k:ℝ)+1) ∧ a (2*k+1) = -(1 / (2*(k:ℝ)+2))) ∧
    (∀ p q : ℕ, 1 ≤ p → 1 ≤ q →
      -- the round `r + 1` has first `p` positive terms, then `q` negative ones, in their order
      (∀ r s, s < p → place p q (r*(p+q)+s) = 2*(r*p+s)) ∧
      (∀ r s, s < q → place p q (r*(p+q)+(p+s)) = 2*(r*q+s)+1) ∧
      -- every term comes exactly once
      Function.Bijective (place p q) ∧
      -- the sum after `n` rounds
      ∀ n, ∑ i ∈ range (n*(p+q)), a (place p q i) =
        (harmonic (2*(p*n)) : ℝ) - harmonic (p*n) / 2 - harmonic (q*n) / 2) ∧
    -- `1 - 1/2 + 1/3 - ...` has a value `S`, and
    ∃ S : ℝ, Tendsto (fun n => ∑ i ∈ range n, a i) atTop (𝓝 S) ∧ S = log 2 ∧
      -- `H_(2n) - H_n` goes to `S`
      Tendsto (fun n : ℕ => (harmonic (2*n) : ℝ) - harmonic n) atTop (𝓝 S) ∧
      -- the value of the new order, for `p = 2^m q` with an integer `m`
      (∀ p q : ℕ, 1 ≤ p → 1 ≤ q → ∀ m : ℤ, (p:ℝ) = 2^m * q →
        Tendsto (fun n => ∑ i ∈ range n, a (place p q i)) atTop (𝓝 ((1 + m/2) * S))) ∧
      -- the three examples
      Tendsto (fun n => ∑ i ∈ range n, a (place 1 4 i)) atTop (𝓝 0) ∧
      Tendsto (fun n => ∑ i ∈ range n, a (place 4 1 i)) atTop (𝓝 (2*S)) ∧
      Tendsto (fun n => ∑ i ∈ range n, a (place 1 2 i)) atTop (𝓝 (S/2)) ∧
      -- the value for all `p` and `q`
      ∀ p q : ℕ, 1 ≤ p → 1 ≤ q →
        Tendsto (fun n => ∑ i ∈ range n, a (place p q i)) atTop (𝓝 (log 2 + 1/2 * log (p/q))) := by
  have base : Tendsto (fun n => ∑ i ∈ range n, a i) atTop (𝓝 (log 2)) := by
    simpa [place_one] using step2 (p := 1) (q := 1) le_rfl le_rfl
  have power (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (m : ℤ) (h : (p:ℝ) = 2^m * q) :
      Tendsto (fun n => ∑ i ∈ range n, a (place p q i)) atTop (𝓝 ((1 + m/2) * log 2)) := by
    have q0 : (q:ℝ) ≠ 0 := by positivity
    have e : (1 + m/2) * log 2 = log 2 + 1/2 * log (p/q) := by
      rw [h, mul_div_cancel_right₀ _ q0, log_zpow]; ring
    rw [e]
    exact step2 hp hq
  refine ⟨fun k => ⟨a_even k, a_odd k⟩, fun p q hp hq => ⟨fun r s hs => ?_, fun r s hs => ?_,
    place_bijective hp hq, fun n => ?_⟩, log 2, base, rfl, ?_, power, ?_, ?_, ?_,
    fun p q hp hq => step2 hp hq⟩
  · rw [place_eq (by omega), ite_eq_left hs]
  · rw [place_eq (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]
  · rw [rounds, mul_comm n p, mul_comm n q]; ring
  · exact (base.comp (tendsto_id.const_mul_atTop' two_pos)).congr (fun n => double n)
  · have h := power 1 4 le_rfl (by norm_num) (-2) (by norm_num [zpow_neg])
    convert h using 2
    push_cast; ring
  · have h := power 4 1 (by norm_num) le_rfl 2 (by norm_num)
    convert h using 2
    push_cast; ring
  · have h := power 1 2 le_rfl (by norm_num) (-1) (by norm_num)
    convert h using 2
    push_cast; ring

end Arche.Developments.TheHeadStart.Claim9
