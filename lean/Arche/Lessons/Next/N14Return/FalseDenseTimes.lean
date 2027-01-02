import Arche.Lessons.Next.N14Return.Times
import Arche.Lessons.Ergodic.Squares

/-! The odd numbers are frequent and can be avoided. -/

open MeasureTheory Finset
open scoped ENNReal
namespace Arche.Lessons.Next.N14Return.FalseDenseTimes
open Times

open Classical in
/-- At least half of the numbers `1, …, N` are odd. -/
lemma half (N : ℕ) : (N:ℝ)/2 ≤ #{n ∈ Icc 1 N | Odd n} := by
  have : N ≤ 2*#{n ∈ Icc 1 N | Odd n} := by
    have inj : #(range ((N+1)/2)) ≤ #{n ∈ Icc 1 N | Odd n} := by
      refine card_le_card_of_injOn (fun i => 2*i+1) (fun i hi => ?_) fun i _ j _ e => by
        change 2*i+1 = 2*j+1 at e; omega
      rw [coe_range, Set.mem_Iio] at hi
      rw [mem_coe, mem_filter, mem_Icc]
      change (1 ≤ 2*i+1 ∧ 2*i+1 ≤ N) ∧ _
      exact ⟨by omega, i, rfl⟩
    rw [card_range] at inj
    omega
  have : (N:ℝ) ≤ 2*#{n ∈ Icc 1 N | Odd n} := by exact_mod_cast this
  linarith

/-- Exchanging two points an odd number of times exchanges them. -/
lemma swap_odd {n : ℕ} (h : Odd n) (x : Bool) : not^[n] x = !x := by
  rw [Function.Involutive.iterate_odd Bool.not_not h]

/-- Two points of the measure `1/2`. After an odd number of steps one of them does not meet itself. -/
lemma two_points : IsProbabilityMeasure (uniform Bool) ∧
    MeasurePreserving not (uniform Bool) (uniform Bool) ∧ (∀ x : Bool, uniform Bool {x} = 2⁻¹) ∧
    ∀ n, Odd n → not^[n] '' {true} ∩ {true} = ∅ ∧ uniform Bool ({true} ∩ not^[n] ⁻¹' {true}) = 0 := by
  refine ⟨uniform_prob, uniform_preserved Equiv.boolNot, fun x => ?_, fun n hn => ⟨?_, ?_⟩⟩
  · rw [uniform_singleton, Fintype.card_bool]; norm_num
  · ext x
    simp [swap_odd hn]
  · have : ({true} : Set Bool) ∩ not^[n] ⁻¹' {true} = ∅ := by
      ext x
      cases x <;> simp [swap_odd hn]
    rw [this, measure_empty]

/-- `ana.recurrence.false-dense-times.witness`. For every `N ≥ 1` at least `N/2` of the numbers
`1, …, N` are odd. Exchange two points of the measure `1/2` each: for odd `n` the set `T^n(A)` of one
point `A` does not meet `A`, and `μ(A ∩ T^{-n}(A)) = 0`. So the set of the odd numbers can be avoided,
and the claim is false. On the other hand the squares are unavoidable, and only `⌊√N⌋` of the numbers
`1, …, N` are squares. -/
theorem falseDenseTimes :
    (∀ N : ℕ, 1 ≤ N → (N:ℝ)/2 ≤ Set.ncard {n | Odd n ∧ 1 ≤ n ∧ n ≤ N}) ∧
    (∃ (μ : Measure Bool), IsProbabilityMeasure μ ∧ MeasurePreserving not μ μ ∧ (∀ x, μ {x} = 2⁻¹) ∧
      ∀ n, Odd n → not^[n] '' {true} ∩ {true} = ∅ ∧ μ ({true} ∩ not^[n] ⁻¹' {true}) = 0) ∧
    ¬ Unavoidable {n | Odd n} ∧
    (¬ ∀ R : Set ℕ, (∀ n ∈ R, 1 ≤ n) →
      (∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, c*N ≤ Set.ncard {n | n ∈ R ∧ 1 ≤ n ∧ n ≤ N}) →
      Unavoidable R) ∧
    Unavoidable {n | ∃ k ≥ 1, n = k^2} ∧
    ∀ N : ℕ, Set.ncard {n | (∃ k ≥ 1, n = k^2) ∧ 1 ≤ n ∧ n ≤ N} = Nat.sqrt N := by
  classical
  have frequent (N : ℕ) : (N:ℝ)/2 ≤ Set.ncard {n | Odd n ∧ 1 ≤ n ∧ n ≤ N} := by
    have e : {n | Odd n ∧ 1 ≤ n ∧ n ≤ N} = ({n ∈ Icc 1 N | Odd n} : Finset ℕ) := by
      ext n; simp [and_comm]
    rw [e, Set.ncard_coe_finset]
    exact half N
  obtain ⟨pr, inv, wt, no⟩ := two_points
  have avoided : ¬ Unavoidable {n | Odd n} := by
    intro un
    obtain ⟨n, hn, pos⟩ := un Bool (uniform Bool) not inv {true} (measurableSet_singleton _)
      (by rw [wt]; simp)
    exact pos.ne' (no n hn).2
  refine ⟨fun N _ => frequent N, ⟨_, pr, inv, wt, no⟩, avoided, fun claim => avoided ?_, ?_, ?_⟩
  · refine claim _ (fun n hn => Odd.pos hn) ⟨1/2, by norm_num, 0, fun N _ => ?_⟩
    calc 1/2*(N:ℝ) = N/2 := by ring
      _ ≤ _ := frequent N
  · intro X _ μ _ T hT A mA pos
    obtain ⟨n, hn, h⟩ := (Ergodic.Squares.squares (μ := μ)).1 hT mA pos
    exact ⟨n^2, ⟨n, hn, rfl⟩, h⟩
  · intro N
    have e : {n | (∃ k ≥ 1, n = k^2) ∧ 1 ≤ n ∧ n ≤ N} = ((Icc 1 N.sqrt).image (·^2) : Finset ℕ) := by
      ext n
      simp only [Set.mem_ofPred_eq, coe_image, Set.mem_image, mem_coe, mem_Icc]
      constructor
      · rintro ⟨⟨k, hk, rfl⟩, _, h⟩
        exact ⟨k, ⟨hk, Nat.le_sqrt'.mpr h⟩, rfl⟩
      · rintro ⟨k, ⟨hk, h⟩, rfl⟩
        exact ⟨⟨k, hk, rfl⟩, Nat.one_le_pow _ _ hk, Nat.le_sqrt'.mp h⟩
    rw [e, Set.ncard_coe_finset, card_image_of_injective _ (Nat.pow_left_injective two_ne_zero),
      Nat.card_Icc]
    omega

end Arche.Lessons.Next.N14Return.FalseDenseTimes
