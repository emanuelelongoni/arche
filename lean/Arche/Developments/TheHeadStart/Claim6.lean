import Arche.Lessons.SecondProofs.LevySteinitz
import Arche.Lessons.SecondProofs.SignedHarmonic
import Mathlib.Analysis.PSeries

set_option autoImplicit false

namespace Arche.Developments.TheHeadStart.Claim6

open Filter Finset Topology
open scoped RealInnerProductSpace
open Arche.Lessons.SecondProofs (SignedHarmonic.a)

/-!
Certificate for the claim `m6` of `dev.ana.series.rearrangement.the-head-start`, stated in the
margin note on the plane.

`a n = (-1)^n / (n+1)` is the term number `n` of `1 - 1/2 + 1/3 - ...`, counted from zero. The set of
the values of all orders is taken from the certificate of `ana.second-proofs.levy-steinitz`.
-/

/-- The plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The steps: `(1, 0)`, `(0, 1/2)`, `(-1/2, 0)`, `(0, 1/4)`, `(1/3, 0)`, ... -/
noncomputable def v (n : ℕ) : Plane :=
  if n % 2 = 0 then !₂[SignedHarmonic.a (n/2), 0] else !₂[0, (1/2:ℝ)^(n/2+1)]

lemma v_even (k : ℕ) : v (2*k) = !₂[SignedHarmonic.a k, 0] := by
  rw [v, ite_eq_left (by omega), show 2*k/2 = k by omega]

lemma v_odd (k : ℕ) : v (2*k+1) = !₂[0, (1/2:ℝ)^(k+1)] := by
  rw [v, ite_eq_right (by omega), show (2*k+1)/2 = k by omega]

/-- The partial sums, by coordinates. -/
lemma sums (n : ℕ) : ∑ i ∈ range n, v i =
    !₂[∑ i ∈ range ((n+1)/2), SignedHarmonic.a i, ∑ i ∈ range (n/2), (1/2:ℝ)^(i+1)] := by
  induction n with
  | zero => ext j; fin_cases j <;> simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2*k ∨ n = 2*k+1 := ⟨n/2, by omega⟩
    · rw [v_even, show (2*k+1)/2 = k by omega, show (2*k+1+1)/2 = k+1 by omega,
        show 2*k/2 = k by omega]
      ext j; fin_cases j <;> simp [sum_range_succ]
    · rw [v_odd, show (2*k+1)/2 = k by omega, show (2*k+1+1)/2 = k+1 by omega,
        show (2*k+1+1+1)/2 = k+1 by omega]
      ext j; fin_cases j <;> simp [sum_range_succ]

lemma halves : HasSum (fun k : ℕ => (1/2:ℝ)^(k+1)) 1 := by
  have h := hasSum_geometric_two.mul_right (1/2:ℝ)
  norm_num at h
  exact h.congr_fun (fun k => by rw [pow_succ])

/-- The sum has a value, and its second coordinate is 1. -/
lemma value {s : ℝ} (hs : Tendsto (fun n => ∑ i ∈ range n, SignedHarmonic.a i) atTop (𝓝 s)) :
    Tendsto (fun n => ∑ i ∈ range n, v i) atTop (𝓝 !₂[s, 1]) := by
  simp_rw [sums]
  refine ((PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).tendsto _).comp (tendsto_pi_nhds.mpr ?_)
  have half : Tendsto (fun n : ℕ => n/2) atTop atTop := Nat.tendsto_div_const_atTop (by norm_num)
  intro j
  fin_cases j
  · simpa [Function.comp_def] using hs.comp (half.comp (tendsto_add_atTop_nat 1))
  · simpa [Function.comp_def] using halves.tendsto_sum_nat.comp half

/-- The sizes `1, 1/2, 1/3, ...` have no value. -/
lemma sizes : ¬ Summable (fun n => |SignedHarmonic.a n|) := by
  intro h
  refine Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp (h.congr (fun n => ?_)))
  rw [SignedHarmonic.a, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos (by positivity : (0:ℝ) < (n:ℝ)+1)]
  push_cast; rfl

/-- The directions in which the sum converges absolutely are the vertical ones. -/
lemma gamma (y : Plane) : Summable (fun n => |⟪v n, y⟫|) ↔ y 0 = 0 := by
  have e (k : ℕ) : |⟪v (2*k), y⟫| = |y 0| * |SignedHarmonic.a k| := by
    rw [v_even]; simp [PiLp.inner_apply, Fin.sum_univ_two, abs_mul]
  have o (k : ℕ) : |⟪v (2*k+1), y⟫| = |y 1| * (1/2:ℝ)^(k+1) := by
    rw [v_odd]; simp [PiLp.inner_apply, Fin.sum_univ_two, abs_mul]
  constructor
  · intro h
    by_contra p
    have h1 := h.comp_injective (i := fun k : ℕ => 2*k) (fun a b h => by simpa using h)
    refine sizes ((h1.mul_left |y 0|⁻¹).congr (fun k => ?_))
    simp only [Function.comp, e]
    rw [inv_mul_cancel_left₀ (abs_ne_zero.mpr p)]
  · intro h
    refine Summable.even_add_odd ?_ ?_
    · simp only [e, h, abs_zero, zero_mul]; exact summable_zero
    · simp only [o]; exact halves.summable.mul_left _

/-- The heights of the steps are not negative and add up to 1, so they do this in every order. -/
lemma height (σ : Equiv.Perm ℕ) :
    Tendsto (fun n => (∑ i ∈ range n, v (σ i)) 1) atTop (𝓝 1) := by
  have h : HasSum (fun n => v n 1) (0 + 1) := by
    refine HasSum.even_add_odd ?_ ?_
    · simp [v_even]
    · simpa [v_odd] using halves
  rw [zero_add] at h
  have := (σ.hasSum_iff.2 h).tendsto_sum_nat
  simpa [Function.comp_def] using this

/-- The claim `m6`. -/
theorem certificate :
    -- the two kinds of steps, taken alternately
    (∀ k : ℕ, v (2*k) = !₂[(-1)^k / ((k:ℝ)+1), 0] ∧ v (2*k+1) = !₂[0, 1/2^(k+1)]) ∧
    -- the sum has a value
    (∃ S, Tendsto (fun n => ∑ i ∈ range n, v i) atTop (𝓝 S)) ∧
    -- and the values of all orders that have one are the points `(t, 1)`
    {S : Plane | ∃ σ : Equiv.Perm ℕ, Tendsto (fun n => ∑ i ∈ range n, v (σ i)) atTop (𝓝 S)} =
      {S | ∃ t : ℝ, S = !₂[t, 1]} ∧
    -- the height goes to 1 in every order, also in one in which the sum has no value
    (∀ σ : Equiv.Perm ℕ, Tendsto (fun n => (∑ i ∈ range n, v (σ i)) 1) atTop (𝓝 1)) := by
  obtain ⟨s, hs⟩ : ∃ s, Tendsto (fun n => ∑ i ∈ range n, SignedHarmonic.a i) atTop (𝓝 s) := by
    have anti : Antitone (fun n : ℕ => 1 / ((n:ℝ)+1)) := fun m n h =>
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    obtain ⟨s, hs⟩ := anti.tendsto_alternating_series_of_tendsto_zero
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact ⟨s, hs.congr (fun n => sum_congr rfl (fun i _ => by rw [SignedHarmonic.a, mul_one_div]))⟩
  refine ⟨fun k => ⟨v_even k, by rw [v_odd, one_div_pow]⟩, ⟨_, value hs⟩, ?_, height⟩
  rw [(Arche.Lessons.SecondProofs.LevySteinitz.levySteinitz one_le_two v _ (value hs)).2]
  simp only [gamma]
  ext S'
  constructor
  · rintro ⟨w, hw, rfl⟩
    have w1 : w 1 = 0 := by
      simpa [PiLp.inner_apply, Fin.sum_univ_two] using hw !₂[0, 1] (by simp)
    refine ⟨s + w 0, ?_⟩
    ext j; fin_cases j <;> simp [w1]
  · rintro ⟨t, rfl⟩
    refine ⟨!₂[t - s, 0], fun y hy => by simp [PiLp.inner_apply, Fin.sum_univ_two, hy], ?_⟩
    ext j; fin_cases j <;> simp

end Arche.Developments.TheHeadStart.Claim6
