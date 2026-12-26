import Mathlib

namespace Arche.Lessons.Astra.AnaIntegrateAnalysis2.Diagonal
open MeasureTheory Set MeasurableSpace
open scoped ENNReal unitInterval
noncomputable section

-- Indices start at zero. Only the last interval includes its right endpoint.
def cell (n i : ℕ) : Set I := {x | (i : ℝ) ≤ 2^n * (x : ℝ) ∧
  (2^n * (x : ℝ) < i+1 ∨ (i+1 = 2^n ∧ (x : ℝ) = 1))}
def squares (n : ℕ) := ⋃ i < 2^n, cell n i ×ˢ cell n i

lemma cover (n : ℕ) (x : I) : ∃ i < 2^n, x ∈ cell n i := by
  by_cases e : (x : ℝ) = 1
  · have h : 0 < (2:ℕ)^n := by positivity
    refine ⟨2^n-1, by omega, ?_, Or.inr ⟨by omega,e⟩⟩
    rw [e,mul_one]
    exact_mod_cast Nat.sub_le (2^n) 1
  have t := mul_lt_mul_of_pos_left (lt_of_le_of_ne x.property.2 e)
    (show (0:ℝ) < 2^n by positivity)
  rw [mul_one] at t
  have z := mul_nonneg (show (0:ℝ) ≤ 2^n by positivity) x.property.1
  refine ⟨⌊2^n * (x:ℝ)⌋₊,?_,Nat.floor_le z, Or.inl (Nat.lt_floor_add_one _)⟩
  exact_mod_cast (Nat.floor_le z).trans_lt t

lemma bound {n i : ℕ} {x : I} (h : x ∈ cell n i) : 2^n * (x:ℝ) ≤ i+1 := by
  rcases h.2 with h|⟨h,e⟩
  · exact h.le
  rw [e,mul_one]
  exact_mod_cast h.ge

lemma diag : diagonal I = ⋂ n, squares n := by
  ext ⟨x,y⟩
  constructor
  · intro h
    change x = y at h
    subst y
    refine mem_iInter.mpr fun n => ?_
    obtain ⟨i,hi,hx⟩ := cover n x
    exact mem_iUnion₂.mpr ⟨i,hi,hx,hx⟩
  intro h
  change x = y
  apply Subtype.ext
  by_contra ne
  have pos := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1 / |(x:ℝ)-y|) (show (1:ℝ) < 2 by norm_num)
  obtain ⟨i,_,hx,hy⟩ := mem_iUnion₂.mp (mem_iInter.mp h n)
  have big := (div_lt_iff₀ pos).mp hn
  rw [← abs_of_pos (show (0:ℝ) < 2^n by positivity),← abs_mul,mul_sub] at big
  have low : (i:ℝ) ≤ 2^n * (x:ℝ) := hx.1
  have low' : (i:ℝ) ≤ 2^n * (y:ℝ) := hy.1
  exact big.not_ge (abs_le.mpr ⟨by linarith [bound hy], by linarith [bound hx]⟩)

def f : I × I → ℝ≥0∞ := (diagonal I).indicator 1

theorem certificate :
    diagonal I = ⋂ n, squares n ∧
    Measurable[generateFrom (image2 (· ×ˢ ·) {s : Set I | MeasurableSet s}
      {s : Set I | MeasurableSet s})] f ∧ (∀ z, f z < ∞) ∧
    (∀ x, (∫⁻ y, f (x,y) ∂Measure.count) = 1) ∧
    (∀ y, (∫⁻ x, f (x,y)) = 0) ∧
    (∫⁻ x, (∫⁻ y, f (x,y) ∂Measure.count) ∂volume) = 1 ∧
    (∫⁻ y, (∫⁻ x, f (x,y) ∂volume) ∂Measure.count) = 0 ∧
    ¬ SigmaFinite (Measure.count : Measure I) := by
  have vert (x : I) : (∫⁻ y, f (x,y) ∂Measure.count) = 1 := by
    have e : (fun y => f (x,y)) = ({x} : Set I).indicator 1 := by
      ext y
      simp [f,indicator,mem_diagonal_iff,eq_comm]
    rw [e,lintegral_indicator_one (measurableSet_singleton x),Measure.count_singleton]
  have hor (y : I) : (∫⁻ x, f (x,y)) = 0 := by
    have e : (fun x => f (x,y)) = ({y} : Set I).indicator 1 := by
      ext x
      simp [f,indicator,mem_diagonal_iff]
    rw [e,lintegral_indicator_one (measurableSet_singleton y),measure_singleton]
  refine ⟨diag,?_,?_,vert,hor,?_,?_,?_⟩
  · rw [generateFrom_prod]
    exact measurable_one.indicator measurableSet_diagonal
  · intro z
    by_cases h : z ∈ diagonal I <;> simp [f,h]
  · simp [vert]
  · simp [hor]
  · intro hs
    let ν : Measure I := Measure.count
    have zero (n : ℕ) : volume (spanningSets ν n) = 0 := by
      have fin : (spanningSets ν n).Finite := by
        by_contra hn
        exact (measure_spanningSets_lt_top ν n).ne (Measure.count_apply_infinite hn)
      exact fin.countable.measure_zero volume
    have e := measure_iUnion_null zero
    rw [iUnion_spanningSets,measure_univ] at e
    exact one_ne_zero e
end
end Arche.Lessons.Astra.AnaIntegrateAnalysis2.Diagonal
