import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Tactic

/-! A map that stretches enough small places over the whole space is ergodic. -/

open MeasureTheory Set Function
open scoped symmDiff

namespace Arche.Lessons.Next.N14Ergodic.Stretching

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}

/-- Every measurable set that is equal to its preimage has the measure `0` or `1`. A map that
preserves `μ` is ergodic if it has this property. -/
def ZeroOne {X : Type*} [MeasurableSpace X] (T : X → X) (ν : Measure X) : Prop :=
  ∀ A : Set X, MeasurableSet A → T ⁻¹' A = A → ν A = 0 ∨ ν A = 1

/-- Property (a): finite disjoint unions of members of `I` approximate every measurable set. -/
def Approximates (μ : Measure X) (I : Set (Set X)) : Prop :=
  ∀ B, MeasurableSet B → ∀ ε : ℝ, 0 < ε → ∃ F : Finset (Set X), (∀ J ∈ F, J ∈ I) ∧
    (F : Set (Set X)).PairwiseDisjoint id ∧ μ.real (B ∆ ⋃ J ∈ F, J) < ε

/-- Property (b): each member of `I` is stretched over everything, up to the factor `c`. -/
def Stretches (T : X → X) (μ : Measure X) (I : Set (Set X)) (c : ℝ) : Prop :=
  ∀ J ∈ I, ∃ n : ℕ, ∀ A, MeasurableSet A → c * μ.real A * μ.real J ≤ μ.real (T^[n] ⁻¹' A ∩ J)

/-- Step 1 for one member of the family and for finite disjoint unions of them. -/
lemma union_share {I : Set (Set X)} (hI : ∀ J ∈ I, MeasurableSet J) {c : ℝ}
    (hb : Stretches T μ I c) {A : Set X} (hA : MeasurableSet A) (inv : T ⁻¹' A = A)
    (F : Finset (Set X)) (hF : ∀ J ∈ F, J ∈ I) (hd : (F : Set (Set X)).PairwiseDisjoint id) :
    c * μ.real A * μ.real (⋃ J ∈ F, J) ≤ μ.real (A ∩ ⋃ J ∈ F, J) := by
  have hn (n : ℕ) : T^[n] ⁻¹' A = A := by rw [preimage_iterate_eq, iterate_fixed inv]
  have one (J) (hJ : J ∈ F) : c * μ.real A * μ.real J ≤ μ.real (A ∩ J) := by
    obtain ⟨n, h⟩ := hb J (hF J hJ)
    simpa only [hn] using h A hA
  have e1 : μ.real (⋃ J ∈ F, J) = ∑ J ∈ F, μ.real J :=
    measureReal_biUnion_finset hd fun J hJ => hI J (hF J hJ)
  have e2 : μ.real (A ∩ ⋃ J ∈ F, J) = ∑ J ∈ F, μ.real (A ∩ J) := by
    rw [inter_iUnion₂]
    exact measureReal_biUnion_finset (fun J hJ K hK h =>
      (hd hJ hK h).mono inter_subset_right inter_subset_right) fun J hJ => hA.inter (hI J (hF J hJ))
  rw [e1, e2, Finset.mul_sum]
  exact Finset.sum_le_sum one

/-- Step 1: an invariant set keeps at least the share `c μ(A)` of every measurable set. -/
lemma share {I : Set (Set X)} (hI : ∀ J ∈ I, MeasurableSet J) {c : ℝ} (hc : 0 < c)
    (ha : Approximates μ I) (hb : Stretches T μ I c) {A : Set X} (hA : MeasurableSet A)
    (inv : T ⁻¹' A = A) {B : Set X} (hB : MeasurableSet B) :
    c * μ.real A * μ.real B ≤ μ.real (A ∩ B) := by
  have hk : 0 ≤ c * μ.real A := mul_nonneg hc.le measureReal_nonneg
  have step (ε : ℝ) (he : 0 < ε) : c * μ.real A * (μ.real B - ε) - ε ≤ μ.real (A ∩ B) := by
    obtain ⟨F, hF, hd, hlt⟩ := ha B hB ε he
    have h := union_share hI hb hA inv F hF hd
    set B' := ⋃ J ∈ F, J
    have h1 : μ.real B ≤ μ.real B' + ε := by
      have : B ⊆ B' ∪ B ∆ B' := fun x hx => by
        by_cases h : x ∈ B'
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨hx, h⟩)
      linarith [(measureReal_mono (μ := μ) this).trans (measureReal_union_le _ _)]
    have h2 : μ.real (A ∩ B') ≤ μ.real (A ∩ B) + ε := by
      have : A ∩ B' ⊆ A ∩ B ∪ B ∆ B' := fun x hx => by
        by_cases h : x ∈ B
        · exact Or.inl ⟨hx.1, h⟩
        · exact Or.inr (Or.inr ⟨hx.2, h⟩)
      linarith [(measureReal_mono (μ := μ) this).trans (measureReal_union_le _ _)]
    have := mul_le_mul_of_nonneg_left (show μ.real B - ε ≤ μ.real B' by linarith) hk
    linarith
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hp : 0 < c * μ.real A + 1 := by linarith
  have h := step (δ / (c * μ.real A + 1)) (by positivity)
  have : (c * μ.real A + 1) * (δ / (c * μ.real A + 1)) = δ := mul_div_cancel₀ _ hp.ne'
  linarith

/-- `ana.orbit-means.stretching.proof`. Let `T` preserve the probability measure `μ`, and let the
family `I` of measurable sets have the properties (a) and (b) with a number `c > 0`. Then every
measurable set `A` with `T⁻¹(A) = A` has the measure `0` or `1`: `T` is ergodic. -/
theorem stretching (_ht : MeasurePreserving T μ μ) (I : Set (Set X))
    (hI : ∀ J ∈ I, MeasurableSet J) (c : ℝ) (hc : 0 < c)
    (ha : Approximates μ I) (hb : Stretches T μ I c) :
    ZeroOne T μ := by
  intro A hA inv
  have h := share hI hc ha hb hA inv hA.compl
  rw [inter_compl_self, measureReal_empty, probReal_compl_eq_one_sub hA] at h
  have h0 : 0 ≤ μ.real A := measureReal_nonneg
  have h1 : μ.real A ≤ 1 := measureReal_le_one
  have hz : μ.real A * (1 - μ.real A) = 0 := by
    refine le_antisymm ?_ (mul_nonneg h0 (by linarith))
    rw [mul_assoc] at h
    exact nonpos_of_mul_nonpos_right h hc
  rcases mul_eq_zero.1 hz with h | h
  · exact Or.inl ((measureReal_eq_zero_iff).1 h)
  · refine Or.inr ?_
    rw [← ofReal_measureReal (μ := μ) (s := A), show μ.real A = 1 by linarith, ENNReal.ofReal_one]

end Arche.Lessons.Next.N14Ergodic.Stretching
