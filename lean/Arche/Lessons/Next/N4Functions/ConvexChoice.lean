import Arche.Lessons.Next.N4Functions.Partition
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Local continuous choices from convex sets are averaged with a partition of unity. -/

namespace Arche.Lessons.Next.N4Functions.ConvexChoice
open Set Filter Topology Function

universe u
variable {X : Type u} [MetricSpace X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Step 1. A weight times a local choice, which is 0 where the choice is not defined. -/
lemma extend_zero {U : Set X} (oU : IsOpen U) {ρ : X → ℝ} (hρ : Continuous ρ)
    (sub : closure {x | ρ x ≠ 0} ⊆ U) {s : X → E} (hs : ContinuousOn s U) :
    Continuous fun x => ρ x • s x := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ U
  · exact hρ.continuousAt.smul (hs.continuousAt (oU.mem_nhds hx))
  · have h0 : (closure {x | ρ x ≠ 0})ᶜ ∈ 𝓝 x :=
      isClosed_closure.isOpen_compl.mem_nhds fun h => hx (sub h)
    refine (continuousAt_const (y := (0 : E))).congr ?_
    filter_upwards [h0] with y hy
    have : ρ y = 0 := by_contra fun h => hy (subset_closure h)
    rw [this, zero_smul]

/-- Both steps, for values in a normed space. The atom has `ℝ^m`. -/
theorem average (C : X → Set E) (hC : ∀ x, Convex ℝ (C x))
    (loc : ∀ p : X, ∃ U : Set X, IsOpen U ∧ p ∈ U ∧
      ∃ s : X → E, ContinuousOn s U ∧ ∀ x ∈ U, s x ∈ C x) :
    ∃ s : X → E, Continuous s ∧ ∀ x, s x ∈ C x := by
  choose U oU hpU s hs hsC using loc
  obtain ⟨ρ, hρ, hI, sub, lf, one⟩ := Partition.partition X U oU
    (eq_univ_of_forall fun p => mem_iUnion.2 ⟨p, hpU p⟩)
  refine ⟨fun x => ∑ᶠ p, ρ p x • s p x, ?_, fun x => ?_⟩
  · -- near each point only finitely many terms are different from 0
    refine continuous_finsum (fun p => extend_zero (oU p) (hρ p) (sub p) (hs p)) fun x => ?_
    obtain ⟨N, hN, h⟩ := lf x
    refine ⟨N, hN, h.subset ?_⟩
    rintro p ⟨y, hy, hyN⟩
    exact ⟨y, hyN, fun h0 => hy (by simp only [h0, zero_smul])⟩
  · -- the indices with positive weight at `x`
    obtain ⟨fin, sum⟩ := one x
    have h1 : ∑ p ∈ fin.toFinset, ρ p x = 1 := by
      rw [← sum]
      exact (finsum_eq_sum_of_support_subset _ fun p hp => by simpa using hp).symm
    change ∑ᶠ p, ρ p x • s p x ∈ C x
    rw [finsum_eq_sum_of_support_subset (s := fin.toFinset) _ fun p hp => ?_]
    · refine (hC x).sum_mem (fun p _ => (hI p x).1) h1 fun p hp => hsC p x ?_
      exact sub p (subset_closure (by simpa using hp))
    · have : ρ p x ≠ 0 := fun h0 => hp (by simp only [h0, zero_smul])
      simpa using this

/-- `top.functions.convex-choice.proof`. A continuous choice of points of the convex sets. -/
theorem choice (X : Type u) [MetricSpace X] (m : ℕ) (C : X → Set (EuclideanSpace ℝ (Fin m)))
    (hC : ∀ x, Convex ℝ (C x))
    (loc : ∀ p : X, ∃ U : Set X, IsOpen U ∧ p ∈ U ∧
      ∃ s : U → EuclideanSpace ℝ (Fin m), Continuous s ∧ ∀ x : U, s x ∈ C x) :
    ∃ s : X → EuclideanSpace ℝ (Fin m), Continuous s ∧ ∀ x, s x ∈ C x := by
  classical
  refine average C hC fun p => ?_
  obtain ⟨U, oU, hp, s, hs, hsC⟩ := loc p
  refine ⟨U, oU, hp, fun x => if h : x ∈ U then s ⟨x, h⟩ else 0, ?_, fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert hs using 1
    ext1 x
    simp
  · simpa [hx] using hsC ⟨x, hx⟩

end Arche.Lessons.Next.N4Functions.ConvexChoice
