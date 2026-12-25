import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-!
# Continuity in terms of closures

Certificate for `top.nearness.continuous-closure.proof`: the circle (a), (b), (c), (a), with the
test for closed sets (`top.limits.closed-test`, here `continuous_iff_isClosed`), and the two
examples of strict inclusions.
-/

namespace Arche.Lessons.First.W4Topology.ContinuousClosure

open Set

universe u v

section Circle

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}

/-- Step 1: (a) gives (b). -/
theorem image_of_continuous (hf : Continuous f) (A : Set X) :
    f '' closure A ⊆ closure (f '' A) := by
  have closed : IsClosed (f ⁻¹' closure (f '' A)) :=
    continuous_iff_isClosed.1 hf _ isClosed_closure
  have contains : A ⊆ f ⁻¹' closure (f '' A) :=
    fun a ha => subset_closure (mem_image_of_mem f ha)
  exact image_subset_iff.2 (closure_minimal contains closed)

/-- Step 2: (b) gives (c), by (b) for `f ⁻¹' B`. -/
theorem preimage_of_image (hb : ∀ A : Set X, f '' closure A ⊆ closure (f '' A)) (B : Set Y) :
    closure (f ⁻¹' B) ⊆ f ⁻¹' closure B := by
  have h : closure (f '' (f ⁻¹' B)) ⊆ closure B :=
    closure_minimal ((image_preimage_subset f B).trans subset_closure) isClosed_closure
  exact image_subset_iff.1 ((hb (f ⁻¹' B)).trans h)

/-- Step 3: (c) gives (a). -/
theorem continuous_of_preimage (hc : ∀ B : Set Y, closure (f ⁻¹' B) ⊆ f ⁻¹' closure B) :
    Continuous f := by
  rw [continuous_iff_isClosed]
  intro B hB
  have h : closure (f ⁻¹' B) ⊆ f ⁻¹' B := by
    have := hc B
    rwa [hB.closure_eq] at this
  rw [← Subset.antisymm h subset_closure]
  exact isClosed_closure

end Circle

/-- The function of Step 4. -/
noncomputable def bump (x : ℝ) : ℝ := 1 / (1 + x ^ 2)

theorem continuous_bump : Continuous bump := by
  have h1 : Continuous fun x : ℝ => 1 + x ^ 2 := by fun_prop
  have h2 : ∀ x : ℝ, 1 + x ^ 2 ≠ 0 := fun x => by positivity
  exact continuous_const.div h1 h2

/-- Step 4: the image of `bump` is `(0,1]`, by solving `y = 1/(1+x²)`. -/
theorem range_bump : bump '' univ = Ioc 0 1 := by
  ext y
  constructor
  · rintro ⟨x, -, rfl⟩
    refine ⟨by unfold bump; positivity, ?_⟩
    unfold bump
    rw [div_le_one (by positivity)]
    nlinarith [sq_nonneg x]
  · rintro ⟨h0, h1⟩
    refine ⟨Real.sqrt (1 / y - 1), trivial, ?_⟩
    have : 0 ≤ 1 / y - 1 := by
      rw [sub_nonneg, le_div_iff₀ h0]
      linarith
    unfold bump
    rw [Real.sq_sqrt this]
    simp

/-- Step 4: for `bump` and `A = ℝ` the inclusion in (b) is strict. -/
theorem strict_image :
    bump '' closure univ = Ioc 0 1 ∧ closure (bump '' univ) = Icc 0 1 ∧
      bump '' closure univ ⊂ closure (bump '' univ) := by
  have h1 : bump '' closure univ = Ioc 0 1 := by rw [closure_univ, range_bump]
  have h2 : closure (bump '' univ) = Icc 0 1 := by
    rw [range_bump, closure_Ioc zero_ne_one]
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  exact ⟨Ioc_subset_Icc_self, fun h => lt_irrefl _ (h (left_mem_Icc.2 zero_le_one)).1⟩

/-- Step 4: for the constant map `0` and `B = (0,1)` the inclusion in (c) is strict. -/
theorem strict_preimage :
    (fun _ : ℝ => (0 : ℝ)) ⁻¹' Ioo 0 1 = ∅ ∧
      (fun _ : ℝ => (0 : ℝ)) ⁻¹' closure (Ioo 0 1) = univ ∧
      closure ((fun _ : ℝ => (0 : ℝ)) ⁻¹' Ioo 0 1) ⊂
        (fun _ : ℝ => (0 : ℝ)) ⁻¹' closure (Ioo 0 1) := by
  have h1 : (fun _ : ℝ => (0 : ℝ)) ⁻¹' Ioo 0 1 = ∅ :=
    eq_empty_of_forall_notMem fun _ hx => lt_irrefl _ hx.1
  have h2 : (fun _ : ℝ => (0 : ℝ)) ⁻¹' closure (Ioo 0 1) = univ := by
    rw [closure_Ioo zero_ne_one]
    exact eq_univ_of_forall fun _ => left_mem_Icc.2 zero_le_one
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2, closure_empty]
  exact ⟨empty_subset _, fun h => h (mem_univ (0 : ℝ))⟩

/-- Certifies `top.nearness.continuous-closure.proof`: the equivalence, and one continuous map
for each of the two strict inclusions. -/
theorem continuous_closure :
    (∀ (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y),
      List.TFAE [Continuous f, ∀ A : Set X, f '' closure A ⊆ closure (f '' A),
        ∀ B : Set Y, closure (f ⁻¹' B) ⊆ f ⁻¹' closure B]) ∧
    (Continuous bump ∧ bump '' closure univ ⊂ closure (bump '' univ)) ∧
    (Continuous (fun _ : ℝ => (0 : ℝ)) ∧
      closure ((fun _ : ℝ => (0 : ℝ)) ⁻¹' Ioo 0 1) ⊂
        (fun _ : ℝ => (0 : ℝ)) ⁻¹' closure (Ioo 0 1)) := by
  refine ⟨fun X Y _ _ f => ?_, ⟨continuous_bump, strict_image.2.2⟩,
    ⟨continuous_const, strict_preimage.2.2⟩⟩
  tfae_have 1 → 2 := image_of_continuous
  tfae_have 2 → 3 := preimage_of_image
  tfae_have 3 → 1 := continuous_of_preimage
  tfae_finish

end Arche.Lessons.First.W4Topology.ContinuousClosure
