import Arche.Lessons.Learning.Shatter
import Arche.Lessons.Convex.Hull
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Points cut out by half-planes

`x.prob.learning.half-planes.solution`: the class of closed half-planes has the dimension `3`.
-/

namespace Arche.Lessons.Learning.HalfPlanes

open Shatter
open scoped RealInnerProductSpace

/-- The plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The closed half-planes `{x | ⟨a, x⟩ ≥ c}` with `a ≠ 0`. -/
def halfPlanes : Set (Set Plane) := {H | ∃ a : Plane, a ≠ 0 ∧ ∃ c : ℝ, H = {x | c ≤ ⟪a, x⟫}}

theorem inner_eq (a x : Plane) : ⟪a, x⟫ = a 0 * x 0 + a 1 * x 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- The three points `(0, 0)`, `(1, 0)`, `(0, 1)`. -/
noncomputable def corner : Fin 3 → Plane := ![!₂[0, 0], !₂[1, 0], !₂[0, 1]]

theorem corner_injective : Function.Injective corner := by
  intro i j h
  have h0 := congrArg (fun p : Plane => p 0) h
  have h1 := congrArg (fun p : Plane => p 1) h
  fin_cases i <;> fin_cases j <;> simp [corner] at h0 h1 ⊢

/-- Step 1: every set of the three points is cut out by a half-plane. -/
theorem corners_cut (B : Set Plane) : ∃ H ∈ halfPlanes, ∀ i, corner i ∈ H ↔ corner i ∈ B := by
  classical
  let b : Fin 3 → ℝ := fun i => if corner i ∈ B then 1 else -1
  have hb : ∀ i, 0 ≤ b i ↔ corner i ∈ B := by
    intro i
    by_cases h : corner i ∈ B <;> simp [b, h]
  by_cases hc : b 1 - b 0 = 0 ∧ b 2 - b 0 = 0
  · -- the values are all equal: all three points, or none
    have e : ∀ i, b i = b 0 := by
      intro i
      fin_cases i
      · rfl
      · exact sub_eq_zero.1 hc.1
      · exact sub_eq_zero.1 hc.2
    have ha : (!₂[1, 0] : Plane) ≠ 0 := fun h => by
      simpa using congrArg (fun p : Plane => p 0) h
    by_cases h0 : corner 0 ∈ B
    · refine ⟨_, ⟨!₂[1, 0], ha, 0, rfl⟩, fun i => ?_⟩
      have : corner i ∈ B := (hb i).1 (by rw [e i]; exact (hb 0).2 h0)
      simp only [this, iff_true, Set.mem_ofPred_eq, inner_eq]
      fin_cases i <;> simp [corner]
    · refine ⟨_, ⟨!₂[1, 0], ha, 2, rfl⟩, fun i => ?_⟩
      have : corner i ∉ B := fun h => h0 ((hb 0).1 (by rw [← e i]; exact (hb i).2 h))
      simp only [this, iff_false, Set.mem_ofPred_eq, inner_eq, not_le]
      fin_cases i <;> simp [corner]
  · -- the function `b 0 + (b 1 - b 0) x + (b 2 - b 0) y` has the value `b i` at the point `i`
    refine ⟨_, ⟨!₂[b 1 - b 0, b 2 - b 0], ?_, -b 0, rfl⟩, fun i => ?_⟩
    · intro h
      exact hc ⟨by simpa using congrArg (fun p : Plane => p 0) h,
        by simpa using congrArg (fun p : Plane => p 1) h⟩
    · rw [← hb i]
      simp only [Set.mem_ofPred_eq, inner_eq]
      fin_cases i <;> simp [corner]

open scoped Classical in
theorem corners_shattered : Shatters halfPlanes (Finset.univ.image corner) := by
  intro B hB
  obtain ⟨H, hH, h⟩ := corners_cut B
  refine ⟨H, hH, ?_⟩
  ext p
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 h2)
    exact (h i).1 h1
  · intro hp
    have h2 := hB hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 h2)
    exact ⟨(h i).2 hp, h2⟩

/-- Half-planes are convex, and so are their complements. -/
theorem convex {H : Set Plane} (hH : H ∈ halfPlanes) : Convex ℝ H ∧ Convex ℝ Hᶜ := by
  obtain ⟨a, _, c, rfl⟩ := hH
  have hl : IsLinearMap ℝ fun x : Plane => ⟪a, x⟫ :=
    ⟨fun x y => inner_add_right a x y, fun r x => by simp [inner_smul_right]⟩
  refine ⟨convex_halfSpace_ge hl c, ?_⟩
  have : {x : Plane | c ≤ ⟪a, x⟫}ᶜ = {x | ⟪a, x⟫ < c} := by
    ext x; simp
  rw [this]
  exact convex_halfSpace_lt hl c

/-- Step 2: no set of four points is shattered. -/
theorem four_not_shattered (S : Finset Plane) (hS : S.card = 4) : ¬ Shatters halfPlanes S := by
  intro h
  -- Radon's theorem in the plane
  obtain ⟨I, z, hP, hQ⟩ := Convex.Hull.radon (fun p : S => (p : Plane)) (by simp [hS])
  obtain ⟨H, hH, e⟩ := h ((fun p : S => (p : Plane)) '' I) (by
    rintro _ ⟨p, _, rfl⟩
    exact p.2)
  have h1 : (fun p : S => (p : Plane)) '' I ⊆ H := fun p hp => (e.symm ▸ hp : p ∈ H ∩ S).1
  have h2 : (fun p : S => (p : Plane)) '' Iᶜ ⊆ Hᶜ := by
    rintro _ ⟨p, hp, rfl⟩ hpH
    have : (p : Plane) ∈ H ∩ S := ⟨hpH, p.2⟩
    rw [e] at this
    obtain ⟨q, hq, hqp⟩ := this
    exact hp (Subtype.ext hqp ▸ hq)
  exact convexHull_min h2 (convex hH).2 hQ (convexHull_min h1 (convex hH).1 hP)

/-- `x.prob.learning.half-planes.solution`: the dimension of the class of all closed half-planes
is `3`. -/
theorem dimension : DimEq halfPlanes 3 := by
  classical
  refine ⟨⟨_, corners_shattered, ?_⟩, fun S hS => ?_⟩
  · rw [Finset.card_image_of_injective _ corner_injective]
    rfl
  · by_contra hc
    obtain ⟨T, hT, e⟩ := Finset.exists_subset_card_eq (show 4 ≤ S.card by omega)
    exact four_not_shattered T e (hS.mono hT)

end Arche.Lessons.Learning.HalfPlanes
