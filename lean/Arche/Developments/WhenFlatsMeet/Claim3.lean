import Arche.Lessons.First.G1Affine.FlatAverages
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

set_option autoImplicit false

namespace Arche.Developments.WhenFlatsMeet.Claim3

/-!
Certificate for the claim `m3` of `dev.geo.affine.meet.when-flats-meet`, stated in the section
"Recognising a flat". The average of points, the line through two points and flats are those of the
certificates of `geo.affine.average` and `geo.affine.flat-averages`: `line K A B` is the set of the
points `A + t(B - A)`, and `ContainsLines K F` says that `F` contains `line K A B` for any two
different points `A`, `B` of `F`.
-/

open Finset Module Arche.Lessons.First.G1Affine.Averages Arche.Lessons.First.G1Affine.FlatAverages

section
variable {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]

/-- The fourth corner `O + v + w` as an average of two points on the lines from `O`. -/
theorem fourth_corner {m : K} (h0 : m ≠ 0) (h1 : m ≠ 1) (O : X) (v w : V) :
    average univ ![m, 1 - m] ![((1 / m) • v) +ᵥ O, ((1 / (1 - m)) • w) +ᵥ O] = (v + w) +ᵥ O := by
  have h1' : 1 - m ≠ 0 := sub_ne_zero.2 h1.symm
  rw [average_two (by ring) _ _ O, vadd_vsub, vadd_vsub, smul_smul, smul_smul,
    mul_one_div_cancel h0, mul_one_div_cancel h1', one_smul, one_smul]

/-- Without an element other than 0 and 1 the field has exactly two elements. -/
theorem card_eq_two (h : ¬ ∃ m : K, m ≠ 0 ∧ m ≠ 1) : Nat.card K = 2 := by
  have h1 : (Set.univ : Set K) = {0, 1} := by
    ext a
    simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, true_iff]
    by_contra ha
    push Not at ha
    exact h ⟨a, ha⟩
  rw [← Set.ncard_univ, h1, Set.ncard_pair zero_ne_one]

theorem line_eq_pair (h : ¬ ∃ m : K, m ≠ 0 ∧ m ≠ 1) (A B : X) : line K A B = {A, B} := by
  ext R
  constructor
  · rintro ⟨t, rfl⟩
    by_cases h0 : t = 0
    · left; simp [h0]
    · have h1 : t = 1 := by
        by_contra h1
        exact h ⟨t, h0, h1⟩
      right; simp [h1]
  · rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

/-- If three different points `A`, `B`, `C` are a flat, it contains `A + (B - A) + (C - A)`. But
this is none of the three points, because `1 + 1 = 0`. -/
theorem three_not_flat (h : ¬ ∃ m : K, m ≠ 0 ∧ m ≠ 1) {A B C : X} (hAB : A ≠ B) (hAC : A ≠ C)
    (hBC : B ≠ C) : ¬ IsFlat K ({A, B, C} : Set X) := by
  intro hF
  have h2 : (-1 : K) = 1 := by
    by_contra h1
    exact h ⟨-1, neg_ne_zero.2 one_ne_zero, h1⟩
  have hD := hF.averages 3 ![1, 1, -1] ![B, C, A] (by simp [Fin.sum_univ_three]) (by
    intro i; fin_cases i <;> simp)
  rw [average_three (by ring) B C A A] at hD
  simp only [one_smul, vsub_self, smul_zero, add_zero] at hD
  rcases hD with e | e | e
  · -- `(B - A) + (C - A) = 0` gives `B - A = C - A`
    have e1 : (B -ᵥ A : V) + (C -ᵥ A) = 0 := by
      rw [← vadd_vsub ((B -ᵥ A : V) + (C -ᵥ A)) A, e, vsub_self]
    have e2 : (B -ᵥ A : V) = C -ᵥ A := by
      rw [eq_neg_of_add_eq_zero_left e1, ← neg_one_smul K, h2, one_smul]
    exact hBC (vsub_left_cancel e2)
  · have e1 : (B -ᵥ A : V) + (C -ᵥ A) = B -ᵥ A := by
      rw [← vadd_vsub ((B -ᵥ A : V) + (C -ᵥ A)) A, e]
    exact hAC (vsub_eq_zero_iff_eq.1 (add_eq_left.1 e1)).symm
  · have e1 : (B -ᵥ A : V) + (C -ᵥ A) = C -ᵥ A := by
      rw [← vadd_vsub ((B -ᵥ A : V) + (C -ᵥ A)) A, e]
    exact hAB (vsub_eq_zero_iff_eq.1 (add_eq_right.1 e1)).symm

end

/-- The claim `m3`. -/
theorem certificate (K V X : Type*) [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X] :
    -- `O + v + w` is the average with the weights `m`, `1 - m` of `O + (1/m)v`, `O + (1/(1-m))w`
    (∀ m : K, m ≠ 0 → m ≠ 1 → ∀ (O : X) (v w : V),
      average univ ![m, 1 - m] ![((1 / m) • v) +ᵥ O, ((1 / (1 - m)) • w) +ᵥ O] = (v + w) +ᵥ O) ∧
    -- if `2 ≠ 0`, it is the midpoint of `O + 2v` and `O + 2w`
    ((2 : K) ≠ 0 → ∀ (O : X) (v w : V),
      average univ ![(1 / 2 : K), 1 / 2] ![((2 : K) • v) +ᵥ O, ((2 : K) • w) +ᵥ O] =
        (v + w) +ᵥ O) ∧
    -- a field without such an `m`
    ((¬ ∃ m : K, m ≠ 0 ∧ m ≠ 1) →
      -- has exactly two elements
      Nat.card K = 2 ∧
      -- the line through two different points `A`, `B` is `{A, B}`
      (∀ A B : X, A ≠ B → line K A B = {A, B}) ∧
      -- every set contains the line through any two of its different points
      (∀ F : Set X, ContainsLines K F) ∧
      -- a plane has four points, and no three different points of it are a flat
      (finrank K V = 2 → Nat.card X = 4 ∧
        ∀ A B C : X, A ≠ B → A ≠ C → B ≠ C → ¬ IsFlat K ({A, B, C} : Set X))) := by
  refine ⟨fun m h0 h1 O v w => fourth_corner h0 h1 O v w, fun h O v w => ?_, fun h =>
    ⟨card_eq_two h, fun A B _ => line_eq_pair h A B, fun F A hA B hB _ => ?_, fun hV =>
      ⟨?_, fun A B C => three_not_flat h⟩⟩⟩
  · rw [average_two (by rw [← add_div, one_add_one_eq_two, div_self h]) _ _ O, vadd_vsub,
      vadd_vsub, smul_smul, smul_smul, one_div_mul_cancel h, one_smul, one_smul]
  · rw [line_eq_pair h]
    rintro R (rfl | rfl)
    exacts [hA, hB]
  · have hfin : FiniteDimensional K V := .of_finrank_pos (by omega)
    let O : X := Classical.arbitrary X
    rw [← Nat.card_congr (Equiv.vaddConst O), Nat.card_congr (finBasis K V).equivFun.toEquiv,
      Nat.card_fun, card_eq_two h, Nat.card_fin, hV]
    norm_num

end Arche.Developments.WhenFlatsMeet.Claim3
