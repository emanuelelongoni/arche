import Arche.Lessons.First.G1Affine.Averages
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

/-!
Flats are the non-empty sets that contain the averages of their points; over a field with more than
two elements it is enough that they contain lines, and over the field with two elements it is not.

`v +ᵥ P` is the point `P + v` of the prose, and `Q -ᵥ P` is the vector `Q - P`.
-/

namespace Arche.Lessons.First.G1Affine.FlatAverages

open Finset Averages

section
variable (K : Type*) {V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]

/-- The set `P + W` of all points `P + w` with `w` in the subspace `W`. -/
def flat {K : Type*} [Field K] [Module K V] (P : X) (W : Submodule K V) : Set X :=
  {Q | ∃ w ∈ W, Q = w +ᵥ P}

/-- `F` is a flat: it has the form `P + W` with a point `P` and a subspace `W`. -/
def IsFlat (F : Set X) : Prop := ∃ (P : X) (W : Submodule K V), F = flat P W

/-- The set of the points `A + t(B - A)` with `t ∈ K`. For `A ≠ B` it is the line through `A` and
`B`. -/
def line (A B : X) : Set X := {R | ∃ t : K, R = (t • (B -ᵥ A)) +ᵥ A}

/-- `F` contains every average of `n` points of `F`. -/
def ContainsAverages (n : ℕ) (F : Set X) : Prop :=
  ∀ (l : Fin n → K) (P : Fin n → X), ∑ i, l i = 1 → (∀ i, P i ∈ F) → average univ l P ∈ F

/-- `F` contains with any two different points the line through them. -/
def ContainsLines (F : Set X) : Prop := ∀ A ∈ F, ∀ B ∈ F, A ≠ B → line K A B ⊆ F

variable {K}

/-- The line through `A` and `B` consists of the points `(1 - t) A + t B`. -/
theorem mem_line_iff {A B R : X} :
    R ∈ line K A B ↔ ∃ t : K, R = average univ ![1 - t, t] ![A, B] := by
  refine exists_congr fun t => ?_
  rw [average_two (by ring) A B A]
  simp

/-- The idea of the proof: if the shifts from the point `O` of `F` to the points of `F` can be added
and multiplied by numbers, then `F = O + W` with the subspace `W` of these shifts. -/
theorem isFlat_of_shifts {F : Set X} {O : X} (hO : O ∈ F)
    (hadd : ∀ v w : V, v +ᵥ O ∈ F → w +ᵥ O ∈ F → (v + w) +ᵥ O ∈ F)
    (hsmul : ∀ (a : K) (v : V), v +ᵥ O ∈ F → (a • v) +ᵥ O ∈ F) : IsFlat K F := by
  let W : Submodule K V :=
    { carrier := {v | v +ᵥ O ∈ F}
      zero_mem' := by simpa using hO
      add_mem' := fun {v w} => hadd v w
      smul_mem' := hsmul }
  refine ⟨O, W, Set.ext fun Q => ⟨fun hQ => ⟨Q -ᵥ O, ?_, (vsub_vadd Q O).symm⟩, ?_⟩⟩
  · change (Q -ᵥ O) +ᵥ O ∈ F
    rwa [vsub_vadd]
  · rintro ⟨w, hw, rfl⟩
    exact hw

/-- Step 1. A flat contains the averages of its points. -/
theorem IsFlat.averages {F : Set X} (hF : IsFlat K F) (n : ℕ) : ContainsAverages K n F := by
  obtain ⟨O, W, rfl⟩ := hF
  intro l P hl hP
  choose w hw hPw using hP
  refine ⟨∑ i, l i • w i, W.sum_mem fun i _ => W.smul_mem _ (hw i), ?_⟩
  rw [average_eq hl P O, pointFrom, vectorFrom]
  simp only [hPw, vadd_vsub]

/-- Step 1, the last sentence. A flat contains the line through any two of its points. -/
theorem IsFlat.lines {F : Set X} (hF : IsFlat K F) : ContainsLines K F := by
  intro A hA B hB _ R hR
  obtain ⟨t, rfl⟩ := mem_line_iff.1 hR
  refine hF.averages 2 _ _ (by simp [Fin.sum_univ_two]) fun i => ?_
  fin_cases i
  exacts [hA, hB]

/-- Step 2. Averages of three points are enough, over every field. The multiple `a v` is reached by
the average `a P + (1 - a) O + 0 O`. This is also the last sentence of the witness. -/
theorem isFlat_of_three {F : Set X} (hne : F.Nonempty) (hF : ContainsAverages K 3 F) :
    IsFlat K F := by
  obtain ⟨O, hO⟩ := hne
  have key : ∀ (a b c : K) (P Q : X), a + b + c = 1 → P ∈ F → Q ∈ F →
      average univ ![a, b, c] ![P, Q, O] ∈ F := by
    intro a b c P Q h hP hQ
    refine hF _ _ (by simpa [Fin.sum_univ_three] using h) fun i => ?_
    fin_cases i
    exacts [hP, hQ, hO]
  refine isFlat_of_shifts hO (fun v w hv hw => ?_) fun a v hv => ?_
  · -- the average `P + Q - O`
    have h := key 1 1 (-1) _ _ (by ring) hv hw
    rw [average_three (by ring) _ _ _ O] at h
    simpa using h
  · -- the average `a P + (1 - a) O`
    have h := key a (1 - a) 0 _ _ (by ring) hv hO
    rw [average_three (by ring) _ _ _ O] at h
    simpa using h

/-- Step 3. If `K` has more than two elements, lines are enough. -/
theorem isFlat_of_lines (hK : 2 < ENat.card K) {F : Set X} (hne : F.Nonempty)
    (hF : ContainsLines K F) : IsFlat K F := by
  obtain ⟨O, hO⟩ := hne
  have hsmul : ∀ (a : K) (v : V), v +ᵥ O ∈ F → (a • v) +ᵥ O ∈ F := by
    intro a v hv
    by_cases hP : v +ᵥ O = O
    · have h0 : v = 0 := by rw [← vadd_vsub v O, hP, vsub_self]
      simpa [h0] using hO
    · exact hF O hO _ hv (Ne.symm hP) ⟨a, by rw [vadd_vsub]⟩
  refine isFlat_of_shifts hO (fun v w hv hw => ?_) hsmul
  obtain ⟨m, h0, h1⟩ := exists_ne_zero_one hK
  have h1' : 1 - m ≠ 0 := sub_ne_zero.2 h1.symm
  have hP' := hsmul m⁻¹ v hv
  have hQ' := hsmul (1 - m)⁻¹ w hw
  -- the point `m P' + (1 - m) Q'` is `O + (v + w)`
  have hR : average univ ![m, 1 - m] ![(m⁻¹ • v) +ᵥ O, ((1 - m)⁻¹ • w) +ᵥ O] = (v + w) +ᵥ O := by
    rw [average_two (by ring) _ _ O, vadd_vsub, vadd_vsub, smul_inv_smul₀ h0, smul_inv_smul₀ h1']
  rw [← hR]
  by_cases hPQ : (m⁻¹ • v) +ᵥ O = ((1 - m)⁻¹ • w) +ᵥ O
  · -- if `P' = Q'`, the average is `P'`
    rw [← hPQ, average_two (by ring) _ _ ((m⁻¹ • v) +ᵥ O)]
    simpa using hP'
  · refine hF _ hP' _ hQ' hPQ (mem_line_iff.2 ⟨1 - m, ?_⟩)
    rw [sub_sub_cancel]

/-- Certifies `geo.affine.flat-averages.proof`, parts (a) and (b). -/
theorem flat_averages {F : Set X} (hne : F.Nonempty) :
    (IsFlat K F ↔ ∀ n, ContainsAverages K n F) ∧
    (2 < ENat.card K → (IsFlat K F ↔ ContainsLines K F)) :=
  ⟨⟨fun h n => h.averages n, fun h => isFlat_of_three hne (h 3)⟩,
    fun hK => ⟨fun h => h.lines, isFlat_of_lines hK hne⟩⟩

end

section TwoElements

/-- The set `{(0,0), (1,0), (0,1)}` in the plane over the field with two elements. -/
def threePoints : Set (ZMod 2 × ZMod 2) := {(0, 0), (1, 0), (0, 1)}

/-- Over the field with two elements the line through `A` and `B` has only the points `A` and `B`. -/
theorem line_two_elements (A B : ZMod 2 × ZMod 2) : line (ZMod 2) A B = {A, B} := by
  ext R
  constructor
  · rintro ⟨t, rfl⟩
    have ht : t = 0 ∨ t = 1 := by revert t; decide
    rcases ht with rfl | rfl
    · left; simp
    · right; simp
  · rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

/-- A flat `P + W` has as many points as `W`, and in this plane this number is 1, 2 or 4. -/
theorem card_flat (P : ZMod 2 × ZMod 2) (W : Submodule (ZMod 2) (ZMod 2 × ZMod 2)) :
    (flat P W).ncard = 1 ∨ (flat P W).ncard = 2 ∨ (flat P W).ncard = 4 := by
  have h1 : flat P W = (fun w => w +ᵥ P) '' (W : Set (ZMod 2 × ZMod 2)) := by
    ext Q
    exact ⟨fun ⟨w, hw, h⟩ => ⟨w, hw, h.symm⟩, fun ⟨w, hw, h⟩ => ⟨w, hw, h.symm⟩⟩
  have h2 : (flat P W).ncard = Nat.card W.toAddSubgroup := by
    rw [h1, Set.ncard_image_of_injective _ (vadd_right_injective P)]
    rfl
  have h3 : Nat.card W.toAddSubgroup ∣ 4 := by
    have h := W.toAddSubgroup.card_addSubgroup_dvd_card
    simpa [Nat.card_prod, Nat.card_zmod] using h
  rw [h2]
  have h4 := Nat.le_of_dvd (by norm_num) h3
  interval_cases Nat.card W.toAddSubgroup <;> omega

/-- The set has three points, so it is not a flat. -/
theorem not_flat_by_counting : ¬ IsFlat (ZMod 2) threePoints := by
  rintro ⟨P, W, h⟩
  have h3 : threePoints.ncard = 3 := by
    rw [threePoints, Set.ncard_eq_toFinset_card']
    decide
  have h4 := card_flat P W
  rw [← h, h3] at h4
  omega

/-- Certifies `geo.affine.false-two-elements.witness`: the set is not empty and contains the line
through any two of its points, it is not a flat, and the average `(0,0) + (1,0) + (0,1) = (1,1)` of
its points is missing. -/
theorem witness :
    threePoints.Nonempty ∧ ContainsLines (ZMod 2) threePoints ∧ ¬ IsFlat (ZMod 2) threePoints ∧
    ∑ i, (![1, 1, 1] : Fin 3 → ZMod 2) i = 1 ∧
    average univ (![1, 1, 1] : Fin 3 → ZMod 2)
      (![(0, 0), (1, 0), (0, 1)] : Fin 3 → ZMod 2 × ZMod 2) = (1, 1) ∧
    ((1, 1) : ZMod 2 × ZMod 2) ∉ threePoints := by
  refine ⟨⟨(0, 0), Or.inl rfl⟩, ?_, not_flat_by_counting, by decide, ?_, ?_⟩
  · intro A hA B hB _
    rw [line_two_elements]
    rintro R (rfl | rfl)
    exacts [hA, hB]
  · rw [average_three (by decide) _ _ _ ((0, 0) : ZMod 2 × ZMod 2)]
    decide
  · simp [threePoints]

/-- The claim `geo.affine.false-two-elements`, for all fields and all affine spaces, is false. -/
theorem claim_false :
    ¬ ∀ (K V X : Type) [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X] (F : Set X),
      F.Nonempty → ContainsLines K F → IsFlat K F := fun h =>
  witness.2.2.1 (h (ZMod 2) _ _ threePoints witness.1 witness.2.1)

end TwoElements

end Arche.Lessons.First.G1Affine.FlatAverages
