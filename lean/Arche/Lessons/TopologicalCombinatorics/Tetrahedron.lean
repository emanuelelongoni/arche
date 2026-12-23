import Arche.Lessons.TopologicalCombinatorics.Radon
import Mathlib.Data.Fin.VecNotation

/-! x.comb.topological.tetrahedron.solution: two ways to divide four corners. -/

noncomputable section
open Set
namespace Arche.Lessons.TopologicalCombinatorics.Tetrahedron
open Shared

abbrev Map := (Fin 4 → ℝ) → Fin 2 → ℝ

/-- The image of the corner `i` lies in the image of the opposite side. -/
def CornerInSide (f : Map) (i : Fin 4) : Prop := f (Pi.single i 1) ∈ f '' face {i}ᶜ

/-- The images of the edge `s` and of the opposite edge meet. -/
def EdgesMeet (f : Map) (s : Finset (Fin 4)) : Prop := (f '' face s ∩ f '' face sᶜ).Nonempty

/-- A face with one corner is a point. -/
lemma face_single {i : Fin 4} {x : Fin 4 → ℝ} (h : x ∈ face {i}) : x = Pi.single i 1 := by
  have z (j) (hj : j ≠ i) : x j = 0 := h.2 j (by simpa using hj)
  have one : x i = 1 := by rw [← h.1.2, Finset.sum_eq_single i (fun j _ hj => z j hj) (by simp)]
  ext j
  by_cases hj : j = i
  · rw [hj, one, Pi.single_eq_same]
  · rw [z j hj, Pi.single_eq_of_ne hj]

/-- Step 1. One of the two cases occurs. -/
theorem cases (f : Map) (cf : ContinuousOn f (simplex 4)) :
    (∃ i, CornerInSide f i) ∨ ∃ s : Finset (Fin 4), s.card = 2 ∧ EdgesMeet f s := by
  obtain ⟨s,t,dis,_,⟨x,hx,rfl⟩,⟨y,hy,e⟩⟩ := Radon.radon (d := 2) (by norm_num) f cf
  -- add the other corners to the second face
  have hy := face_mono (Finset.subset_compl_iff_disjoint_left.mpr dis) hy
  have a := Finset.card_pos.mpr (face_nonempty hx)
  have b := Finset.card_pos.mpr (face_nonempty hy)
  have c := Finset.card_add_card_compl s
  rw [Fintype.card_fin] at c
  rcases (by omega : s.card = 1 ∨ s.card = 2 ∨ sᶜ.card = 1) with h|h|h
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h
    exact Or.inl ⟨i, y, hy, by rw [e, ← face_single hx]⟩
  · exact Or.inr ⟨s, h, f x, ⟨x,hx,rfl⟩, ⟨y,hy,e⟩⟩
  · obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h
    rw [hi] at hy
    refine Or.inl ⟨i, x, ?_, by rw [← e, ← face_single hy]⟩
    rwa [← hi, compl_compl]

/-- The affine map with the given images of the corners. -/
def affine (p : Fin 4 → Fin 2 → ℝ) : Map := fun x => ∑ i, x i • p i

lemma affine_continuous (p : Fin 4 → Fin 2 → ℝ) : Continuous (affine p) := by
  unfold affine; fun_prop

lemma affine_corner (p : Fin 4 → Fin 2 → ℝ) (i : Fin 4) : affine p (Pi.single i 1) = p i := by
  simp [affine, Pi.single_apply]

lemma affine_eq (p : Fin 4 → Fin 2 → ℝ) (x : Fin 4 → ℝ) (a : Fin 2) :
    affine p x a = x 0 * p 0 a + x 1 * p 1 a + x 2 * p 2 a + x 3 * p 3 a := by
  simp [affine, Fin.sum_univ_four]

/-- The centre and the corners of a triangle. -/
def triangle : Fin 4 → Fin 2 → ℝ := ![![0,0], ![1,0], ![0,1], ![-1,-1]]

/-- The corners of a square, in their order. -/
def square : Fin 4 → Fin 2 → ℝ := ![![1,0], ![0,1], ![-1,0], ![0,-1]]

lemma coords {s : Finset (Fin 4)} {x : Fin 4 → ℝ} (h : x ∈ face s) :
    (0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ 0 ≤ x 3) ∧ x 0 + x 1 + x 2 + x 3 = 1 ∧ ∀ i ∉ s, x i = 0 :=
  ⟨⟨h.1.1 0, h.1.1 1, h.1.1 2, h.1.1 3⟩, by rw [← h.1.2, Fin.sum_univ_four], h.2⟩

/-- Step 2, first example. Only the corner over the centre lies in the opposite side. -/
theorem triangleCorner (i : Fin 4) : CornerInSide (affine triangle) i ↔ i = 0 := by
  constructor
  · rintro ⟨y,hy,e⟩
    rw [affine_corner] at e
    obtain ⟨⟨_,_,_,_⟩,_,z⟩ := coords hy
    have e0 := congrFun e 0
    have e1 := congrFun e 1
    have zi := z i (by simp)
    rw [affine_eq] at e0 e1
    fin_cases i <;> simp [triangle] at e0 e1 zi ⊢ <;> linarith
  · rintro rfl
    refine ⟨![0,1/3,1/3,1/3], ⟨⟨fun i => ?_, ?_⟩, fun i hi => ?_⟩, ?_⟩
    · fin_cases i <;> norm_num
    · simp [Fin.sum_univ_four]; norm_num
    · have : i = 0 := by simpa using hi
      rw [this]; rfl
    · rw [affine_corner]
      ext a
      rw [affine_eq]
      fin_cases a <;> simp [triangle]

/-- Step 2, first example. No two opposite edges have images that meet. -/
theorem triangleEdges (s : Finset (Fin 4)) (hs : s.card = 2) :
    ¬EdgesMeet (affine triangle) s := by
  rintro ⟨_,⟨x,hx,rfl⟩,⟨y,hy,e⟩⟩
  obtain ⟨⟨_,_,_,_⟩,_,zx⟩ := coords hx
  obtain ⟨⟨_,_,_,_⟩,_,zy⟩ := coords hy
  have e0 := congrFun e 0
  have e1 := congrFun e 1
  rw [affine_eq, affine_eq] at e0 e1
  simp [triangle] at e0 e1
  have all : s = {0,1} ∨ s = {0,2} ∨ s = {0,3} ∨ s = {1,2} ∨ s = {1,3} ∨ s = {2,3} := by
    clear zx zy hx hy
    revert s; decide
  have z0 := zx 0; have z1 := zx 1; have z2 := zx 2; have z3 := zx 3
  have w0 := zy 0; have w1 := zy 1; have w2 := zy 2; have w3 := zy 3
  rcases all with rfl|rfl|rfl|rfl|rfl|rfl <;> simp at z0 z1 z2 z3 w0 w1 w2 w3 <;> linarith

/-- Step 2, second example. No corner lies in the triangle of the three others. -/
theorem squareCorner (i : Fin 4) : ¬CornerInSide (affine square) i := by
  rintro ⟨y,hy,e⟩
  rw [affine_corner] at e
  obtain ⟨⟨_,_,_,_⟩,_,z⟩ := coords hy
  have e0 := congrFun e 0
  have e1 := congrFun e 1
  have zi := z i (by simp)
  rw [affine_eq] at e0 e1
  fin_cases i <;> simp [square] at e0 e1 zi <;> linarith

/-- Step 2, second example. The two diagonals meet. -/
theorem squareEdges : EdgesMeet (affine square) {0,2} := by
  refine ⟨affine square ![1/2,0,1/2,0], ⟨_, ⟨⟨fun i => ?_, ?_⟩, fun i hi => ?_⟩, rfl⟩,
    ⟨![0,1/2,0,1/2], ⟨⟨fun i => ?_, ?_⟩, fun i hi => ?_⟩, ?_⟩⟩
  · fin_cases i <;> norm_num
  · simp [Fin.sum_univ_four]; norm_num
  · fin_cases i <;> simp at hi ⊢
  · fin_cases i <;> norm_num
  · simp [Fin.sum_univ_four]; norm_num
  · fin_cases i <;> simp at hi ⊢
  · ext a
    rw [affine_eq, affine_eq]
    fin_cases a <;> simp [square]

/-- x.comb.topological.tetrahedron.solution: for a continuous map of a tetrahedron to the plane
the image of a corner lies in the image of the opposite side, or the images of two opposite edges
meet. There is a map with only the first case and one with only the second case. -/
theorem solution :
    (∀ f : Map, ContinuousOn f (simplex 4) →
      (∃ i, CornerInSide f i) ∨ ∃ s : Finset (Fin 4), s.card = 2 ∧ EdgesMeet f s) ∧
    (∃ f : Map, Continuous f ∧ (∃ i, CornerInSide f i) ∧
      ¬∃ s : Finset (Fin 4), s.card = 2 ∧ EdgesMeet f s) ∧
    ∃ f : Map, Continuous f ∧ (¬∃ i, CornerInSide f i) ∧
      ∃ s : Finset (Fin 4), s.card = 2 ∧ EdgesMeet f s :=
  ⟨cases,
    ⟨affine triangle, affine_continuous _, ⟨0, (triangleCorner 0).mpr rfl⟩,
      fun ⟨s,hs,h⟩ => triangleEdges s hs h⟩,
    ⟨affine square, affine_continuous _, fun ⟨i,h⟩ => squareCorner i h, {0,2}, rfl, squareEdges⟩⟩

end Arche.Lessons.TopologicalCombinatorics.Tetrahedron
