import Mathlib

namespace Arche.Lessons.Astra.ClaimsHomology1.Hexagon

noncomputable section

abbrev V := Fin 6
def x : V → ℤ := ![2,1,-1,-2,-1,1]
def y : V → ℤ := ![0,1,1,0,-1,-1]

/-- Standard regular hexagon of circumradius and side length 1. -/
def point (i : V) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(x i : ℝ) / 2, (y i : ℝ) * Real.sqrt 3 / 2]

def Edge (t : ℝ) (i j : V) := i ≠ j ∧ dist (point i) (point j) ≤ t

def Triangle (t : ℝ) (i j k : V) := Edge t i j ∧ Edge t j k ∧ Edge t k i

abbrev Side (i j : V) := j = i + 1 ∨ i = j + 1

/-- Label vertices by an axis and its sign. -/
def label (i : V) : Fin 3 × Fin 2 :=
  (⟨i.val % 3, by omega⟩, ⟨i.val / 3, by omega⟩)

private lemma chord (i j : V) :
    dist (point i) (point j) =
    if i = j then 0 else if Side i j then 1
    else if (label i).1 = (label j).1 then 2 else Real.sqrt 3 := by
  have table : ∀ a b : V,
      (x a - x b)^2 + 3 * (y a - y b)^2 =
      if a = b then 0 else if Side a b then 4
      else if (label a).1 = (label b).1 then 16 else 12 := by decide
  have geom : 4 * dist (point i) (point j)^2 =
      (((x i - x j)^2 + 3 * (y i - y j)^2 : ℤ) : ℝ) := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp [point, Real.dist_eq, sq_abs]
    ring_nf
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  rw [table] at geom
  have d := dist_nonneg (x := point i) (y := point j)
  have := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have := Real.sqrt_nonneg 3
  split_ifs at geom ⊢ <;> push_cast at geom <;> nlinarith

private lemma first (t : ℝ) (h : 1 ≤ t) (u : t < Real.sqrt 3) (i j : V) :
    Edge t i j ↔ Side i j := by
  have b : t < 2 := u.trans (by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)])
  rw [Edge, chord]
  by_cases e : i = j
  · subst j; simp
  split_ifs <;> simp_all [not_le.mpr u, not_le.mpr b]

/-- An octahedron has three pairs of opposite vertices. Its faces choose
one vertex from each pair. -/
def Octahedron (t : ℝ) :=
  Function.Bijective label ∧
  (∀ i j, Edge t i j ↔ (label i).1 ≠ (label j).1) ∧
  (∀ i j k, Triangle t i j k ↔ (label i).1 ≠ (label j).1 ∧
    (label j).1 ≠ (label k).1 ∧ (label k).1 ≠ (label i).1)

private lemma second (t : ℝ) (h : Real.sqrt 3 ≤ t) (u : t < 2) : Octahedron t := by
  have one : 1 ≤ t := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have edges (i j : V) : Edge t i j ↔ (label i).1 ≠ (label j).1 := by
    have sep : ∀ a b, Side a b → (label a).1 ≠ (label b).1 := by decide
    rw [Edge, chord]
    by_cases e : i = j
    · subst j; simp
    by_cases s : Side i j
    · simp [e, s, one, sep i j s]
    split_ifs <;> simp_all [not_le.mpr u]
  refine ⟨⟨?_, ?_⟩, edges, fun i j k => by simp only [Triangle, edges]⟩
  · intro i j; exact (show ∀ i j, label i = label j → i = j by decide) i j
  · unfold Function.Surjective; decide

abbrev Chain := V → V → ZMod 2

def Round (t : ℝ) (r : Chain) :=
  (∀ i j, r i j = r j i) ∧ (∀ i j, ¬ Edge t i j → r i j = 0) ∧
  ∀ i, ∑ j, r i j = 0

def ringChain : Chain := fun i j => if Side i j then 1 else 0

private lemma ends (r : Chain) (hr : ∀ i j, ¬ Side i j → r i j = 0) (i : V) :
    ∑ j, r i j = r i (i-1) + r i (i+1) := by
  have ne : ∀ a : V, a-1 ≠ a+1 := by decide
  have pair : ∀ a b : V, Side a b → b ∈ ({a-1, a+1} : Finset V) := by decide
  calc
    _ = ∑ j ∈ ({i-1, i+1} : Finset V), r i j := by
      exact (Finset.sum_subset (Finset.subset_univ _) fun j _ h => hr i j (mt (pair i j) h)).symm
    _ = _ := by simp [ne i]

private lemma only (t : ℝ) (h : 1 ≤ t) (u : t < Real.sqrt 3) (r : Chain) :
    Round t r ↔ r = 0 ∨ r = ringChain := by
  have same := first t h u
  unfold Round
  simp only [same]
  constructor
  · rintro ⟨sym, supp, cycle⟩
    let a (i : V) := r i (i+1)
    have step (i : V) : a i = a (i+1) := by
      have hh := cycle (i+1)
      rw [ends r supp, add_sub_cancel_right, sym (i+1) i] at hh
      exact (show ∀ x y : ZMod 2, x+y = 0 → x = y by decide) _ _ hh
    have const (i : V) : a i = a 0 := by
      have h1 : a 0 = a 1 := step 0
      have h2 : a 1 = a 2 := step 1
      have h3 : a 2 = a 3 := step 2
      have h4 : a 3 = a 4 := step 3
      have h5 : a 4 = a 5 := step 4
      fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one] <;> grind
    have onSide (i j : V) (hs : Side i j) : r i j = a 0 := by
      rcases hs with rfl | rfl
      · exact const i
      · rw [sym]; exact const j
    rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) (a 0) with hz | ho
    · left; funext i j
      by_cases hs : Side i j
      · exact (onSide i j hs).trans hz
      · exact supp i j hs
    · right; funext i j
      unfold ringChain
      split
      · exact (onSide i j (by assumption)).trans ho
      · exact supp i j (by assumption)
  · rintro (rfl | rfl)
    · simp
    have supp : ∀ i j, ¬ Side i j → ringChain i j = 0 := by decide
    refine ⟨by decide, supp, fun i => ?_⟩
    rw [ends _ supp]
    exact (show ∀ a : V, ringChain a (a-1) + ringChain a (a+1) = 0 by decide) i

/-- With no triangles, there are no nonzero rims. Exactly two rounds
therefore mean exactly two homology classes, or one hole. -/
theorem certificate :
    (∀ t : ℝ, 1 ≤ t → t < Real.sqrt 3 →
      (∀ i j, Edge t i j ↔ Side i j) ∧ (∀ i j k, ¬ Triangle t i j k) ∧
      ringChain ≠ 0 ∧ (∀ r, Round t r ↔ r = 0 ∨ r = ringChain)) ∧
    (∀ t : ℝ, Real.sqrt 3 ≤ t → t < 2 → Octahedron t) := by
  refine ⟨fun t h u => ⟨first t h u, ?_, ?_, only t h u⟩, second⟩
  · simp only [Triangle, first t h u]
    decide
  · intro hz
    exact (by decide : ringChain 0 1 ≠ 0) (congrFun (congrFun hz 0) 1)

end

end Arche.Lessons.Astra.ClaimsHomology1.Hexagon
