import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open Matrix Arche.Pivots
variable {K : Type*} [Field K] {m n : ℕ}

example (A : Matrix (Fin n) (Fin n) K) (i j : Fin n) (h : i ≠ j) (c : K) :
    (A.updateRow i (c • A i)).det = c * A.det ∧
    ((A.updateRow i (A j)).updateRow j (A i)).det = -A.det ∧
    (A.updateRow i (A i + c • A j)).det = A.det :=
  rules A i j h c

example [CharP K 2] (A : Matrix (Fin n) (Fin n) K) (i j : Fin n) (h : i ≠ j) :
    (-1 : K) = 1 ∧ ((A.updateRow i (A j)).updateRow j (A i)).det = A.det :=
  charTwo A i j h

#print axioms Arche.Pivots.scale
#print axioms Arche.Pivots.exchange
#print axioms Arche.Pivots.adjust
#print axioms Arche.Pivots.rules
#print axioms Arche.Pivots.charTwo

example (t : ℚ) :
    (family t).det = -2 * t ∧ (IsUnit (family t) ↔ t ≠ 0) ∧
    (t ≠ 0 → (1 / t) • (triangle t 2) = ![0, 0, 1]) ∧
    (family 0).det = 0 ∧ ¬ IsUnit (family 0) ∧
    (∀ c : ℚ, c • triangle 0 2 = 0 ∧ (c • triangle 0 2) 2 ≠ 1) :=
  lastPivot t

example :
    family 2 = !![0,2,1; 1,3,2; 2,8,7] ∧
    (∀ c : ℚ, family 2 1 0 - c * family 2 0 0 = 1) ∧
    middle 2 2 = ![0,2,3] ∧ triangle 2 2 = ![0,0,2] ∧
    (triangle 2).det = 4 ∧ (family 2).det = -4 := opening

#print axioms Arche.Pivots.clearDown
#print axioms Arche.Pivots.lastPivot
#print axioms Arche.Pivots.opening

example (R S : Matrix (Fin m) (Fin n) K) (hr : Reduced R) (hs : Reduced S)
    (toS : ∃ P : Matrix (Fin m) (Fin m) K, P * R = S)
    (toR : ∃ Q : Matrix (Fin m) (Fin m) K, Q * S = R) :
    R = S := uniqueForm R S hr hs toS toR

#print axioms Arche.Pivots.freeColumn
#print axioms Arche.Pivots.uniqueForm

example (K : Type*) [Field K] :
    (¬ ∃ L U, LU (cross K) L U) ∧
    (cross K).updateRow 0 (cross K 0 + cross K 1) = lifted K ∧
    (lifted K).updateRow 1 (lifted K 1 - lifted K 0) = top K ∧
    LU (lifted K) (undo K) (top K) ∧
    (undo K).updateRow 0 (undo K 0 - undo K 1) = leftFactor K ∧
    leftFactor K * top K = cross K ∧ ¬ (leftFactor K).IsLowerTriangular :=
  upwards K

#print axioms Arche.Pivots.noLU
#print axioms Arche.Pivots.upwards

example (K : Type*) [Field K] :
    LU (sparse K) (lower (0 : K)) (sparse K) ∧ LU (sparse K) (lower (1 : K)) (sparse K) ∧
    lower (0 : K) ≠ lower (1 : K) ∧ Reduced (sparse K) ∧
    (∀ S : Matrix (Fin 3) (Fin 3) K, Reduced S →
      (∃ P : Matrix (Fin 3) (Fin 3) K, P * sparse K = S) →
      (∃ Q : Matrix (Fin 3) (Fin 3) K, Q * S = sparse K) → sparse K = S) :=
  contrast K

#print axioms Arche.Pivots.invisible
#print axioms Arche.Pivots.twoPairs
#print axioms Arche.Pivots.contrast

example (A : Matrix (Fin n) (Fin n) K) (i : Fin n) (c : K) :
    (A.updateRow i (c • A i)).det = c * A.det := Arche.Pivots.scale A i c

example (t : ℚ) :
    (family t).det = -2 * t ∧ (triangle t).det = 2 * t ∧
    ((family t).updateRow 0 (family t 1)).updateRow 1 (family t 0) = first t ∧
    (first t).updateRow 2 (first t 2 + (-2 : ℚ) • first t 0) = middle t ∧
    (middle t).updateRow 2 (middle t 2 + (-1 : ℚ) • middle t 1) = triangle t :=
  clearDown t

example (R S : Matrix (Fin m) (Fin n) K) (hr : Reduced R)
    (toS : ∃ P : Matrix (Fin m) (Fin m) K, P * R = S)
    (j : Fin n) (earlier : ∀ b < j, ∀ i, R i b = S i b)
    (free : ¬ ∃ i, Leads R i j) : ∀ a, R a j = S a j :=
  freeColumn R S hr toS j earlier free

example (x : K) : LU (sparse K) (lower x) (sparse K) := invisible x
