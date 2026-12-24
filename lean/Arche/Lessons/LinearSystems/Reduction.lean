import Mathlib
import Arche.Lessons.Linear.Pivots
import Arche.Lessons.Rings.RowRepresentatives

open Matrix Module
open Arche.Pivots
open scoped Classical
noncomputable section
namespace Arche.Lessons.LinearSystems.Reduction
variable {K : Type*} [Field K] {m n : ℕ}

/-- lin.systems.same-solutions.proof -/
theorem same (A : Matrix (Fin m) (Fin n) K) (P : (Matrix (Fin m) (Fin m) K)ˣ) (v : Fin n → K) (b : Fin m → K) :
    A *ᵥ v = b ↔ (P.val * A) *ᵥ v = P.val *ᵥ b := by
  constructor
  · intro h
    rw [← mulVec_mulVec, h]
  · intro h
    rw [← mulVec_mulVec] at h
    have e := congrArg (fun w => P.inv *ᵥ w) h
    simpa only [mulVec_mulVec, ← Matrix.mul_assoc, P.inv_val, Matrix.one_mul, one_mulVec] using e

variable (R : Matrix (Fin m) (Fin n) K)
def rows := Finset.univ.filter fun i => ¬ ∀ j, R i j = 0
def compatible (c : Fin m → K) := ∀ i ∉ rows R, c i = 0

lemma zeroRow (i : Fin m) (hi : i ∉ rows R) : ∀ j, R i j = 0 := by
  simpa [rows] using hi

lemma needed (v : Fin n → K) : compatible R (R *ᵥ v) := by
  intro i hi
  simp [mulVec, dotProduct, zeroRow R i hi]

variable (h : Reduced R)
include h in
lemma hasLead (i : ↥(rows R)) : ∃ j, Leads R i j :=
  (h i).resolve_left (Finset.mem_filter.mp i.property).2

def pivot (h : Reduced R) (i : ↥(rows R)) := (hasLead R h i).choose
lemma column (h : Reduced R) (i : ↥(rows R)) : Leads R i (pivot R h i) :=
  (hasLead R h i).choose_spec

lemma distinct (h : Reduced R) : Function.Injective (pivot R h) := by
  intro i k e
  have a := (column R h i).1 i
  rw [e, (column R h k).1, ite_eq_left rfl] at a
  exact Subtype.ext (by by_contra ne; simp [ne] at a)

def piv (h : Reduced R) := Finset.univ.image (pivot R h)
def free (h : Reduced R) := (piv R h)ᶜ
def keep (h : Reduced R) (v : Fin n → K) (j : ↥(free R h)) := v j
def value (h : Reduced R) (c : Fin m → K) (w : ↥(free R h) → K)
    (i : ↥(rows R)) := c i - ∑ j : ↥(free R h), R i j * w j

lemma rowFormula (h : Reduced R) (v : Fin n → K) (i : ↥(rows R)) :
    (R *ᵥ v) i = v (pivot R h i) + ∑ j : ↥(free R h), R i j * keep R h v j := by
  change (∑ j, R i j * v j) = _
  rw [← Finset.sum_add_sum_compl (piv R h)]
  congr 1
  · unfold piv
    rw [Finset.sum_image (distinct R h).injOn]
    simp [(fun k => (column R h k).1 i), ite_mul]
  · exact (Finset.sum_attach (free R h) (fun j => R i j * v j)).symm

lemma prescribe (h : Reduced R) (c : Fin m → K) (hc : compatible R c)
    (w : ↥(free R h) → K) : ∃! v, R *ᵥ v = c ∧ keep R h v = w := by
  let v : Fin n → K := fun j =>
    if hj : j ∈ free R h then w ⟨j,hj⟩ else
      if he : ∃ i, pivot R h i = j then value R h c w he.choose else 0
  have k : keep R h v = w := by
    funext j
    simp [keep, v, j.property]
  have p (i : ↥(rows R)) : v (pivot R h i) = value R h c w i := by
    have hn : pivot R h i ∉ free R h := by simp [free, piv]
    have he : ∃ a, pivot R h a = pivot R h i := ⟨i,rfl⟩
    simp only [v, dite_eq_right hn, dite_eq_left he, distinct R h he.choose_spec]
  refine ⟨v, ⟨?_, k⟩, ?_⟩
  · funext i
    by_cases hi : i ∈ rows R
    · rw [rowFormula R h v ⟨i,hi⟩, p, k, value, sub_add_cancel]
    · exact (needed R v i hi).trans (hc i hi).symm
  · rintro u ⟨hu,ku⟩
    funext j
    by_cases hj : j ∈ free R h
    · exact congrFun (ku.trans k.symm) ⟨j,hj⟩
    · have hp : j ∈ piv R h := by simpa [free] using hj
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
      rw [p, value, ← ku, ← hu, rowFormula, add_sub_cancel_right]

/-- lin.systems.read-off.proof -/
theorem readOff (h : Reduced R) (c : Fin m → K) :
    ((∃ v, R *ᵥ v = c) ↔ compatible R c) ∧
    (compatible R c → ∀ w, ∃! v, R *ᵥ v = c ∧ keep R h v = w) ∧
    (∀ v, R *ᵥ v = c → ∀ i, v (pivot R h i) = value R h c (keep R h v) i) := by
  refine ⟨⟨?_, ?_⟩, prescribe R h c, ?_⟩
  · rintro ⟨v,rfl⟩
    exact needed R v
  · intro hc
    obtain ⟨v,hv,_⟩ := prescribe R h c hc 0
    exact ⟨v,hv.1⟩
  · rintro v rfl i
    rw [value, rowFormula, add_sub_cancel_right]

end Arche.Lessons.LinearSystems.Reduction
