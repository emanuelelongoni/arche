import Arche.Lessons.Simplicial.Torus

namespace Arche.Lessons.Astra.ClaimsDevTopSimplicialTorusSevenTowns2.Trips
open Arche.Lessons.Simplicial.Torus

def step (i : Fin 7) : ℤ × ℤ :=
  ![(0,0),(1,0),(0,1),(1,1),(-1,-1),(0,-1),(-1,0)] i

def diary (l : List (Fin 7)) : ℤ × ℤ := (l.map step).sum

theorem sumTrip : diary [1-0,4-1,0-4] = (3,2) := by decide

def unitAt (i : Fin 7) : V := fun j => if j = i then 1 else 0

def arc (i j : Fin 7) : Edges :=
  ![0,(unitAt i,0,0),(0,unitAt i,0),(0,0,unitAt i),
    (0,0,-unitAt j),(0,-unitAt j,0),(-unitAt j,0)] (j-i)

def walk : List (Fin 7) → Edges
  | i :: j :: xs => arc i j + walk (j :: xs)
  | _ => 0

def bounds (l : List (Fin 7)) := ∃ t, faces t = walk l

lemma test (l : List (Fin 7)) :
    bounds l ↔ (∀ i, X (walk l) i = 0) ∧ total (U (walk l)) = 0 := by
  unfold bounds
  rw [← eliminate]
  change (X (walk l), total (U (walk l))) = (0,0) ↔ _
  rw [Prod.mk.injEq, funext_iff]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
theorem whichBounds :
    ¬ bounds [0,1,2,3,0] ∧ ¬ bounds [0,2,4,6,0] ∧
    bounds [0,1,3,2,0] ∧ ¬ bounds [0,3,6,0] ∧
    diary [1,1,1,-3] = (2,-1) ∧ diary [2,2,2,1] = (1,3) ∧
    diary [1,2,-1,-2] = (0,0) ∧ diary [3,3,1] = (3,2) := by
  simp only [test, sum7]
  decide

def occurs (p : ℤ × ℤ) := ∃ l : List (Fin 7), 0 ∉ l ∧ l.sum = 0 ∧ diary l = p

lemma offset (l : List (Fin 7)) :
    (diary l).1 + 2 * (diary l).2 ≡ (l.sum.val : ℤ) [ZMOD 7] := by
  induction l with
  | nil => decide
  | cons i l ih =>
    have hi : (step i).1 + 2 * (step i).2 ≡ (i.val : ℤ) [ZMOD 7] := by
      fin_cases i <;> decide
    change (step i).1 + (diary l).1 + 2 * ((step i).2 + (diary l).2) ≡
      ((i + l.sum).val : ℤ) [ZMOD 7]
    simp only [Int.ModEq, Fin.val_add] at *
    omega

lemma runs (a b : ℤ) : ∃ l : List (Fin 7), 0 ∉ l ∧ diary l = (a,b) := by
  refine ⟨List.replicate a.toNat 1 ++ List.replicate (-a).toNat 6 ++
    List.replicate b.toNat 2 ++ List.replicate (-b).toNat 5, ?_, ?_⟩
  · simp [List.mem_replicate]
  · have h1 : step 1 = (1,0) := by decide
    have h2 : step 2 = (0,1) := by decide
    have h5 : step 5 = (0,-1) := by decide
    have h6 : step 6 = (-1,0) := by decide
    ext <;> simp [diary, List.sum_replicate, h1,h2,h5,h6] <;> omega

theorem criterion (a b : ℤ) : occurs (a,b) ↔ 7 ∣ a + 2*b := by
  constructor
  · rintro ⟨l,_,h,e⟩
    have q := offset l
    rw [e,h] at q
    simp only [Int.ModEq] at q
    change (a + 2*b) % 7 = 0 at q
    exact Int.dvd_of_emod_eq_zero q
  · intro h
    obtain ⟨l,n,e⟩ := runs a b
    refine ⟨l,n,?_,e⟩
    have q := offset l
    rw [e] at q
    simp only [Int.ModEq] at q
    apply Fin.ext
    change l.sum.val = 0
    omega

theorem possible : occurs (3,2) ∧ ¬ occurs (1,1) ∧ occurs (7,0) ∧
    ¬ occurs (2,2) ∧ occurs (4,-2) := by
  simp only [criterion]
  decide

end Arche.Lessons.Astra.ClaimsDevTopSimplicialTorusSevenTowns2.Trips
