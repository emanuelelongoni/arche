import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevLinSystemsObstructionNoSolution1.Corner

abbrev Vec := Fin 3 → ℚ
abbrev Table := Matrix (Fin 3) (Fin 3) ℚ

def D (r c : Vec) := r 0 + r 1 + r 2 - c 0 - c 1 - c 2
def margins (A : Table) (r c : Vec) :=
  (∀ i, ∑ j, A i j = r i) ∧ (∀ j, ∑ i, A i j = c j)

def fill (r c : Vec) (a b d e z : ℚ) : Table :=
  !![a,b,r 0-a-b; d,e,r 1-d-e; c 0-a-d,c 1-b-e,z]

def row (r c : Vec) (a b d e : ℚ) := r 2 - (c 0-a-d) - (c 1-b-e)
def col (r c : Vec) (a b d e : ℚ) := c 2 - (r 0-a-b) - (r 1-d-e)

example : row ![0,0,1] 0 0 0 0 0 - col ![0,0,1] 0 0 0 0 0 = 1 := by norm_num [row,col]

lemma corner (r c : Vec) (a b d e : ℚ) :
    row r c a b d e = col r c a b d e + D r c := by unfold row col D; ring

theorem certificate (r c : Vec) :
    ((∃ A, margins A r c) ↔ D r c = 0) ∧
    ∀ a b d e : ℚ,
      row r c a b d e = col r c a b d e + D r c ∧
      ∀ z : ℚ, let A := fill r c a b d e z; (∑ j, A 0 j = r 0) ∧ (∑ j, A 1 j = r 1) ∧
                (∑ i, A i 0 = c 0) ∧ (∑ i, A i 1 = c 1) ∧
                ((∑ j, A 2 j) = r 2 ↔ z = row r c a b d e) ∧
                ((∑ i, A i 2) = c 2 ↔ z = col r c a b d e) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨A,h,k⟩
    have e : ∑ i, r i = ∑ j, c j := by simp_rw [←h,←k]; rw [Finset.sum_comm]
    rw [Fin.sum_univ_three,Fin.sum_univ_three] at e
    unfold D
    linarith
  · intro h
    refine ⟨fill r c 0 0 0 0 (r 2-c 0-c 1),?_,?_⟩
    · intro i
      fin_cases i <;> simp [fill,Fin.sum_univ_three]
    · unfold D at h
      intro i
      fin_cases i <;> simp [fill,Fin.sum_univ_three]
      linarith
  · intro a b d e
    refine ⟨corner r c a b d e,?_⟩
    intro z
    simp [fill,Fin.sum_univ_three,row,col]
    grind

end Arche.Lessons.Astra.ClaimsDevLinSystemsObstructionNoSolution1.Corner
