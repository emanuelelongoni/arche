import Mathlib
import Arche.Lessons.LinearSystems.Rank

open Matrix Arche.Lessons.LinearSystems.Reduction Arche.Lessons.LinearSystems.Rank Arche.Pivots
open scoped Classical
noncomputable section
namespace Arche.Lessons.LinearSystems.Square
variable (K : Type*) [Field K]
abbrev Two := Matrix (Fin 2) (Fin 2) K
def A : Two K := !![1,1;1,1]
def R : Two K := !![1,1;0,0]
def P : (Two K)ˣ where
  val := !![1,0;-1,1]
  inv := !![1,0;1,1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_succ]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_succ]

lemma duplicateRank : r (A K) = 1 := by
  have prod : (P K).val * A K = R K := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P,A,R,Matrix.mul_apply,Fin.sum_univ_succ]
  have red : Reduced (R K) := by
    intro i
    fin_cases i
    · right
      refine ⟨0,?_,?_,?_⟩
      · intro a
        fin_cases a <;> simp [R]
      · intro b h
        omega
      · intro a h
        change a < 0 at h
        omega
    · left
      intro j
      fin_cases j <;> simp [R]
  have s : rows (R K) = {0} := by
    ext i
    fin_cases i <;> simp [rows,R,Fin.forall_fin_succ]
  have rank := (rankSteps (A K) (P K) (by rw [prod]; exact red)).1
  rw [prod,s,Finset.card_singleton] at rank
  exact rank.symm

/-- lin.systems.false-square-means-one.witness -/
theorem witness :
    (¬ ∃ v, A K *ᵥ v = ![0,1]) ∧
    A K *ᵥ ![0,0] = 0 ∧ A K *ᵥ ![1,-1] = 0 ∧
    (![0,0] : Fin 2 → K) ≠ ![1,-1] ∧
    (∀ t : K, A K *ᵥ ![t,-t] = 0) ∧
    (Infinite K → Infinite {v // A K *ᵥ v = 0}) ∧
    r (A K) = 1 ∧
    ∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) K),
      (∀ b, ∃! v, B *ᵥ v = b) ↔ N B = ⊥ := by
  have none : ¬ ∃ v, A K *ᵥ v = ![0,1] := by
    rintro ⟨v,h⟩
    have e : (A K *ᵥ v) 0 = (A K *ᵥ v) 1 := rfl
    rw [h] at e
    exact zero_ne_one e
  have all (t : K) : A K *ᵥ ![t,-t] = 0 := by
    ext i
    fin_cases i <;> simp [A,mulVec,dotProduct,Fin.sum_univ_succ]
  have diff : (![0,0] : Fin 2 → K) ≠ ![1,-1] :=
    fun e => zero_ne_one (congrFun e 0)
  have many (inf : Infinite K) : Infinite {v // A K *ᵥ v = 0} := by
    let f : K → {v // A K *ᵥ v = 0} := fun t => ⟨_,all t⟩
    exact Infinite.of_injective f fun _ _ e => congrFun (congrArg Subtype.val e) 0
  refine ⟨none,by simp,all 1,diff,all,many,duplicateRank K,?_⟩
  intro n B
  obtain ⟨Q,h⟩ := eliminate B
  exact (rankSteps B Q h).2.2.2.2.2 rfl

end Arche.Lessons.LinearSystems.Square
