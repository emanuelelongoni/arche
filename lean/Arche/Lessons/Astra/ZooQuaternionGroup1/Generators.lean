import Arche.Lessons.Products.QuaternionNoProduct
import Arche.Lessons.GroupProofs.FreePresentations1.Dicyclic

namespace Arche.Lessons.Astra.ZooQuaternionGroup1.Generators

open Products.QuaternionNoProduct QuaternionGroup Subgroup
open GroupProofs.FreePresentations1.Dicyclic GroupProofs.FreePresentations2.Shared
noncomputable section

abbrev Q := QuaternionGroup 2
abbrev M := Matrix (Fin 2) (Fin 2) ℂ

def labels : Fin 8 → Q := ![a 0,a 2,a 1,a 3,xa 0,xa 2,xa 3,xa 1]
def mats : Fin 8 → M := ![1,-1,A,-A,B,-B,C,-C]

def table : Fin 8 → Fin 8 → Fin 8 :=
  ![![0,1,2,3,4,5,6,7],![1,0,3,2,5,4,7,6],
    ![2,3,1,0,6,7,5,4],![3,2,0,1,7,6,4,5],
    ![4,5,7,6,1,0,2,3],![5,4,6,7,0,1,3,2],
    ![6,7,4,5,3,2,1,0],![7,6,5,4,2,3,0,1]]

lemma nine :
    A*A = -1 ∧ B*B = -1 ∧ C*C = -1 ∧
    A*B = C ∧ B*C = A ∧ C*A = B ∧ B*A = -C ∧ C*B = -A ∧ A*C = -B := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A,B,C,Matrix.mul_apply,Fin.sum_univ_two]

lemma listed (i : Fin 8) : representation (labels i) = mats i := by
  fin_cases i <;> rfl

lemma size : Nat.card Q = 8 := by rw [Nat.card_eq_fintype_card]; rfl

lemma labels_bijective : Function.Bijective labels := by
  rw [Nat.bijective_iff_injective_and_card]
  exact ⟨by unfold Function.Injective; decide,by rw [size,Nat.card_fin]⟩

lemma products (i j : Fin 8) : mats i * mats j = mats (table i j) := by
  obtain ⟨aa,bb,cc,ab,bc,ca,ba,cb,ac⟩ := nine
  fin_cases i <;> fin_cases j <;>
    simp [mats,table,aa,bb,cc,ab,bc,ca,ba,cb,ac]

theorem multiplication :
    A^2 = -1 ∧ B^2 = -1 ∧ C^2 = -1 ∧ A*B*C = -1 ∧
    A*B = C ∧ B*C = A ∧ C*A = B ∧ B*A = -C ∧ C*B = -A ∧ A*C = -B ∧
    (∀ X Y : M, Commute (-1:M) X ∧ (-X)*Y = -(X*Y) ∧ X*(-Y) = -(X*Y) ∧ (-X)*(-Y) = X*Y) ∧
    (∃ H : Subgroup Mˣ, Set.range (fun u : H => (u.val : M)) =
      {1,-1,A,-A,B,-B,C,-C} ∧ Nat.card H = 8 ∧
      ∃ e : Q ≃* H, ∀ i, ((e (labels i)).val : M) = mats i) ∧
    Function.Bijective labels ∧
    (∀ i, (mats i).det = 1 ∧ (mats i)⁻¹ = if i < 2 then mats i else -mats i) ∧
    ∀ i j, mats i * mats j = mats (table i j) := by
  obtain ⟨aa,bb,cc,ab,bc,ca,ba,cb,ac⟩ := nine
  refine ⟨by rw [sq,aa],by rw [sq,bb],by rw [sq,cc],by rw [ab,cc],ab,bc,ca,ba,cb,ac,
    fun X Y => ⟨by simp [Commute,SemiconjBy],neg_mul X Y,mul_neg X Y,neg_mul_neg X Y⟩,
    ⟨_,matrixRange,(Nat.card_congr matrixIso.toEquiv).symm.trans size,matrixIso,listed⟩,
    labels_bijective,?_,products⟩
  intro i
  constructor
  · fin_cases i <;> norm_num [mats,Matrix.det_fin_two,A,B,C]
  · symm
    apply Matrix.inv_eq_left_inv
    fin_cases i <;> norm_num [mats,aa,bb,cc]

#check dyck
#check Subgroup.zpowers_eq_closure
#check QuaternionGroup.orderOf_a
#check Subgroup.card_le_card_of_le
#check Nat.dvd_prime_pow
