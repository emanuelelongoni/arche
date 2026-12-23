import Mathlib
import Arche.Lessons.LinearSystems.Counts

open Module Arche.Lessons.LinearSystems.Counts
noncomputable section
namespace Arche.Lessons.LinearSystems.Margins
abbrev Grid (K : Type*) := Fin 3 → Fin 3 → K
variable (K : Type*) [Field K]

def sums : Grid K →ₗ[K] ((Fin 3 → K) × (Fin 3 → K)) where
  toFun X := (fun i => ∑ j, X i j, fun j => ∑ i, X i j)
  map_add' := by intros; ext <;> simp [Finset.sum_add_distrib]
  map_smul' := by intros; ext <;> simp [Finset.mul_sum]

abbrev Z := LinearMap.ker (sums K)

def block : Z K →ₗ[K] (Fin 4 → K) where
  toFun X := ![X.val 0 0,X.val 0 1,X.val 1 0,X.val 1 1]
  map_add' := by intros; ext i; fin_cases i <;> rfl
  map_smul' := by intros; ext i; fin_cases i <;> rfl

variable {K}
def fill (w : Fin 4 → K) : Grid K :=
  ![![w 0,w 1,-w 0-w 1],![w 2,w 3,-w 2-w 3],
    ![-w 0-w 2,-w 1-w 3,w 0+w 1+w 2+w 3]]

lemma forced (X : Z K) : fill (block K X) = X.val := by
  have h : sums K X.val = 0 := X.property
  have row (i : Fin 3) : X.val i 0 + X.val i 1 + X.val i 2 = 0 := by
    simpa [sums,Fin.sum_univ_succ,add_assoc] using congrFun (congrArg Prod.fst h) i
  have col (j : Fin 3) : X.val 0 j + X.val 1 j + X.val 2 j = 0 := by
    simpa [sums,Fin.sum_univ_succ,add_assoc] using congrFun (congrArg Prod.snd h) j
  funext i j
  fin_cases i <;> fin_cases j <;> simp [fill,block]
  · linear_combination -row 0
  · linear_combination -row 1
  · linear_combination -col 0
  · linear_combination -col 1
  · linear_combination col 0 + col 1 - row 2

lemma valid (w : Fin 4 → K) : fill w ∈ Z K := by
  change sums K (fill w) = 0
  apply Prod.ext
  · funext i
    fin_cases i <;> simp [sums,fill,Fin.sum_univ_succ]; ring
  · funext j
    fin_cases j <;> simp [sums,fill,Fin.sum_univ_succ]

variable (K)
/-- x.lin.systems.zero-margins.solution -/
theorem margins :
    finrank K (Z K) = 4 ∧
    (∀ [Fintype K], Nat.card (Z K) = Fintype.card K ^ 4) ∧
    finrank K (LinearMap.range (sums K)) = 5 ∧
    ∀ X, (∑ i, (sums K X).1 i) = ∑ j, (sums K X).2 j := by
  have bij : Function.Bijective (block K) := by
    constructor
    · intro X Y e
      exact Subtype.ext ((forced X).symm.trans ((congrArg fill e).trans (forced Y)))
    · intro w
      refine ⟨⟨fill w,valid w⟩,?_⟩
      funext i
      fin_cases i <;> rfl
  let B := (Pi.basisFun K _).map (LinearEquiv.ofBijective (block K) bij).symm
  have dim : finrank K (Z K) = 4 := by rw [finrank_eq_card_basis B,Fintype.card_fin]
  refine ⟨dim,?_,?_,?_⟩
  · intro inst
    rw [coordinates K,dim]
  · have total : finrank K (Grid K) = 9 := by
      simp [Grid,Module.finrank_pi_fintype]
    have rn := (sums K).finrank_range_add_finrank_ker
    rw [total,show finrank K (LinearMap.ker (sums K)) = 4 from dim] at rn
    omega
  · intro X
    change (∑ i, ∑ j, X i j) = ∑ j, ∑ i, X i j
    rw [Finset.sum_comm]

end Arche.Lessons.LinearSystems.Margins
