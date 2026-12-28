import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevModScalarsOneModuleForgetTheOperator1.Columns
noncomputable section
open Matrix
variable {K : Type*} [Field K]
abbrev V (K : Type*) := Fin 2 → K
abbrev M (K : Type*) := Matrix (Fin 2) (Fin 2) K
def e (i : Fin 2) : V K := Pi.single i 1
def col (i : Fin 2) : V K →+ M K where
  toFun x := vecMulVec x (e i)
  map_zero' := by ext; simp
  map_add' x y := add_vecMulVec _ _ _

lemma entry (i : Fin 2) (x : V K) (j k : Fin 2) :
    col i x j k = if k = i then x j else 0 := by
  simp [col,e,Pi.single_apply]

lemma hit (i : Fin 2) (x y : V K) : col i x *ᵥ y = y i • x := by
  ext j
  fin_cases i <;> simp [mulVec,dotProduct,Fin.sum_univ_two,entry,mul_comm]

lemma unit_hit (i : Fin 2) (x : V K) : col i x *ᵥ e i = x := by
  rw [hit,show (e i : V K) i = 1 by simp [e],one_smul]

def LinearToRing (u : V K →+ M K) := ∀ A : M K, ∀ x, u (A *ᵥ x) = A * u x
def Endo (f : V K →+ V K) := ∀ A : M K, ∀ x, f (A *ᵥ x) = A *ᵥ f x

theorem full :
    (∀ u : V K →+ M K, LinearToRing u → ∀ x, (u x).rank ≤ 1) ∧
    (∃ u v : V K →+ M K, LinearToRing u ∧ LinearToRing v ∧ u (e 0) + v (e 1) = 1) ∧
    (∀ C : V K →+ V K, (∀ f, Endo f → Function.Commute C f) →
      ∃ A : M K, ∀ x, C x = A *ᵥ x) := by
  have lin (i : Fin 2) : LinearToRing (col i : V K →+ M K) :=
    fun A x => (mul_vecMulVec A x (e i)).symm
  refine ⟨?_, ⟨col 0,col 1,lin _,lin _,?_⟩,?_⟩
  · intro u hu x
    have h := hu (col 0 x) (e 0)
    rw [unit_hit] at h
    rw [h]
    exact (rank_mul_le_left _ _).trans (rank_vecMulVec_le x (e 0))
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [entry,e,one_apply,Pi.single_apply]
  · intro C h
    let L : V K →ₗ[K] V K := { C with
      map_smul' := fun c x => h (DistribSMul.toAddMonoidHom _ _ c)
        (fun A y => (mulVec_smul A c y).symm) x }
    obtain ⟨A,ha⟩ := Matrix.toLin'.surjective L
    exact ⟨A,fun x => (DFunLike.congr_fun ha x).symm⟩
end
end Arche.Lessons.Astra.ClaimsDevModScalarsOneModuleForgetTheOperator1.Columns
