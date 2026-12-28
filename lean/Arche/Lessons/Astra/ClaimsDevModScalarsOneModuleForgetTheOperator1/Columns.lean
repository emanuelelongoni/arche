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
  simp [col,e,vecMulVec_apply,Pi.single_apply, mul_ite]

lemma hit (i : Fin 2) (x y : V K) : col i x *ᵥ y = y i • x := by
  ext j
  fin_cases i <;> simp [mulVec,dotProduct,entry,mul_comm]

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
    fin_cases i <;> fin_cases j <;> simp [entry,e]
  · intro C h
    let L : V K →ₗ[K] V K := { C with
      map_smul' := fun c x => h (DistribSMul.toAddMonoidHom _ c)
        (fun A y => (mulVec_smul A c y).symm) x }
    obtain ⟨A,ha⟩ := Matrix.toLin'.surjective L
    exact ⟨A,fun x => (DFunLike.congr_fun ha x).symm⟩

def TrEnd (f : V K →+ V K) :=
  ∀ A : M K, A 1 0 = 0 → ∀ x, f (A *ᵥ x) = A *ᵥ f x
def TrMap (u : V K →+ M K) :=
  (∀ x, u x 1 0 = 0) ∧ ∀ A : M K, A 1 0 = 0 → ∀ x, u (A *ᵥ x) = A * u x

lemma shape {u : V K →+ M K} (hu : TrMap u) :
    ∃ c : K, ∀ x, u x = c • col 1 x := by
  refine ⟨u (e 1) 1 1,fun x => ?_⟩
  have h := hu.2 (col 1 x) (by simp [entry]) (e 1)
  rw [unit_hit] at h
  rw [h]
  ext i j
  fin_cases j <;> simp [Matrix.mul_apply,entry,hu.1,mul_comm]

theorem triangular :
    (∀ f : V K →+ V K, TrEnd f ↔ ∃ c : K, ∀ x, f x = c • x) ∧
    (∀ f : V K →+ V K, TrEnd f → Endo f) ∧
    (∀ u : V K →+ M K, TrMap u → ∃ c : K,
      u (e 0) = c • col 1 (e 0) ∧ u (e 1) = c • col 1 (e 1)) ∧
    (∀ (ι : Type*) [Fintype ι] (u : ι → V K →+ M K), (∀ i, TrMap (u i)) →
      ∀ x : ι → V K, ∑ i, u i (x i) ≠ 1) := by
  have scal (f : V K →+ V K) (hf : TrEnd f) (x : V K) :
      f x = f (e 1) 1 • x := by
    have h := hf (col 1 x) (by simp [entry]) (e 1)
    rwa [unit_hit,hit] at h
  refine ⟨fun f => ⟨fun hf => ⟨_,scal f hf⟩,?_⟩,?_,?_,?_⟩
  · rintro ⟨c,h⟩ A _ x
    rw [h,h x,mulVec_smul]
  · intro f hf A x
    rw [scal f hf,scal f hf x,mulVec_smul]
  · intro u hu
    obtain ⟨c,h⟩ := shape hu
    exact ⟨c,h _,h _⟩
  · intro ι _ u hu x h
    have z : (∑ i, u i (x i)) 0 0 = 0 := by
      rw [Matrix.sum_apply]
      apply Finset.sum_eq_zero
      intro i _
      obtain ⟨c,hc⟩ := shape (hu i)
      simp [hc,entry]
    rw [h] at z
    simp at z
end
end Arche.Lessons.Astra.ClaimsDevModScalarsOneModuleForgetTheOperator1.Columns
