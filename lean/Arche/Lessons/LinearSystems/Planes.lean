import Mathlib
import Arche.Lessons.LinearSystems.Counts

open Matrix Module Arche.Lessons.LinearSystems.Reduction Arche.Lessons.LinearSystems.Rank Arche.Pivots Arche.Lessons.LinearSystems.Counts
open scoped Classical
noncomputable section
namespace Arche.Lessons.LinearSystems.Planes
variable (K : Type*) [Field K]
abbrev Three := Matrix (Fin 3) (Fin 3) K
def A : Three K := !![1,1,1;0,1,-1;1,2,0]
def R : Three K := !![1,0,2;0,1,-1;0,0,0]

-- Both subtractions use the original equations.
def P : (Three K)ˣ where
  val := !![1,-1,0;0,1,0;-1,-1,1]
  inv := !![1,1,0;0,1,0;1,2,1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_succ]; ring
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_succ]; ring

lemma product : (P K).val * A K = R K := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P,A,R,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring

lemma reduced : Reduced (R K) := by
  intro i
  fin_cases i
  · right
    refine ⟨0,?_,?_,?_⟩
    · intro a
      fin_cases a <;> simp [R]
    · intro b h
      omega
    · intro a h
      change a < 0 at h; omega
  · right
    refine ⟨1,?_,?_,?_⟩
    · intro a
      fin_cases a <;> simp [R]
    · intro b h
      have : b = 0 := by omega
      simp [this,R]
    · intro a h
      have : a = 0 := by change a < 1 at h; omega
      exact ⟨0,by decide,by simp [this,R]⟩
  · left
    intro j
    fin_cases j <;> simp [R]

lemma two : (rows (R K)).card = 2 := by
  have e : rows (R K) = {0,1} := by
    ext i
    fin_cases i <;> simp [rows,R,Fin.forall_fin_succ]
  rw [e]
  decide

variable {K}
/-- lin.systems.eg-three-planes, obstruction and parametrization. -/
theorem planes (a b c : K) :
    ![1,1,-1] ᵥ* A K = 0 ∧ (![1,1,-1] ⬝ᵥ ![a,b,c]) = a+b-c ∧
    ((∃ v, A K *ᵥ v = ![a,b,c]) ↔ c = a+b) ∧
    (∀ v, A K *ᵥ v = ![a,b,c] ↔ c = a+b ∧ v = ![a-b-2*v 2,b+v 2,v 2]) ∧
    (∀ t, A K *ᵥ ![a-b-2*t,b+t,t] = ![a,b,a+b]) := by
  have annih : ![1,1,-1] ᵥ* A K = 0 := by
    funext j
    fin_cases j <;> simp [vecMul,dotProduct,A,Fin.sum_univ_succ]; ring
  have rhs : (![1,1,-1] ⬝ᵥ ![a,b,c]) = a+b-c := by
    simp [dotProduct,Fin.sum_univ_succ]
    ring
  have nec (v) (hv : A K *ᵥ v = ![a,b,c]) : c = a+b := by
    rw [← hv,dotProduct_mulVec,annih,zero_dotProduct] at rhs
    exact (sub_eq_zero.mp rhs.symm).symm
  have pb : (P K).val *ᵥ ![a,b,a+b] = ![a-b,b,0] := by
    funext i
    fin_cases i <;> simp [P,mulVec,dotProduct,Fin.sum_univ_succ]; ring
  have eq (v : Fin 3 → K) : A K *ᵥ v = ![a,b,a+b] ↔
      v 0 + 2*v 2 = a-b ∧ v 1 - v 2 = b := by
    rw [same _ (P K),product,pb]
    simp [funext_iff,Fin.forall_fin_succ,R,dotProduct,Fin.sum_univ_succ,sub_eq_add_neg]
  have param (t : K) : A K *ᵥ ![a-b-2*t,b+t,t] = ![a,b,a+b] := by
    rw [eq]
    simp
  refine ⟨annih,rhs,⟨fun ⟨v,hv⟩ => nec v hv,fun e => ⟨_,e.symm ▸ param 0⟩⟩,?_,param⟩
  intro v
  constructor
  · intro hv
    have e := nec v hv
    subst c
    obtain ⟨hx,hy⟩ := (eq v).mp hv
    refine ⟨rfl,?_⟩
    funext i
    fin_cases i
    · exact eq_sub_of_add_eq hx
    · exact eq_add_of_sub_eq hy
    · rfl
  · rintro ⟨e,ev⟩
    exact ev.symm ▸ (e.symm ▸ param (v 2))

variable (K)
/-- lin.systems.eg-three-planes, rank, homogeneous solutions and finite counts. -/
theorem numbers :
    r (A K) = 2 ∧ finrank K (N (A K)) = 1 ∧
    (∀ v, A K *ᵥ v = 0 ↔ ∃ t : K, v = t • ![-2,1,1]) ∧
    (∀ [Fintype K], Nat.card (LinearMap.range (A K).mulVecLin) = Fintype.card K ^ 2 ∧
      ∀ b ∈ LinearMap.range (A K).mulVecLin, size (A K) b = Fintype.card K) ∧
    (∀ [CharP K 2], (-2 : K) = 0) := by
  have h := rankSteps (A K) (P K) (by rw [product]; exact reduced K)
  rw [product,two] at h
  have rank := h.1.symm
  have dim := h.2.1
  rw [rank] at dim
  refine ⟨rank,dim,?_,?_,?_⟩
  · intro v
    have z : (![0,0,0] : Fin 3 → K) = 0 := by ext i; fin_cases i <;> rfl
    have p := planes (0 : K) 0 0
    constructor
    · intro hv
      have e := ((p.2.2.2.1 v).mp (hv.trans z.symm)).2
      refine ⟨v 2,e.trans ?_⟩
      ext i
      fin_cases i <;> simp; ring
    · rintro ⟨t,rfl⟩
      have e : t • (![-2,1,1] : Fin 3 → K) = ![0-0-2*t,0+t,t] := by
        ext i
        fin_cases i <;> simp; ring
      rw [e,p.2.2.2.2,zero_add,z]
  · intro inst
    obtain ⟨a,b,_⟩ := counts (A K)
    rw [rank] at a b
    exact ⟨a,by simpa using b⟩
  · intro inst
    simpa using congrArg Neg.neg (CharP.cast_eq_zero K 2)

/-- lin.systems.eg-three-planes, the complete example over an arbitrary field. -/
theorem exampleAll (a b c : K) :
    (![1,1,-1] ᵥ* A K = 0 ∧ (![1,1,-1] ⬝ᵥ ![a,b,c]) = a+b-c ∧
    ((∃ v, A K *ᵥ v = ![a,b,c]) ↔ c = a+b) ∧
    (∀ v, A K *ᵥ v = ![a,b,c] ↔ c = a+b ∧ v = ![a-b-2*v 2,b+v 2,v 2]) ∧
    (∀ t, A K *ᵥ ![a-b-2*t,b+t,t] = ![a,b,a+b])) ∧
    (r (A K) = 2 ∧ finrank K (N (A K)) = 1 ∧
    (∀ v, A K *ᵥ v = 0 ↔ ∃ t : K, v = t • ![-2,1,1]) ∧
    (∀ [Fintype K], Nat.card (LinearMap.range (A K).mulVecLin) = Fintype.card K ^ 2 ∧
      ∀ b ∈ LinearMap.range (A K).mulVecLin, size (A K) b = Fintype.card K) ∧
    (∀ [CharP K 2], (-2 : K) = 0)) :=
  ⟨planes a b c, numbers K⟩

end Arche.Lessons.LinearSystems.Planes
