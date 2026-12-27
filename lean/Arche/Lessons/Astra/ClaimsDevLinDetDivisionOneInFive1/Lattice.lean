import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevLinDetDivisionOneInFive1.Lattice

open Matrix Module
abbrev V := Fin 2 → ℤ

def cols (a b : V) : Matrix (Fin 2) (Fin 2) ℤ := !![a 0,b 0;a 1,b 1]
def D (a b : V) := (cols a b).det

def lattice (a b : V) := (LinearMap.range (cols a b).mulVecLin).toAddSubgroup

example : D ![3,1] ![1,2] = 5 := by decide

lemma idx (a b : V) (h : D a b ≠ 0) : (lattice a b).index = (D a b).natAbs := by
  let A := cols a b
  let e := LinearEquiv.ofInjective A.mulVecLin (mulVec_injective_of_det_ne_zero h)
  let B := Pi.basisFun ℤ (Fin 2)
  have q : (lattice a b).index = (B.det (fun i => (e (B i)).val)).natAbs :=
    (Submodule.natAbs_det_basis_change B (LinearMap.range A.mulVecLin) (B.map e)).symm
  rw [q, Basis.det_apply]
  have eq : B.toMatrix (fun i => (e (B i)).val) = A := by
    ext i j
    change B.repr (A *ᵥ B j) i = A i j
    simp [B,Pi.basisFun_apply]
  rw [eq]
  rfl

lemma mem (a b c : V) : c ∈ lattice a b ↔ ∃ x y : ℤ, c = x • a + y • b := by
  constructor
  · rintro ⟨w,rfl⟩
    refine ⟨w 0,w 1,?_⟩
    ext i
    fin_cases i <;> simp [cols,mulVec,dotProduct] <;> ring
  · rintro ⟨x,y,rfl⟩
    refine ⟨![x,y],?_⟩
    ext i
    fin_cases i <;> simp [cols,mulVec,dotProduct] <;> ring

lemma criterion (a b c : V) (h : D a b ≠ 0) :
    (∃ x y : ℤ, c = x • a + y • b) ↔ D a b ∣ D c b ∧ D a b ∣ D a c := by
  constructor
  · rintro ⟨x,y,rfl⟩
    refine ⟨⟨x,?_⟩,⟨y,?_⟩⟩ <;> simp [D,cols,det_fin_two] <;> ring
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    refine ⟨x,y,?_⟩
    ext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    apply mul_left_cancel₀ h
    simp [D,cols,det_fin_two] at hx hy
    change (a 0*b 1-b 0*a 1)*c i = (a 0*b 1-b 0*a 1)*(x*a i+y*b i)
    fin_cases i
    · linear_combination a 0 * hx + b 0 * hy
    · linear_combination a 1 * hx + b 1 * hy

end Arche.Lessons.Astra.ClaimsDevLinDetDivisionOneInFive1.Lattice
