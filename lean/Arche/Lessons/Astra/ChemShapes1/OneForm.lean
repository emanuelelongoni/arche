import Mathlib

noncomputable section
namespace Arche.Lessons.Astra.ChemShapes1.OneForm
open Matrix Equiv Equiv.Perm
abbrev V := Fin 3 → ℝ
abbrev M := Matrix (Fin 3) (Fin 3) ℝ
abbrev I := Fin 4
abbrev S := Perm I

def d (x y : V) := (x-y) ⬝ᵥ (x-y)
def Regular (P : I → V) : Prop := ∃ r : ℝ, 0 < r ∧ ∀ i j, i ≠ j → d (P i) (P j) = r
def Moves (P : I → V) (σ : S) (A : M) (u : V) : Prop :=
  Aᵀ * A = 1 ∧ ∀ i, A *ᵥ P i + u = P (σ i)
def acts (P : I → V) (proper : Bool) : Set S :=
  {σ | ∃ A u, Moves P σ A u ∧ (proper = true → A.det = 1)}
def PairTransitive (P : I → V) : Prop :=
  ∀ i j k l, i ≠ j → k ≠ l →
    ∃ σ ∈ acts P false, (σ i = k ∧ σ j = l) ∨ (σ i = l ∧ σ j = k)

lemma keep {P : I → V} {σ : S} {A : M} {u : V} (h : Moves P σ A u) (i j : I) :
    d (P (σ i)) (P (σ j)) = d (P i) (P j) := by
  unfold d
  rw [← h.2,← h.2,add_sub_add_right_eq_sub,← mulVec_sub,← vecMul_transpose A,
    ← dotProduct_mulVec, vecMul_transpose,mulVec_mulVec,h.1,one_mulVec]

lemma first {P : I → V} (inj : Function.Injective P) (h : PairTransitive P) : Regular P := by
  refine ⟨d (P 0) (P 1),dotProduct_self_pos_of_ne_zero (sub_ne_zero.mpr (inj.ne (by decide))),?_⟩
  intro i j ne
  obtain ⟨σ,⟨A,u,e,_⟩,h⟩ := h i j 0 1 ne (by decide)
  rw [← keep e i j]
  rcases h with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b]
  unfold d
  rw [← neg_sub (P 0), dotProduct_neg,neg_dotProduct,neg_neg]

lemma mirror (a : V) (r : ℝ) (hr : 0 < r) (ha : a ⬝ᵥ a = r) :
    let F : M := 1 - (2/r) • vecMulVec a a
    Fᵀ * F = 1 ∧ F.det = -1 ∧ ∀ x, F *ᵥ x = x - ((2/r)*(a ⬝ᵥ x)) • a := by
  have z : 2 / r * r = 2 := div_mul_cancel₀ _ hr.ne'
  refine ⟨?_,?_,?_⟩
  · dsimp only
    rw [transpose_sub,transpose_one,transpose_smul,transpose_vecMulVec,
      sub_mul,mul_sub,mul_sub,one_mul,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,
      vecMulVec_mul_vecMulVec,ha,vecMulVec_smul,smul_smul (2/r) r,z]
    module
  · suffices (1 - (2/r) • vecMulVec a a).det = 1 - (2/r)*(a ⬝ᵥ a) by
      rw [this,ha,z]; norm_num
    generalize 2/r = c
    simp [det_fin_three,vecMulVec_apply,dotProduct,Fin.sum_univ_three]
    ring
  · intro x
    rw [sub_mulVec,one_mulVec,smul_mulVec,vecMulVec_mulVec,smul_smul]

lemma exchange {P : I → V} (reg : Regular P) (i j : I) (h : i ≠ j) :
    ∃ A u, Moves P (swap i j) A u ∧ A.det = -1 := by
  obtain ⟨r,hr,w⟩ := reg
  let a := P i - P j
  let A : M := 1 - (2/r) • vecMulVec a a
  have ha : a ⬝ᵥ a = r := w i j h
  obtain ⟨o,f,m⟩ := mirror a r hr ha
  refine ⟨A,P j - A *ᵥ P i,⟨o,?_⟩,f⟩
  intro k
  rw [add_sub_left_comm,← mulVec_sub]
  change P j + ((1 - (2/r) • vecMulVec a a) *ᵥ _) = _
  rw [m]
  by_cases x : k = i
  · subst k; simp
  by_cases y : k = j
  · subst k
    rw [swap_apply_right,← neg_sub (P i),dotProduct_neg,show P i - P j = a from rfl,
      ha,mul_neg,div_mul_cancel₀ _ hr.ne']
    unfold a
    module
  have s : a ⬝ᵥ (P k - P i) = -r/2 := by
    have t := w k i x
    have u := w k j y
    unfold d at t u
    rw [show P k - P j = a + (P k - P i) by unfold a; abel,
      add_dotProduct,dotProduct_add,dotProduct_add,ha,t,dotProduct_comm (P k-P i) a] at u
    linarith
  rw [swap_apply_of_ne_of_ne x y,s,show 2/r*(-r/2) = -1 by field_simp]
  unfold a
  module
