import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinFormsDiagonalTableOfSquares2.Maps

abbrev V := ℝ × ℝ

def Form (q : V → ℝ) : Prop :=
  ∃ b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ, (∀ x y, b x y = b y x) ∧ ∀ x, q x = b x x

noncomputable def matrix (a b c : ℝ) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun x y => a*x.1*y.1 + b*(x.1*y.2 + x.2*y.1) + c*x.2*y.2)
    (by intros; simp; ring) (by intros; simp; ring)
    (by intros; simp; ring) (by intros; simp; ring)

lemma symmetric (a b c : ℝ) (x y : V) : matrix a b c x y = matrix a b c y x := by
  simp [matrix]; ring

lemma parallelogram {q : V → ℝ} (h : Form q) (x y : V) :
    q (x+y) + q (x-y) = 2*q x + 2*q y := by
  obtain ⟨b,_,e⟩ := h
  simp [e,map_add,map_sub]; ring

theorem which_are_forms :
    Form (fun v => v.1^2 - 3*v.1*v.2) ∧
    ¬ Form (fun v => v.1^2 + v.2) ∧
    ¬ Form (fun v => |v.1*v.2|) ∧
    Form (fun v => (v.1 + 2*v.2)^2) ∧
    ¬ Form (fun v => v.1^2 + v.2^2 + 1) ∧
    ∀ (a : ℝ) (v : V), |(a • v).1 * (a • v).2| = a^2 * |v.1 * v.2| := by
  refine ⟨⟨matrix 1 (-3/2) 0,symmetric _ _ _,?_⟩,?_,?_,
    ⟨matrix 1 2 4,symmetric _ _ _,?_⟩,?_,?_⟩
  · intro v; simp [matrix]; ring
  · rintro ⟨b,_,e⟩
    have h := e ((2:ℝ) • ((0,1) : V))
    rw [map_smul,map_smul,LinearMap.smul_apply,← e] at h
    norm_num at h
  · intro h
    have bad := parallelogram h (1,0) (0,1)
    norm_num at bad
  · intro v; simp [matrix]; ring
  · rintro ⟨b,_,e⟩
    have h := e 0
    norm_num at h
  · intro a v
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    rw [mul_mul_mul_comm,← sq,abs_mul,abs_of_nonneg (sq_nonneg a)]

end Arche.Lessons.Astra.ClaimsDevLinFormsDiagonalTableOfSquares2.Maps
