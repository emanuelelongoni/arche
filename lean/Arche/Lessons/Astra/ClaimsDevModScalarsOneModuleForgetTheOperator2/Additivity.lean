import Arche.Lessons.Next.N9Scalars.OneModule
import Mathlib.LinearAlgebra.Matrix.Action

namespace Arche.Lessons.Astra.ClaimsDevModScalarsOneModuleForgetTheOperator2.Additivity

open Arche.Lessons.Next.N9Scalars.OneModule

set_option autoImplicit false

section General

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- The first two lines hold for the bundled linear maps through the ring. -/
lemma split_sum (u v : M →ₗ[R] R) (a b : M) (h : u a + v b = 1) (m : M) :
    through u m a + through v m b = m := by
  change u a • m + v b • m = m
  rw [← add_smul,h,one_smul]

lemma repaired (u v : M →ₗ[R] R) (a b : M) (h : u a + v b = 1) (m : M)
    (C : M → M) (hc : ∀ (f : M →ₗ[R] M) (x : M), C (f x) = f (C x)) :
    (C (through u m a) = u (C a) • m ∧ C (through v m b) = v (C b) • m) ∧
    ((∀ x y, C (x+y) = C x + C y) →
      C m = C (through u m a) + C (through v m b) ∧
      C m = (u (C a) + v (C b)) • m) := by
  refine ⟨⟨hc _ _,hc _ _⟩,fun ha => ?_⟩
  have H := ha (through u m a) (through v m b)
  rw [split_sum u v a b h m] at H
  exact ⟨H,by rw [H,hc,hc,add_smul]; rfl⟩

end General

abbrev Mat := Matrix (Fin 2) (Fin 2) (ZMod 2)
abbrev Col := Fin 2 → ZMod 2

/-- Place x in column i and zero in the other column. -/
def insertCol (i : Fin 2) : Col →ₗ[Mat] Mat where
  toFun x := Matrix.of fun j k => if k = i then x j else 0
  map_add' x y := by
    ext j k
    by_cases h : k = i <;> simp [h]
  map_smul' A x := by
    ext j k
    rw [RingHom.id_apply,smul_eq_mul,Matrix.smul_eq_mulVec,Matrix.mul_apply]
    by_cases h : k = i <;> simp [h,Matrix.mulVec,dotProduct]

lemma act (i : Fin 2) (x y : Col) (j : Fin 2) :
    (insertCol i x • y) j = x j * y i := by
  simp [insertCol,Matrix.smul_eq_mulVec,Matrix.mulVec,dotProduct]

def e (i : Fin 2) : Col := fun j => if j = i then 1 else 0
def both : Col := fun _ => 1
def nonlinear (x : Col) : Col := fun _ => x 0 * x 1

lemma reach : insertCol 0 (e 0) + insertCol 1 (e 1) = 1 := by
  ext j k
  fin_cases j <;> fin_cases k <;> simp [insertCol,e]

lemma endos (f : Col →ₗ[Mat] Col) : f = 0 ∨ f = LinearMap.id := by
  have H (x : Col) (j : Fin 2) : f x j = x j * f (e 0) 0 := by
    have hu : insertCol 0 x • e 0 = x := by
      funext k
      rw [act]
      simp [e]
    have h := map_smul f (insertCol 0 x) (e 0)
    rw [hu] at h
    exact (congrFun h j).trans (act _ _ _ _)
  have bin : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases bin (f (e 0) 0) with h|h
  · left; apply LinearMap.ext; intro x; funext j; rw [H,h]; simp
  · right; apply LinearMap.ext; intro x; funext j; rw [H,h]; simp

lemma commutes (C : Col → Col) (h : C 0 = 0) (f : Col →ₗ[Mat] Col) (x : Col) :
    C (f x) = f (C x) := by
  rcases endos f with rfl|rfl <;> simp [h]


lemma summand (i : Fin 2) : through (insertCol i) both (e i) = e i := by
  funext j
  change (insertCol i (e i) • both) j = _
  rw [act]
  exact mul_one _

lemma failure : nonlinear both ≠ nonlinear (through (insertCol 0) both (e 0)) +
    nonlinear (through (insertCol 1) both (e 1)) := by
  rw [summand,summand]
  intro H
  have h := congrFun H 0
  simp [nonlinear,both,e] at h

theorem where_additive :
    (type_of% @split_sum) ∧ (type_of% @repaired) ∧
    insertCol 0 (e 0) + insertCol 1 (e 1) = 1 ∧
    (∀ f : Col →ₗ[Mat] Col, f = 0 ∨ f = LinearMap.id) ∧
    (∀ C : Col → Col, C 0 = 0 → ∀ (f : Col →ₗ[Mat] Col) x, C (f x) = f (C x)) ∧
    nonlinear 0 = 0 ∧
    (∀ (f : Col →ₗ[Mat] Col) x, nonlinear (f x) = f (nonlinear x)) ∧
    (∀ i, through (insertCol i) both (e i) = e i) ∧
    nonlinear both ≠ nonlinear (through (insertCol 0) both (e 0)) +
      nonlinear (through (insertCol 1) both (e 1)) ∧
    ¬ ∃ A : Mat, ∀ x : Col, nonlinear x = A • x := by
  have hz : nonlinear 0 = 0 := by ext; simp [nonlinear]
  refine ⟨@split_sum,@repaired,reach,endos,commutes,hz,commutes nonlinear hz,summand,failure,?_⟩
  rintro ⟨A,hA⟩
  apply failure
  rw [hA,hA,hA,← smul_add,split_sum _ _ _ _ reach]

end Arche.Lessons.Astra.ClaimsDevModScalarsOneModuleForgetTheOperator2.Additivity
