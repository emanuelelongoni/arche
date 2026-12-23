import Mathlib
import Arche.Lessons.SingularValues.Existence
open Arche.Lessons.SingularValues.Existence
open LinearMap Module RCLike
open scoped InnerProductSpace
noncomputable section
namespace Arche.Lessons.SingularValues.PseudoInverse
variable {K E F : Type*} [RCLike K] [NormedAddCommGroup E] [InnerProductSpace K E]
  [NormedAddCommGroup F] [InnerProductSpace K F] [FiniteDimensional K E]
  [FiniteDimensional K F] {n m : ℕ} {A : E →ₗ[K] F}

def Four (A : E →ₗ[K] F) (X : F →ₗ[K] E) :=
  (A ∘ₗ X) ∘ₗ A = A ∧ (X ∘ₗ A) ∘ₗ X = X ∧
  (A ∘ₗ X).adjoint = A ∘ₗ X ∧ (X ∘ₗ A).adjoint = X ∘ₗ A

lemma construct (d : SVD A n m) : ∃ X, Four A X := by
  let f (j : Fin m) := if h : j.val < n then
    (d.σ ⟨j.val,h⟩ : K)⁻¹ • d.v ⟨j.val,h⟩ else 0
  let X := d.u.toBasis.constr K f
  have act (j) : X (d.u j) = f j := d.u.toBasis.constr_basis K f j
  have rev (i : Fin n) (j : Fin m) (e : i.val = j.val) :
      X (d.u j) = (d.σ i : K)⁻¹ • d.v i := by simp [act,f,← e]
  let s (i) := if d.σ i = 0 then (0 : ℝ) else 1
  let t (j : Fin m) := if h : j.val < n then s ⟨j.val,h⟩ else 0
  have xa (i) : (X ∘ₗ A) (d.v i) = (s i : K) • d.v i := by
    by_cases h : i.val < m
    · rw [comp_apply,d.eqn i ⟨_,h⟩ rfl,map_smul,rev i _ rfl,smul_smul]
      by_cases z : d.σ i = 0
      · simp [z,s]
      simp [s,z]
    obtain ⟨z,w⟩ := d.tail i (le_of_not_gt h)
    simp [s,w,z]
  have ax (j) : (A ∘ₗ X) (d.u j) = (t j : K) • d.u j := by
    rw [comp_apply,act]
    unfold f t
    split
    · rename_i h
      rw [map_smul,d.eqn _ j rfl,smul_smul]
      by_cases z : d.σ ⟨j.val,h⟩ = 0
      · simp [s,z]
      simp [s,z]
    · simp
  refine ⟨X,?_,?_,diagonal d.u _ t ax,diagonal d.v _ s xa⟩
  · apply d.v.toBasis.ext
    intro i
    change (A ∘ₗ X) (A (d.v i)) = A (d.v i)
    by_cases h : i.val < m
    · rw [d.eqn i ⟨_,h⟩ rfl,map_smul,ax]
      by_cases z : d.σ i = 0 <;> simp [t,s,z]
    simp [(d.tail i (le_of_not_gt h)).2]
  · apply d.u.toBasis.ext
    intro j
    change (X ∘ₗ A) (X (d.u j)) = X (d.u j)
    rw [act]
    unfold f
    split
    · rename_i h
      rw [map_smul,xa]
      by_cases z : d.σ ⟨j.val,h⟩ = 0 <;> simp [s,z]
    · simp

lemma unique {X Y : F →ₗ[K] E} (h : Four A X) (k : Four A Y) : X = Y := by
  have xy : (A ∘ₗ Y) ∘ₗ (A ∘ₗ X) = A ∘ₗ X := by
    rw [← comp_assoc,k.1]
  have yx := congrArg LinearMap.adjoint xy
  rw [adjoint_comp,h.2.2.1,k.2.2.1] at yx
  have uv : (Y ∘ₗ A) ∘ₗ (X ∘ₗ A) = Y ∘ₗ A := by
    rw [comp_assoc,← comp_assoc A,h.1]
  have vu := congrArg LinearMap.adjoint uv
  rw [adjoint_comp,h.2.2.2,k.2.2.2] at vu
  calc
    X = X ∘ₗ (A ∘ₗ X) := h.2.1.symm
    _ = X ∘ₗ ((A ∘ₗ X) ∘ₗ (A ∘ₗ Y)) := by rw [yx]
    _ = (X ∘ₗ A) ∘ₗ Y := by rw [← comp_assoc,← comp_assoc X A X,h.2.1]; rfl
    _ = (X ∘ₗ A) ∘ₗ ((Y ∘ₗ A) ∘ₗ Y) := by rw [k.2.1]
    _ = Y := by rw [← comp_assoc,vu,k.2.1]

def Best (A : E →ₗ[K] F) (b : F) (x : E) := ∀ y, ‖A x - b‖ ≤ ‖A y - b‖

/-- lin.svd.pseudo-inverse.proof -/
theorem pseudoInverse (A : E →ₗ[K] F) :
    ∃ X, Four A X ∧ (∀ Y, Four A Y → X = Y) ∧
    (∀ Y : F →ₗ[K] E, A ∘ₗ Y = LinearMap.id → Y ∘ₗ A = LinearMap.id → X = Y) ∧
    ∀ b, Best A b (X b) ∧ ∀ y, Best A b y → y ≠ X b → ‖X b‖ < ‖y‖ := by
  obtain ⟨d,_⟩ := spectral A rfl rfl
  obtain ⟨X,h⟩ := construct d
  refine ⟨X,h,fun _ => unique h,?_,?_⟩
  · intro Y ay ya
    exact unique h (show Four A Y by simp [Four,ay,ya])
  intro b
  have normal : A.adjoint (A (X b) - b) = 0 := by
    have e := congrArg LinearMap.adjoint h.1
    rw [adjoint_comp,h.2.2.1] at e
    rw [map_sub,sub_eq_zero]
    exact DFunLike.congr_fun e b
  have err (y : E) : ‖A y - b‖^2 = ‖A (X b) - b‖^2 + ‖A (y-X b)‖^2 := by
    have e : A y - b = A (X b) - b + A (y-X b) := by rw [map_sub]; abel
    rw [e,norm_add_sq (𝕜 := K),← adjoint_inner_left,normal,inner_zero_left]
    simp
  constructor
  · intro y
    nlinarith [err y,sq_nonneg ‖A (y-X b)‖,norm_nonneg (A y-b)]
  intro y best ne
  have zero : A (y-X b) = 0 := by
    apply norm_eq_zero.mp
    nlinarith [err y,best (X b),norm_nonneg (A y-b)]
  have perp : ⟪X b,y-X b⟫_K = 0 := by
    calc
      _ = ⟪(X ∘ₗ A).adjoint (X b),y-X b⟫_K := by
        rw [h.2.2.2,← comp_apply,h.2.1]
      _ = 0 := by rw [adjoint_inner_left,comp_apply,zero,map_zero,inner_zero_right]
  have p := norm_add_sq (𝕜 := K) (X b) (y-X b)
  rw [add_sub_cancel,perp,map_zero] at p
  nlinarith [norm_pos_iff.mpr (sub_ne_zero.mpr ne),norm_nonneg y]

