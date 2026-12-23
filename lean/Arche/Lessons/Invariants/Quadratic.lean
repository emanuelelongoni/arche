import Mathlib
namespace Arche.Lessons.Invariants.Quadratic
noncomputable section
open LinearMap Module Finset
variable {V G : Type*} [AddCommGroup V] [Module ℝ V] [Group G]
local notation "B" => LinearMap.BilinForm ℝ V
variable (ρ : G →* (V ≃ₗ[ℝ] V))

def invariant (P : B) := ∀ g x, P (ρ g x) (ρ g x) = P x x

lemma polar {P : B} (s : ∀ x y, P x y = P y x) (h : invariant ρ P)
    (g : G) (x y : V) : P (ρ g x) (ρ g y) = P x y := by
  have e := h g (x+y)
  unfold invariant at h
  simp only [map_add, LinearMap.add_apply, h, s y x, s (ρ g y) (ρ g x)] at e
  linarith

variable [FiniteDimensional ℝ V]

lemma spectral (Q : B) (s : ∀ x y, Q x y = Q y x)
    (pos : ∀ x, x ≠ 0 → 0 < Q x x) (A : V →ₗ[ℝ] V)
    (hs : ∀ x y, Q (A x) y = Q x (A y)) [Nontrivial V] :
    ∃ r : ℝ, Module.End.HasEigenvalue A r := by
  let core : InnerProductSpace.Core ℝ V :=
    { inner := fun x y => Q x y
      conj_inner_symm := fun x y => by simpa using s y x
      re_inner_nonneg := fun x => by
        change 0 ≤ Q x x
        by_cases hx : x = 0
        · simp [hx]
        exact (pos x hx).le
      add_left := fun x y z => by simp
      smul_left := fun x y r => by simp
      definite := fun x hx => by by_contra hn; exact (pos x hn).ne' hx }
  let := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ) (F := V)
  let := InnerProductSpace.ofCore core.toCore
  have sym : A.IsSymmetric := hs
  exact ⟨_, sym.hasEigenvalue_eigenvalues rfl ⟨0, Module.finrank_pos⟩⟩

def irreducible := ∀ W : Submodule ℝ V, (∀ g x, x ∈ W → ρ g x ∈ W) → W = ⊥ ∨ W = ⊤

/-- x.ring.invariants.quadratic.solution, uniqueness for quadratic forms
represented by symmetric bilinear forms. -/
theorem unique (hi : irreducible ρ) (Q P : B)
    (sq : ∀ x y, Q x y = Q y x) (hq : invariant ρ Q)
    (pos : ∀ x, x ≠ 0 → 0 < Q x x)
    (sp : ∀ x y, P x y = P y x) (hp : invariant ρ P) :
    ∃ r : ℝ, ∀ x, P x x = r * Q x x := by
  cases subsingleton_or_nontrivial V with
  | inl h => exact ⟨0, fun x => by simp [Subsingleton.elim x 0]⟩
  | inr h =>
    have nd : Q.Nondegenerate := by
      constructor <;> intro x hx <;> by_contra hn <;> exact (pos x hn).ne' (hx x)
    let e := Q.toDual nd
    let A := e.symm.toLinearMap.comp P
    have rep (x y : V) : Q (A x) y = P x y :=
      DFunLike.congr_fun (e.apply_symm_apply (P x)) y
    have sym (x y : V) : Q (A x) y = Q x (A y) := by
      rw [rep, sq, rep, sp]
    have comm (g : G) (x : V) : A (ρ g x) = ρ g (A x) := by
      apply e.injective
      ext z
      obtain ⟨y,rfl⟩ := (ρ g).surjective z
      change Q (A (ρ g x)) (ρ g y) = Q (ρ g (A x)) (ρ g y)
      rw [rep, polar ρ sp hp, polar ρ sq hq, rep]
    obtain ⟨r,hr⟩ := spectral Q sq pos A sym
    have full := (hi (Module.End.eigenspace A r) (by
      intro g x hx
      rw [Module.End.mem_eigenspace_iff] at *
      rw [comm, hx, map_smul])).resolve_left (Module.End.hasEigenvalue_iff.mp hr)
    refine ⟨r, fun x => ?_⟩
    have hx : x ∈ Module.End.eigenspace A r := by simp [full]
    rw [← rep, Module.End.mem_eigenspace_iff.mp hx, map_smul, LinearMap.smul_apply, smul_eq_mul]

section Average
variable {n : ℕ} [Fintype G]
local notation "E" => Fin n → ℝ
variable (π : G →* ((Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)))

def avg (x y : E) := (Fintype.card G : ℝ)⁻¹ *
  ∑ g : G, ∑ i, π g⁻¹ x i * π g⁻¹ y i

def form : LinearMap.BilinForm ℝ (Fin n → ℝ) :=
  LinearMap.mk₂ ℝ (avg π)
    (by intros; simp [avg, add_mul, sum_add_distrib, mul_add])
    (by intros; simp [avg, mul_assoc, ← mul_sum]; ring)
    (by intros; simp [avg, mul_add, sum_add_distrib])
    (by intros; simp [avg, mul_left_comm, ← mul_sum])

/-- x.ring.invariants.quadratic.solution, the averaged sum of squares. -/
theorem existence : (∀ x y, form π x y = form π y x) ∧ invariant π (form π) ∧
    ∀ x, x ≠ 0 → 0 < form π x x := by
  refine ⟨fun x y => ?_, fun h x => ?_, fun x hx => ?_⟩
  · change avg π x y = avg π y x
    simp [avg, mul_comm]
  · change avg π (π h x) (π h x) = avg π x x
    unfold avg
    congr 1
    apply Fintype.sum_equiv (Equiv.mulLeft h⁻¹)
    intro g
    simp [mul_apply_eq_comp]
  · change 0 < avg π x x
    apply mul_pos (by positivity)
    apply sum_pos _ univ_nonempty
    intro g _
    have hn : π g⁻¹ x ≠ 0 := by simpa using hx
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    exact sum_pos' (fun j _ => mul_self_nonneg _) ⟨i,mem_univ _,mul_self_pos.mpr hi⟩
/-- x.ring.invariants.quadratic.solution. The average is positive definite
and spans the invariant quadratic forms under irreducibility. -/
theorem solution :
    invariant π (form π) ∧ (∀ x, x ≠ 0 → 0 < form π x x) ∧
    (irreducible π → ∀ P : LinearMap.BilinForm ℝ (Fin n → ℝ),
      (∀ x y, P x y = P y x) → invariant π P → ∃ r : ℝ, ∀ x, P x x = r * form π x x) := by
  obtain ⟨s,h,pos⟩ := existence π
  exact ⟨h,pos,fun hi P => unique π hi _ P s h pos⟩
end Average
end
end Arche.Lessons.Invariants.Quadratic
