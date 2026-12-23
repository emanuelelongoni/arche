import Mathlib
namespace Arche.Lessons.Invariants.FalseSeparate
noncomputable section
open Polynomial

lemma orbit (x y : ℂ) : (∃ g : ℂˣ, (g : ℂ) * x = y) ↔ (x = 0 ↔ y = 0) := by
  constructor
  · rintro ⟨g, rfl⟩
    simp
  · intro h
    by_cases hx : x = 0
    · exact ⟨1, by simp [hx, h.mp hx]⟩
    exact ⟨Units.mk0 (y/x) (div_ne_zero (mt h.mpr hx) hx), div_mul_cancel₀ _ hx⟩

def invariant (p : ℂ[X]) := ∀ (g : ℂˣ) (x : ℂ), p.eval (g.val*x) = p.eval x

lemma constant (p : ℂ[X]) (h : invariant p) : p = C (p.eval 1) := by
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))).mono
  intro x hx
  have hn : x ≠ 0 := hx.2
  obtain ⟨g,hg⟩ := (orbit 1 x).mpr (by simp [hn])
  change p.eval x = _
  rw [← hg, h, eval_C]

/-- ring.invariants.false-separate.witness. Scalar multiplication has two
orbits but every invariant takes equal values at zero and one. -/
theorem witness :
    (¬ ∃ g : ℂˣ, g.val * 0 = (1 : ℂ)) ∧
    ∀ p : ℂ[X], invariant p → p.eval 0 = p.eval 1 := by
  refine ⟨by simp, fun p hp => ?_⟩
  conv => lhs; rw [constant p hp, eval_C]

lemma closure_zero : (0 : ℂ) ∈ closure ({0}ᶜ : Set ℂ) := by
  rw [dense_compl_singleton 0 |>.closure_eq]
  trivial

lemma closure_value {s : Set ℂ} (p : ℂ[X]) (c : ℂ)
    (h : ∀ x ∈ s, p.eval x = c) : ∀ x ∈ closure s, p.eval x = c := by
  exact fun _ hx => closure_minimal (t := {x | p.eval x = c})
    (fun x hx' => h x hx') (isClosed_eq p.continuous continuous_const) hx
open Matrix
abbrev M := Matrix (Fin 2) (Fin 2) ℂ
def block (t : ℂ) : M := !![0,t;0,0]
def sim (A B : M) := ∃ U V : M, U*V = 1 ∧ V*U = 1 ∧ U*A*V = B

lemma similar (t : ℂ) (ht : t ≠ 0) : sim (block 1) (block t) := by
  refine ⟨!![t,0;0,1],!![t⁻¹,0;0,1],?_,?_,?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [block,ht]

/-- ring.invariants.false-separate.witness, the Jordan example. The two
nilpotents have the same characteristic polynomial and distinct Jordan types. -/
theorem jordan :
    ¬ sim (block 0) (block 1) ∧ (block 0).charpoly = (block 1).charpoly ∧
    ∀ F : M → ℂ, Continuous F → (∀ A B, sim A B → F A = F B) →
      F (block 0) = F (block 1) := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨U,V,_,_,e⟩
    have z : block 0 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [block]
    rw [z,mul_zero,zero_mul] at e
    simpa [block] using congrArg (fun m : M => m 0 1) e
  · simp [charpoly,det_fin_two,charmatrix,block]
  · intro F hc hi
    have cb : Continuous block := by
      apply continuous_matrix
      intro i j
      fin_cases i <;> fin_cases j <;> simp [block] <;> fun_prop
    have e : ({0}ᶜ : Set ℂ) ⊆ {t | F (block t) = F (block 1)} :=
      fun t ht => (hi _ _ (similar t ht)).symm
    exact closure_minimal e (isClosed_eq (hc.comp cb) continuous_const) closure_zero
end
end Arche.Lessons.Invariants.FalseSeparate
