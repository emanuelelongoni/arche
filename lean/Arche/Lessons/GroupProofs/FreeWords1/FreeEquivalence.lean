import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Order.Setoid.Partition

/-! Free equivalence of words is decided by the reduced form. A letter is a pair `(x, b)`, which
stands for `x` if `b` is true and for the formal inverse of `x` if `b` is false; a word is a list
of letters. `FreeGroup.Red.Step` is the removal step, `FreeGroup.Red` its reflexive and transitive
closure, `FreeGroup.IsReduced` says that no inverse pair occurs. -/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreeWords1.FreeEquivalence

open FreeGroup Relation

variable {X : Type*}

/-- `v` comes from `u` by a removal step or by an insertion step. -/
def Move (u v : List (X × Bool)) : Prop := Red.Step u v ∨ Red.Step v u

instance : Std.Symm (Move (X := X)) := ⟨fun _ _ h => Or.symm h⟩

/-- Free equivalence: a finite list of words, each obtained from the one before by a move. -/
def FreeEq : List (X × Bool) → List (X × Bool) → Prop := ReflTransGen Move

theorem FreeEq.symm {u v : List (X × Bool)} (h : FreeEq u v) : FreeEq v u :=
  (ReflTransGen.stdSymm (r := Move)).symm _ _ h

theorem FreeEq.trans {u v w : List (X × Bool)} (h : FreeEq u v) (k : FreeEq v w) : FreeEq u w :=
  ReflTransGen.trans h k

/-- A word is freely equivalent to each of its reductions. -/
theorem freeEq_of_red {u v : List (X × Bool)} (h : Red u v) : FreeEq u v :=
  ReflTransGen.mono (fun _ _ s => Or.inl s) _ _ h

/-- Free equivalence as an equivalence relation. -/
def freeSetoid (X : Type*) : Setoid (List (X × Bool)) :=
  ⟨FreeEq, fun _ => .refl, FreeEq.symm, FreeEq.trans⟩

open Classical in
/-- The reduced form of a word. -/
noncomputable def rho (w : List (X × Bool)) : List (X × Bool) := reduce w

theorem red_rho (w : List (X × Bool)) : Red w (rho w) := by
  classical
  exact reduce.red

theorem isReduced_rho (w : List (X × Bool)) : IsReduced (rho w) := by
  classical
  exact IsReduced.of_reduce_eq reduce.idem

/-- `rho w` is the only reduced word below `w`. -/
theorem eq_rho {w r : List (X × Bool)} (h : Red w r) (hr : IsReduced r) : r = rho w := by
  classical
  have := reduce.eq_of_red h
  rw [hr.reduce_eq] at this
  exact this.symm

/-- A removal step does not change the reduced form. -/
theorem rho_step {u v : List (X × Bool)} (h : Red.Step u v) : rho v = rho u :=
  eq_rho ((Red.Step.to_red h).trans (red_rho v)) (isReduced_rho v)

/-- Statement 2. -/
theorem freeEq_iff {u v : List (X × Bool)} : FreeEq u v ↔ rho u = rho v := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ s ih =>
      rcases s with s | s
      · rw [ih, rho_step s]
      · rw [ih, rho_step s]
  · intro h
    have h₁ := freeEq_of_red (red_rho u)
    rw [h] at h₁
    exact h₁.trans (freeEq_of_red (red_rho v)).symm

/-- Statement 1. -/
theorem red_of_freeEq {w μ : List (X × Bool)} (h : FreeEq w μ) (hμ : IsReduced μ) : Red w μ := by
  have e : μ = rho w := (eq_rho Red.refl hμ).trans (freeEq_iff.mp h).symm
  rw [e]
  exact red_rho w

/-- A sequence of `n` removals shortens a word by `2 n` letters. -/
theorem length_of_steps (f : ℕ → List (X × Bool)) (n : ℕ)
    (h : ∀ i < n, Red.Step (f i) (f (i + 1))) : (f n).length + 2 * n = (f 0).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ := ih fun i hi => h i (by omega)
    have h₂ := (h n (by omega)).length
    omega

/-- `grp.free.free-equivalence-by-reduced-form.proof-insertion-is-undone-by-reduction`.

1. If `w ~ μ` and `μ` is reduced, then removal steps alone carry `w` to `μ`.
2. `u ~ v` if and only if the reduced forms are equal.
3. Each class `E` of free equivalence contains exactly one reduced word `μ`. It is `rho w` for
every `w` in `E`, it lies below every `w` in `E`, and it is the unique shortest word of `E`.
Deleting inverse pairs from `w` in any order comes to an end (a sequence of `n` removals from `w` has
`2 n ≤ ℓ(w)`), and when no inverse pair is left the word is `μ`. -/
theorem free_equivalence_by_reduced_form :
    (∀ w μ : List (X × Bool), FreeEq w μ → IsReduced μ → Red w μ) ∧
    (∀ u v : List (X × Bool), FreeEq u v ↔ rho u = rho v) ∧
    ∀ E ∈ (freeSetoid X).classes, ∃ μ ∈ E, IsReduced μ ∧ (∀ ν ∈ E, IsReduced ν → ν = μ) ∧
      ∀ w ∈ E, rho w = μ ∧ Red w μ ∧ μ.length ≤ w.length ∧ (w.length = μ.length → w = μ) ∧
        (∀ (f : ℕ → List (X × Bool)) (n : ℕ), f 0 = w →
          (∀ i < n, Red.Step (f i) (f (i + 1))) → 2 * n ≤ w.length) ∧
        ∀ v, Red w v → (¬ ∃ v', Red.Step v v') → v = μ := by
  refine ⟨fun w μ h hμ => red_of_freeEq h hμ, fun u v => freeEq_iff, ?_⟩
  rintro E ⟨w₀, rfl⟩
  have key : ∀ w, FreeEq w w₀ → rho w = rho w₀ := fun w hw => freeEq_iff.mp hw
  refine ⟨rho w₀, (freeEq_of_red (red_rho w₀)).symm, isReduced_rho w₀, ?_, ?_⟩
  · intro ν hν red
    exact (eq_rho Red.refl red).trans (key ν hν)
  · intro w hw
    have hr : Red w (rho w₀) := key w hw ▸ red_rho w
    refine ⟨key w hw, hr, hr.length_le, fun e => ?_, fun f n h0 hf => ?_, fun v hv irr => ?_⟩
    · exact (hr.sublist.eq_of_length e.symm).symm
    · have := length_of_steps f n hf
      rw [h0] at this
      omega
    · exact (eq_rho hv (isReduced_iff_not_step.mpr fun v' s => irr ⟨v', s⟩)).trans (key w hw)

end Arche.Lessons.GroupProofs.FreeWords1.FreeEquivalence
