import Mathlib

open SimpleGraph

noncomputable section
namespace Arche.Lessons.Astra.ClaimsArrowsFirst1.Stars
set_option autoImplicit false

variable {X Y : Type*}

abbrev rays (k : ℕ) := starGraph (none : Option (Fin k))

/-- The centre chooses a vertex and each ray independently chooses its neighbour. -/
def choices (G : SimpleGraph X) (k : ℕ) :
    (rays k →g G) ≃ Σ x : X, Fin k → G.neighborSet x where
  toFun f := ⟨f none,fun i => ⟨f (some i), f.map_adj (starGraph_center_adj (by simp))⟩⟩
  invFun z := {
    toFun := fun a => a.elim z.1 (fun i => (z.2 i).val)
    map_rel' := by
      rintro (_|i) (_|j) h
      · exact False.elim (h.ne rfl)
      · exact (z.2 j).property
      · exact Adj.symm (z.2 i).property
      · simp [rays] at h }
  left_inv f := RelHom.ext fun a => by cases a <;> rfl
  right_inv := by rintro ⟨x,g⟩; rfl

lemma count [Fintype X] (G : SimpleGraph X) [G.LocallyFinite] (k : ℕ) :
    Nat.card (rays k →g G) = ∑ x, G.degree x ^ k := by
  rw [Nat.card_congr (choices G k),Nat.card_sigma]
  simp only [Nat.card_fun,Nat.card_eq_fintype_card,card_neighborSet_eq_degree,Fintype.card_fin]

section
variable [Fintype X] [Fintype Y] (a : X → ℕ) (b : Y → ℕ)

/-- Insert a factor (x-d) by taking a difference of two moment identities. -/
lemma weighted (h : ∀ k : ℕ, ∑ x, a x ^ k = ∑ y, b y ^ k)
    (s : Finset ℕ) (k : ℕ) :
    (∑ x, (a x : ℤ)^k * ∏ d ∈ s, ((a x : ℤ)-d)) =
      ∑ y, (b y : ℤ)^k * ∏ d ∈ s, ((b y : ℤ)-d) := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simp only [Finset.prod_empty,mul_one]
    exact_mod_cast h k
  | @insert d s hd ih =>
    have step (z : ℤ) : z^k * (∏ i ∈ insert d s, (z-i)) =
        z^(k+1) * (∏ i ∈ s, (z-i)) - d * (z^k * (∏ i ∈ s, (z-i))) := by
      rw [Finset.prod_insert hd]
      ring
    simp only [step, Finset.sum_sub_distrib, ← Finset.mul_sum, ih]

#check Fintype.card_subtype
#check Fintype.sum_ite_eq
#check Finset.sum_boole
#check Finset.prod_ne_zero_iff
#check Finset.prod_eq_zero

