import Mathlib

namespace Arche.Lessons.TableauxAndPaths.Paths

open Finset Equiv
open scoped Classical
variable {k : ℕ} {R : Type} [CommRing R]
abbrev I (k : ℕ) := Fin k
abbrev Family (P : I k → I k → Type) :=
  Σ σ : Perm (I k), ∀ i, P i (σ i)
variable (P : I k → I k → Type) [∀ i j, Fintype (P i j)]
variable (w : ∀ i j, P i j → R)

def weight (p : Family P) := ∏ i, w i (p.1 i) (p.2 i)
def term (p : Family P) : R := (Perm.sign p.1 : ℤ) * weight P w p

lemma expand :
    (Matrix.of fun i j => ∑ p, w i j p).det =
      ∑ p : Family P, term P w p := by
  rw [← Matrix.det_transpose, Matrix.det_apply', Fintype.sum_sigma]
  apply sum_congr rfl
  intro σ _
  simp only [Matrix.transpose_apply, Matrix.of_apply, term, weight, ← mul_sum]
  rw [Fintype.prod_sum (fun i => w i (σ i))]

/-- comb.tableaux.paths.proof. Cancellation given the properties of the first-intersection exchange. -/
theorem certificate (bad : Family P → Prop) (swap : Family P → Family P)
    (ends : ∀ p, bad p → ∃ i j, i ≠ j ∧ (swap p).1 = p.1 * Equiv.swap i j)
    (same : ∀ p, bad p → weight P w (swap p) = weight P w p)
    (meets : ∀ p, bad p → bad (swap p))
    (back : ∀ p, bad p → swap (swap p) = p) :
    (Matrix.of fun i j => ∑ p, w i j p).det =
      ∑ p : Family P with ¬ bad p, term P w p := by
  rw [expand, ← sum_filter_add_sum_filter_not univ bad]
  suffices (∑ p : Family P with bad p, term P w p) = 0 by rw [this, zero_add]
  refine sum_involution (fun p _ => swap p) ?_ ?_ ?_ ?_
  · intro p hp
    have h := (mem_filter.mp hp).2
    obtain ⟨i,j,ne,e⟩ := ends p h
    unfold term
    rw [same p h, e, map_mul, Perm.sign_swap ne]
    simp
  · intro p hp _ eq
    obtain ⟨i,j,ne,e⟩ := ends p (mem_filter.mp hp).2
    rw [eq] at e
    have he := DFunLike.congr_fun e i
    simp only [Perm.mul_apply, swap_apply_left] at he
    exact ne (p.1.injective he)
  · intro p hp
    exact mem_filter.mpr ⟨mem_univ _, meets p (mem_filter.mp hp).2⟩
  · intro p hp
    exact back p (mem_filter.mp hp).2

end Arche.Lessons.TableauxAndPaths.Paths
