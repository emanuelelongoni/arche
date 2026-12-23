import Mathlib
import Arche.Lessons.FiniteChance.Entropy

/-! Independent variables with one distribution on a finite set. Used by `Typical`, `Types` and
`Sanov`. -/

noncomputable section
namespace Arche.Lessons.Entropy.Product
open FiniteChance.Space Finset
open scoped Classical
variable {S : Type} [Fintype S]

lemma probNonneg (p : Law S) (A : S → Prop) : 0 ≤ P p A :=
  sum_nonneg fun i _ => mul_nonneg (by dsimp only; split <;> norm_num) (p.pos i)

/-- The law of `n` independent variables with the distribution `p`. -/
def prod (p : Law S) (n : ℕ) : Law (Fin n → S) where
  w x := ∏ i, p.w (x i)
  pos x := prod_nonneg fun i _ => p.pos (x i)
  total := by
    have h := prod_univ_sum (fun _ : Fin n => (univ : Finset S)) (fun _ a => p.w a)
    simpa [p.total] using h.symm

/-- The mean of a product of functions of the single places. -/
lemma factor (p : Law S) {n : ℕ} (g : Fin n → S → ℝ) :
    E (prod p n) (fun x => ∏ i, g i (x i)) = ∏ i, E p (g i) := by
  have h := prod_univ_sum (fun _ : Fin n => (univ : Finset S)) (fun i a => g i a * p.w a)
  simp only [Fintype.piFinset_univ, prod_mul_distrib] at h
  exact h.symm

/-- The place `i` has the distribution `p`. -/
lemma place (p : Law S) {n : ℕ} (i : Fin n) (f : S → ℝ) :
    E (prod p n) (fun x => f (x i)) = E p f := by
  have h := factor p (fun j a => if j = i then f a else 1)
  have k (j : Fin n) : E p (fun a => if j = i then f a else 1) =
      if j = i then E p f else 1 := by
    split
    · rfl
    · exact const p 1
  simpa [k] using h

/-- Functions of two different places are independent. -/
lemma places (p : Law S) {n : ℕ} (f : S → ℝ) :
    Pairwise fun i j : Fin n => indep (prod p n) (fun x => f (x i)) (fun x => f (x j)) := by
  intro i j ij a b
  have h := factor p (fun k s => (if k = i then (if f s = a then 1 else 0) else 1) *
    (if k = j then (if f s = b then 1 else 0) else 1))
  simp only [prod_mul_distrib, prod_ite_eq', mem_univ, ite_true] at h
  have k (k : Fin n) : E p (fun s => (if k = i then (if f s = a then 1 else 0) else 1) *
      (if k = j then (if f s = b then 1 else 0) else 1)) =
      (if k = i then P p (fun s => f s = a) else 1) *
      (if k = j then P p (fun s => f s = b) else 1) := by
    by_cases ki : k = i
    · have kj : k ≠ j := fun e => ij (ki.symm.trans e)
      simp [ki, ij, P]
    · by_cases kj : k = j
      · simp [kj, ij.symm, P]
      · simp [ki, kj, const]
  simp only [k, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true] at h
  have l := place p i (fun s => if f s = a then 1 else 0)
  have r := place p j (fun s => if f s = b then 1 else 0)
  change P (prod p n) (fun x => f (x i) = a) = P p (fun s => f s = a) at l
  change P (prod p n) (fun x => f (x j) = b) = P p (fun s => f s = b) at r
  rw [l, r, ← h, P]
  congr 1
  funext x
  by_cases u : f (x i) = a <;> by_cases v : f (x j) = b <;> simp [u, v]

end Arche.Lessons.Entropy.Product
