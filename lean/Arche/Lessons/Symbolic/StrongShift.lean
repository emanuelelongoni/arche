import Arche.Lessons.Symbolic.Graph

/-! Strong shift equivalent matrices have conjugate edge shifts and equal traces of powers. -/

open Set Matrix
open Arche.Lessons.Symbolic.Subshift Arche.Lessons.Symbolic.Graph
namespace Arche.Lessons.Symbolic.StrongShift

/-- `M = RS` and `N = SR` with matrices of nonnegative integers. -/
def Elementary {I J : Type} [Fintype I] [Fintype J] (M : Matrix I I ℕ) (N : Matrix J J ℕ) : Prop :=
  ∃ (R : Matrix I J ℕ) (S : Matrix J I ℕ), M = R * S ∧ N = S * R

/-- Strong shift equivalence: a finite chain of matrices, perhaps of different sizes, in which
neighbours are elementary strong shift equivalent. -/
inductive Strong : ∀ {I J : Type} [Fintype I] [Fintype J], Matrix I I ℕ → Matrix J J ℕ → Prop
  | refl {I : Type} [Fintype I] (M : Matrix I I ℕ) : Strong M M
  | step {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {M : Matrix I I ℕ}
      {N : Matrix J J ℕ} {P : Matrix K K ℕ} : Elementary M N → Strong N P → Strong M P

lemma Elementary.strong {I J : Type} [Fintype I] [Fintype J] {M : Matrix I I ℕ}
    {N : Matrix J J ℕ} (h : Elementary M N) : Strong M N := .step h (.refl N)

section Pairs
variable {I J : Type}

/-- `R i j` edges from `i` to `j`. -/
abbrev Arrow (R : Matrix I J ℕ) := Σ p : I × J, Fin (R p.1 p.2)

/-- The pairs `rs` in which the end of `r` is the beginning of `s`. -/
abbrev Pair (R : Matrix I J ℕ) (S : Matrix J I ℕ) :=
  {p : Arrow R × Arrow S // p.1.1.2 = p.2.1.1}

def source {R : Matrix I J ℕ} {S : Matrix J I ℕ} (p : Pair R S) : I := p.1.1.1.1
def target {R : Matrix I J ℕ} {S : Matrix J I ℕ} (p : Pair R S) : I := p.1.2.1.2

/-- The number of the pairs from `i` to `i'` is the entry of the product. -/
lemma pair_isMatrixOf [Fintype J] (R : Matrix I J ℕ) (S : Matrix J I ℕ) :
    IsMatrixOf (R * S) (source (R := R) (S := S)) target := by
  intro i i'
  have e : (R * S) i i' = Nat.card (Σ j, Fin (R i j) × Fin (S j i')) := by
    simp [Matrix.mul_apply]
  rw [e]
  refine Nat.card_congr (Equiv.ofBijective
    (fun s => ⟨⟨(⟨(i, s.1), s.2.1⟩, ⟨(s.1, i'), s.2.2⟩), rfl⟩, rfl, rfl⟩) ⟨?_, ?_⟩)
  · rintro ⟨j, k, l⟩ ⟨j', k', l'⟩ h
    simp only [Subtype.mk.injEq, Prod.mk.injEq, Sigma.mk.injEq] at h
    obtain ⟨⟨⟨-, rfl⟩, h1⟩, -, h2⟩ := h
    rw [eq_of_heq h1, eq_of_heq h2]
  · rintro ⟨⟨⟨⟨⟨a, j⟩, k⟩, ⟨⟨j', c⟩, l⟩⟩, h⟩, h1, h2⟩
    change j = j' at h
    change a = i at h1
    change c = i' at h2
    subst h h1 h2
    exact ⟨⟨j, k, l⟩, rfl⟩

/-- The regrouping `(r_k s_k)_k ↦ (s_k r_{k+1})_k`. -/
def regroup {R : Matrix I J ℕ} {S : Matrix J I ℕ}
    (x : walks (source (R := R) (S := S)) target) : walks (source (R := S) (S := R)) target :=
  ⟨fun k => ⟨((x.1 k).1.2, (x.1 (k + 1)).1.1), x.2 k⟩, fun k => (x.1 (k + 1)).2⟩

/-- The inverse `(s_k r_{k+1})_k ↦ (r_k s_k)_k`. -/
def ungroup {R : Matrix I J ℕ} {S : Matrix J I ℕ}
    (y : walks (source (R := S) (S := R)) target) : walks (source (R := R) (S := S)) target :=
  ⟨fun k => ⟨((y.1 (k - 1)).1.2, (y.1 k).1.1), by
      have := y.2 (k - 1)
      rwa [sub_add_cancel] at this⟩,
    fun k => by
      have := (y.1 k).2
      change (y.1 k).1.1.1.2 = (y.1 (k + 1 - 1)).1.2.1.1
      rwa [add_sub_cancel_right]⟩

/-- Step 1 for the walks along pairs. -/
theorem regroup_conjugacy (R : Matrix I J ℕ) (S : Matrix J I ℕ) :
    IsConjugacy (regroup (R := R) (S := S)) := by
  let g : walks (source (R := R) (S := S)) target ≃ₜ walks (source (R := S) (S := R)) target :=
    { toFun := regroup
      invFun := ungroup
      left_inv := fun x => Subtype.ext (funext fun k => Subtype.ext (by
        change ((x.1 (k - 1 + 1)).1.1, (x.1 k).1.2) = (x.1 k).1
        rw [sub_add_cancel]))
      right_inv := fun y => Subtype.ext (funext fun k => Subtype.ext (by
        change ((y.1 k).1.1, (y.1 (k + 1 - 1)).1.2) = (y.1 k).1
        rw [add_sub_cancel_right]))
      continuous_toFun := continuous_of_window 1 fun x y i h => Subtype.ext (by
        change ((x.1 i).1.2, (x.1 (i + 1)).1.1) = ((y.1 i).1.2, (y.1 (i + 1)).1.1)
        rw [h i (by simp) (by simp), h (i + 1) (by push_cast; omega) (by simp)])
      continuous_invFun := continuous_of_window 1 fun x y i h => Subtype.ext (by
        change ((x.1 (i - 1)).1.2, (x.1 i).1.1) = ((y.1 (i - 1)).1.2, (y.1 i).1.1)
        rw [h i (by simp) (by simp), h (i - 1) (by simp) (by push_cast; omega)]) }
  exact ⟨g.isHomeomorph, fun _ _ => rfl⟩

end Pairs

/-- Step 1: if `M = RS` and `N = SR`, then `X_M` and `X_N` are conjugate. -/
theorem elementary_conjugate {I J : Type} [Fintype I] [Fintype J] {M : Matrix I I ℕ}
    {N : Matrix J J ℕ} (h : Elementary M N) : Conjugate (edgeShift M) (edgeShift N) := by
  obtain ⟨R, S, rfl, rfl⟩ := h
  refine ((walks_conjugate (pair_isMatrixOf R S)).symm (walks_isSubshift _ _)).trans
    (walks_isSubshift _ _) (Conjugate.trans (walks_isSubshift _ _) ?_
      (walks_conjugate (pair_isMatrixOf S R)))
  exact ⟨regroup, regroup_conjugacy R S⟩

/-- Step 2, one link of the chain: `tr (RS)^n = tr (R (SR)^{n-1} S) = tr (SR)^n`. -/
theorem elementary_trace {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {M : Matrix I I ℕ} {N : Matrix J J ℕ} (h : Elementary M N) {n : ℕ} (hn : 1 ≤ n) :
    (M ^ n).trace = (N ^ n).trace := by
  obtain ⟨R, S, rfl, rfl⟩ := h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e : (R * S) ^ (m + 1) = R * (S * R) ^ m * S := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih (by omega), pow_succ (S * R)]
      simp only [Matrix.mul_assoc]
  rw [e, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, ← pow_succ]

theorem strong_conjugate {I J : Type} [Fintype I] [Fintype J] {M : Matrix I I ℕ}
    {N : Matrix J J ℕ} (h : Strong M N) : Conjugate (edgeShift M) (edgeShift N) := by
  induction h with
  | refl M => exact Conjugate.refl _
  | step h _ ih => exact (elementary_conjugate h).trans (walks_isSubshift _ _) ih

theorem strong_trace {I J : Type} [Fintype I] [Fintype J] {M : Matrix I I ℕ}
    {N : Matrix J J ℕ} (h : Strong M N) : ∀ [DecidableEq I] [DecidableEq J] (n : ℕ), 1 ≤ n →
      (M ^ n).trace = (N ^ n).trace := by
  induction h with
  | refl M =>
    intro d d' n _
    rw [Subsingleton.elim d d']
  | step h _ ih =>
    intro _ _ n hn
    classical
    exact (elementary_trace h hn).trans (ih n hn)

/-- top.symbolic.strong-shift.proof, both parts. -/
theorem strongShift {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (M : Matrix I I ℕ) (N : Matrix J J ℕ) (h : Strong M N) :
    Conjugate (edgeShift M) (edgeShift N) ∧
      ∀ n : ℕ, 1 ≤ n → (M ^ n).trace = (N ^ n).trace :=
  ⟨strong_conjugate h, strong_trace h⟩

end Arche.Lessons.Symbolic.StrongShift
