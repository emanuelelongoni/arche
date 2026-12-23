import Mathlib

namespace Arche.Lessons.Symmetric.Frobenius
open Finset Equiv
variable {m : ℕ}

def delta (i : Fin m) : ℤ := m - 1 - (i.val : ℤ)

def shift (l : Fin m → ℤ) (w : Perm (Fin m)) (i : Fin m) :=
  l i + delta i - delta (w i)

def pref (k : ℕ) (l : Fin m → ℤ) :=
  ∑ i : Fin m with i.val < k, l i

lemma delta_max (k : ℕ) (w : Perm (Fin m)) :
    pref k (delta ∘ w) ≤ pref (m := m) k delta := by
  let f : Fin m → ℤ := fun i => if i.val < k then 1 else 0
  have mono : Monovary f delta := by
    intro i j h
    unfold delta at h
    dsimp [f]
    split_ifs <;> omega
  simpa [pref, sum_filter, f, ite_mul] using
    mono.sum_mul_comp_perm_le_sum_mul (σ := w)

/-- grp.symmetric.frobenius.proof, step 2. Every shifted sequence
dominates the original on initial segments, even before sorting. -/
theorem dominates (l : Fin m → ℤ) (w : Perm (Fin m)) (k : ℕ) :
    pref k l ≤ pref k (shift l w) := by
  have h := delta_max k w
  simp only [pref, Function.comp_apply, shift, sum_sub_distrib, sum_add_distrib] at *
  omega

/-- grp.symmetric.frobenius.proof, step 2. At the first moved index
the initial segment inequality is strict. -/
theorem strict (l : Fin m → ℤ) (w : Perm (Fin m)) (hw : w ≠ 1) :
    ∃ k, pref k l < pref k (shift l w) := by
  let S := univ.filter fun i => w i ≠ i
  have hn : S.Nonempty := by
    by_contra he
    exact hw (Equiv.ext fun i => by
      change w i = i
      exact Classical.byContradiction fun h => he ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
  let a := S.min' hn
  have ha : w a ≠ a := (mem_filter.mp (S.min'_mem hn)).2
  have least (i) (hi : w i ≠ i) : a ≤ i :=
    S.min'_le i (mem_filter.mpr ⟨mem_univ _,hi⟩)
  have hwa : a < w a := lt_of_le_of_ne (least _ (fun h => ha (w.injective h))) ha.symm
  refine ⟨a.val+1, sum_lt_sum ?_ ⟨a,mem_filter.mpr ⟨mem_univ _,by omega⟩,?_⟩⟩
  · intro i hi
    have := (mem_filter.mp hi).2
    by_cases h : w i = i
    · simp [shift,h]
    have e : i = a := le_antisymm (by omega) (least i h)
    subst i
    unfold shift delta
    omega
  · unfold shift delta
    omega

/-- grp.symmetric.frobenius.proof, step 3. In the determinant
expansion only the identity permutation matches both exponent lists. -/
theorem diagonal (l : Fin m → ℤ) (hl : Antitone l) :
    (∑ w : Perm (Fin m), if ∀ i, l (w i) + delta (w i) = l i + delta i
      then (Perm.sign w : ℤ) else 0) = 1 := by
  have desc : StrictAnti (fun i => l i + delta i) := by
    intro i j h
    have := hl h.le
    dsimp [delta]
    omega
  rw [sum_eq_single_of_mem 1 (mem_univ _)]
  · simp
  · intro w _ hw
    exact ite_eq_right fun e => hw (Equiv.ext fun i => desc.injective (e i))

/-- grp.symmetric.frobenius.proof, step 4. Integer coordinates with
one distinguished unit have squared length one exactly when all
remaining coordinates vanish. -/
theorem normCriterion {I : Type} [Fintype I] (c : I → ℤ) :
    1 + ∑ i, c i ^ 2 = 1 ↔ ∀ i, c i = 0 := by
  constructor
  · intro h i
    have hi := single_le_sum (f := fun j => c j ^ 2)
      (fun j _ => sq_nonneg _) (mem_univ i)
    nlinarith
  · intro h
    simp [h]

end Arche.Lessons.Symmetric.Frobenius
