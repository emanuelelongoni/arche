import Mathlib
import Arche.Lessons.Symmetric.Submodule
import Arche.Lessons.TableauxAndPaths.UpDown

namespace Arche.Lessons.Symmetric.Classification
open Arche.Lessons.Symmetric.Submodule Arche.Lessons.TableauxAndPaths.Tableaux
open Finset
noncomputable section
open Classical
variable {n : ℕ}

-- In a sorted row the column index counts earlier labels in that row.
def rankInRow (r : Row n) (x : Fin n) :=
  #{y : Fin n | r y = r x ∧ y < x}

def Standard (t : Numbering n) :=
  (∀ x, t.col x = rankInRow t.row x) ∧
  ∀ x y, t.col x = t.col y → x < y → t.row x < t.row y

abbrev StdTab (n : ℕ) := {t : Numbering n // Standard t}

lemma distinct : Function.Injective (fun t : StdTab n => t.val.row) := by
  rintro ⟨⟨r,c,h,d⟩,a⟩ ⟨⟨s,b,g,l⟩,u⟩ e
  change r = s at e
  subst s
  have eq : c = b := funext fun x => (a.1 x).trans (u.1 x).symm
  subst b
  rfl

lemma drops (t : StdTab n) (p : G n) (hp : p ∈ C t.val) (ne : p ≠ 1) :
    toColex (relabel p t.val.row) < toColex t.val.row := by
  let moved := univ.filter fun i => p⁻¹ i ≠ i
  have someMoved : moved.Nonempty := by
    by_contra h
    apply ne
    apply inv_eq_one.mp
    apply Equiv.ext; intro i
    exact by_contra fun a => h ⟨i,mem_filter.mpr ⟨mem_univ _,a⟩⟩
  let j := moved.max' someMoved
  have changed := (mem_filter.mp (max'_mem moved someMoved)).2
  have fixed (i : Fin n) (hi : j < i) : p⁻¹ i = i := by
    by_contra h
    exact hi.not_ge (le_max' moved i (mem_filter.mpr ⟨mem_univ _,h⟩))
  have earlier : p⁻¹ j < j := by
    apply lt_of_le_of_ne _ changed
    exact le_of_not_gt fun h => changed (p⁻¹.injective (fixed _ h))
  exact ⟨j,fun i hi => congrArg t.val.row (fixed i hi),
    t.property.2 _ _ (colMem.mp (invCol hp) j) earlier⟩

variable (K : Type) [Field K]
def poly (t : StdTab n) := alt K t.val t.val.row

lemma leading (t u : StdTab n) (h : toColex u.val.row ≤ toColex t.val.row) :
    poly K u t.val.row = if u = t then 1 else 0 := by
  unfold poly alt
  rw [sum_apply,sum_eq_single (1 : G n)]
  · have one : relabel (1 : G n) u.val.row = u.val.row := rfl
    rw [one,Finsupp.single_apply]
    have eq : u.val.row = t.val.row ↔ u = t := distinct.eq_iff
    simp [show t.val.row = u.val.row ↔ u.val.row = t.val.row from eq_comm,eq,ε]
  · intro p hp ne
    have d := (drops u p hp ne).trans_le h
    exact Finsupp.single_eq_of_ne (fun e => d.ne (congrArg toColex e.symm))
  · exact fun a => False.elim (a (colMem.mpr fun _ => rfl))

/-- grp.symmetric.classification.proof, step 3. Take the greatest tabloid
among the nonzero terms of a finite relation. -/
theorem independent : LinearIndependent K (poly K (n := n)) := by
  rw [linearIndependent_iff']
  intro s c rel i hi
  by_contra ne
  let active := s.filter fun t => c t ≠ 0
  obtain ⟨t,ht,largest⟩ := exists_max_image active (fun u => toColex u.val.row)
    ⟨i,mem_filter.mpr ⟨hi,ne⟩⟩
  have eq := congrArg (fun x : V K n => x t.val.row) rel
  simp only [sum_apply, smul_apply, smul_eq_mul,zero_apply] at eq
  rw [sum_eq_single_of_mem t (mem_filter.mp ht).1, leading K t t le_rfl] at eq
  · exact (mem_filter.mp ht).2 (by simpa using eq)
  · intro u hu diff
    by_cases hz : c u = 0
    · simp [hz]
    rw [leading K t u (largest u (mem_filter.mpr ⟨hu,hz⟩)), ite_eq_right diff,mul_zero]

/-- grp.symmetric.classification.proof, step 4, numerical exhaustion.
Any strict excess above a tableau count forces a factorial overrun. -/
theorem exhaustion (d : Shape n → ℕ) :
    (∃ a, d a < f a) ∨ d = f ∨ n.factorial < ∑ a, d a ^ 2 := by
  by_cases small : ∃ a, d a < f a
  · exact Or.inl small
  push Not at small
  by_cases eq : d = f
  · exact Or.inr (Or.inl eq)
  obtain ⟨a,ha⟩ := Function.ne_iff.mp eq
  have strict := lt_of_le_of_ne (small a) (Ne.symm ha)
  right; right
  rw [← Arche.Lessons.TableauxAndPaths.UpDown.squareSum n]
  exact sum_lt_sum (fun b _ => Nat.pow_le_pow_left (small b) 2)
    ⟨a,mem_univ _,by nlinarith⟩

end
end Arche.Lessons.Symmetric.Classification
