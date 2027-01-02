import Arche.Lessons.Astra.ProbSharingHardQuestions1.Shared

namespace Arche.Lessons.Astra.ProbSharingHardQuestions1.Rows

open Arche.Lessons.Astra.ProbSharingHardQuestions1.Shared Finset
open scoped Classical

noncomputable section

variable {I G : Type} [Fintype I] [AddCommGroup G]

/-- Complete the omitted entry q by subtracting all the others. -/
private def complete (s : G) (q : I) (f : I → G) : Row I s :=
  ⟨Function.update f q (s - ∑ i ∈ univ.erase q, f i), by
    have same (g : G) : ∑ i ∈ univ.erase q, Function.update f q g i =
        ∑ i ∈ univ.erase q, f i :=
      sum_congr rfl fun _ h => Function.update_of_ne (mem_erase.mp h).1 _ _
    rw [← add_sum_erase univ _ (mem_univ q), Function.update_self, same, sub_add_cancel]⟩

theorem nonempty (q : I) (s : G) : Nonempty (Row I s) :=
  ⟨complete s q 0⟩

private lemma complete_off (s : G) (q : I) (f : I → G) {i : I} (h : i ≠ q) :
    (complete s q f).val i = f i :=
  Function.update_of_ne h _ _

private lemma complete_unique (s : G) (q : I) (r : Row I s) (f : I → G)
    (h : ∀ i, i ≠ q → f i = r.val i) : complete s q f = r := by
  apply Subtype.ext
  funext i
  by_cases hi : i = q
  · subst i
    have same : ∑ j ∈ univ.erase q, f j = ∑ j ∈ univ.erase q, r.val j :=
      sum_congr rfl fun j hj => h j (mem_erase.mp hj).1
    simp only [complete, Function.update_self, same, sub_eq_iff_eq_add,
      add_sum_erase _ _ (mem_univ q), r.property]
  · exact (complete_off s q f hi).trans (h i hi)

private abbrev Hidden (q : I) (B : Finset I) := {i : I // i ≠ q ∧ i ∉ B}

private def combine (q : I) (B : Finset I) (z : (↥B → G) × (Hidden q B → G)) (i : I) : G :=
  if h : i ∈ B then z.1 ⟨i, h⟩ else if g : i ≠ q then z.2 ⟨i, g, h⟩ else 0

/-- After omitting q, visible and hidden coordinates may both be chosen freely.
The row sum puts no further restriction on these two tuples. -/
private def splitRow (s : G) (q : I) (B : Finset I) (hq : q ∉ B) :
    Row I s ≃ (↥B → G) × (Hidden q B → G) where
  toFun r := (fun i => r.val i.val, fun i => r.val i.val)
  invFun z := complete s q (combine q B z)
  left_inv r := by
    apply complete_unique
    intro i hi
    by_cases h : i ∈ B <;> simp [combine, hi, h]
  right_inv z := by
    apply Prod.ext
    · funext i
      have ne : i.val ≠ q := by rintro h; exact hq (h ▸ i.property)
      simp [complete_off _ _ _ ne, combine, i.property]
    · funext i
      simp [complete_off _ _ _ i.property.1, combine, i.property.2, i.property.1]

/-- For each fixed first component the number of completions is the full
cardinality of the second factor. It cancels with the same factor below. -/
private lemma first_mass {R V H : Type} [Fintype R] [Fintype V] [Fintype H]
    [DecidableEq V] [Nonempty H] (e : R ≃ V × H) (v : V) :
    (∑ r, if (e r).1 = v then (Fintype.card R : ℝ)⁻¹ else 0) = (Fintype.card V : ℝ)⁻¹ := by
  have pos : (Fintype.card H : ℝ) ≠ 0 := by positivity
  rw [e.sum_comp (fun z => if z.1 = v then (Fintype.card R : ℝ)⁻¹ else 0),
    Fintype.sum_prod_type, sum_comm]
  simp only [Fintype.sum_ite_eq', sum_const, card_univ, nsmul_eq_mul, Fintype.card_congr e,
    Fintype.card_prod, Nat.cast_mul, mul_inv_rev, mul_inv_cancel_left₀ pos]

variable [Fintype G]

/-- Every prescribed tuple on B has the same mass for every s, including
the empty visible tuple and the case where q is the only index. -/
theorem uniform (s : G) (q : I) (B : Finset I) (hq : q ∉ B) (v : I → G) :
    rowMass s (fun u => ∀ i ∈ B, u i = v i) = ((Fintype.card G : ℝ)^B.card)⁻¹ := by
  let e := splitRow s q B hq
  let w : ↥B → G := fun i => v i.val
  have test (r : Row I s) : (∀ i ∈ B, r.val i = v i) ↔ (e r).1 = w := by
    constructor
    · exact fun h => funext fun i => h i.val i.property
    · exact fun h i hi => congrFun h ⟨i, hi⟩
  calc
    _ = ∑ r : Row I s, if (e r).1 = w then (Fintype.card (Row I s) : ℝ)⁻¹ else 0 := by
      simp only [rowMass, test]
    _ = (Fintype.card (↥B → G) : ℝ)⁻¹ := first_mass e w
    _ = _ := by rw [Fintype.card_fun, Fintype.card_coe, Nat.cast_pow]

end

end Arche.Lessons.Astra.ProbSharingHardQuestions1.Rows
