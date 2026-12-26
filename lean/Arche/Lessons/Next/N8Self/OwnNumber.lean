import Arche.Lessons.Undecidable.Rice

/-! What a program can do with its own number. -/

namespace Arche.Lessons.Next.N8Self.OwnNumber

open Arche.Lessons.Undecidable
open Universal Halting Rice Computable

/-- Step 1. The partial function with the value `0` for `y = x`, not defined otherwise. -/
def g (x y : ℕ) : Part ℕ := cond (decide (y = x)) (Part.some 0) Part.none

theorem g_partrec : Partrec₂ g :=
  Partrec.cond (Primrec.eq.decide.to_comp.comp snd fst) (Computable.const 0).partrec Partrec.none

theorem g_dom (x y : ℕ) : (g x y).Dom ↔ y = x := by
  by_cases h : y = x <;> simp [g, h]

/-- Step 1, part (a). -/
theorem only_itself : ∃ e, ∀ y, (φ e y).Dom ↔ y = e := by
  obtain ⟨e, he⟩ := Recursion.recursionTheorem.2 g g_partrec
  exact ⟨e, fun y => by rw [he]; exact g_dom e y⟩

/-- Step 2, part (b). The numbers of a function form a set that is not empty, not everything, and
depends only on the function. By Rice's theorem it is not decidable, so it is not finite. -/
theorem infinitely_many (ψ : ℕ →. ℕ) (hψ : Partrec ψ) : {i | φ i = ψ}.Infinite := by
  intro fin
  have ne : ∃ i, φ i = ψ := indexOfPart hψ
  have notAll : ∃ i, φ i ≠ ψ := by
    obtain ⟨m, hm⟩ := indexOfPart (Computable.const 0).partrec
    obtain ⟨n, hn⟩ := indexOfPart (Computable.const 1).partrec
    by_contra! all
    have h : (fun _ : ℕ => Part.some 0) = fun _ : ℕ => Part.some 1 :=
      hm.symm.trans ((all m).trans ((all n).symm.trans hn))
    exact absurd (Part.some_injective (congrFun h 0)) (by decide)
  have inv : Invariant {i | φ i = ψ} := fun i j e hi => e.symm.trans hi
  rcases byReduction.1 _ (finiteDec _ fin) inv with h | h
  · obtain ⟨i, hi⟩ := ne
    exact Set.notMem_empty i (h ▸ (show i ∈ {i | φ i = ψ} from hi))
  · obtain ⟨i, hi⟩ := notAll
    exact hi (show i ∈ {i | φ i = ψ} from h ▸ Set.mem_univ i)

/-- Step 3, part (c). -/
theorem two_numbers : ∃ e e', K e ∧ ¬ K e' ∧ φ e = φ e' := by
  obtain ⟨e, he⟩ := only_itself
  obtain ⟨e', h, ne⟩ := (infinitely_many (φ e)
    (universal.comp (Computable.const e) Computable.id)).exists_notMem_finite
      (Set.finite_singleton e)
  refine ⟨e, e', (he e).mpr rfl, fun hk => ne ?_, h.symm⟩
  have d : (φ e e').Dom := by rw [← show φ e' = φ e from h]; exact hk
  exact (he e').mp d

/-- x.logic.self.own-number.solution. Parts (a), (b), (c); the last line is the answer to the
question in (c): `K` does not satisfy the hypothesis of Rice's theorem. -/
theorem own_number :
    (∃ e, ∀ y, (φ e y).Dom ↔ y = e) ∧
    (∀ ψ : ℕ →. ℕ, Partrec ψ → {i | φ i = ψ}.Infinite) ∧
    (∃ e e', K e ∧ ¬ K e' ∧ φ e = φ e') ∧ ¬ Invariant {x | K x} := by
  refine ⟨only_itself, infinitely_many, two_numbers, fun inv => ?_⟩
  obtain ⟨e, e', he, he', eq⟩ := two_numbers
  exact he' (inv e e' eq he)

end Arche.Lessons.Next.N8Self.OwnNumber
