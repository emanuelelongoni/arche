import Arche.Lessons.SurfaceWords.SurfaceList

/-! x.top.surfaces.recognise.solution: the surfaces of the words `abcda⁻¹b⁻¹c⁻¹d⁻¹`, `abca⁻¹b⁻¹c⁻¹` and
`abcabc`. `determined`: the characteristic and the exponents determine the surface in the list. -/

open Arche.Lessons.SurfaceWords.Words Arche.Lessons.SurfaceWords.Classification
open Arche.Lessons.SurfaceWords.Homology Arche.Lessons.SurfaceWords.CornerCount
open Arche.Lessons.SurfaceWords.NormalForm Arche.Lessons.SurfaceWords.SurfaceList
open scoped Arche.Lessons.SurfaceWords.MovesTheorem
namespace Arche.Lessons.SurfaceWords.Recognise

/-- The characteristic and the exponents determine the surface in the list. -/
theorem determined {α : Type*} [DecidableEq α] {W : Word α} (hW : IsWord W) :
    (Both W → ∃ g : ℕ, W ∼ S g ∧ chi W = 2 - 2 * g) ∧
    (¬ Both W → ∃ k : ℕ, 1 ≤ k ∧ W ∼ crosscaps k ∧ chi W = 2 - k) := by
  -- by the normal form it is one of the list, and the invariants agree
  have h : (∃ g : ℕ, W ∼ S g) ∨ ∃ k ≥ 1, W ∼ crosscaps k := by
    rcases normal_form W hW with h | ⟨g, hg, h⟩ | h
    · exact Or.inl ⟨0, h⟩
    · obtain ⟨g, rfl⟩ : ∃ m, g = m + 1 := ⟨g - 1, by omega⟩
      exact Or.inl ⟨g + 1, h⟩
    · exact Or.inr h
  rcases h with ⟨g, ⟨h⟩⟩ | ⟨k, hk, ⟨h⟩⟩
  · have i := invariant hW (isWord_S g) h
    exact ⟨fun _ => ⟨g, ⟨h⟩, i.1.trans (values_S g).1⟩, fun b => absurd (i.2.mpr (values_S g).2) b⟩
  · have i := invariant hW (isWord_crosscaps hk) h
    exact ⟨fun b => absurd (i.2.mp b) (values.2.2 k hk).2, fun _ => ⟨k, hk, ⟨h⟩, i.1.trans (values.2.2 k hk).1⟩⟩

/-- `abcda⁻¹b⁻¹c⁻¹d⁻¹`. -/
def first : Word ℕ :=
  [(0, true), (1, true), (2, true), (3, true), (0, false), (1, false), (2, false), (3, false)]
/-- `abca⁻¹b⁻¹c⁻¹`. -/
def second : Word ℕ := [(0, true), (1, true), (2, true), (0, false), (1, false), (2, false)]
/-- `abcabc`. -/
def third : Word ℕ := [(0, true), (1, true), (2, true), (0, true), (1, true), (2, true)]

/-- Step 1: there is one class, `χ = -2`, and the surface is `S₂`. -/
theorem step1 : V first = 1 ∧ chi first = -2 ∧ first ∼ handles 2 := by
  have w : IsWord first := by unfold IsWord first; decide
  have v : V first = 1 := by
    -- the equations that the four letters give
    have a := (turn (W := first) (i := 0) (j := 4) rfl rfl).2 (by decide)
    have b := (turn (W := first) (i := 1) (j := 5) rfl rfl).2 (by decide)
    have c := (turn (W := first) (i := 2) (j := 6) rfl rfl).2 (by decide)
    have d := (turn (W := first) (i := 3) (j := 7) rfl rfl).2 (by decide)
    have l : cor first 8 = cor first 0 := cor_len
    refine V_one w.1 fun i hi => ?_
    simp only [Nat.reduceAdd, zero_add] at a b c d
    have h5 := a.1.symm
    have h2 := b.2.trans h5
    have h7 := c.1.symm.trans h2
    have h4 := d.2.trans h7
    have h1 := a.2.trans h4
    have h6 := b.1.symm.trans h1
    have h3 := c.2.trans h6
    have hi : i < 8 := hi
    interval_cases i
    exacts [rfl, h1, h2, h3, h4, h5, h6, h7]
  have x : chi first = -2 := by rw [chi_eq w v (n := 4) rfl]; norm_num
  obtain ⟨g, h, hg⟩ := (determined w).1 (by unfold Both first; decide)
  obtain rfl : g = 2 := by omega
  exact ⟨v, x, h⟩

/-- Step 2: there are two classes, `χ = 0`, and the surface is `S₁`. -/
theorem step2 : V second = 2 ∧ chi second = 0 ∧ second ∼ handles 1 := by
  have w : IsWord second := by unfold IsWord second; decide
  have v : V second = 2 := by
    have a := (turn (W := second) (i := 0) (j := 3) rfl rfl).2 (by decide)
    have b := (turn (W := second) (i := 1) (j := 4) rfl rfl).2 (by decide)
    have c := (turn (W := second) (i := 2) (j := 5) rfl rfl).2 (by decide)
    simp only [Nat.reduceAdd, zero_add] at a b c
    refine V_eq (fun a : Fin 2 => a) (fun a => a.2.trans (by decide)) (fun i hi => ?_) fun x y h => ?_
    · have hi : i < 6 := hi
      interval_cases i
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨0, b.2.trans a.1.symm⟩, ⟨1, a.2.symm⟩, ⟨0, a.1.symm⟩, ⟨1, b.1.symm⟩]
    · have : (x : ℕ) % 2 = y % 2 := labels (W := second) (fun i => i % 2) rfl (by decide)
        (x.2.trans (by decide)) (y.2.trans (by decide)) h
      apply Fin.ext; omega
  have x : chi second = 0 := by rw [chi_eq w v (n := 3) rfl]; norm_num
  obtain ⟨g, h, hg⟩ := (determined w).1 (by unfold Both second; decide)
  obtain rfl : g = 1 := by omega
  exact ⟨v, x, h⟩

/-- Step 3: there are three classes, `χ = 1`, and the surface is `N₁`. -/
theorem step3 : V third = 3 ∧ chi third = 1 ∧ third ∼ crosscaps 1 := by
  have w : IsWord third := by unfold IsWord third; decide
  have v : V third = 3 := by
    have a := (turn (W := third) (i := 0) (j := 3) rfl rfl).1 rfl
    have b := (turn (W := third) (i := 1) (j := 4) rfl rfl).1 rfl
    have c := (turn (W := third) (i := 2) (j := 5) rfl rfl).1 rfl
    refine V_eq (fun a : Fin 3 => a) (fun a => a.2.trans (by decide)) (fun i hi => ?_) fun x y h => ?_
    · have hi : i < 6 := hi
      interval_cases i
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨0, a.1.symm⟩, ⟨1, b.1.symm⟩, ⟨2, c.1.symm⟩]
    · have : (x : ℕ) % 3 = y % 3 := labels (W := third) (fun i => i % 3) rfl (by decide)
        (x.2.trans (by decide)) (y.2.trans (by decide)) h
      apply Fin.ext; omega
  have x : chi third = 1 := by rw [chi_eq w v (n := 3) rfl]; norm_num
  obtain ⟨k, hk, h, e⟩ := (determined w).2 (by unfold Both third; decide)
  obtain rfl : k = 1 := by omega
  exact ⟨v, x, h⟩

/-- x.top.surfaces.recognise.solution. The words `abcda⁻¹b⁻¹c⁻¹d⁻¹`, `abca⁻¹b⁻¹c⁻¹` and `abcabc` give the
surfaces `S₂`, `S₁` and `N₁`, with 1, 2 and 3 classes of corners and the characteristics -2, 0 and 1. -/
theorem recognise : (V first = 1 ∧ chi first = -2 ∧ first ∼ handles 2) ∧
    (V second = 2 ∧ chi second = 0 ∧ second ∼ handles 1) ∧
    (V third = 3 ∧ chi third = 1 ∧ third ∼ crosscaps 1) := ⟨step1, step2, step3⟩

end Arche.Lessons.SurfaceWords.Recognise
