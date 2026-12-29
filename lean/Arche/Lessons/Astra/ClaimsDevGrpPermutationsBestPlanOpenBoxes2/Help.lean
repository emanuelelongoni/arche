import Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes2.Shared

/-! The first two lines use only the completed order of fresh openings.
A stopping rule is also needed to recover the turns from that order. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes2.Help

open Shared Finset

def labels (r : Arr 4) : List ℕ := List.ofFn (fun i => (r i).val + 1)

def rows : Finset (List ℕ) := [1, 2, 3, 4].permutations'.toFinset

lemma labels_inj : Function.Injective labels := by
  intro r t e
  apply Equiv.ext
  intro i
  exact Fin.ext (Nat.add_right_cancel (congrFun (List.ofFn_injective e) i))

/-- All 24 rows occur exactly once for each causal order, including
the fixed continuation used to finish writing the row after a loss. -/
lemma all_rows (P : Plan 4) : univ.image (labels ∘ row P) = rows := by
  apply eq_of_subset_of_card_le
  · intro l hl
    obtain ⟨s, _, rfl⟩ := mem_image.mp hl
    apply List.mem_toFinset.mpr
    apply List.mem_permutations'.mpr
    exact (row P s).ofFn_comp_perm (fun i => i.val + 1)
  · rw [card_image_of_injective _ (labels_inj.comp (bij P).1), card_univ, Fintype.card_perm,
      Fintype.card_fin]
    decide

inductive Rule where
  | help
  | stop
  deriving DecidableEq

abbrev Turn := ℕ × List ℕ

/-- The suffix consists precisely of the invisible numbers. Its minimum
is the player. A failed turn returns false at once, irrespective of how
the remaining boxes are opened for the record. -/
def play (rule : Rule) : List ℕ → List Turn × Bool
  | [] => ([], true)
  | [x] => ([(x, [x])], true)
  | x :: y :: xs =>
    let p := ((x :: y :: xs).min?).getD 0
    if rule = .stop ∧ x = p then
      let g := play rule (y :: xs)
      ((p, [x]) :: g.1, g.2)
    else if x = p ∨ y = p then
      let g := play rule xs
      ((p, [x, y]) :: g.1, g.2)
    else ([(p, [x, y])], false)

def wins (rule : Rule) (P : Plan 4) :=
  #(univ.filter fun s => (play rule (labels (row P s))).2)

lemma transfer (rule : Rule) (P : Plan 4) :
    wins rule P = #(rows.filter fun l => (play rule l).2) := by
  rw [← all_rows P, filter_image, card_image_of_injective _ (labels_inj.comp (bij P).1)]
  rfl

/-- Both policies can use the same increasing order of boxes. -/
def straight : Plan 4 := ⟨fun _ => Equiv.refl _, fun _ _ _ _ => rfl⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
theorem with_help :
    (∀ P : Plan 4, Function.Injective (row P) ∧ Function.Bijective (row P)) ∧
    Fintype.card (Arr 4) = 24 ∧ rows.card = 24 ∧
    labels (row straight 1) = [1, 2, 3, 4] ∧
    play .stop [1, 2, 3, 4] = ([(1, [1]), (2, [2]), (3, [3]), (4, [4])], true) ∧
    play .help [1, 2, 3, 4] = ([(1, [1, 2]), (3, [3, 4])], true) ∧
    (play .help [1, 3, 4, 2]).2 = true ∧ (play .stop [1, 3, 4, 2]).2 = false ∧
    (play .help [3, 4, 1, 2]).2 = false ∧ (play .stop [3, 4, 1, 2]).2 = false ∧
    ∀ P : Plan 4, wins .help P = 12 ∧ wins .stop P = 10 := by
  refine ⟨fun P => ⟨(bij P).1, bij P⟩, ?_, by decide, rfl, by decide, by decide,
    by decide, by decide, by decide, by decide, fun P => ?_⟩
  · rw [Fintype.card_perm, Fintype.card_fin]
    decide
  · rw [transfer, transfer]
    decide

end Arche.Lessons.Astra.ClaimsDevGrpPermutationsBestPlanOpenBoxes2.Help
