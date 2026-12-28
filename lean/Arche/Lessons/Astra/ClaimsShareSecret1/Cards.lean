import Arche.Lessons.Astra.ClaimsShareSecret1.CardsPlane
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Count equiprobable outcomes of the two public statements. A deal is specified
by Anna's hand and Clara's card, leaving Ben the complement. -/
namespace Arche.Lessons.Astra.ClaimsShareSecret1.Cards
open Finset CardsPlane

/-- Fixing a line and its three labels leaves all permutations of the four
remaining labels as equally likely completions. -/
def completions (i : Card) (p : Layout) : Finset Layout :=
  univ.filter fun z => ∀ x ∈ line i, z x = p x

def reports (i : Card) (p : Layout) (L : Plane) :=
  (completions i p).filter fun z => announcement z = L

private def idP : Layout := Equiv.refl _
private def total := (completions 0 idP).card
private def hits := (reports 0 idP (announcement idP)).card

private def normal (i : Card) (p : Layout) : Layout ≃ Layout where
  toFun z := ((shift i).trans z).trans ((shift i).trans p).symm
  invFun z := ((shift i).symm.trans z).trans ((shift i).trans p)
  left_inv := by intro z; ext x; simp
  right_inv := by intro z; ext x; simp

private lemma normal_mem (i : Card) (p z : Layout) :
    z ∈ completions i p ↔ normal i p z ∈ completions 0 idP := by
  simp only [completions, mem_filter, mem_univ, true_and]
  constructor
  · intro h x hx
    change ((shift i).trans p).symm (z (shift i x)) = x
    rw [h _ ((move_mem _ _).mp hx)]
    exact ((shift i).trans p).symm_apply_apply x
  · intro h x hx
    have he := h ((shift i).symm x) ((move_mem _ _).mp (by simpa))
    change ((shift i).trans p).symm (z (shift i ((shift i).symm x))) = (shift i).symm x at he
    simpa using congrArg ((shift i).trans p) he

private theorem uniform_total (i : Card) (p : Layout) : (completions i p).card = total :=
  card_equiv (normal i p) (normal_mem i p)

private lemma normal_report (i : Card) (p z : Layout) :
    announcement z = announcement p ↔ announcement (normal i p z) = announcement idP := by
  let u := (shift i).trans p
  let v := (shift i).trans z
  have hu : announcement u = announcement p := (shift_sym i).announce p
  have hv : announcement v = announcement z := (shift_sym i).announce z
  rw [←hu,←hv]
  change announcement v = announcement u ↔ announcement (v.trans u.symm) = announcement idP
  constructor
  · intro h
    simpa [idP] using CardsPlane.rename v u u.symm h
  · intro h
    simpa [idP] using CardsPlane.rename _ _ u h

private lemma uniform_hits (i : Card) (p r : Layout) (h : onLine p i ∈ announcement r) :
    (reports i p (announcement r)).card = hits := by
  obtain ⟨w,hw,he⟩ := compatible p r i h
  have eq : completions i p = completions i w := by
    ext z
    simp only [completions,mem_filter,mem_univ,true_and]
    exact forall_congr' fun x => forall_congr' fun hx => by rw [hw x hx]
  unfold reports
  rw [eq,← he]
  apply card_equiv (normal i w)
  intro z
  exact mem_filter.trans ((and_congr (normal_mem i w z) (normal_report i w z)).trans
    mem_filter.symm)
