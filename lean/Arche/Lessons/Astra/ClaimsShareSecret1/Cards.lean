import Arche.Lessons.Astra.ClaimsShareSecret1.CardsPlane
import Mathlib.Basic.Real.Basic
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
    rw [h _ ((move_mem i x).mpr hx)]
    exact ((shift i).trans p).symm_apply_apply x
  · intro h x hx
    have he := h ((shift i).symm x) ((move_mem i _).mp (by simpa))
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
    have hu0 : u.trans u.symm = idP := Equiv.ext fun x => u.symm_apply_apply x
    exact (CardsPlane.rename v u u.symm h).trans (congrArg announcement hu0)
  · intro h
    have e := CardsPlane.rename (v.trans u.symm) idP u h
    have key : (v.trans u.symm).trans u = v := Equiv.ext fun x => u.apply_symm_apply (v x)
    rw [key] at e
    exact e
private theorem uniform_hits (i : Card) (p r : Layout) (h : onLine p i ∈ announcement r) :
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
  simp only [reports,mem_filter]
  exact and_congr (normal_mem i w z) (normal_report i w z)

lemma own_line {p z : Layout} {i : Card} (hz : z ∈ completions i p) :
    onLine z i = onLine p i := by
  rw [onLine,onLine]
  apply Finset.map_congr rfl
  exact (mem_filter.mp hz).2

/-- A rule for placing the hand on a line. Only the three specified positions of
the layout are used. The rule can be chosen separately for each hand. -/
structure Rule where
  index : Hand → Card
  layout : Hand → Layout
  valid : ∀ s, s.card = 3 → onLine (layout s) (index s) = s

theorem rule_exists : Nonempty Rule := by
  classical
  have h (s : Hand) : ∃ p : Layout, s.card = 3 → onLine p 0 = s := by
    by_cases hs : s.card = 3
    · obtain ⟨p,hp⟩ := Equiv.Perm.exists_map_finset_eq (line 0) s ((line_size _).trans hs.symm)
      exact ⟨p,fun _ => hp⟩
    · exact ⟨idP,fun h' => (hs h').elim⟩
  choose p hp using h
  exact ⟨fun _ => 0,p,hp⟩

/-- Count outcomes for a given hand under Clara's observation. A common
deal probability and the common reciprocal completion count cancel. -/
def ways (R : Rule) (c : Card) (L : Plane) (s : Hand) : ℕ :=
  if s.card = 3 ∧ c ∉ s then (reports (R.index s) (R.layout s) L).card else 0

private theorem ways_eq (R : Rule) (c : Card) (p : Layout) (s : Hand) :
    ways R c (announcement p) s = if s ∈ options (announcement p) c then hits else 0 := by
  by_cases hs : s ∈ options (announcement p) c
  · obtain ⟨h,hc⟩ := mem_filter.mp hs
    obtain ⟨i,hi⟩ := (announced _ _).mp h
    have h3 : s.card = 3 := hi ▸ size p i
    rw [ways,ite_eq_left ⟨h3,hc⟩,ite_eq_left hs]
    apply uniform_hits
    rwa [R.valid s h3]
  · rw [ite_eq_right hs,ways]
    split
    · rename_i h
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro z hz
      obtain ⟨hc,he⟩ := mem_filter.mp hz
      apply hs
      refine mem_filter.mpr ⟨?_,h.2⟩
      rw [← he]
      exact (announced _ _).mpr ⟨_, (own_line hc).trans (R.valid _ h.1)⟩
    · rfl
