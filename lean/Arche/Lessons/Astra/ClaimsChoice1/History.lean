import Mathlib
namespace Arche.Lessons.Astra.ClaimsChoice1.History
open MeasureTheory Set Real Filter Topology
noncomputable section

abbrev Story := ℝ → Bool
abbrev Past (t : ℝ) := Iio t → Bool
def past (h : Story) (t : ℝ) : Past t := fun s => h s
def Bad (B : ∀ t, Past t → Story) (h : Story) :=
  {s | ∀ t > s, ∃ r ∈ Ico s t, B s (past h s) r ≠ h r}

theorem future : ∃ B : ∀ t, Past t → Story,
    (∀ t p, past (B t p) t = p) ∧ ∀ h, (Bad B h).Countable := by
  obtain ⟨o,w⟩ := exists_wellFoundedLT Story
  have wf : WellFounded (fun a b : Story => o.lt a b) := w
  have first (t : ℝ) (p : Past t) : ∃ b : Story, past b t = p ∧
      ∀ c : Story, past c t = p → ¬ o.lt c b := by
    let c : Story := fun r => if h : r < t then p ⟨r,h⟩ else false
    have hc : past c t = p := by funext r; exact dite_eq_left r.property
    exact wf.has_min {b | past b t = p} ⟨c,hc⟩
  choose B hb least using first
  refine ⟨B,hb,fun h => ?_⟩
  let F (t : ℝ) := B t (past h t)
  have match' (t r : ℝ) (l : r < t) : F t r = h r :=
    congrFun (hb t (past h t)) ⟨r,l⟩
  have inc (s) (bs : s ∈ Bad B h) (t) (lt : s < t) : o.lt (F s) (F t) := by
    obtain ⟨r,hr,e⟩ := bs t lt
    refine @lt_of_le_of_ne Story o.toPartialOrder _ _ (@le_of_not_gt Story o _ _ (least s (past h s) (F t) ?_)) ?_
    · exact funext fun u => match' t u (lt_trans u.2 lt)
    · intro he
      exact e ((congrFun he r).trans (match' t r hr.2))
  have gap (s : Bad B h) : ∃ q : ℚ, (s:ℝ) < q ∧
      ∀ t ∈ Bad B h, (s:ℝ) < t → (q:ℝ) < t := by
    by_cases e : ∃ t ∈ Bad B h, (s:ℝ) < t
    · obtain ⟨a,ha,mi⟩ := wf.has_min (F '' {t ∈ Bad B h | (s:ℝ) < t})
        (Set.Nonempty.image F e)
      obtain ⟨u,⟨bu,su⟩,rfl⟩ := ha
      obtain ⟨q,sq,qu⟩ := exists_rat_btwn su
      exact ⟨q,sq,fun t bt st => qu.trans_le (le_of_not_gt fun tu =>
        mi (F t) ⟨t,⟨bt,st⟩,rfl⟩ (inc t bt u tu))⟩
    · obtain ⟨q,sq⟩ := exists_rat_gt (s:ℝ)
      exact ⟨q,sq,fun t bt st => (e ⟨t,bt,st⟩).elim⟩
  choose q left right using gap
  apply Set.countable_coe_iff.mp
  apply Function.Injective.countable (f := q)
  intro s t e
  apply Subtype.ext
  rcases lt_trichotomy (s:ℝ) (t:ℝ) with l|l|l
  · exact ((left t).not_ge (e ▸ (right s t t.2 l).le)).elim
  · exact l
  · exact ((left s).not_ge (e.symm ▸ (right t s s.2 l).le)).elim

theorem now : ∃ g : ∀ t, Past t → Bool, ∀ h : Story,
    {t | g t (past h t) ≠ h t}.Countable := by
  obtain ⟨B,_,good⟩ := future
  refine ⟨fun t p => B t p t,fun h => Set.Countable.mono ?_ (good h)⟩
  intro t e s ts
  exact ⟨t,⟨le_rfl,ts⟩,e⟩

end
end Arche.Lessons.Astra.ClaimsChoice1.History
