import Arche.Developments.OpenSetsOnly.Claim1

namespace Arche.Lessons.Astra.ClaimsDevTopLimitsContinuityOpenSetsOnly1.Ball
open Arche.Developments.OpenSetsOnly.Claim1

abbrev Plane := ℝ × ℝ
abbrev Distance := Plane → Plane → ℝ

lemma facts {a : Distance} (ha : a ∈ ({d2,d1,dm} : Set Distance)) :
    IsMetric a ∧ (∀ x y, dm x y ≤ a x y) ∧ Controls a d2 ∧ Controls d2 a := by
  refine ⟨?_,?_,controls (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢; tauto)⟩
  · rcases ha with rfl|rfl|rfl
    · exact metric_d2
    · exact metric_d1
    · exact metric_dm
  · rcases ha with rfl|rfl|rfl
    · exact dm_le_d2
    · exact fun x y => (dm_le_d2 x y).trans (d2_le_d1 x y)
    · exact fun _ _ => le_rfl

/-- A boundary point bounds all admissible radii. Every point strictly inside
the supremal ball lies in some admissible ball. -/
theorem certificate (a b : Distance) (ha : a ∈ ({d2,d1,dm} : Set Distance))
    (hb : b ∈ ({d2,d1,dm} : Set Distance)) (p q : Plane) (r : ℝ) (hr : 0 < r) :
    (a q p < r → ∃ s : ℝ, IsGreatest {t | 0 < t ∧ ball b q t ⊆ ball a p r} s) ∧
    (r ≤ a q p → q ∉ ball a p r) := by
  refine ⟨?_,fun h => not_lt.mpr h⟩
  intro inside
  let S := {t : ℝ | 0 < t ∧ ball b q t ⊆ ball a p r}
  obtain ⟨ma,lower,_,toA⟩ := facts ha
  obtain ⟨s,hs,small⟩ := ((facts hb).2.2.1.trans toA) _ (sub_pos.mpr inside)
  have good : s ∈ S := by
    refine ⟨hs,fun x hx => ?_⟩
    exact (ma.triangle x p q).trans_lt (by linarith [small x q hx])
  let y : Plane := (p.1 + r,p.2)
  have out : r ≤ a y p := by
    apply le_trans _ (lower y p)
    exact le_trans (by simp [y,abs_of_pos hr] : r ≤ |y.1 - p.1|) (le_max_left _ _)
  have bd : BddAbove S := by
    refine ⟨b y q,fun t ht => le_of_not_gt fun h => ?_⟩
    exact (not_lt.mpr out) (ht.2 (show y ∈ ball b q t from h))
  refine ⟨sSup S,⟨hs.trans_le (le_csSup bd good),?_⟩,fun _ ht => le_csSup bd ht⟩
  intro x hx
  obtain ⟨t,ht,lt⟩ := exists_lt_of_lt_csSup (show S.Nonempty from ⟨s,good⟩)
    (show b x q < sSup S from hx)
  exact ht.2 lt

end Arche.Lessons.Astra.ClaimsDevTopLimitsContinuityOpenSetsOnly1.Ball
