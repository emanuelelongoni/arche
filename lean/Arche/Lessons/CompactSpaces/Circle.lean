import Mathlib

open Set Filter Topology Metric

namespace Arche.Lessons.CompactSpaces.Circle

open Real
noncomputable section

abbrev Half := Ico (0 : ℝ) 1
abbrev Full := Icc (0 : ℝ) 1

def turn (t : ℝ) : Circle := Circle.exp (2 * π * t)
def wind (t : Half) := turn t
def start : Half := ⟨0, le_rfl, zero_lt_one⟩

private theorem cont : Continuous turn :=
  Circle.exp.continuous.comp (continuous_const.mul continuous_id)

private theorem ends : turn 1 = turn 0 := by simp [turn]

private theorem bij : Function.Bijective wind := by
  have hp : 0 < 2 * π := by positivity
  have rangeAngle (x : Half) : 2 * π * x.val ∈ Ico 0 (2 * π) :=
    ⟨mul_nonneg hp.le x.property.1, by simpa using mul_lt_mul_of_pos_left x.property.2 hp⟩
  constructor
  · intro x y he
    have eq := Circle.exp_injOn_Ico (by simp : 2 * π - 0 ≤ 2 * π)
      (rangeAngle x) (rangeAngle y) he
    exact Subtype.ext (mul_left_cancel₀ hp.ne' eq)
  · intro y
    have hy : y ∈ Circle.exp '' Icc 0 (0 + 2 * π) := by
      rw [Circle.periodic_exp.image_Icc hp]
      exact Circle.exp_surjective y
    obtain ⟨a, ⟨ha, ha'⟩, rfl⟩ := hy
    rw [zero_add] at ha'
    rcases ha'.eq_or_lt with h | h
    · exact ⟨start, by simp [wind, start, turn, h]⟩
    refine ⟨⟨a / (2 * π), div_nonneg ha hp.le, (div_lt_one hp).mpr h⟩, ?_⟩
    change Circle.exp (2 * π * (a / (2 * π))) = _
    rw [mul_div_cancel₀ _ hp.ne']

def seqPt (n : ℕ) : Half := ⟨1 - 1 / ((n : ℝ) + 1), by
  constructor
  · exact sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by simp))
  · exact sub_lt_self _ (by positivity)⟩

def closedWind (x : Full) := turn x
abbrev Glue := Setoid.ker closedWind
def descend : Quotient Glue → Circle :=
  Quotient.lift closedWind (fun _ _ h => h)

private def rep (x : Full) : Half :=
  if h : x.val < 1 then ⟨x.val, x.property.1, h⟩ else start

private theorem rep_eq (x : Full) : wind (rep x) = closedWind x := by
  unfold rep
  split
  · rfl
  · rename_i h
    change turn 0 = turn x.val
    rw [le_antisymm x.property.2 (le_of_not_gt h), ends]

private theorem glue_exact (x y : Full) :
    (Quotient.mk Glue x = Quotient.mk Glue y) ↔
      x = y ∨ (x.val = 0 ∧ y.val = 1) ∨ (x.val = 1 ∧ y.val = 0) := by
  constructor
  · intro h
    have eq : closedWind x = closedWind y := Quotient.exact h
    have e := congrArg Subtype.val (bij.1 ((rep_eq x).trans (eq.trans (rep_eq y).symm)))
    rw [Subtype.ext_iff]
    unfold rep start at e
    split at e <;> split at e <;> simp only at e <;>
      have hx := x.property.2 <;> have hy := y.property.2 <;> grind
  · intro h
    apply Quotient.sound
    change turn x.val = turn y.val
    rcases h with rfl | ⟨h, k⟩ | ⟨h, k⟩
    · rfl
    · rw [h, k, ends]
    · rw [h, k, ends]

/-- top.compact.eg-circle -/
theorem winding :
    Continuous wind ∧ Function.Bijective wind ∧
    ¬ Continuous (Equiv.ofBijective wind bij).symm ∧ ¬ CompactSpace Half ∧
    (∀ φ : ℕ → ℕ, StrictMono φ → ∀ x, ¬ Tendsto (seqPt ∘ φ) atTop (𝓝 x)) ∧
    (∀ x y : Full, Quotient.mk Glue x = Quotient.mk Glue y ↔
      x = y ∨ (x.val = 0 ∧ y.val = 1) ∨ (x.val = 1 ∧ y.val = 0)) ∧
    CompactSpace (Quotient Glue) ∧ ∃ e : Quotient Glue ≃ₜ Circle, ⇑e = descend := by
  have hc : Continuous wind := cont.comp continuous_subtypeVal
  have lim : Tendsto (fun n => (seqPt n).val) atTop (𝓝 1) := by
    simpa [seqPt] using (tendsto_const_nhds (x := (1 : ℝ)) |>.sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  have loop : Tendsto (wind ∘ seqPt) atTop (𝓝 (wind start)) := by
    change Tendsto _ _ (𝓝 (turn 0))
    rw [← ends]
    exact (cont.tendsto 1).comp lim
  let e := Equiv.ofBijective wind bij
  have tear : ¬ Continuous e.symm := by
    intro hi
    have ht : Tendsto seqPt atTop (𝓝 start) := by
      change Tendsto (e ∘ seqPt) atTop (𝓝 (e start)) at loop
      simpa [Function.comp_def] using (hi.tendsto _).comp loop
    exact one_ne_zero (tendsto_nhds_unique lim (continuous_subtypeVal.continuousAt.tendsto.comp ht))
  have nc : ¬ CompactSpace Half := fun _ =>
    tear (Continuous.homeoOfEquivCompactToT2 (f := e) hc).symm.continuous
  have no (φ : ℕ → ℕ) (hm : StrictMono φ) (x : Half) (ht : Tendsto (seqPt ∘ φ) atTop (𝓝 x)) :
      False := by
    have eq : x.val = 1 := tendsto_nhds_unique ((continuous_subtypeVal.tendsto x).comp ht)
      (lim.comp hm.tendsto_atTop)
    exact x.property.2.ne eq
  have dc : Continuous descend :=
    (show Continuous closedWind from cont.comp continuous_subtypeVal).quotient_lift _
  have db : Function.Bijective descend := by
    constructor
    · intro a b
      induction a using Quotient.inductionOn with
      | _ x =>
        induction b using Quotient.inductionOn with
        | _ y => exact fun h => Quotient.sound h
    · intro y
      obtain ⟨x, hx⟩ := bij.2 y
      exact ⟨Quotient.mk Glue ⟨x.val, x.property.1, x.property.2.le⟩, hx⟩
  exact ⟨hc, bij, tear, nc, no, glue_exact, inferInstance,
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective descend db) dc, rfl⟩

end


end Arche.Lessons.CompactSpaces.Circle
