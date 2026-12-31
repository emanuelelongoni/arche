import Mathlib

open Set MeasureTheory
open scoped ENNReal

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureFubiniTwoWaysToSlice1.Points

abbrev Plane := ℝ × ℝ
abbrev Grid := ℤ × ℤ

def Q : Set Plane := Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1
def grid (z : Grid) : Plane := (z.1,z.2)
def points (E : Set Plane) (v : Plane) := {z | grid z - v ∈ E}
def number (E : Set Plane) (v : Plane) := Measure.count (points E v)

lemma mem_points (E : Set Plane) (v : Plane) (z : Grid) :
    z ∈ points E v ↔ ∃ x ∈ E, x + v = grid z := by
  constructor
  · intro h
    exact ⟨_,h,sub_add_cancel _ _⟩
  · rintro ⟨x,hx,e⟩
    change grid z - v ∈ E
    rwa [← e,add_sub_cancel_right]

def window (E : Set Plane) (z : Grid) : Set Plane :=
  (fun v => grid z - v) ⁻¹' E

def cell (E : Set Plane) (z : Grid) : Set Plane := E ∩ window Q z

lemma whereCell (E : Set Plane) (x : Plane) (z : Grid) :
    x ∈ cell E z ↔ x ∈ E ∧ (⌈x.1⌉,⌈x.2⌉) = z := by
  rcases z with ⟨i,j⟩
  simp only [cell,window,Q,grid,mem_inter_iff,mem_preimage,mem_prod,Prod.fst_sub,Prod.snd_sub,
    mem_Ico,Prod.mk.injEq,Int.ceil_eq_iff]
  constructor
  · rintro ⟨h,⟨a,b⟩,c,d⟩
    exact ⟨h,⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  · rintro ⟨h,⟨a,b⟩,c,d⟩
    exact ⟨h,⟨by linarith,by linarith⟩,by linarith,by linarith⟩

lemma mq : MeasurableSet Q := measurableSet_Ico.prod measurableSet_Ico

lemma wm {E : Set Plane} (h : MeasurableSet E) (z : Grid) :
    MeasurableSet (window E z) := h.preimage (by fun_prop)

lemma split {E : Set Plane} (h : MeasurableSet E) : volume E = ∑' z, volume (cell E z) := by
  have hd : Pairwise (Function.onFun Disjoint (cell E)) := by
    intro i j ne
    refine disjoint_left.mpr fun x hi hj => ne ?_
    exact ((whereCell E x i).mp hi).2.symm.trans ((whereCell E x j).mp hj).2
  have e : (⋃ z, cell E z) = E := by
    ext x
    simp [whereCell]
  rw [← measure_iUnion hd (fun i => h.inter (wm mq i)),e]

lemma size {E : Set Plane} (h : MeasurableSet E) (z : Grid) :
    volume (window E z ∩ Q) = volume (cell E z) := by
  have eq : (fun v => grid z - v) ⁻¹' (cell E z) = window E z ∩ Q := by
    ext v
    simp [window,cell]
  rw [← eq]
  exact (volume.measurePreserving_sub_left (grid z)).measure_preimage
    (h.inter (wm mq z)).nullMeasurableSet

lemma count (E : Set Plane) (v : Plane) :
    number E v = ∑' z, (window E z).indicator (1 : Plane → ℝ≥0∞) v := by
  have m : MeasurableSet (points E v) := (to_countable _).measurableSet
  rw [number,← lintegral_indicator_one m,lintegral_count]
  exact tsum_congr fun _ => rfl

theorem area {E : Set Plane} (h : MeasurableSet E) :
    (∫⁻ v in Q, number E v) = volume E := by
  simp_rw [count]
  rw [lintegral_tsum (f := fun z => (window E z).indicator (1 : Plane → ℝ≥0∞))
    (fun i => (measurable_one.indicator (wm h i)).aemeasurable),split h]
  refine tsum_congr fun z => ?_
  rw [lintegral_indicator_one (wm h z),Measure.restrict_apply (wm h z),size h]

lemma unit : volume Q = 1 := by
  change (volume.prod volume) (Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1) = 1
  rw [Measure.prod_prod,Real.volume_Ico]
  norm_num

theorem certificate (E : Set Plane) (h : MeasurableSet E) :
    (∫⁻ v in Q, number E v) = volume E ∧
    (1 < volume E → ∃ x ∈ E, ∃ y ∈ E, x ≠ y ∧ ∃ z : Grid, x - y = grid z) := by
  refine ⟨area h,?_⟩
  intro he
  by_contra bad
  have sub (v : Plane) : (points E v).Subsingleton := by
    intro a ha b hb
    by_contra ne
    have e : grid a - v ≠ grid b - v := by
      intro g
      have p : grid a = grid b := sub_left_injective g
      apply ne
      ext <;> simp [grid] at p <;> tauto
    apply bad
    refine ⟨grid a - v,ha,grid b - v,hb,e,a-b,?_⟩
    rw [sub_sub_sub_cancel_right]
    ext <;> simp [grid]
  have bound (v : Plane) : number E v ≤ 1 := by
    rw [number,Measure.count_apply (to_countable _).measurableSet]
    simpa using ENat.toENNReal_le.mpr (encard_le_one_iff_subsingleton.mpr (sub v))
  apply he.not_ge
  rw [← area h]
  exact (lintegral_mono bound).trans (by simp [unit])

end Arche.Lessons.Astra.ClaimsDevAnaMeasureFubiniTwoWaysToSlice1.Points
end
