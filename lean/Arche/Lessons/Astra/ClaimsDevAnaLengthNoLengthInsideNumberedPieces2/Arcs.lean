import Mathlib

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaLengthNoLengthInsideNumberedPieces2.Arcs

abbrev T := AddCircle (1:ℝ)
def lift (x : ℝ) : T := x
def band (i : Fin 1000) := Ico ((i:ℝ)/1000) (((i:ℝ)+1)/1000)
def arc (i : Fin 1000) := lift '' band i

private lemma sub (i : Fin 1000) : band i ⊆ Ico (0:ℝ) (0+1) := by
  have h : (i:ℝ) + 1 ≤ 1000 := by exact_mod_cast (show i.val + 1 ≤ 1000 from i.isLt)
  exact Ico_subset_Ico (by positivity) (by linarith)

private lemma measurable (i : Fin 1000) : MeasurableSet (arc i) := by
  let r := fun x : T => ((AddCircle.measurableEquivIco 1 0 x).val)
  have mr : Measurable r := measurable_subtypeVal.comp (AddCircle.measurableEquivIco 1 0).measurable
  have eq : arc i = r ⁻¹' band i := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      change (AddCircle.equivIco 1 0 (y : T)).val ∈ band i
      rw [AddCircle.equivIco_coe_eq (sub i hy)]
      exact hy
    · intro h
      exact ⟨r x,h,AddCircle.coe_equivIco⟩
  rw [eq]
  exact mr measurableSet_Ico

private lemma size (i : Fin 1000) : volume (arc i) = 1/1000 := by
  have mp := AddCircle.measurePreserving_mk 1 0
  have ae : Ioc (0:ℝ) (0+1) =ᵐ[volume] Ico 0 (0+1) := Ioc_ae_eq_Icc.trans Ico_ae_eq_Icc.symm
  have eq : lift ⁻¹' arc i ∩ Ico 0 (0+1) = band i := by
    ext x
    constructor
    · rintro ⟨⟨y,hy,ey⟩,hx⟩
      exact (AddCircle.injOn_coe_Ico 1 0 (sub i hy) hx ey) ▸ hy
    · exact fun h => ⟨⟨x,h,rfl⟩,sub i h⟩
  rw [← mp.map_eq, Measure.map_apply mp.measurable (measurable i),
    Measure.restrict_congr_set ae, Measure.restrict_apply (mp.measurable (measurable i))]
  change volume (lift ⁻¹' arc i ∩ Ico 0 (0+1)) = _
  rw [eq, band, Real.volume_Ico, show ((i:ℝ)+1)/1000 - i/1000 = 1/1000 by ring]
  rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

private lemma turn (i : Fin 1000) :
    arc i = (fun x : T => x + lift ((i:ℝ)/1000)) '' arc 0 := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    refine ⟨lift (y-i/1000),⟨y-i/1000,?_,rfl⟩,?_⟩
    · simp only [band, mem_Ico, Fin.val_zero, Nat.cast_zero] at hy ⊢
      constructor <;> linarith
    · dsimp [lift]
      rw [sub_add_cancel]
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    refine ⟨y+i/1000,?_,AddCircle.coe_add 1 _ _⟩
    simp only [band, mem_Ico, Fin.val_zero, Nat.cast_zero] at hy ⊢
    constructor <;> linarith

theorem certificate :
    (∀ i : Fin 1000, MeasurableSet (arc i) ∧ volume (arc i) = 1/1000 ∧
      arc i = (fun x : T => x + lift ((i:ℝ)/1000)) '' arc 0) ∧
    Pairwise (fun i j => Disjoint (arc i) (arc j)) ∧
    (⋃ i, arc i) = univ ∧
    (∀ c : ℝ≥0∞, (∑' _ : ℕ, c) = 0 ∨ (∑' _ : ℕ, c) = ∞) := by
  refine ⟨fun i => ⟨measurable i, size i, turn i⟩, ?_, ?_, ?_⟩
  · intro i j ne
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    have eq := AddCircle.injOn_coe_Ico 1 0 (sub j hy) (sub i hx) e
    simp only [band,mem_Ico] at hx hy
    rcases lt_or_gt_of_ne ne with h|h
    · have h' : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i.val+1 ≤ j.val from h)
      linarith
    · have h' : (j:ℝ)+1 ≤ i := by exact_mod_cast (show j.val+1 ≤ i.val from h)
      linarith
  · apply eq_univ_of_forall
    intro x
    let y := (AddCircle.equivIco 1 0 x).val
    have hy : y ∈ Ico 0 (0+1) := (AddCircle.equivIco 1 0 x).property
    have p : 0 ≤ 1000*y := by linarith [hy.1]
    have h : ⌊1000*y⌋₊ < 1000 := (Nat.floor_lt p).mpr (by push_cast; linarith [hy.2])
    refine mem_iUnion.mpr ⟨⟨_,h⟩, y, ?_, AddCircle.coe_equivIco⟩
    simp only [band, mem_Ico]
    constructor <;> linarith [Nat.floor_le p, Nat.lt_floor_add_one (1000*y)]
  · intro c
    by_cases h : c = 0
    · left; simp [h]
    exact Or.inr (ENNReal.tsum_const_eq_top_of_ne_zero h)

end Arche.Lessons.Astra.ClaimsDevAnaLengthNoLengthInsideNumberedPieces2.Arcs
