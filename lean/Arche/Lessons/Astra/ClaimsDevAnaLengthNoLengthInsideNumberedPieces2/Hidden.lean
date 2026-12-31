import Mathlib

open Set MeasureTheory
open scoped ENNReal Pointwise
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaLengthNoLengthInsideNumberedPieces2.Hidden

abbrev T := AddCircle (1 : ℝ)
abbrev Q := ↥(Ico (0 : ℚ) 1)
def turn (q : Q) : T := ((q.val : ℝ) : T)
def copy (V : Set T) (q : Q) := turn q +ᵥ V

lemma inj : Function.Injective turn := by
  have mem (q : Q) : (q.val : ℝ) ∈ Ico (0:ℝ) (0+1) := by
    rw [zero_add]
    exact ⟨by exact_mod_cast q.property.1, by exact_mod_cast q.property.2⟩
  intro q p h
  exact Subtype.ext (Rat.cast_injective ((AddCircle.injOn_coe_Ico (1:ℝ) 0) (mem q) (mem p) h))

theorem certificate (V : Set T)
    (h : ∀ x : T, ∃! v, v ∈ V ∧ ∃ q : Q, x = turn q + v) :
    Pairwise (fun q p => Disjoint (copy V q) (copy V p)) ∧
    (∀ q, volume (copy V q) = volume V) ∧
    (⋃ q, copy V q) = univ ∧
    volume (⋃ q, copy V q) = 1 ∧
    0 < volume V ∧ (∑' q, volume (copy V q)) = ∞ ∧
    volume (⋃ q, copy V q) < ∑' q, volume (copy V q) := by
  have disj : Pairwise (fun q p => Disjoint (copy V q) (copy V p)) := by
    intro q p ne
    rw [disjoint_left]
    rintro x ⟨v,hv,ev⟩ ⟨w,hw,ew⟩
    change turn q + v = x at ev
    change turn p + w = x at ew
    have same : v = w := (h x).unique ⟨hv,q,ev.symm⟩ ⟨hw,p,ew.symm⟩
    subst w
    exact ne (inj (add_right_cancel (ev.trans ew.symm)))
  have eq (q : Q) : volume (copy V q) = volume V := by rw [copy,measure_vadd]
  have cover : (⋃ q, copy V q) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨v,hv,q,ex⟩ := (h x).exists
    exact mem_iUnion.mpr ⟨q,v,hv,ex.symm⟩
  have unit : volume (⋃ q, copy V q) = 1 := by rw [cover,AddCircle.measure_univ]; simp
  have pos : 0 < volume V := by
    by_contra! le
    have z := measure_iUnion_null (μ := volume) (s := copy V) (fun q => (eq q).trans (nonpos_iff_eq_zero.mp le))
    exact one_ne_zero (unit.symm.trans z)
  have : Infinite Q := (Set.Ico_infinite (show (0:ℚ) < 1 by norm_num)).to_subtype
  have sum : (∑' q, volume (copy V q)) = ∞ := by
    simp only [eq, ENNReal.tsum_const_eq_top_of_ne_zero pos.ne']
  exact ⟨disj,eq,cover,unit,pos,sum,by rw [unit,sum]; exact ENNReal.one_lt_top⟩

end Arche.Lessons.Astra.ClaimsDevAnaLengthNoLengthInsideNumberedPieces2.Hidden
