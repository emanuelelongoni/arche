import Arche.Lessons.LebesgueMeasure.Staircase
import Arche.Lessons.LebesgueMeasure.Monotone

open MeasureTheory Set Filter Topology
open scoped NNReal
open Arche.Lessons.LebesgueMeasure Staircase
namespace Arche.Lessons.Astra.ClaimsDevAnaLebesgueAbsolutelyContinuousClimbWithoutSlope1.Growth

theorem cantor :
    ContinuousOn stair (Icc 0 1) ∧ MonotoneOn stair (Icc 0 1) ∧
    stair 0 = 0 ∧ stair 1 = 1 ∧ ∀ᵐ x, HasDerivAt stair 0 x := by
  obtain ⟨c,m,_,a,b,_,d,_⟩ := witness
  exact ⟨c,m,a,b,d⟩

theorem absolute :
    ¬ AbsolutelyContinuousOnInterval stair 0 1 ∧
    ∀ (a b : ℝ) (f : ℝ → ℝ) (K : ℝ≥0), LipschitzOnWith K f (Icc a b) →
      a ≤ b → AbsolutelyContinuousOnInterval f a b := by
  obtain ⟨_,_,_,a,b,_,_,d⟩ := witness
  constructor
  · intro h
    have := h.integral_deriv_eq_sub
    rw [a,b,d] at this
    norm_num at this
  · intro a b f K h hab
    rw [← uIcc_of_le hab] at h
    exact h.absolutelyContinuousOnInterval

theorem two_suns {a b c C : ℝ} {f : ℝ → ℝ} (hc : ContinuousOn f (Icc a b))
    (hm : MonotoneOn f (Icc a b)) (_h : 0 < c) (lt : c < C) :
    volume {x ∈ Ioo a b | Monotone.FlatL f c x ∧ Monotone.SteepR f C x} = 0 := by
  rcases le_or_gt a b with hab|hab
  · have h := Monotone.derivativeExists hab hc hm
    rw [ae_restrict_iff' measurableSet_Ioo] at h
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [h] with x hx
    rintro ⟨hi,hl,hr⟩
    obtain ⟨d,hd⟩ := hx hi
    have sl := hasDerivAt_iff_tendsto_slope.mp hd
    rcases lt_or_ge d C with l|l
    · have r := sl.mono_left (nhdsGT_le_nhdsNE x)
      obtain ⟨y,hy,hxy,he⟩ := (hr.and_eventually (eventually_mem_nhdsWithin.and
        (r.eventually (gt_mem_nhds l)))).exists
      change x < y at hxy
      rw [slope_def_field,div_lt_iff₀ (sub_pos.mpr hxy)] at he
      exact hy.not_ge he.le
    · have r := sl.mono_left (nhdsLT_le_nhdsNE x)
      obtain ⟨y,hy,hxy,he⟩ := (hl.and_eventually (eventually_mem_nhdsWithin.and
        (r.eventually (lt_mem_nhds (lt.trans_le l))))).exists
      change y < x at hxy
      rw [slope_comm,slope_def_field,lt_div_iff₀ (sub_pos.mpr hxy)] at he
      exact hy.not_ge he.le
  · simp [Ioo_eq_empty_of_le hab.le]

theorem memory {f : ℝ → ℝ} {C : ℝ} (hc : ContinuousOn f (Icc 0 1))
    (hm : MonotoneOn f (Icc 0 1)) (h0 : f 0 = 0) (h1 : f 1 = 1) (hC : 0 < C) :
    volume {x ∈ Ioo (0:ℝ) 1 | ∃ y ∈ Ioc x 1, f y - f x > C*(y-x)} ≤
      ENNReal.ofReal (1/C) := by
  classical
  obtain ⟨K,hK,dis,un,h⟩ := RisingSun.risingSun (g := fun x => f x - C*x) (hc.sub (by fun_prop))
  have : Countable K := hK
  choose l r hr using fun k : K => h k k.property
  have ml (k : K) : l k ∈ Icc (0:ℝ) 1 := by
    obtain ⟨_,a,b,c,_⟩ := hr k
    exact ⟨a,c.le.trans b⟩
  have mr (k : K) : r k ∈ Icc (0:ℝ) 1 := by
    obtain ⟨_,a,b,c,_⟩ := hr k
    exact ⟨a.trans c.le,b⟩
  let V := fun k => Ioo (f (l k)) (f (r k))
  have dv : Pairwise (Function.onFun Disjoint V) := by
    intro i j ne
    have dij : Disjoint (i : Set ℝ) (j : Set ℝ) :=
      dis i.property j.property (fun e => ne (Subtype.ext e))
    rw [(hr i).1,(hr j).1,Ioo_disjoint_Ioo] at dij
    rw [Function.onFun,disjoint_left]
    rintro t ⟨a,b⟩ ⟨c,d⟩
    have lr : r i ≤ l j ∨ r j ≤ l i := by
      have hri := (hr i).2.2.2.1
      have hrj := (hr j).2.2.2.1
      grind
    rcases lr with h|h
    · exact b.not_ge ((hm (mr i) (ml j) h).trans c.le)
    · exact d.not_ge ((hm (mr j) (ml i) h).trans a.le)
  calc
    _ ≤ volume (⋃ k : K, (k : Set ℝ)) := by
      apply measure_mono
      rintro x ⟨hx,y,hy,he⟩
      have hx' : x ∈ ⋃₀ K := by rw [un]; exact ⟨hx,y,hy,by linarith⟩
      obtain ⟨S,hS,hxS⟩ := hx'
      exact mem_iUnion.mpr ⟨⟨S,hS⟩,hxS⟩
    _ ≤ ∑' k : K, volume (k : Set ℝ) := measure_iUnion_le _
    _ ≤ ∑' k : K, ENNReal.ofReal C⁻¹ * volume (V k) := by
      apply tsum_le_tsum
      intro k
      obtain ⟨e,_,_,_,hg⟩ := hr k
      dsimp only [V]
      rw [e,Real.volume_Ioo,Real.volume_Ioo,← ENNReal.ofReal_mul (inv_nonneg.mpr hC.le)]
      apply ENNReal.ofReal_le_ofReal
      rw [le_inv_mul_iff₀ hC]
      linarith
    _ = ENNReal.ofReal C⁻¹ * volume (⋃ k, V k) := by
      rw [ENNReal.tsum_mul_left,measure_iUnion dv (fun _ => measurableSet_Ioo)]
    _ ≤ ENNReal.ofReal C⁻¹ * volume (Ioo (f 0) (f 1)) := by
      apply mul_le_mul_right
      apply measure_mono
      exact iUnion_subset fun k => Ioo_subset_Ioo
        (hm (left_mem_Icc.mpr zero_le_one) (ml k) (ml k).1)
        (hm (mr k) (right_mem_Icc.mpr zero_le_one) (mr k).2)
    _ = _ := by simp [h0,h1,Real.volume_Ioo,one_div]
end Arche.Lessons.Astra.ClaimsDevAnaLebesgueAbsolutelyContinuousClimbWithoutSlope1.Growth
