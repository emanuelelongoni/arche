import Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Bounded

namespace Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Order
noncomputable section

open Set Filter Topology MeasureTheory
open Arche.Lessons.ConservationLaws
open scoped Classical ContDiff ENNReal
open Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Shared
open Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Step Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Estimates Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Means
variable {M B L τ R T : ℝ} {w z f : State} {u v φ : Field}

variable {Λ : ℝ} {a : ℕ → ℝ} {U : ℕ → Field}
open Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Compact
open Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Extract
open Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Passage
open Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Regular
open Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Stability
open Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Bounded

/-- The positive part is controlled by the two errors with respect
to the ordered approximations. -/
lemma on_box (H : Speed f M L) (hw : Data M w) (hz : Data M z) (le : w ≤ᵐ[volume] z)
    (hu : Data M u) (hv : Data M v) (cu : approaches f L w u) (cv : approaches f L z v)
    (hR : 0 < R) (hT : 0 < T) : u ≤ᵐ[volume.restrict (box R T)] v := by
  let g := fun p => max (u p - v p) 0
  have g0 (p : ℝ × ℝ) : 0 ≤ g p := le_max_right _ _
  have bg : Data (M+M) g := by
    refine ⟨(hu.meas.sub hv.meas).max measurable_const,fun p => ?_⟩
    rw [abs_of_nonneg (g0 p)]
    exact max_le ((le_abs_self _).trans ((hu.sub hv).bd p)) (add_nonneg hu.nonneg hv.nonneg)
  have ig := bg.int (fin_box R T)
  have e : (∫ p in box R T, g p) ≤ 0 := by
    have d := (cu R hR T hT).add (cv R hR T hT)
    rw [add_zero] at d
    refine ge_of_tendsto' d fun τ => ?_
    have a := game_data H hw τ
    have b := game_data H hz τ
    have i := (a.gap hu).int (fin_box R T)
    have j := (b.gap hv).int (fin_box R T)
    unfold distBox
    rw [← integral_add i j]
    refine integral_mono_ae ig (i.add j) ?_
    filter_upwards [ae_restrict_of_ae (game_order H hw hz le τ)] with p hp
    apply max_le _ (add_nonneg (abs_nonneg _) (abs_nonneg _))
    linarith [neg_le_abs (game f L w τ p - u p),le_abs_self (game f L z τ p - v p)]
  have he := (integral_eq_zero_iff_of_nonneg g0 ig).mp
    (le_antisymm e (integral_nonneg g0))
  filter_upwards [he] with p hp
  exact sub_nonpos.mp ((le_max_left _ _).trans_eq hp)

lemma upper (H : Speed f M L) (hw : Data M w) (hz : Data M z) (le : w ≤ᵐ[volume] z)
    (hu : Data M u) (hv : Data M v) (cu : approaches f L w u) (cv : approaches f L z v) :
    u ≤ᵐ[volume.restrict Upper] v := by
  have all : ∀ᵐ p : ℝ × ℝ, ∀ n : ℕ, p ∈ box (n+1) (n+1) → u p ≤ v p :=
    ae_all_iff.mpr fun n => (ae_restrict_iff' (meas_box _ _)).mp
      (on_box H hw hz le hu hv cu cv (by positivity) (by positivity))
  apply (ae_restrict_iff' meas_upper).mpr
  filter_upwards [all] with p hp ht
  obtain ⟨n,hn⟩ := exists_nat_gt (max |p.1| p.2)
  obtain ⟨a,b⟩ := abs_lt.mp ((le_max_left _ _).trans_lt hn)
  have hn' := (le_max_right _ _).trans_lt hn
  exact hp n ⟨⟨by linarith,by linarith⟩,ht,by linarith⟩

theorem order (hf : ContDiff ℝ 1 f) (hw : Data M w) (hz : Data B z) (le : w ≤ᵐ[volume] z)
    (eu : IsEntropySolution f w u) (ev : IsEntropySolution f z v) :
    u ≤ᵐ[volume.restrict Upper] v := by
  let A := max M B
  obtain ⟨c,hc⟩ := max_speed hf (show 0 ≤ A from hw.nonneg.trans (le_max_left _ _))
  have H : Speed f A (|c|+1) :=
    ⟨hf,by positivity,fun a ha =>
      (hc.2 ⟨a,ha,rfl⟩).trans ((le_abs_self c).trans (by linarith))⟩
  have a := hw.weaken (le_max_left M B)
  have b := hz.weaken (le_max_right M B)
  obtain ⟨u',hu,e,_,cu⟩ := existence H a
  obtain ⟨v',hv,d,_,cv⟩ := existence H b
  have eq := Kruzhkov.unique hf hw.meas ⟨M,hw.bd⟩ eu e
  have eq' := Kruzhkov.unique hf hz.meas ⟨B,hz.bd⟩ ev d
  filter_upwards [eq,eq',upper H a b le hu hv cu cv] with p he hd h
  exact he.trans_le (h.trans_eq hd.symm)

end
end Arche.Lessons.Astra.AnaConservationHeatAndGrids1.Order
