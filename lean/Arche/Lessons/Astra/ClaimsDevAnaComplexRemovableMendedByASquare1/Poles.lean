import Arche.Lessons.ComplexAnalysis.Removable
import Arche.Lessons.RiemannSurfaces.Forms

open Set Filter
open scoped Topology
open Arche.Lessons.ComplexAnalysis.Removable
open Arche.Lessons.RiemannSurfaces.Forms

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaComplexRemovableMendedByASquare1.Poles

private lemma split (f : ℂ → ℂ) (a z : ℂ) :
    f z = f a + (z-a) * dslope f a z := by
  rw [← smul_eq_mul, sub_smul_dslope]
  ring

private lemma expansion {a : ℂ} (k : ℕ) (g : ℂ → ℂ) (hg : AnalyticAt ℂ g a) :
    ∃ (c : ℕ → ℂ) (h : ℂ → ℂ), AnalyticAt ℂ h a ∧ c k = g a ∧
      ∀ z ≠ a, g z / (z-a)^k =
        (∑ j ∈ Finset.range k, c (j+1) / (z-a)^(j+1)) + h z := by
  induction k generalizing g with
  | zero => exact ⟨fun _ => g a, g, hg, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨c,h,hh,_,he⟩ := ih (dslope g a) (hg.dslope a)
    let d := Function.update c (k+1) (g a)
    refine ⟨d,h,hh,by simp [d],?_⟩
    intro z hz
    have hd : ∑ j ∈ Finset.range k, d (j+1) / (z-a)^(j+1) =
        ∑ j ∈ Finset.range k, c (j+1) / (z-a)^(j+1) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hne : j+1 ≠ k+1 := by have := Finset.mem_range.mp hj; omega
      rw [show d (j+1) = c (j+1) from Function.update_of_ne hne _ _]
    rw [Finset.sum_range_succ, hd, add_right_comm, ← he z hz, split g a z,
      show d (k+1) = g a by simp [d], pow_succ]
    have := sub_ne_zero.mpr hz
    field_simp
    ring

theorem certificate {a : ℂ} {U : Set ℂ} (o : IsOpen U) (ha : a ∈ U)
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (U \ {a})) (k : ℕ) (hk : 1 ≤ k)
    (b : BoundedNear (fun z => (z-a)^k * f z) a)
    (least : ∀ j : ℕ, j < k → ¬ BoundedNear (fun z => (z-a)^j * f z) a) :
    ∃ (c : ℕ → ℂ) (h : ℂ → ℂ), AnalyticAt ℂ h a ∧ c k ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] a, f z =
        (∑ j ∈ Finset.range k, c (j+1) / (z-a)^(j+1)) + h z ∧
        ‖c k‖ / (2 * ‖z-a‖^k) ≤ ‖f z‖ := by
  have hd : DifferentiableOn ℂ (fun z => (z-a)^k * f z) (U \ {a}) :=
    ((differentiableOn_id.sub_const a).pow k).mul hf
  obtain ⟨g,dg,eq⟩ := extend o ha hd b
  have ag := dg.analyticAt (o.mem_nhds ha)
  have near : ∀ᶠ z in 𝓝[≠] a, z ∈ U \ {a} :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (o.mem_nhds ha)) self_mem_nhdsWithin
  have h0 : g a ≠ 0 := by
    intro h0
    apply least (k-1) (by omega)
    refine ⟨‖dslope g a a‖ + 1, ?_⟩
    have hv := (ag.dslope a).continuousAt.norm.eventually_lt_const (lt_add_one _)
    filter_upwards [near, hv.filter_mono nhdsWithin_le_nhds] with z hz hvz
    have hn : z-a ≠ 0 := sub_ne_zero.mpr hz.2
    have he : dslope g a z = (z-a)^(k-1) * f z := by
      rw [dslope_of_ne _ hz.2, slope_def_field, eq hz, h0, sub_zero]
      dsimp only
      rw [show (z-a)^k = (z-a)^(k-1) * (z-a) by rw [← pow_succ, Nat.sub_add_cancel hk]]
      field_simp
    rw [← he]
    exact hvz.le
  obtain ⟨c,h,hh,hc,he⟩ := expansion k g ag
  refine ⟨c,h,hh,hc ▸ h0,?_⟩
  have hv := ag.continuousAt.norm.eventually_const_lt (half_lt_self (norm_pos_iff.mpr h0))
  filter_upwards [near, hv.filter_mono nhdsWithin_le_nhds] with z hz hvz
  have hn : z-a ≠ 0 := sub_ne_zero.mpr hz.2
  have ez : g z = (z-a)^k * f z := eq hz
  constructor
  · rw [← he z hz.2, ez, mul_div_cancel_left₀ _ (pow_ne_zero k hn)]
  · rw [hc, div_le_iff₀ (by positivity)]
    change ‖g a‖ / 2 < ‖g z‖ at hvz
    rw [ez, norm_mul, norm_pow] at hvz
    linarith

private lemma quotient {a : ℂ} {p q : ℂ → ℂ} (hp : AnalyticAt ℂ p a)
    (hq : AnalyticAt ℂ q a) (hz : q a = 0) (hd : deriv q a ≠ 0) :
    resAt (fun z => p z / q z) a = p a / deriv q a := by
  let g := fun z => p z / dslope q a z
  have hg : AnalyticAt ℂ g a := hp.div (hq.dslope a) (by rwa [dslope_same])
  refine resAt_eq ⟨0,fun _ => g a, dslope g a, hg.dslope a, by simp [g], ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z h
  have hn : z-a ≠ 0 := sub_ne_zero.mpr h
  have he : q z = (z-a) * dslope q a z := by rw [split q a z, hz, zero_add]
  have eq : p z / q z = g z / (z-a) := by rw [he, mul_comm, ← div_div]
  rw [eq, split g a z]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, zpow_neg, zpow_one]
  field_simp

private lemma exponential : resAt (fun z => Complex.exp z / z^3) 0 = 1/2 := by
  have ha : AnalyticAt ℂ Complex.exp 0 := analyticAt_cexp
  let g := dslope Complex.exp 0
  let h := dslope g 0
  have ec : h 0 = 1/2 := by
    have q := ha.hasFPowerSeriesAt.has_fpower_series_iterate_dslope_fslope 2
    have hc := q.coeff_zero ![]
    have he : h 0 = iteratedDeriv 2 Complex.exp 0 / (Nat.factorial 2 : ℂ) := by
      have := FormalMultilinearSeries.coeff_iterate_fslope (p := FormalMultilinearSeries.ofScalars ℂ
        (fun n => iteratedDeriv n Complex.exp 0 / n.factorial)) 2 0
      change (Function.swap dslope 0)^[2] Complex.exp 0 = _
      rw [← hc, Subsingleton.elim (![] : Fin 0 → ℂ) 1]
      exact this.trans (by rw [zero_add, FormalMultilinearSeries.coeff_ofScalars])
    rw [he, iteratedDeriv_eq_iterate, Complex.iter_deriv_exp, Complex.exp_zero]
    norm_num [Nat.factorial]
  have eg : g 0 = 1 := by simp [g]
  refine resAt_eq ⟨2,fun i => if i = 0 then 1/2 else 1, dslope h 0,
    ((ha.dslope 0).dslope 0).dslope 0, by simp, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hn : z ≠ 0 := hz
  have he : Complex.exp z = 1 + z * (1 + z * (1/2 + z * dslope h 0 z)) := by
    rw [split Complex.exp 0 z, Complex.exp_zero, sub_zero]
    change 1 + z * g z = _
    rw [split g 0 z, eg, sub_zero]
    change 1 + z * (1 + z * h z) = _
    rw [split h 0 z, ec, sub_zero]
  rw [he]
  norm_num [Finset.sum_range_succ, zpow_neg]
  field_simp
  ring

theorem residues :
    (∀ (a : ℂ) (p q : ℂ → ℂ), AnalyticAt ℂ p a → AnalyticAt ℂ q a →
      q a = 0 → deriv q a ≠ 0 → resAt (fun z => p z / q z) a = p a / deriv q a) ∧
    resAt (fun z => Complex.exp z / z^3) 0 = 1/2 :=
  ⟨fun _ _ _ => quotient, exponential⟩

end Arche.Lessons.Astra.ClaimsDevAnaComplexRemovableMendedByASquare1.Poles
