import Arche.Lessons.RiemannIntegral.Defs
import Arche.Lessons.LebesgueMeasure.Staircase
import Arche.Lessons.Astra.AnaDensityAnalysis2.Shared
namespace Arche.Lessons.Astra.ClaimsAnaIntegralFundamentalTwo2.Basic
open MeasureTheory Set Real Filter Topology
open Arche.Lessons.LebesgueMeasure.Staircase
open intervalIntegral

theorem staircase :
    ∃ (F : ℝ → ℝ) (E : Set ℝ), ContinuousOn F (Icc 0 1) ∧
      F 0 = 0 ∧ F 1 = 1 ∧ E ⊆ Icc 0 1 ∧ IsClosed E ∧
      volume E = 0 ∧ ∀ x ∉ E, HasDerivAt F 0 x := by
  obtain ⟨hc, _, _, hz, ho, hd, _, _⟩ := witness
  exact ⟨stair, cantorSet, hc, hz, ho, cantorSet_subset_unitInterval,
    isClosed_cantorSet, Arche.Lessons.Astra.AnaDensityAnalysis2.Shared.null, hd⟩

theorem hole (f : ℝ → ℝ) (h : ∀ x ∈ Icc (-1:ℝ) 1, x ≠ 0 → f x = 1/x^2) :
    ¬ Arche.Lessons.RiemannIntegral.Defs.Bounded f (-1) 1 ∧
    ¬ Arche.Lessons.RiemannIntegral.Defs.Integrable f (-1) 1 := by
  suffices hn : ¬ Arche.Lessons.RiemannIntegral.Defs.Bounded f (-1) 1 from
    ⟨hn, fun hi => hn hi.1⟩
  rintro ⟨M,hM⟩
  obtain ⟨n,hn⟩ := exists_nat_gt |M|
  have hp : 0 < (n:ℝ) := (abs_nonneg _).trans_lt hn
  have hu : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hp.ne')
  have hx : (n:ℝ)⁻¹ ∈ Icc (-1:ℝ) 1 :=
    ⟨by linarith [inv_pos.mpr hp], inv_le_one_of_one_le₀ hu⟩
  have e := hM _ hx
  rw [h _ hx (by positivity), inv_pow, one_div, inv_inv, abs_of_nonneg (sq_nonneg _)] at e
  nlinarith [le_abs_self M]

theorem bound (F g : ℝ → ℝ) {a b M : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt F (g x) (Icc a b) x)
    (hm : ∀ x ∈ Icc a b, |g x| ≤ M) : |F b - F a| ≤ M * (b - a) := by
  rcases hab.eq_or_lt with rfl|hlt
  · simp
  obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope F g hlt
    (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  have H := hm x (Ioo_subset_Icc_self hx)
  rwa [e, abs_div, abs_of_pos (sub_pos.mpr hlt), div_le_iff₀ (sub_pos.mpr hlt)] at H

theorem ball :
    (∀ r : ℝ, 0 < r → HasDerivAt (fun x : ℝ => 4/3*π*x^3) (4*π*r^2) r) ∧
    (∀ b : ℝ, 1 ≤ b → (∫ x in (1:ℝ)..b, 1/x^2) = 1 - 1/b) := by
  constructor
  · intro r _
    convert (((hasDerivAt_id' r).pow 3).const_mul (4/3*π)) using 1; norm_num; ring
  intro b hb
  have hp (x : ℝ) (hx : x ∈ Icc 1 b) : x ≠ 0 := by linarith [hx.1]
  have hc : ContinuousOn (fun x : ℝ => 1/x^2) (Icc 1 b) :=
    continuousOn_const.div (continuousOn_id.pow 2) fun x hx => pow_ne_zero 2 (hp x hx)
  have hd (x : ℝ) (hx : x ∈ Icc 1 b) : HasDerivAt (fun t : ℝ => -t⁻¹) (1/x^2) x := by
    convert ((hasDerivAt_id' x).inv (hp x hx)).neg using 1; simp [div_eq_mul_inv]
  rw [integral_eq_sub_of_hasDerivAt_of_le hb (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => hd x (Ioo_subset_Icc_self hx)) (hc.intervalIntegrable_of_Icc hb)]
  simp
  ring
end Arche.Lessons.Astra.ClaimsAnaIntegralFundamentalTwo2.Basic
