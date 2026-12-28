import Arche.Lessons.Astra.NtExplicit1.Weighted
import Arche.Lessons.Astra.NtExplicit1.Trivial
import Arche.Lessons.Astra.NtExplicit1.Principal
import Arche.Lessons.Astra.NtExplicit1.ZetaPV

set_option autoImplicit false
namespace Arche.Lessons.Astra.NtExplicit1.Assemble
noncomputable section

open Set Filter Complex MeasureTheory
open scoped Topology

/-- Symmetric cuts of an integrable function converge to its full integral. -/
lemma restore {G : ℝ → ℂ} (h : IntegrableOn G (Ioi 0)) :
    Tendsto (fun ε : ℝ => (∫ y in (0:ℝ)..1-ε, G y) + ∫ y in Ioi (1+ε), G y)
      (𝓝[>] 0) (𝓝 (∫ y in Ioi (0:ℝ), G y)) := by
  let T (a : ℝ) := ∫ y in Ioi a, G y
  have ct : ContinuousAt T 1 :=
    h.continuousOn_Ici_primitive_Ioi.continuousAt (Ici_mem_nhds one_pos)
  have he : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have lo : Tendsto (fun ε : ℝ => 1-ε) (𝓝[>] 0) (𝓝 1) := by
    simpa using he.const_sub 1
  have hi : Tendsto (fun ε : ℝ => 1+ε) (𝓝[>] 0) (𝓝 1) := by
    simpa using he.const_add 1
  have lim := ((ct.tendsto.comp lo).const_sub (T 0)).add (ct.tendsto.comp hi)
  rw [sub_add_cancel] at lim
  refine lim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with ε hε
  rw [← intervalIntegral.integral_Ioi_sub_Ioi h (sub_nonneg.mpr hε.2.le)]
  rfl

/-- On either piece left by the cut, the pole term may be subtracted
before integration. No separate absolute convergence at the pole is needed. -/
lemma split_piece {x : ℝ} {S : Set ℝ} (ms : MeasurableSet S) {G : ℝ → ℂ}
    (iG : IntegrableOn G S) (iD : IntegrableOn ZetaPV.D S)
    (eq : ∀ y ∈ S, G y - ZetaPV.D y = ((x^(1-y)/(1-y) : ℝ) : ℂ)) :
    (∫ y in S, G y) = ((∫ y in S, x^(1-y)/(1-y) : ℝ) : ℂ) + ∫ y in S, ZetaPV.D y := by
  apply sub_eq_iff_eq_add.mp
  rw [← integral_sub iG iD, ← integral_complex_ofReal]
  exact setIntegral_congr_fun ms eq

/-- Integrated formula, with the symmetric cut shared by both principal
values. -/
theorem assemble {x : ℝ} (hx : 2 ≤ x) (F : ℝ → ℂ) (int : IntegrableOn F (Ioi 0))
    (eq : ∀ y : ℝ, 0 < y → y ≠ 1 → Weighted.A x y =
      ((x^(1-y)/(1-y) : ℝ) : ℂ) - F y + Trivial.J x y + ZetaPV.D y) :
    (PrimeRoots.bigPi x : ℂ) = (Principal.li x : ℂ) - (∫ y in Ioi (0 : ℝ), F y)
      - (Real.log 2 : ℂ) + (Trivial.tail x : ℂ) := by
  let G (y : ℝ) := Weighted.A x y + F y - Trivial.J x y
  have ig : IntegrableOn G (Ioi 0) := ((Weighted.integrable x).add int).sub (Trivial.integrable hx)
  have sub (y : ℝ) (hy : 0 < y) (hne : y ≠ 1) :
      G y - ZetaPV.D y = ((x^(1-y)/(1-y) : ℝ) : ℂ) := by
    unfold G
    rw [eq y hy hne]
    ring
  have pv := ((Principal.value (show 1 < x by linarith)).ofReal).add ZetaPV.pv
  have result : (∫ y in Ioi (0:ℝ), G y) = (Principal.li x : ℂ) + -(Real.log 2 : ℂ) := by
    apply tendsto_nhds_unique (restore ig)
    refine pv.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with ε hε
    have le : 0 ≤ 1 - ε := sub_nonneg.mpr hε.2.le
    have left := split_piece (x := x) (S := Ioc 0 (1-ε)) measurableSet_Ioc
      (ig.mono_set Ioc_subset_Ioi_self)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le le).mp
        (ZetaPV.left_integrable hε.1 hε.2))
      (fun y hy => sub y hy.1 (by linarith [hy.2,hε.1]))
    have right := split_piece (x := x) (S := Ioi (1+ε)) measurableSet_Ioi
      (ig.mono_set (Ioi_subset_Ioi (by linarith [hε.1]))) (ZetaPV.right_integrable hε.1)
      (fun y hy => sub y (by linarith [mem_Ioi.mp hy,hε.1]) (by linarith [mem_Ioi.mp hy,hε.1]))
    simp only [intervalIntegral.integral_of_le le, left,right,ofReal_add]
    ring
  unfold G at result
  have isum : IntegrableOn (fun y : ℝ => Weighted.A x y + F y) (Ioi 0) := (Weighted.integrable x).add int
  rw [integral_sub isum (Trivial.integrable hx),
    integral_add (Weighted.integrable x) int,Weighted.integral_eq hx,Trivial.formula hx] at result
  linear_combination result

end
end Arche.Lessons.Astra.NtExplicit1.Assemble
