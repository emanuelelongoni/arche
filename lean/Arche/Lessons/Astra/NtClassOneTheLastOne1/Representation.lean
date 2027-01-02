import Arche.Lessons.Astra.NtClassOneTheLastOne1.Torsion
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.RationalFunction

namespace Arche.Lessons.Astra.NtClassOneTheLastOne1.Representation
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.NtClassOneTheLastOne1.Shared
open PeriodPair Arche.Lessons.Astra.NtClassOneTheLastOne1.Multipliers Arche.Lessons.Astra.NtClassOneTheLastOne1.Torsion

theorem rational_multiples (L : PeriodPair) : RationalMultiples L := by
  intro a h
  have he : L.IsEllipticFunction (fun z => ℘[L] (a*z)) := by
    refine ⟨mer L a, ?_⟩
    intro l hl z
    change ℘[L] (a*(z+l)) = ℘[L] (a*z)
    rw [mul_add]
    exact L.weierstrassP_add_coe _ ⟨_, h l hl⟩
  obtain ⟨R,hR⟩ := he.exists_ratFunc_of_even
    (Eventually.of_forall (fun z => by rw [mul_neg, L.weierstrassP_neg]))
  refine ⟨R.num, R.denom, R.isCoprime_num_denom, R.denom_ne_zero, ?_⟩
  intro x
  filter_upwards [mem_codiscrete_iff_forall_mem_nhdsNE.mp hR x,
    mem_codiscrete_iff_forall_mem_nhdsNE.mp
      (L.eventually_codiscrete_eval_weierstrassP_ne_zero R.denom_ne_zero) x]
    with z hz hn
  change ℘[L] (a*z) = R.num.eval (℘[L] z) / R.denom.eval (℘[L] z) at hz
  exact ((eq_div_iff hn).mp hz).symm.trans (mul_comm _ _)
end
end Arche.Lessons.Astra.NtClassOneTheLastOne1.Representation

