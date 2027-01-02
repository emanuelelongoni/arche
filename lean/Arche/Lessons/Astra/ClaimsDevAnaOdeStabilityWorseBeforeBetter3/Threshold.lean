import Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter3.Boundary
import Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter3.Escape
import Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter3.Limits
import Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter3.Flow

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter3.Threshold
noncomputable section

open Set Filter Topology Real
open Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter3.Shared Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter3.Boundary

variable {b : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (h : Shared.Flow b u)

def Cut (u : ℝ → ℝ → ℝ) (p : WithBot ℝ) : Prop :=
  (∀ a : ℝ, a ∈ Good u ↔ (a : WithBot ℝ) ≤ p) ∧
  (∀ a : ℝ, (a : WithBot ℝ) < p → Tendsto (path u a) atTop (𝓝 0)) ∧
  (∀ a : ℝ, (a : WithBot ℝ) = p → Tendsto (path u a) atTop (𝓝 1))

include h

lemma threshold (cb : Continuous b) (lim : Tendsto b atTop (𝓝 0)) :
    ∃ p, Cut u p := by
  by_cases ne : (Good u).Nonempty
  · obtain ⟨M,hM⟩ := Escape.large b cb
    have bd : BddAbove (Good u) := by
      refine ⟨M,fun a ha => ?_⟩
      simpa only [path_zero h] using hM _ (scalar h a ha)
    let p := sSup (Good u)
    have top : p ∈ Good u := (closed h).csSup_mem ne bd
    have ray (a : ℝ) : a ∈ Good u ↔ a ≤ p :=
      ⟨fun ha => le_csSup bd ha, fun le t ht =>
        ((h.order t ht).monotone le).trans (top t ht)⟩
    have one : Tendsto (path u p) atTop (𝓝 1) := by
      refine (Limits.limits _ _ lim (scalar h p top)).resolve_left ?_
      intro zero
      obtain ⟨w,hw,lt⟩ := larger h p top zero lim
      exact lt.not_ge ((ray w).mp hw)
    refine ⟨p,fun a => by simpa using ray a,fun a ha => ?_,fun a ha => ?_⟩
    · have lt : a < p := by simpa using ha
      have ok := (ray a).mpr lt.le
      refine (Limits.limits _ _ lim (scalar h a ok)).resolve_right fun l =>
        Limits.separate b _ _ (scalar h a ok) (scalar h p top) ?_ l one
      exact fun t ht => tan_lt_tan_of_lt_of_lt_pi_div_two (lower h _ _ ht)
        (inside h p top t ht) (h.order t ht lt)
    · have eq : a = p := by simpa using ha
      exact eq.symm ▸ one
  · refine ⟨⊥,fun a => ⟨fun ha => (ne ⟨a,ha⟩).elim,by simp⟩,?_,?_⟩ <;> simp

lemma reflects (x : ℝ → ℝ) (hx : Scalar b x) (t : ℝ) (ht : 0 ≤ t) :
    arctan (x t) = u (x 0) t :=
  h.unique x t ht (fun r hr => (hx r hr.1).mono Icc_subset_Ici_self) t (right_mem_Icc.mpr ht)

lemma at_zero (zero : ∀ t, b t = 0) (p : WithBot ℝ) (cut : Cut u p) :
    p = (↑(1:ℝ) : WithBot ℝ) := by
  have const : Scalar b (fun _ => 1) := by
    intro t ht
    simpa [rhs,zero] using (hasDerivAt_const t (1:ℝ)).hasDerivWithinAt (s := Ici 0)
  have e (t : ℝ) (ht : 0 ≤ t) : arctan 1 = u 1 t := reflects h _ const t ht
  have ok : (1:ℝ) ∈ Good u := fun t ht => (e t ht).symm.le.trans (arctan_lt_pi_div_two _).le
  refine ((cut.1 1).mp ok).eq_or_lt.resolve_right ?_ |>.symm
  intro lt
  have one : Tendsto (path u 1) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [path,← e t ht,tan_arctan]
  exact one_ne_zero (tendsto_nhds_unique one (cut.2.1 1 lt))

end
end Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter3.Threshold
