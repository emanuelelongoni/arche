import Arche.Lessons.Astra.NtClassOneTheLastOne1.Transfer
import TauCeti.Analysis.SpecialFunctions.Elliptic.Function
import TauCeti.Analysis.Meromorphic.Identity
import Mathlib.Analysis.Calculus.Deriv.Polynomial

namespace Arche.Lessons.Astra.NtClassOneTheLastOne1.Multipliers
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.NtClassOneTheLastOne1.Shared
open PeriodPair Polynomial Arche.Lessons.Astra.NtClassOneTheLastOne1.Transfer

/- A scalar preserving a lattice is represented by a rational function on
x-coordinates. Transport of its expansion identifies the same rational
formula on the conjugate curve. At a finite argument we control its
denominator before using either the formula or its derivative. -/

variable {L M : PeriodPair} {a z w : ℂ} {P Q : ℂ[X]} {σ : Sym}

def Preserves (L : PeriodPair) (a : ℂ) : Prop := ∀ l ∈ L.lattice, a*l ∈ L.lattice

def Formula (L : PeriodPair) (a : ℂ) (P Q : ℂ[X]) : Prop :=
  ∀ x : ℂ, ∀ᶠ z in 𝓝[≠] x, P.eval (℘[L] z) = Q.eval (℘[L] z) * ℘[L] (a*z)

lemma mer (L : PeriodPair) (a : ℂ) : Meromorphic (fun z => ℘[L] (a*z)) :=
  fun z => (L.meromorphic_weierstrassP (a*z)).comp_analyticAt (analyticAt_const.mul analyticAt_id)

lemma Formula.map (h : Formula L a P Q) (ha : a ≠ 0)
    (h₂ : σ L.g₂ = M.g₂) (h₃ : σ L.g₃ = M.g₃) :
    Formula M (σ a) (P.map σ.toRingHom) (Q.map σ.toRingHom) := by
  have rel := Related.wp h₂ h₃
  have e := (rel.polynomial P).congr ((rel.polynomial Q).mul (rel.scale ha)) (h 0)
  have he (R : ℂ[X]) := (M.isEllipticFunction_weierstrassP.polynomial_eval R).meromorphic
  intro x
  exact (he _).meromorphicOn.eventuallyEq_of_isPreconnected
    ((he _).mul (mer M (σ a))).meromorphicOn isPreconnected_univ (mem_univ 0) (mem_univ x) e

lemma mul_tendsto (ha : a ≠ 0) (z : ℂ) :
    Tendsto (fun u => a*u) (𝓝[≠] z) (𝓝[≠] (a*z)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨(continuousAt_const.mul continuousAt_id).continuousWithinAt, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ z) using
    fun h => hx (mul_left_cancel₀ ha h)

lemma pole (ha : a ≠ 0) (h : a*z ∈ L.lattice) :
    Tendsto (fun u => ℘[L] (a*u)) (𝓝[≠] z) (Bornology.cobounded ℂ) := by
  have hh : Tendsto ℘[L] (𝓝[≠] (a*z)) (Bornology.cobounded ℂ) :=
    tendsto_cobounded_of_meromorphicOrderAt_neg (by rw [L.order_weierstrassP _ h]; decide)
  exact hh.comp (mul_tendsto ha z)

lemma Formula.preserves (h : Formula L a P Q) (ha : a ≠ 0) (hq : Q ≠ 0) : Preserves L a := by
  intro l hl
  by_contra hn
  have hh : Tendsto (fun u => u + l) (𝓝[≠] (0:ℂ)) (𝓝[≠] l) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have htl : Tendsto (fun u => u+l) (𝓝[≠] (0:ℂ)) (𝓝 (0+l)) :=
        (continuousAt_id.add_const l).continuousWithinAt
      rwa [zero_add] at htl
    · filter_upwards [self_mem_nhdsWithin] with u (hu : u ≠ 0) using
        fun he => hu (add_right_cancel (he.trans (zero_add l).symm))
  have hin : Tendsto ℘[L] (𝓝[≠] 0) (Bornology.cobounded ℂ) :=
    tendsto_cobounded_of_meromorphicOrderAt_neg (by rw [L.order_weierstrassP _ (zero_mem _)]; decide)
  have hq' := (hin.mono_right (Bornology.le_cofinite ℂ)).eventually (eventually_eval_ne_zero_cofinite hq)
  have hper : (fun u => ℘[L] (a*u)) =ᶠ[𝓝[≠] (0:ℂ)] fun u => ℘[L] (a*(u+l)) := by
    filter_upwards [h 0, hh.eventually (h l), hq'] with u e f hnq
    have hehe : ℘[L] (u+l) = ℘[L] u := L.weierstrassP_add_coe u ⟨l,hl⟩
    rw [hehe] at f
    exact mul_left_cancel₀ hnq (e.symm.trans f)
  have ht := ((L.analyticOnNhd_weierstrassP _ hn).continuousAt.comp
    (continuousAt_const.mul continuousAt_id)).tendsto.comp (hh.mono_right nhdsWithin_le_nhds)
  have hinf := (pole (L := L) (z := 0) ha (by simp)).congr' hper
  exact Filter.not_disjoint_self_iff.mpr inferInstance
    (hinf.disjoint (Metric.disjoint_cobounded_nhds _) ht)

lemma Formula.finite (h : Formula L a P Q) (ha : a ≠ 0) (hz : z ∉ L.lattice)
    (hQ : Q.eval (℘[L] z) ≠ 0) : a*z ∉ L.lattice := by
  intro hc
  have ct (R : ℂ[X]) : ContinuousAt (fun u => R.eval (℘[L] u)) z :=
    R.continuous.continuousAt.comp (L.analyticOnNhd_weierstrassP z hz).continuousAt
  have ht := ((ct P).div (ct Q) hQ).continuousWithinAt (s := {z}ᶜ)
  have e : (fun u => ℘[L] (a*u)) =ᶠ[𝓝[≠] z]
      fun u => P.eval (℘[L] u) / Q.eval (℘[L] u) := by
    filter_upwards [h z, ((ct Q).eventually_ne hQ).filter_mono nhdsWithin_le_nhds] with u e ne
    rw [e, mul_div_cancel_left₀ _ ne]
  exact Filter.not_disjoint_self_iff.mpr inferInstance
    (((pole ha hc).congr' e).disjoint (Metric.disjoint_cobounded_nhds _) ht)

lemma dwp (hz : z ∉ L.lattice) : HasDerivAt ℘[L] (℘'[L] z) z := by
  rw [← L.deriv_weierstrassP]
  exact (L.analyticOnNhd_weierstrassP z hz).differentiableAt.hasDerivAt

lemma Formula.value (h : Formula L a P Q) (hz : z ∉ L.lattice) (haz : a*z ∉ L.lattice) :
    P.eval (℘[L] z) = Q.eval (℘[L] z) * ℘[L] (a*z) ∧
    P.derivative.eval (℘[L] z) * ℘'[L] z =
      Q.derivative.eval (℘[L] z) * ℘'[L] z * ℘[L] (a*z) +
        Q.eval (℘[L] z) * (℘'[L] (a*z) * a) := by
  have d (R : ℂ[X]) := (R.hasDerivAt _).comp z (dwp hz)
  have D := (d Q).mul ((dwp haz).comp z (hasDerivAt_id' z |>.const_mul a))
  have e : (fun u => P.eval (℘[L] u)) =ᶠ[𝓝[≠] z]
      (fun u => Q.eval (℘[L] u) * ℘[L] (a*u)) := h z
  have h0 := tendsto_nhds_unique_of_eventuallyEq
    ((d P).continuousAt.continuousWithinAt (s := {z}ᶜ)) D.continuousAt.continuousWithinAt e
  have e' : (fun u => P.eval (℘[L] u)) =ᶠ[𝓝 z]
      (fun u => Q.eval (℘[L] u) * ℘[L] (a*u)) := by
    filter_upwards [eventually_nhdsWithin_iff.mp e] with u hu
    by_cases h : u = z
    · subst u; exact h0
    exact hu h
  refine ⟨h0, ?_⟩
  simpa only [comp_apply, mul_one] using (d P).unique (D.congr_of_eventuallyEq e')

/-- Conjugate coordinate pairs, with marked finite arguments. -/
structure Image (σ : Sym) (L M : PeriodPair) (z w : ℂ) : Prop where
  src : z ∉ L.lattice
  tgt : w ∉ M.lattice
  x : σ (℘[L] z) = ℘[M] w
  y : σ (℘'[L] z) = ℘'[M] w

theorem Image.mul (im : Image σ L M z w) (h₂ : σ L.g₂ = M.g₂) (h₃ : σ L.g₃ = M.g₃)
    (ha : a ≠ 0) (hcop : IsCoprime P Q) (hf : Formula L a P Q) (haz : a*z ∉ L.lattice) :
    Image σ L M (a*z) (σ a*w) := by
  have hg := hf.map ha h₂ h₃
  obtain ⟨e,d⟩ := hf.value im.src haz
  have nq : Q.eval (℘[L] z) ≠ 0 := by
    intro hq
    have h : P.eval (℘[L] z) ≠ 0 ∨ Q.eval (℘[L] z) ≠ 0 := by
      exact aeval_ne_zero_of_isCoprime hcop (℘[L] z)
    exact h.elim (fun h => h (by rw [e,hq,zero_mul])) (fun h => h hq)
  have nqm : (Q.map σ.toRingHom).eval (℘[M] w) ≠ 0 := by
    rw [← im.x]
    exact (eval_map_apply (p := Q) σ.toRingHom (℘[L] z)).trans_ne ((map_ne_zero σ).mpr nq)
  have n := hg.finite ((map_ne_zero σ).mpr ha) im.tgt nqm
  obtain ⟨e',d'⟩ := hg.value im.tgt n
  have mv (R : ℂ[X]) : (R.map σ.toRingHom).eval (℘[M] w) = σ (R.eval (℘[L] z)) := by
    rw [← im.x]; exact eval_map_apply σ.toRingHom _
  rw [mv, mv, e, map_mul] at e'
  have ex := mul_left_cancel₀ ((map_ne_zero σ).mpr nq) e'
  rw [derivative_map, derivative_map, mv, mv, mv, ← im.y, ← ex, ← map_mul, d] at d'
  simp only [map_add, map_mul, add_right_inj] at d'
  exact ⟨haz, n, ex, mul_right_cancel₀ ((map_ne_zero σ).mpr ha)
    (mul_left_cancel₀ ((map_ne_zero σ).mpr nq) d')⟩
end
end Arche.Lessons.Astra.NtClassOneTheLastOne1.Multipliers

