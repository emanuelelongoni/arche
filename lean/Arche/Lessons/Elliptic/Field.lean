import Mathlib
import Arche.Lessons.Elliptic.EvenFunctions

/-!
`ana.elliptic.field`: every elliptic function is `R(℘) + S(℘) ℘'` with exactly one pair of rational
functions `R`, `S`. Even functions are in the file `EvenFunctions`; here a function is split into its
even and its odd part.
-/

open Filter Set Topology PeriodPair
noncomputable section
namespace Arche.Lessons.Elliptic.Field
open GoodCorner ResidueSum CountValues OrderTwo EvenFunctions

variable {L : PeriodPair} {f g : ℂ → ℂ} {z : ℂ}

lemma reflect {P : ℂ → Prop} (h : ∀ᶠ y in codiscrete ℂ, P y) : ∀ᶠ y in codiscrete ℂ, P (-y) :=
  cod.mpr fun z => (neg_tendsto z).eventually (cod.mp h (-z))

lemma E_neg (R : RatFunc ℂ) (z : ℂ) : E L R (-z) = E L R z := by
  rw [E, E, L.weierstrassP_neg]

/-- `℘'` has the order `-3` at `0`, so it vanishes only on a set without limit points. -/
lemma deriv_ne (L : PeriodPair) : ∀ᶠ y in codiscrete ℂ, ℘'[L] y ≠ 0 := cod.mpr fun z => by
  refine (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (L.meromorphic_derivWeierstrassP z)).mp ?_
  refine L.meromorphic_derivWeierstrassP.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
    (U := univ) isPreconnected_univ (mem_univ 0) (mem_univ z) ?_
  have := meromorphicOrderAt_deriv_eq_sub_one (f := ℘[L]) (x := 0) (n := -2) (by norm_num)
    (L.order_weierstrassP 0 (zero_mem _))
  rw [L.deriv_weierstrassP] at this
  rw [this]
  exact WithTop.coe_ne_top

lemma neg_germ (h : Germ L f) : Germ L fun z => f (-z) := by
  refine ⟨fun z => (h.mer (-z)).comp_analyticAt (g := fun z => -z) (by fun_prop), fun w hw z => ?_⟩
  filter_upwards [(neg_tendsto z).eventually (h.per (-w) (neg_mem hw) (-z))] with y hy
  rw [neg_add, hy]

/-- The even part. -/
lemma even_part (h : Germ L f) : ∃ R : RatFunc ℂ,
    (fun z => (f z + f (-z))/2) =ᶠ[codiscrete ℂ] E L R := by
  have n := neg_germ h
  refine even ⟨fun z => ((h.mer z).add (n.mer z)).div (.const 2 z), fun w hw z => ?_⟩
    fun z => .of_forall fun y => by simp only [neg_neg, add_comm]
  filter_upwards [h.per w hw z, n.per w hw z] with y h1 h2
  rw [h1, h2]

/-- The odd part is `℘'` times an even function. -/
lemma odd_part (h : Germ L f) : ∃ S : RatFunc ℂ,
    (fun z => (f z - f (-z))/2) =ᶠ[codiscrete ℂ] fun z => E L S z * ℘'[L] z := by
  have n := neg_germ h
  obtain ⟨S, hS⟩ := even (L := L) (f := fun z => (f z - f (-z))/2 / ℘'[L] z)
    ⟨fun z => (((h.mer z).sub (n.mer z)).div (.const 2 z)).div (L.meromorphic_derivWeierstrassP z),
      fun w hw z => by
        filter_upwards [h.per w hw z, n.per w hw z] with y h1 h2
        have h3 := L.derivWeierstrassP_add_coe y ⟨w, hw⟩
        dsimp only at h3
        rw [h1, h2, h3]⟩
    fun z => .of_forall fun y => by
      simp only [neg_neg, L.derivWeierstrassP_neg]
      ring
  refine ⟨S, ?_⟩
  filter_upwards [hS, deriv_ne L] with y h1 h2
  rw [← h1]
  field_simp

/-- If `R(℘) = 0`, then `R = 0`, because `℘` takes the finitely many zeros and poles of a rational
function `R ≠ 0` only on a set without limit points. -/
lemma E_zero {R : RatFunc ℂ} (h : ∀ᶠ y in codiscrete ℂ, E L R y = 0) : R = 0 := by
  by_contra k
  have := cod.mp ((E_ne (L := L) k).and h) 0
  obtain ⟨y, h1, h2⟩ := this.exists
  exact h1 h2

/-- Take the even and the odd part of `R(℘) + S(℘) ℘' = 0`. -/
lemma independent {R S : RatFunc ℂ}
    (h : ∀ᶠ y in codiscrete ℂ, E L R y + E L S y * ℘'[L] y = 0) : R = 0 ∧ S = 0 := by
  have h' := reflect h
  simp only [E_neg, L.derivWeierstrassP_neg] at h'
  constructor
  · refine E_zero (L := L) ?_
    filter_upwards [h, h'] with y h1 h2
    linear_combination (h1 + h2)/2
  · refine E_zero (L := L) ?_
    filter_upwards [h, h', deriv_ne L] with y h1 h2 h3
    refine (mul_eq_zero.mp ?_).resolve_right h3
    linear_combination (h1 - h2)/2

lemma E_sub (R S : RatFunc ℂ) : E L (R - S) =ᶠ[codiscrete ℂ] fun z => E L R z - E L S z := by
  filter_upwards [E_add (L := L) (R - S) S] with y h
  rw [sub_add_cancel] at h
  rw [h]
  ring

/-- `R(℘)` is holomorphic where the denominator does not vanish. -/
lemma E_analytic (R : RatFunc ℂ) (hz : z ∉ L.lattice)
    (h : R.denom.eval (℘[L] z) ≠ 0) : AnalyticAt ℂ (E L R) z := by
  have hp := L.analyticOnNhd_weierstrassP z hz
  have pol (q : Polynomial ℂ) : AnalyticAt ℂ (fun y => q.eval (℘[L] y)) z :=
    (AnalyticAt.aeval_polynomial hp q).congr (.of_forall fun y => by simp [Polynomial.aeval_def,
      Polynomial.eval₂_eq_eval_map])
  exact ((pol R.num).div (pol R.denom) h).congr (.of_forall fun y => by
    simp [E, RatFunc.eval, Polynomial.eval₂_id])

/-- `ana.elliptic.field.proof`. For every elliptic function `f` there is exactly one pair of rational
functions `R, S` with `f = R(℘) + S(℘) ℘'`, as meromorphic functions, that is, outside a set without
limit points. For this pair the equation holds at every point `z` outside the lattice for which `℘ z`
is not a zero of the denominators of `R` and `S`. If `f(-z) = f(z)` wherever `f` is holomorphic, then
`S = 0`. -/
theorem field (L : PeriodPair) (f : ℂ → ℂ) (h : IsElliptic L f) :
    (∃! p : RatFunc ℂ × RatFunc ℂ,
      f =ᶠ[codiscrete ℂ] fun z => E L p.1 z + E L p.2 z * ℘'[L] z) ∧
    ∀ R S : RatFunc ℂ, (f =ᶠ[codiscrete ℂ] fun z => E L R z + E L S z * ℘'[L] z) →
      (∀ z ∉ L.lattice, R.denom.eval (℘[L] z) ≠ 0 → S.denom.eval (℘[L] z) ≠ 0 →
        f z = E L R z + E L S z * ℘'[L] z) ∧
      ((∀ z, AnalyticAt ℂ f z → f (-z) = f z) → S = 0) := by
  have unique {R S R' S' : RatFunc ℂ}
      (h1 : f =ᶠ[codiscrete ℂ] fun z => E L R z + E L S z * ℘'[L] z)
      (h2 : f =ᶠ[codiscrete ℂ] fun z => E L R' z + E L S' z * ℘'[L] z) : R = R' ∧ S = S' := by
    have := independent (L := L) (R := R - R') (S := S - S') (by
      filter_upwards [h1, h2, E_sub (L := L) R R', E_sub (L := L) S S'] with y e1 e2 e3 e4
      rw [e3, e4]
      linear_combination e2 - e1)
    exact ⟨sub_eq_zero.mp this.1, sub_eq_zero.mp this.2⟩
  refine ⟨?_, fun R S hRS => ⟨fun z hz hR hS => ?_, fun he => ?_⟩⟩
  · obtain ⟨R, hR⟩ := even_part h.germ
    obtain ⟨S, hS⟩ := odd_part h.germ
    have e : f =ᶠ[codiscrete ℂ] fun z => E L R z + E L S z * ℘'[L] z := by
      filter_upwards [hR, hS] with y h1 h2
      rw [← h1, ← h2]
      ring
    exact ⟨(R, S), e, fun p hp => Prod.ext (unique hp e).1 (unique hp e).2⟩
  · have an : AnalyticAt ℂ (fun z => E L R z + E L S z * ℘'[L] z) z :=
      (E_analytic R hz hR).add ((E_analytic S hz hS).mul (L.analyticOnNhd_derivWeierstrassP z hz))
    have near : f =ᶠ[𝓝[≠] z] fun z => E L R z + E L S z * ℘'[L] z := cod.mp hRS z
    have af : AnalyticAt ℂ f z := (h.holo z).resolve_right fun k => by
      have := k.2
      rw [meromorphicOrderAt_congr near] at this
      exact absurd an.meromorphicOrderAt_nonneg (not_le.mpr this)
    have t1 := af.continuousAt.continuousWithinAt (s := {z}ᶜ) |>.tendsto
    have t2 := an.continuousAt.continuousWithinAt (s := {z}ᶜ) |>.tendsto
    exact tendsto_nhds_unique (t1.congr' near) t2
  · obtain ⟨R', hR'⟩ := even h.germ fun z =>
      (h.mer z).eventually_analyticAt.mono fun y hy => he y hy
    exact (unique (R' := R') (S' := 0) hRS (by
      filter_upwards [hR'] with y hy
      rw [hy]
      simp [E])).2

end Arche.Lessons.Elliptic.Field
