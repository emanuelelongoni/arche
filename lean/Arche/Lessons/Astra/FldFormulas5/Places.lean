import Arche.Lessons.Astra.FldFormulas5.LogPaths

/-! A countable set that suffices for all the steps, and the obstruction at a simple zero. -/

noncomputable section
namespace Arche.Lessons.Astra.FldFormulas5.Places
open Set Filter Metric
open scoped Topology unitInterval
open Arche.Lessons.Astra.FldFormulas5.Shared

open Arche.Lessons.Astra.FldFormulas5.LogSheets Arche.Lessons.Astra.FldFormulas5.LogPaths

variable {a b z : ℂ} {p : Path a b} {r : ℝ} {S A : Set ℂ}
    {W Z : Branch} {u f : Fn}

/-- Take the zero sets on every sheet, with all four singular points. -/
def zeros : Set ℂ := {z | ∃ W, Sheets W z ∧ Y W z = 0}
def avoid := poles ∪ zeros

lemma count_on (h : ∀ z ∈ ball a r, Sheets W z) (hr : 0 < r) :
    ({z | Y W z = 0} ∩ ball a r).Countable := by
  have an : AnalyticOnNhd ℂ (Y W) (ball a r) := fun _ hz => (h _ hz).analytic
  have ne := (an.eqOn_zero_or_eventually_ne_zero_of_preconnected
    (convex_ball _ _).isPreconnected).resolve_left (fun e => nonconstant h hr ⟨0, e⟩)
  exact IsLindelof.of_coe.countable_of_isDiscrete (isDiscrete_of_codiscreteWithin ne)

lemma count_all (h : ∀ z ∈ ball a r, Sheets W z) (hr : 0 < r) :
    (zeros ∩ ball a r).Countable := by
  have c := countable_iUnion fun m : Turns =>
    count_on (fun z hz => (h z hz).translate m) hr
  apply c.mono
  rintro z ⟨⟨Z, hz, e⟩, hu⟩
  choose m hm using fun j => E_fiber ((hz j).val.trans (h z hu j).val.symm)
  exact mem_iUnion.mpr ⟨m, show Y (shifted W m) z = 0 by simpa only [Y, hm, shifted] using e, hu⟩

lemma countable_avoid : avoid.Countable := by
  refine poles_fin.countable.union ?_
  choose W hw using fun z : (polesᶜ : Set ℂ) => local_sheets z.property
  choose d hd onB using fun z => Metric.eventually_nhds_iff_ball.mp (hw z).near
  let U (z : (polesᶜ : Set ℂ)) := ball (z : ℂ) (d z)
  obtain ⟨T, count, eq⟩ := TopologicalSpace.isOpen_iUnion_countable U (fun _ => isOpen_ball)
  have c : (⋃ z ∈ T, zeros ∩ U z).Countable :=
    count.biUnion fun z _ => count_all (onB z) (hd z)
  apply c.mono
  intro z hz
  obtain ⟨G, h, _⟩ := show ∃ W, Sheets W z ∧ Y W z = 0 from hz
  have mem : z ∈ ⋃ i ∈ T, U i := by
    rw [eq]
    exact mem_iUnion.mpr ⟨⟨z, h.out⟩, mem_ball_self (hd _)⟩
  obtain ⟨i, hi, h'⟩ := mem_iUnion₂.mp mem
  exact mem_iUnion₂.mpr ⟨i, hi, hz, h'⟩

/-- All four logarithms and the root travel together. The affine arguments,
weighted sum and square-root equation are the very same expressions on
each disc along the path. -/
def SameSteps (p : Path a b) (W : Branch) (u : Fn) :=
  ∃ (G : I → Branch) (U : Family), Along p W G ∧ Live p U ∧ U 0 =ᶠ[𝓝 a] u ∧
    (∀ j, Carries p (W j) (G 1 j)) ∧ Carries p (Y W) (Y (G 1)) ∧ Carries p u (U 1) ∧
    ∀ t, ∃ d > 0, (∀ z ∈ ball (p t) d, Sheets (G t) z ∧ Root (G t) (U t) z) ∧
      Formula (ball (p t) d) (U t)

/-- The path condition in fld.formula.continues, specialized to this formula. -/
def Valid (S : Set ℂ) (W : Branch) (u : Fn) (A : Set ℂ) :=
  A.Countable ∧ ∀ {a b : ℂ} (p : Path a b), a ∈ S → Misses p A → SameSteps p W u

lemma valid_avoid (h : ∀ z ∈ S, Sheets W z) (k : ∀ z ∈ S, Root W u z) : Valid S W u avoid := by
  refine ⟨countable_avoid, ?_⟩
  intro a b p ha safe
  obtain ⟨B, t⟩ := lift_path (A := values W a) (fun j => (h a ha j).val)
    (p := p) (fun t hz => safe t (.inl hz))
  obtain ⟨G, l, _⟩ := t.realize (h _ ha)
  have nz (t) : Y (G t) (p t) ≠ 0 := fun e => safe t (.inr ⟨_, l.steps t, e⟩)
  obtain ⟨U, m, st, sq⟩ := l.sum.root (by decide : 0 < 2) nz (k _ ha).1
    ((k _ ha).2.trans (y_germ l.start).symm)
  refine ⟨G, U, l, m, st, fun j => (l.live j).use (l.start j) (.refl _ _),
    l.sum.use (y_germ l.start) (.refl _ _), m.use st (.refl _ _), fun t => ?_⟩
  have steps : ∀ᶠ z in 𝓝 (p t), Sheets (G t) z ∧ Root (G t) (U t) z :=
    (l.steps t).near.and ((m.an t).eventually_analyticAt.and (sq t).eventuallyEq_nhds)
  obtain ⟨d, hd, good⟩ := Metric.eventually_nhds_iff_ball.mp steps
  exact ⟨d, hd, good, root_formula (fun _ hz => (good _ hz).1) _ (fun _ hz => (good _ hz).2)⟩

lemma no_square (h : Sheets Z b) (e : Y Z b = 0) (ne : R b ≠ 0)
    (df : AnalyticAt ℂ f b) (sq : (fun z => f z * f z) =ᶠ[𝓝 b] Y Z) : False := by
  have n : f b * f b = 0 := sq.eq_of_nhds.trans e
  have v : f b = 0 := (mul_eq_zero.mp n).elim id id
  have d := df.differentiableAt.hasDerivAt
  have eq := h.der.unique ((d.mul d).congr_of_eventuallyEq sq.symm)
  exact ne (by simpa [v] using eq)

lemma blocked (h : Root W u a) (c : Carries p (Y W) (Y Z)) (k : Sheets Z b)
    (e : Y Z b = 0) (ne : R b ≠ 0) : ¬ ∃ g, Carries p u g := by
  rintro ⟨_, U, r, cont, _⟩
  have l : Live p U :=
    ⟨fun t => (cont.hol t).analyticOnNhd isOpen_ball _ (mem_ball_self (cont.pos t)),
      fun t => (cont.near t).mono fun _ ht => ht.2⟩
  have start := cont.start
  rw [p.source] at start
  have sq : U 0 * U 0 =ᶠ[𝓝 a] Y W := by
    filter_upwards [start, h.2] with z hz he
    simpa only [Pi.mul_apply, hz, pow_two] using he
  have an := l.an 1
  rw [p.target] at an
  exact no_square k e ne an (((l.mul l).use sq (.refl _ _)).unique c)

end Arche.Lessons.Astra.FldFormulas5.Places
