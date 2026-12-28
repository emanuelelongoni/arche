import Arche.Lessons.Astra.FldFormulas5.Places
import Arche.Lessons.ComplexAnalysis.OpenMapping

/-! A simple zero in each disc, and density for every set of places to avoid. -/

noncomputable section
namespace Arche.Lessons.Astra.FldFormulas5.Dense
open Set Filter Metric
open scoped Topology unitInterval
open Arche.Lessons.Astra.FldFormulas5.Shared

open Arche.Lessons.Astra.FldFormulas5.LogSheets Arche.Lessons.Astra.FldFormulas5.LogPaths

variable {a b z : ℂ} {p : Path a b} {r : ℝ} {S A : Set ℂ}
    {W Z : Branch} {u f : Fn}
open Arche.Lessons.Astra.FldFormulas5.Places

lemma hit (h : ∀ z ∈ ball b r, Sheets Z z) (hr : 0 < r) :
    IsOpen (Y Z '' ball b r) ∧ ∃ z ∈ ball b r, ∃ m, Y Z z = -shift m := by
  have ne : (ball b r).Nonempty := ⟨_, mem_ball_self hr⟩
  have o := (Arche.Lessons.ComplexAnalysis.OpenMapping.openImage isOpen_ball
    ⟨ne, (convex_ball b r).isPreconnected⟩ (f := Y Z)
    (fun z hz => (h _ hz).analytic.differentiableAt.differentiableWithinAt) (nonconstant h hr)).1
  obtain ⟨_, ⟨m, rfl⟩, z, hz, e⟩ := dense_sums.exists_mem_open o (ne.image _)
  exact ⟨o, z, hz, -m, by rw [negative, neg_neg, e]⟩

/-- The extra countable set may even be dense outside the target disc.
The final segment stays inside that disc, so the complete path avoids it. -/
lemma reach (h : Sheets W a) (count : A.Countable) (ha : a ∉ A)
    (hr : 0 < r) (clear : ball b r ⊆ Aᶜ) :
    ∃ z ∈ ball b r, ∃ (p : Path a z) (Z : Branch), Misses p (A ∪ poles) ∧
      (∀ j, Carries p (W j) (Z j)) ∧ Carries p (Y W) (Y Z) ∧
      Sheets Z z ∧ Y Z z = 0 ∧ R z ≠ 0 := by
  obtain ⟨x, nx, hx⟩ := (bad_fin.countable.dense_compl ℝ).exists_mem_open
    (U := ball b r) isOpen_ball ⟨_, mem_ball_self hr⟩
  have ax : a ∉ A ∪ poles := fun e => e.elim ha h.out
  have bx : x ∉ A ∪ poles := fun e => e.elim (clear hx) (fun u => nx (.inl u))
  obtain ⟨p, hp⟩ := connect (count.union poles_fin.countable) ax bx
  obtain ⟨B, t⟩ := lift_path (A := values W a) (p := p) (fun j => (h j).val)
    (fun i e => hp i (.inr e))
  obtain ⟨G, along, eq⟩ := t.realize h
  have k := along.steps 1
  rw [p.target] at k
  obtain ⟨d, hd, sub⟩ := Metric.eventually_nhds_iff_ball.mp
    (k.near.and ((isOpen_ball.eventually_mem hx).and (bad_fin.isClosed.isOpen_compl.eventually_mem nx)))
  obtain ⟨_, z, hz, m, e⟩ := hit (fun y hy => (sub y hy).1) hd
  have seg (i : I) : Path.segment x z i ∈ ball x d := by
    apply (convex_ball _ _).segment_subset (mem_ball_self hd) hz
    rw [← Path.range_segment]
    exact mem_range_self i
  have hs : Misses (Path.segment x z) (A ∪ poles) := fun i f =>
    f.elim (clear (sub _ (seg i)).2.1) (fun u => (sub _ (seg i)).2.2 (.inl u))
  have finish := within_branch (Path.segment x z) (fun i => (sub _ (seg i)).1)
  rw [eq] at finish
  obtain ⟨l, safe, w⟩ := loops count ax m
  have tl := lift_loop (A := values W a) (fun j => (h j).val) w
  have tr : Trip ((l.trans p).trans (Path.segment x z)) (values W a)
      (values (shifted (G 1) m) z) := (tl.trans (t.translate m)).trans (finish.translate m)
  have f := (sub z hz).1.translate m
  obtain ⟨c, y⟩ := tr.carries h f
  exact ⟨z, (sub z hz).2.1, _, _, (safe.trans hp).trans hs, c, y, f,
    by rw [Y_shift, e, neg_add_cancel], fun u => (sub z hz).2.2 (.inr u)⟩

lemma every_disc (h : Initial W) (b : ℂ) (hr : 0 < r) :
    ∃ z ∈ ball b r, ∃ (p : Path (0 : ℂ) z) (Z : Branch),
      Misses p poles ∧ (∀ j, Carries p (W j) (Z j)) ∧ Carries p (Y W) (Y Z) ∧
      Sheets Z z ∧ Y Z z = 0 ∧ R z ≠ 0 ∧
      ¬ ∃ u, Root Z u z := by
  obtain ⟨z, hz, p, Z, safe, tr, y, k, e, ne⟩ :=
    reach (h.1 0 (mem_ball_self one_pos)) countable_empty (notMem_empty _) hr
      (b := b) (by simp)
  refine ⟨z, hz, p, Z, fun t u => safe t (.inr u), tr, y, k, e, ne, ?_⟩
  rintro ⟨f, an, eq⟩
  exact no_square k e ne an (by simpa only [pow_two] using eq)

lemma dense_of_paths (o : IsOpen S) (n : S.Nonempty) (h : ∀ z ∈ S, Sheets W z)
    (k : ∀ z ∈ S, Root W u z) (ct : A.Countable)
    (paths : ∀ {a b : ℂ} (p : Path a b), a ∈ S → Misses p A → ∃ g, Carries p u g) :
    Dense A := by
  obtain ⟨a, ha, hs⟩ := (ct.dense_compl ℝ).exists_mem_open o n
  apply Metric.dense_iff.mpr
  intro b r hr
  by_contra e
  have clear : ball b r ⊆ Aᶜ := fun x hx u => e ⟨x, hx, u⟩
  obtain ⟨z, _, p, Z, safe, _, y, hz, v, ne⟩ := reach (h a hs) ct ha hr clear
  exact blocked (k _ hs) y hz v ne (paths p hs (fun t u => safe t (.inl u)))

lemma consequence (o : IsOpen S) (n : S.Nonempty) (h : ∀ z ∈ S, Sheets W z)
    (k : ∀ z ∈ S, Root W u z) (v : Valid S W u A) :
    Dense A ∧ interior Aᶜ = ∅ ∧ ¬ IsClosed A ∧ ¬ IsDiscrete A := by
  have d : Dense A := by
    apply dense_of_paths o n h k v.1
    intro a b p ha safe
    obtain ⟨_, U, _, _, _, _, _, e, _⟩ := v.2 p ha safe
    exact ⟨U 1, e⟩
  refine ⟨d, d.interior_compl, fun cl => ?_, fun disc => ?_⟩
  · have c := v.1
    rw [← cl.closure_eq, d.closure_eq] at c
    obtain ⟨x, e⟩ := (c.dense_compl ℝ).nonempty
    exact e (mem_univ x)
  · obtain ⟨a, ha⟩ := d.nonempty
    obtain ⟨V, hv, e⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp disc a ha
    have mem : a ∈ V ∩ A := by simp [e]
    obtain ⟨x, ⟨hx, ne⟩, h'⟩ := (d.sdiff_singleton a).exists_mem_open hv ⟨a, mem.1⟩
    exact ne (e ▸ (show x ∈ V ∩ A from ⟨h', hx⟩))

lemma sums_eq : sums = {s | ∃ a b c d : ℤ,
    s = a + (Real.sqrt 2 : ℂ)*b + Complex.I*(c + (Real.sqrt 3 : ℂ)*d)} := by
  ext s
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨m 0, m 1, m 2, m 3, rfl⟩
  · rintro ⟨a, b, c, d, rfl⟩
    exact ⟨![a,b,c,d], rfl⟩

lemma not_zero (h : Initial W) : ∃ a ∈ D, Y W a ≠ 0 := by
  by_contra! e
  exact nonconstant h.1 one_pos ⟨0, fun z hz => e z hz⟩

/-- All conclusions about the original branch, including arbitrary choices
of the local square root and arbitrary countable sets of places to avoid. -/
structure Conclusions (W : Branch) : Prop where
  logs : (∀ j, Formula D (W j)) ∧ Formula D (Y W)
  valuesAtZero : ∀ j, W j 0 = 0
  normalized : ∀ Z, Initial Z → ∀ j, EqOn (W j) (Z j) D
  nonzero : ∃ a ∈ D, Y W a ≠ 0
  localRoot : ∀ a ∈ D, Y W a ≠ 0 →
    ∃ (r : ℝ) (u : Fn), 0 < r ∧ ball a r ⊆ D ∧ (∀ z ∈ ball a r, Y W z ≠ 0) ∧
      (∀ z ∈ ball a r, Root W u z) ∧ Formula (ball a r) u
  one : ∀ (i : J) (p : Path (0 : ℂ) 0), (∀ j, Winds p (pole j) (turn i 1 j)) →
    Carries p (W i) (fun z => W i z + 1) ∧ ∀ j, j ≠ i → Carries p (W j) (W j)
  many : ∀ m : Turns, ∃ p : Path (0 : ℂ) 0, Misses p poles ∧ (∀ j, Winds p (pole j) (m j)) ∧
    (∀ j, Carries p (W j) (fun z => W j z + m j)) ∧ Carries p (Y W) (fun z => Y W z + shift m)
  simple : ∀ b : ℂ, ∀ r > 0, ∃ z ∈ ball b r, ∃ (p : Path (0 : ℂ) z) (Z : Branch),
    Misses p poles ∧ (∀ j, Carries p (W j) (Z j)) ∧ Carries p (Y W) (Y Z) ∧
    Sheets Z z ∧ Y Z z = 0 ∧ R z ≠ 0 ∧ ¬ ∃ u, Root Z u z
  places : ∀ (S : Set ℂ) (u : Fn), IsOpen S → S.Nonempty → S ⊆ D →
    (∀ z ∈ S, Root W u z) → Formula S u ∧ Valid S W u avoid ∧
      ∀ A, Valid S W u A → Dense A ∧ interior Aᶜ = ∅ ∧ ¬ IsClosed A ∧ ¬ IsDiscrete A

lemma conclusions (h : Initial W) : Conclusions W := by
  have st := h.1 0 (mem_ball_self one_pos)
  refine ⟨formulas h.1, h.2, fun _ => initial_unique h, not_zero h, fun _ => near_root h,
    fun i _ => one_turn st i, ?_, fun b _ => every_disc h b, ?_⟩
  · intro m
    simpa only [empty_union] using independent st countable_empty (notMem_empty _) m
  · intro S u o n sub k
    have d : ∀ z ∈ S, Sheets W z := fun _ hz => h.1 _ (sub hz)
    exact ⟨root_formula d u k, valid_avoid d k, fun _ => consequence o n d k⟩

theorem certificate :
    (∃ W, Initial W) ∧ (∀ W, Initial W → Conclusions W) ∧
    sums = {s | ∃ a b c d : ℤ,
      s = a + (Real.sqrt 2 : ℂ)*b + Complex.I*(c + (Real.sqrt 3 : ℂ)*d)} ∧
    Dense sums ∧
    (∀ W z, Sheets W z → (∀ j, HasDerivAt (W j) (1 / (period * (z - pole j))) z) ∧
      HasDerivAt (Y W) (R z) z) ∧
    (∀ z ∉ poles, Q.eval z ≠ 0 ∧ R z = P.eval z / Q.eval z) ∧
    (∃ f : Fn, AnalyticAt ℂ f 1 ∧ f 1 ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] (1 : ℂ), R z * (z-1) = f z) ∧ {z | R z = 0}.Finite ∧
    (∀ (a : ℂ) (W : Branch) (u : Fn), Sheets W a → Root W u a →
      ∀ (b : ℂ) (r : ℝ), 0 < r → ∃ z ∈ ball b r, ∃ (p : Path a z) (Z : Branch),
        Misses p poles ∧ Carries p (Y W) (Y Z) ∧ Sheets Z z ∧ Y Z z = 0 ∧
        R z ≠ 0 ∧ ¬ ∃ g, Carries p u g) := by
  refine ⟨initial, fun _ => conclusions, sums_eq, dense_sums, fun _ _ h =>
    ⟨fun j => (h j).der, h.der⟩, fun _ => rational, simple_pole, finite_zeros, ?_⟩
  intro a W u h k b r hr
  obtain ⟨z, hz, p, Z, safe, _, y, f, e, ne⟩ :=
    reach h countable_empty (notMem_empty _) hr (b := b) (by simp)
  exact ⟨z, hz, p, Z, fun t v => safe t (.inr v), y, f, e, ne, blocked k y f e ne⟩

end Arche.Lessons.Astra.FldFormulas5.Dense
