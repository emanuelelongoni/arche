import Arche.Lessons.Next.N4Mapping.Ascoli
import Arche.Lessons.Contractions.Peano

/-!
Approximate solutions of `x' = F(t, x)`: a subsequence converges uniformly, and each limit is a
solution. The interval is `[a, a + h]`, the closed ball has the centre `p` and the radius `r`. Functions
of the time are functions on `ℝ` of which only the values on the interval count. From
`Contractions.Picard` we take `motion a b p r F x` (the function `x` is a solution on `[a, b]` with values
in the ball) and its integral equation, from `Contractions.Peano` the abbreviation
`good a b p r x` (continuous on `[a, b]` with values in the ball).
-/

open Set Filter Topology Metric

namespace Arche.Lessons.Next.N4Mapping.Attempts

open Arche.Lessons.Contractions.Picard (motion equation)
open Arche.Lessons.Contractions.Peano (good update variation passIntegral)
open Ascoli (CommonMargin values)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  {a h r : ℝ} {p : E} {F : ℝ × E → E}

/-- A sequence of attempts: continuous functions `[a, a + h] → B` that satisfy the integral equation
up to the errors `e k`, which tend to `0`. -/
structure IsAttempts (a h : ℝ) (p : E) (r : ℝ) (F : ℝ × E → E) (X : ℕ → ℝ → E) (e : ℕ → ℝ) : Prop where
  cont : ∀ k, ContinuousOn (X k) (Icc a (a + h))
  maps : ∀ k, MapsTo (X k) (Icc a (a + h)) (closedBall p r)
  small : Tendsto e atTop (𝓝 0)
  error : ∀ k, ∀ t ∈ Icc a (a + h), ‖X k t - p - ∫ s in a..t, F (s, X k s)‖ ≤ e k

namespace IsAttempts
variable {X : ℕ → ℝ → E} {e : ℕ → ℝ}

omit [ProperSpace E] in
theorem good (A : IsAttempts a h p r F X e) (k : ℕ) : good a (a + h) p r (X k) := ⟨A.cont k, A.maps k⟩

omit [ProperSpace E] in
/-- A subsequence of attempts consists of attempts. -/
theorem sub (A : IsAttempts a h p r F X e) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    IsAttempts a h p r F (fun k => X (φ k)) (fun k => e (φ k)) :=
  ⟨fun _ => A.cont _, fun _ => A.maps _, A.small.comp hφ.tendsto_atTop, fun _ => A.error _⟩

omit [ProperSpace E] in
/-- Step 1: the speed bound for attempts, up to twice the error. -/
theorem speed (A : IsAttempts a h p r F X e) (cf : ContinuousOn F (Icc a (a + h) ×ˢ closedBall p r))
    {M : ℝ} (bd : ∀ t ∈ Icc a (a + h), ∀ z ∈ closedBall p r, ‖F (t, z)‖ ≤ M) (k : ℕ) {s t : ℝ}
    (hs : s ∈ Icc a (a + h)) (ht : t ∈ Icc a (a + h)) :
    dist (X k t) (X k s) ≤ M * |t - s| + 2 * e k := by
  have near : ∀ u ∈ Icc a (a + h), dist (X k u) (update a p F (X k) u) ≤ e k := by
    intro u hu
    rw [dist_eq_norm, update, ← sub_sub]
    exact A.error k u hu
  have h1 := variation cf bd (A.good k) ht hs
  have h2 := near s hs
  rw [dist_comm] at h2
  linarith [near t ht, dist_triangle4 (X k t) (update a p F (X k) t) (update a p F (X k) s) (X k s)]

/-- The attempts as members of `C([a, a + h], E)`. -/
def res (A : IsAttempts a h p r F X e) (k : ℕ) : C(Icc a (a + h), E) :=
  ⟨fun t => X k t, continuousOn_iff_continuous_domRestrict.1 (A.cont k)⟩

/-- Step 1: the attempts have a common margin at each time. -/
theorem margin (A : IsAttempts a h p r F X e) (cf : ContinuousOn F (Icc a (a + h) ×ˢ closedBall p r))
    (t : Icc a (a + h)) : CommonMargin (range A.res) t := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_closedBall p r)).exists_bound_of_continuousOn cf
  have bd : ∀ t ∈ Icc a (a + h), ∀ z ∈ closedBall p r, ‖F (t, z)‖ ≤ |M| :=
    fun t ht z hz => (hM (t, z) ⟨ht, hz⟩).trans (le_abs_self M)
  intro ε hε
  -- after `N` the errors are small
  obtain ⟨N, hN⟩ := eventually_atTop.1 (A.small.eventually_lt_const (show 0 < ε / 4 by linarith))
  -- the finitely many first functions are continuous at `t`
  have first : ∀ᶠ s in 𝓝 t, ∀ k ∈ Finset.range N, dist (A.res k s) (A.res k t) < ε := by
    rw [Finset.eventually_all]
    exact fun k _ => Metric.continuous_iff'.1 (A.res k).continuous t ε hε
  have later : ∀ᶠ s : Icc a (a + h) in 𝓝 t, |M| * |(s : ℝ) - t| < ε / 2 := by
    have c : Continuous fun s : Icc a (a + h) => |M| * |(s : ℝ) - t| := by fun_prop
    have := (c.tendsto t).eventually_lt_const (u := ε / 2) (by simpa using hε)
    exact this
  obtain ⟨U, hU, ho, ht⟩ := _root_.eventually_nhds_iff.1 (first.and later)
  refine ⟨U, ho, ht, ?_⟩
  rintro s hs _ ⟨k, rfl⟩
  rcases lt_or_ge k N with hk | hk
  · exact (hU s hs).1 k (Finset.mem_range.2 hk)
  · have h1 := A.speed cf bd k t.2 s.2
    change dist (X k s) (X k t) < ε
    linarith [(hU s hs).2, hN k hk]

/-- Step 1, part (a): a subsequence converges uniformly, by the theorem of Ascoli. -/
theorem subsequence (hh : 0 < h) (A : IsAttempts a h p r F X e)
    (cf : ContinuousOn F (Icc a (a + h) ×ˢ closedBall p r)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ x : ℝ → E,
      TendstoUniformlyOn (fun k => X (φ k)) x atTop (Icc a (a + h)) := by
  have hab : a ≤ a + h := by linarith
  have : Nonempty (Icc a (a + h)) := ⟨⟨a, left_mem_Icc.2 hab⟩⟩
  have vals (t : Icc a (a + h)) : IsCompact (closure (values (range A.res) t)) := by
    refine (isCompact_closedBall p r).of_isClosed_subset isClosed_closure
      (closure_minimal ?_ isClosed_closedBall)
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact A.maps k t.2
  obtain ⟨φ, hφ, g, hg⟩ :=
    (Ascoli.ascoli (range A.res)).2.1 (A.margin cf) vals A.res mem_range_self
  refine ⟨φ, hφ, fun t => g (projIcc a (a + h) hab t), ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.1 hg ε hε] with k hk t ht
  rw [projIcc_of_mem hab ht]
  exact hk ⟨t, ht⟩

/-- Step 2, part (b): the limit of the attempts is a solution. -/
theorem limit (hh : 0 < h) (A : IsAttempts a h p r F X e)
    (cf : ContinuousOn F (Icc a (a + h) ×ˢ closedBall p r)) {x : ℝ → E}
    (lim : TendstoUniformlyOn X x atTop (Icc a (a + h))) : motion a (a + h) p r F x := by
  have hx : Contractions.Peano.good a (a + h) p r x :=
    ⟨lim.continuousOn (Frequently.of_forall A.cont), fun t ht =>
      isClosed_closedBall.mem_of_tendsto (lim.tendsto_at ht) (Eventually.of_forall fun k => A.maps k ht)⟩
  have uc := (isCompact_Icc.prod (isCompact_closedBall p r)).uniformContinuousOn_of_continuous cf
  refine (equation (by linarith) cf hx.2).2 ⟨hx.1, fun t ht => ?_⟩
  -- the integrals converge, because the law is uniformly continuous
  have ints := passIntegral uc hx A.good (Metric.tendstoUniformlyOn_iff.1 lim) ht
  have zero : Tendsto (fun k => X k t - update a p F (X k) t) atTop (𝓝 0) :=
    squeeze_zero_norm (fun k => by rw [update, ← sub_sub]; exact A.error k t ht) A.small
  exact sub_eq_zero.1 (tendsto_nhds_unique ((lim.tendsto_at ht).sub ints) zero)

/-- Step 3, part (c): if there is only one solution, all attempts converge to it. -/
theorem converge (hh : 0 < h) (A : IsAttempts a h p r F X e)
    (cf : ContinuousOn F (Icc a (a + h) ×ˢ closedBall p r)) {x : ℝ → E}
    (uniq : ∀ y, motion a (a + h) p r F y → EqOn y x (Icc a (a + h))) :
    TendstoUniformlyOn X x atTop (Icc a (a + h)) := by
  by_contra no
  rw [Metric.tendstoUniformlyOn_iff] at no
  push Not at no
  obtain ⟨η, hη, far⟩ := no
  obtain ⟨φ, hφ, hfar⟩ := extraction_of_frequently_atTop far
  obtain ⟨ψ, hψ, y, hy⟩ := (A.sub hφ).subsequence hh cf
  have eq := uniq y (((A.sub hφ).sub hψ).limit hh cf hy)
  obtain ⟨k, hk⟩ := (Metric.tendstoUniformlyOn_iff.1 hy η hη).exists
  obtain ⟨t, ht, hd⟩ := hfar (ψ k)
  have := hk t ht
  rw [eq ht] at this
  exact hd.not_gt this

end IsAttempts

/-- The solutions as a set in `C([a, a + h], E)`. -/
def solutions (a h : ℝ) (p : E) (r : ℝ) (F : ℝ × E → E) : Set C(Icc a (a + h), E) :=
  {g | ∃ x, motion a (a + h) p r F x ∧ ∀ t : Icc a (a + h), g t = x t}

omit [ProperSpace E] in
/-- Step 4: solutions are attempts without error. -/
theorem attempts_of_solutions [CompleteSpace E] (hh : 0 < h)
    (cf : ContinuousOn F (Icc a (a + h) ×ˢ closedBall p r)) {X : ℕ → ℝ → E}
    (hX : ∀ k, motion a (a + h) p r F (X k)) : IsAttempts a h p r F X fun _ => 0 := by
  have eq := fun k => (equation (by linarith) cf (hX k).1).1 (hX k)
  refine ⟨fun k => (eq k).1, fun k => (hX k).1, tendsto_const_nhds, fun k t ht => ?_⟩
  rw [sub_sub, ← (eq k).2 t ht, sub_self, norm_zero]

/-- Step 4, part (d): the set of all solutions is compact. -/
theorem solutions_compact (hh : 0 < h) (cf : ContinuousOn F (Icc a (a + h) ×ˢ closedBall p r)) :
    IsCompact (solutions a h p r F) := by
  apply IsSeqCompact.isCompact
  intro u hu
  choose X hX hXu using hu
  have A := attempts_of_solutions hh cf hX
  obtain ⟨φ, hφ, x, hx⟩ := A.subsequence hh cf
  have mx := (A.sub hφ).limit hh cf hx
  have cx : ContinuousOn x (Icc a (a + h)) := fun t ht => (mx.2.2 t ht).continuousWithinAt
  refine ⟨⟨fun t => x t, continuousOn_iff_continuous_domRestrict.1 cx⟩, ⟨x, mx, fun _ => rfl⟩, φ, hφ, ?_⟩
  rw [ContinuousMap.tendsto_iff_tendstoUniformly, Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hx ε hε] with k hk t
  rw [Function.comp_apply, hXu]
  exact hk t t.2

/-- `top.mapping.attempts.proof`, with `ℝⁿ` replaced by any normed space whose closed balls are compact.
(a) A subsequence of the attempts converges uniformly. (b) If a subsequence converges uniformly, its
limit is a solution. (c) If there is only one solution, the whole sequence converges uniformly to it.
(d) The set of all solutions is compact in `C([a, a + h], E)`, and so is the set of their values at each
time. -/
theorem attempts (hh : 0 < h) (cf : ContinuousOn F (Icc a (a + h) ×ˢ closedBall p r)) :
    (∀ X e, IsAttempts a h p r F X e →
      (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ x : ℝ → E,
        TendstoUniformlyOn (fun k => X (φ k)) x atTop (Icc a (a + h))) ∧
      (∀ φ : ℕ → ℕ, StrictMono φ → ∀ x : ℝ → E,
        TendstoUniformlyOn (fun k => X (φ k)) x atTop (Icc a (a + h)) →
          motion a (a + h) p r F x) ∧
      ∀ x, motion a (a + h) p r F x →
        (∀ y, motion a (a + h) p r F y → EqOn y x (Icc a (a + h))) →
          TendstoUniformlyOn X x atTop (Icc a (a + h))) ∧
    IsCompact (solutions a h p r F) ∧
    ∀ t ∈ Icc a (a + h), IsCompact {v | ∃ x, motion a (a + h) p r F x ∧ x t = v} := by
  refine ⟨fun X e A => ⟨A.subsequence hh cf, fun φ hφ x => (A.sub hφ).limit hh cf,
    fun x _ => A.converge hh cf⟩, solutions_compact hh cf, fun t ht => ?_⟩
  -- the value at `t` is a continuous function of the solution
  have im := (solutions_compact hh cf).image
    (continuous_eval_const (⟨t, ht⟩ : Icc a (a + h)) : Continuous fun g : C(Icc a (a + h), E) => g ⟨t, ht⟩)
  suffices eq : {v | ∃ x, motion a (a + h) p r F x ∧ x t = v} =
      (fun g : C(Icc a (a + h), E) => g ⟨t, ht⟩) '' solutions a h p r F by rwa [eq]
  ext v
  constructor
  · rintro ⟨x, hx, rfl⟩
    have cx : ContinuousOn x (Icc a (a + h)) := fun t ht => (hx.2.2 t ht).continuousWithinAt
    exact ⟨⟨fun t => x t, continuousOn_iff_continuous_domRestrict.1 cx⟩, ⟨x, hx, fun _ => rfl⟩, rfl⟩
  · rintro ⟨g, ⟨x, hx, hg⟩, rfl⟩
    exact ⟨x, hx, (hg ⟨t, ht⟩).symm⟩

end Arche.Lessons.Next.N4Mapping.Attempts
