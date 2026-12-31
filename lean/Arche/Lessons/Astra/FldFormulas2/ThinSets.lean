import Arche.Lessons.Astra.FldFormulas2.Shared
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! Countable unions of local analytic zero sets in complex Euclidean space.
The real locus is handled by the identity theorem on complex lines and Baire. -/

noncomputable section
namespace Arche.Lessons.Astra.FldFormulas2.ThinSets

open Set Metric Filter Topology
open scoped unitInterval
open Shared WithLp

abbrev Space (n : ℕ) := EuclideanSpace ℂ (Fin n)
abbrev RealVec (n : ℕ) := Fin n → ℝ
abbrev FunctionN (n : ℕ) := Space n → ℂ

variable {n : ℕ} {S T : Set (Space n)} {x : Space n}

structure Test (n : ℕ) where
  centre : Space n
  r : ℝ
  pos : 0 < r
  f : FunctionN n
  hol : AnalyticOnNhd ℂ f (ball centre r)
  nz : ∃ z ∈ ball centre r, f z ≠ 0

def Test.zeros (p : Test n) := {z ∈ ball p.centre p.r | p.f z = 0}

def Thin (S : Set (Space n)) : Prop :=
  ∃ L : Set (Test n), L.Countable ∧ ∀ x ∈ S, ∃ p ∈ L, x ∈ p.zeros

lemma Thin.mono (h : Thin S) (s : T ⊆ S) : Thin T := by
  obtain ⟨L, c, cov⟩ := h
  exact ⟨L, c, fun x m => cov x (s m)⟩

lemma union {ι : Type} [Countable ι] {s : ι → Set (Space n)} (hs : ∀ i, Thin (s i)) :
    Thin (⋃ i, s i) := by
  choose L cnt cov using hs
  refine ⟨⋃ i, L i, countable_iUnion cnt, fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  obtain ⟨p, hp, m⟩ := cov i x hi
  exact ⟨p, mem_iUnion.mpr ⟨i, hp⟩, m⟩

/-- Countably many basis balls suffice, even when the function is
holomorphic only near the points under consideration. -/
lemma local_zero (f : FunctionN n) (hol : ∀ x ∈ S, AnalyticAt ℂ f x)
    (zero : ∀ x ∈ S, f x = 0)
    (nz : ∀ x ∈ S, ¬ ∀ᶠ z in 𝓝 x, f z = 0) : Thin S := by
  let ok (j : Key) := AnalyticOnNhd ℂ f (basic (Space n) j) ∧
    ∃ z ∈ basic (Space n) j, f z ≠ 0
  let tests : {j // ok j} → Test n := fun j =>
    ⟨TopologicalSpace.denseSeq _ j.val.1, radius j.val, radius_pos _, f, j.2.1, j.2.2⟩
  refine ⟨range tests, countable_range _, fun x hx => ?_⟩
  obtain ⟨j, hj, sub⟩ := basis _ (hol x hx).eventually_analyticAt
  have good : ok j := by
    refine ⟨fun y hy => sub hy, ?_⟩
    by_contra! h
    exact nz x hx ((isOpen_ball.eventually_mem hj).mono h)
  exact ⟨_, mem_range_self (f := tests) ⟨j, good⟩, hj, zero x hx⟩

/-! ### Uniqueness from the real locus -/

def embed (x : RealVec n) : Space n := toLp 2 fun i => (x i : ℂ)
def re (w : Space n) : RealVec n := fun i => (w i).re
def im (w : Space n) : RealVec n := fun i => (w i).im

@[fun_prop] lemma embed_cont : Continuous (@embed n) :=
  (PiLp.continuous_toLp _ _).comp (continuous_pi fun i =>
    Complex.continuous_ofReal.comp (continuous_apply i))

@[fun_prop] lemma re_cont : Continuous (@re n) :=
  continuous_pi fun i => Complex.continuous_re.comp (PiLp.continuous_apply _ _ i)

@[fun_prop] lemma im_cont : Continuous (@im n) :=
  continuous_pi fun i => Complex.continuous_im.comp (PiLp.continuous_apply _ _ i)

def cross (w : Space n) (t : ℂ) := embed (re w) + t • embed (im w)

lemma cross_real (w : Space n) (t : ℝ) :
    cross w t = embed (re w + t • im w) := by
  ext1 i
  simp [cross, embed, Pi.add_apply, Pi.smul_apply]

lemma cross_I (w : Space n) : cross w Complex.I = w := by
  ext1 i
  simp [cross, embed, re, im, mul_comm Complex.I]

lemma cross_start (u : RealVec n) (t : ℂ) : cross (embed u) t = embed u := by
  ext1 i
  simp [cross, embed, re, im]

lemma along_reals {g : Fn} (h : AnalyticAt ℂ g 0)
    (z : ∀ᶠ t : ℝ in 𝓝 0, g t = 0) : ∀ᶠ t in 𝓝 (0 : ℂ), g t = 0 := by
  have T : Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      rw [← Complex.ofReal_zero]
      exact Complex.continuous_ofReal.continuousAt.continuousWithinAt,
      eventually_mem_nhdsWithin.mono fun t ht => Complex.ofReal_ne_zero.mpr ht⟩
  apply (h.frequently_eq_iff_eventually_eq (analyticAt_const (v := (0 : ℂ)))).mp
  exact T.frequently (z.filter_mono nhdsWithin_le_nhds).frequently

/-- A real open patch of zeros forces a complex open patch of zeros.
For every nearby w use the complex line re w + t im w, from 0 to I. -/
lemma Test.no_open (p : Test n) {x : RealVec n} (m : embed x ∈ ball p.centre p.r)
    (z : ∀ᶠ u in 𝓝 x, p.f (embed u) = 0) : False := by
  let G : Space n × ℂ → Space n := fun u => cross u.1 u.2
  have hc : Continuous G := by unfold G cross; fun_prop
  have sub : {embed x} ×ˢ closedBall (0 : ℂ) 2 ⊆ G ⁻¹' ball p.centre p.r := by
    rintro ⟨w, t⟩ ⟨(rfl : w = embed x), _⟩
    change cross (embed x) t ∈ ball p.centre p.r
    rwa [cross_start]
  obtain ⟨U, V, hu, _, u, v, uv⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_closedBall _ _) (isOpen_ball.preimage hc) sub
  have near : ∀ᶠ w in 𝓝 (embed x), p.f w = 0 := by
    have e : re (embed x) = x := by ext; simp [re, embed]
    have T : Tendsto re (𝓝 (embed x)) (𝓝 x) := e ▸ re_cont.continuousAt
    filter_upwards [hu.eventually_mem (u rfl), T.eventually z.eventually_nhds] with w hw hz
    let g : Fn := fun t => p.f (cross w t)
    have ag : AnalyticOnNhd ℂ g (ball 0 2) := by
      intro t ht
      have mt : cross w t ∈ ball p.centre p.r := uv (a := (w,t)) ⟨hw, v (ball_subset_closedBall ht)⟩
      exact (p.hol _ mt).comp
        (analyticAt_const.fun_add (analyticAt_id.fun_smul analyticAt_const))
    have tn : Tendsto (fun t : ℝ => re w + t • im w) (𝓝 0) (𝓝 (re w)) := by
      have c : Continuous fun t : ℝ => re w + t • im w := by fun_prop
      simpa only [zero_smul, add_zero] using c.tendsto 0
    have m0 : (0 : ℂ) ∈ ball (0 : ℂ) 2 := mem_ball_self (by norm_num)
    have g0 : ∀ᶠ t : ℝ in 𝓝 0, g t = 0 := by
      filter_upwards [tn.eventually hz] with t ht
      simpa only [g, cross_real] using ht
    have eq := ag.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball _ _).isPreconnected m0 (along_reals (ag _ m0) g0)
    simpa only [g, cross_I] using eq (show Complex.I ∈ ball (0 : ℂ) 2 by
      norm_num [mem_ball])
  obtain ⟨w, hw, hne⟩ := p.nz
  exact hne (p.hol.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_ball _ _).isPreconnected m near hw)

lemma Test.real_dense (p : Test n) : Dense (closure (embed ⁻¹' p.zeros))ᶜ := by
  refine dense_iff_inter_open.mpr ?_
  rintro U hu ⟨x, hx⟩
  by_contra h
  have sub : U ⊆ closure (embed ⁻¹' p.zeros) := fun y hy =>
    by_contra fun nh => h ⟨y, hy, nh⟩
  obtain ⟨y, my, hy⟩ := ((mem_closure_iff_frequently.mp (sub hx)).and_eventually
    (hu.eventually_mem hx)).exists
  apply p.no_open my.1
  filter_upwards [hu.eventually_mem hy,
    embed_cont.continuousAt.eventually (isOpen_ball.eventually_mem my.1)] with w hw mw
  by_contra nw
  have ne := ((p.hol _ mw).continuousAt.comp embed_cont.continuousAt).eventually_ne nw
  obtain ⟨z, mz, nz⟩ := ((mem_closure_iff_frequently.mp (sub hw)).and_eventually ne).exists
  exact nz mz.2

theorem Thin.real_dense (h : Thin S) : Dense {x : RealVec n | embed x ∉ S} := by
  obtain ⟨L, cnt, cover⟩ := h
  have := cnt.to_subtype
  refine (dense_iInter_of_isOpen (fun _ : L => isClosed_closure.isOpen_compl)
    (fun p => p.1.real_dense)).mono ?_
  intro x hx m
  obtain ⟨p, hp, mp⟩ := cover _ m
  exact mem_iInter.mp hx ⟨p, hp⟩ (subset_closure mp)

end Arche.Lessons.Astra.FldFormulas2.ThinSets
