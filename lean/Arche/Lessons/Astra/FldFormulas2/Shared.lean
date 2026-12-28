import Arche.Lessons.EntirePaths.Monodromy
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Analytic transport of germs. Representatives are unrestricted away from
their points. We relate the local condition directly to continuation on discs. -/

noncomputable section
namespace Arche.Lessons.Astra.FldFormulas2.Shared

open Set Metric Filter Topology
open scoped unitInterval
open Arche.Lessons.EntirePaths

abbrev Fn := ℂ → ℂ

variable {γ : I → ℂ} {F G : I → Fn} {f g h : Fn} {a b d : ℂ}

structure Track (γ : I → ℂ) (F : I → Fn) : Prop where
  analytic : ∀ t, AnalyticAt ℂ (F t) (γ t)
  same : ∀ t, ∀ᶠ s in 𝓝 t, F s =ᶠ[𝓝 (γ s)] F t

lemma Track.restrict (u : Track γ F) {θ : I → I} (c : Continuous θ) :
    Track (γ ∘ θ) (F ∘ θ) :=
  ⟨fun _ => u.analytic _, fun _ => c.continuousAt.eventually (u.same _)⟩

lemma Track.cont (u : Track γ F) (c : Continuous γ) :
    Continuous (fun t => F t (γ t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact ((u.analytic t).continuousAt.comp c.continuousAt).congr
    ((u.same t).mono fun s e => e.self_of_nhds.symm)

lemma Track.discs (u : Track γ F) (c : Continuous γ) (start : F 0 =ᶠ[𝓝 (γ 0)] f) :
    ∃ r, EntirePaths.Shared.Continuation f γ F r := by
  choose r hr hol using fun t => (u.analytic t).exists_ball_analyticOnNhd
  exact ⟨r, hr, fun t => (hol t).differentiableOn, start,
    fun t => (c.continuousAt.eventually (ball_mem_nhds _ (hr t))).and (u.same t)⟩

lemma Track.finish (u : Track γ F) (v : Track γ G) (c : Continuous γ)
    (start : F 0 =ᶠ[𝓝 (γ 0)] G 0) : F 1 =ᶠ[𝓝 (γ 1)] G 1 := by
  obtain ⟨_, hu⟩ := u.discs c start
  obtain ⟨_, hv⟩ := v.discs c EventuallyEq.rfl
  exact Monodromy.onePath hu hv

lemma Track.fixed (H : ∀ t, AnalyticAt ℂ f (γ t)) : Track γ (fun _ => f) :=
  ⟨H, fun _ => .of_forall fun _ => .rfl⟩

/-- Paste a finite family of local continuations on closed parameter sets.
The agreement at the joints is agreement of germs, not just of values. -/
lemma glue {ι : Type} [Finite ι] (c : Continuous γ) (s : ι → Set I) (closed : ∀ i, IsClosed (s i))
    (cover : ∀ t, ∃ i, t ∈ s i) (H : ι → I → Fn)
    (hol : ∀ i t, t ∈ s i → AnalyticAt ℂ (H i t) (γ t))
    (loc : ∀ i t, t ∈ s i → ∀ᶠ v in 𝓝 t, v ∈ s i → H i v =ᶠ[𝓝 (γ v)] H i t)
    (eq : ∀ i j t, t ∈ s i → t ∈ s j → H i t =ᶠ[𝓝 (γ t)] H j t) :
    ∃ F, Track γ F ∧ ∀ i t, t ∈ s i → F t =ᶠ[𝓝 (γ t)] H i t := by
  choose pick hp using cover
  refine ⟨fun t => H (pick t) t, ⟨fun t => hol _ _ (hp t), fun t => ?_⟩,
    fun i t ht => eq _ _ t (hp t) ht⟩
  have one (i : ι) : ∀ᶠ v in 𝓝 t, v ∈ s i → H i v =ᶠ[𝓝 (γ v)] H (pick t) t := by
    by_cases h : t ∈ s i
    · have e := eq i (pick t) t h (hp t)
      filter_upwards [loc i t h, c.continuousAt.eventually e.eventuallyEq_nhds] with v hv ev hv'
      exact (hv hv').trans ev
    · exact ((closed i).isOpen_compl.eventually_mem h).mono fun _ e p => (e p).elim
  exact (eventually_all.mpr one).mono fun v e => e _ (hp v)

def Travel (α : Path a b) (f g : Fn) : Prop :=
  ∃ F, Track α F ∧ F 0 =ᶠ[𝓝 a] f ∧ F 1 =ᶠ[𝓝 b] g

lemma Travel.fixed {α : Path a b} (H : ∀ t, AnalyticAt ℂ f (α t)) : Travel α f f :=
  ⟨_, Track.fixed H, .rfl, .rfl⟩

lemma Travel.change {α : Path a b} {f' g' : Fn} (u : Travel α f g)
    (left : f =ᶠ[𝓝 a] f') (right : g =ᶠ[𝓝 b] g') : Travel α f' g' := by
  obtain ⟨F, t, s, e⟩ := u
  exact ⟨F, t, s.trans left, e.trans right⟩

lemma Travel.reverse {α : Path a b} (u : Travel α f g) : Travel α.symm g f := by
  obtain ⟨F, t, s, e⟩ := u
  refine ⟨_, t.restrict (θ := unitInterval.symm) (by fun_prop), ?_, ?_⟩
  · simpa using e
  · simpa using s

lemma Travel.join {α : Path a b} {β : Path b d} (u : Travel α f g) (v : Travel β g h) :
    Travel (α.trans β) f h := by
  obtain ⟨F, fT, fl, fr⟩ := u
  obtain ⟨G, gT, gl, gr⟩ := v
  let s : Bool → Set I
    | false => {t | (t : ℝ) ≤ 1/2}
    | true => {t | 1/2 ≤ (t : ℝ)}
  let l (t : I) := projIcc 0 1 zero_le_one (2 * (t : ℝ))
  let r (t : I) := projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1)
  let H : Bool → I → Fn
    | false => F ∘ l
    | true => G ∘ r
  let θ : Bool → I → ℂ
    | false => α ∘ l
    | true => β ∘ r
  have tr (i) : Track (θ i) (H i) := by
    cases i
    · exact fT.restrict (θ := l) (by unfold l; fun_prop)
    · exact gT.restrict (θ := r) (by unfold r; fun_prop)
  have part (i t) (m : t ∈ s i) : (α.trans β) t = θ i t := by
    cases i
    · exact ((α.trans β).extend_apply t.2).symm.trans (Path.extend_trans_of_le_half α β m)
    · exact ((α.trans β).extend_apply t.2).symm.trans (Path.extend_trans_of_half_le α β m)
  have middle (t) (l' : t ∈ s false) (r' : t ∈ s true) :
      H false t =ᶠ[𝓝 ((α.trans β) t)] H true t := by
    have e : (t : ℝ) = 1/2 := le_antisymm l' r'
    have lt : l t = 1 := by unfold l; rw [e, show 2 * (1/2 : ℝ) = 1 by norm_num]; rfl
    have rt : r t = 0 := by unfold r; rw [e, show 2 * (1/2 : ℝ) - 1 = 0 by norm_num]; rfl
    rw [part false t l']
    simpa [θ, H, lt, rt] using fr.trans gl.symm
  have cl (i) : IsClosed (s i) := by
    cases i
    · exact isClosed_le continuous_subtypeVal continuous_const
    · exact isClosed_le continuous_const continuous_subtypeVal
  have cov (t) : ∃ i, t ∈ s i :=
    (le_total (t : ℝ) (1/2)).elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
  have loc (i t) (_ : t ∈ s i) :
      ∀ᶠ w in 𝓝 t, w ∈ s i → H i w =ᶠ[𝓝 ((α.trans β) w)] H i t := by
    filter_upwards [(tr i).same t] with w hw m
    rwa [part i w m]
  have eq (i j t) (p : t ∈ s i) (q : t ∈ s j) :
      H i t =ᶠ[𝓝 ((α.trans β) t)] H j t := by
    cases i <;> cases j
    · rfl
    · exact middle t p q
    · exact (middle t q p).symm
    · rfl
  obtain ⟨J, hJ, he⟩ := glue (α.trans β).continuous s cl cov H
    (by intro i t m; rw [part i t m]; exact (tr i).analytic t) loc eq
  have e0 := he false 0 (by change ((0 : I) : ℝ) ≤ 1/2; norm_num)
  have e1 := he true 1 (by change 1/2 ≤ ((1 : I) : ℝ); norm_num)
  have l0 : l 0 = 0 := by simp [l]
  have r1 : r 1 = 1 := by norm_num [r]
  simp only [Path.source, Path.target, H, Function.comp_apply, l0, r1] at e0 e1
  exact ⟨J, hJ, e0.trans fl, e1.trans gr⟩

/-- Entire and arithmetic steps act on every representative. -/
lemma Track.post (u : Track γ F) {p : Fn} (hp : Differentiable ℂ p) :
    Track γ fun t => p ∘ F t :=
  ⟨fun t => (hp.analyticAt _).comp (u.analytic t),
    fun t => (u.same t).mono fun _ e => e.fun_comp _⟩

lemma Track.binary (u : Track γ F) (v : Track γ G) {op : ℂ → ℂ → ℂ}
    (h : ∀ t, AnalyticAt ℂ (fun z => op (F t z) (G t z)) (γ t)) :
    Track γ fun t z => op (F t z) (G t z) := by
  refine ⟨h, fun t => ?_⟩
  filter_upwards [u.same t, v.same t] with s h1 h2
  filter_upwards [h1, h2] with z e1 e2
  simp only [e1, e2]

lemma Travel.post {α : Path a b} (u : Travel α f g) {p : Fn} (hp : Differentiable ℂ p) :
    Travel α (p ∘ f) (p ∘ g) := by
  obtain ⟨F, t, s, e⟩ := u
  exact ⟨_, t.post hp, s.fun_comp _, e.fun_comp _⟩

lemma Travel.add_const {α : Path a b} (u : Travel α f g) (c : ℂ) :
    Travel α (fun z => f z + c) (fun z => g z + c) :=
  u.post (p := fun z => z + c) (by fun_prop)

lemma Travel.mul_const {α : Path a b} (u : Travel α f g) (c : ℂ) :
    Travel α (fun z => f z * c) (fun z => g z * c) :=
  u.post (p := fun z => z * c) (by fun_prop)

/-- A fixed countable basis of balls, used for one-variable continuations
and also for several-variable zero sets. -/
abbrev Key := ℕ × ℕ
open TopologicalSpace

def radius (j : Key) : ℝ := 1 / ((j.2 : ℝ) + 1)

lemma radius_pos (j : Key) : 0 < radius j := by unfold radius; positivity

variable (E : Type) [NormedAddCommGroup E] [SecondCountableTopology E]

def basic (j : Key) : Set E := ball (denseSeq E j.1) (radius j)

lemma basis {x : E} {s : Set E} (h : s ∈ 𝓝 x) :
    ∃ j, x ∈ basic E j ∧ basic E j ⊆ s := by
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨i, hi⟩ := (denseRange_denseSeq E).exists_dist_lt x (radius_pos (0,n))
  refine ⟨(i,n), hi, fun y hy => hsub (mem_ball.mpr ?_)⟩
  have sm : radius (i,n) < ε / 2 := hn
  have d : dist (denseSeq E i) x < radius (i,n) := (dist_comm _ _).trans_lt hi
  exact (dist_triangle _ (denseSeq E i) _).trans_lt
    ((add_lt_add ((mem_ball.mp hy).trans sm) (d.trans sm)).trans_eq (add_halves ε))

end Arche.Lessons.Astra.FldFormulas2.Shared
