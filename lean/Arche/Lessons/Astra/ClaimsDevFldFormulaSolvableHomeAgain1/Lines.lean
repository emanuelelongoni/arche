import Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Primitives

/-! Continuability and return for all the operations of a formula. -/

namespace Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Lines

open Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Shared
open Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Paths
open Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Germs
open Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Primitives
open Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Branches (obstacles)
open Arche.Lessons.MissingAlgebra.Parameters.NoFormula (L comm)
open Set Filter Topology Complex

local notation "J" => unitInterval

variable {D E S : Set ℂ} {n : ℕ} {f g h f' g' P : ℂ → ℂ}
  {x y : ℂ} {γ : Path x y} {U : J → ℂ → ℂ}

lemma smaller {p : J → ℂ} (h : Clear S p) (e : E ⊆ S) : Clear E p :=
  fun s hs => h s (e hs)

lemma valueContinuous {p : J → ℂ} (hc : Continuous p) (hu : Along p U) :
    Continuous (fun s => U s (p s)) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  apply ((hu.an s).continuousAt.comp hc.continuousAt).congr
  exact (hu.near s).mono fun _ e => e.self_of_nhds.symm

lemma whole (h : ∀ x, AnalyticAt ℂ f x) : Good D n f := by
  have r {x y} (p : Path x y) : Follows p f f :=
    ⟨fun _ => f, ⟨fun _ => h _, fun _ => Eventually.of_forall fun _ => .rfl⟩, .rfl, .rfl⟩
  exact ⟨fun _ _ => h _, ∅, countable_empty, fun _ _ _ p _ => ⟨f, r p⟩,
    fun _ _ p _ _ => r p⟩

lemma replace (hd : IsOpen D) (h : Good D n f) (e : EqOn f g D) : Good D n g := by
  have eq (z) (hz : z ∈ D) : f =ᶠ[𝓝 z] g := eventuallyEq_of_mem (hd.mem_nhds hz) e
  obtain ⟨a, E, he, w, r⟩ := h
  refine ⟨fun z hz => (a z hz).congr (eq z hz), E, he, ?_,
    fun z hz p hp c => follow_congr (r z hz p hp c) (eq z hz) (eq z hz)⟩
  intro z hz y p c
  obtain ⟨u, hu⟩ := w z hz p c
  exact ⟨u, follow_congr hu (eq z hz) .rfl⟩

lemma compose (a : ∀ x, AnalyticAt ℂ P x) (h : Good D n f) : Good D n (P ∘ f) := by
  obtain ⟨b, E, he, w, r⟩ := h
  refine ⟨fun z hz => (a _).comp (b z hz), E, he, ?_,
    fun z hz p hp c => applyEntire a (r z hz p hp c)⟩
  intro z hz y p c
  obtain ⟨u, hu⟩ := w z hz p c
  exact ⟨_, applyEntire a hu⟩

def Safe (D E : Set ℂ) (f : ℂ → ℂ) (need : Prop) :=
  ∀ x ∈ D, ∀ {y} (p : Path x y), Clear E p → ∀ {U}, Along p U → U 0 =ᶠ[𝓝 x] f →
    ∀ s, need → U s (p s) ≠ 0

lemma safe (hd : IsOpen D) (cv : Convex ℝ D) (hf : AnalyticOnNhd ℂ f D)
    {need : Prop} (hn : need → ¬ EqOn f 0 D) : ∃ E, E.Countable ∧ Safe D E f need := by
  by_cases b : need
  · obtain ⟨E, he, hn'⟩ := obstacles hd cv hf (hn b)
    refine ⟨E, he, fun z hz _ p hp U hu h0 s _ => ?_⟩
    exact hn' p U p.continuous (by simpa using hz) hu (by simpa using h0) hp s
  · exact ⟨∅, countable_empty, fun _ _ _ _ _ _ _ _ _ q => (b q).elim⟩

lemma binary (hd : IsOpen D) (cv : Convex ℝ D) (ne : D.Nonempty)
    (op : ℂ → ℂ → ℂ) (need : Prop)
    (analytic : ∀ {z} {u v : ℂ → ℂ}, AnalyticAt ℂ u z → AnalyticAt ℂ v z →
      (need → v z ≠ 0) → AnalyticAt ℂ (fun w => op (u w) (v w)) z)
    (hf : Good D n f) (hg : Good D n g) (nonzero : ∀ z ∈ D, need → g z ≠ 0) :
    Good D n (fun z => op (f z) (g z)) := by
  obtain ⟨a, E, he, w, r⟩ := hf
  obtain ⟨b, F, hb, v, s⟩ := hg
  obtain ⟨x, hx⟩ := ne
  obtain ⟨T, ht, nz⟩ := safe hd cv b (need := need) (fun u e => nonzero x hx u (e hx))
  have combine {x y} {p : Path x y} {f' g'} (hx : x ∈ D) (h : Clear T p)
      (u : Follows p f f') (l : Follows p g g') :
      Follows p (fun z => op (f z) (g z)) (fun z => op (f' z) (g' z)) := by
    obtain ⟨U, hu, h0, h1⟩ := u
    obtain ⟨V, hv, k0, k1⟩ := l
    have q {z} {u u' v v' : ℂ → ℂ} (a : u =ᶠ[𝓝 z] u') (b : v =ᶠ[𝓝 z] v') :
        (fun w => op (u w) (v w)) =ᶠ[𝓝 z] (fun w => op (u' w) (v' w)) :=
      (a.and b).mono fun _ e => congrArg₂ op e.1 e.2
    exact ⟨fun t z => op (U t z) (V t z),
      ⟨fun t => analytic (hu.an t) (hv.an t) (nz x hx p h hv k0 t),
        fun t => ((hu.near t).and (hv.near t)).mono fun _ e => q e.1 e.2⟩, q h0 k0, q h1 k1⟩
  refine ⟨fun z hz => analytic (a _ hz) (b _ hz) (nonzero _ hz),
    E ∪ F ∪ T, (he.union hb).union ht, ?_, ?_⟩
  · intro z hz y p c
    obtain ⟨f', hf'⟩ := w z hz p (smaller c (by grind))
    obtain ⟨g', hg'⟩ := v z hz p (smaller c (by grind))
    exact ⟨_, combine hz (smaller c (by grind)) hf' hg'⟩
  · intro z hz p hp c
    exact combine hz (smaller c (by grind)) (r z hz p hp (smaller c (by grind)))
      (s z hz p hp (smaller c (by grind)))

lemma primitiveFollow (p : Prim x f g) (h : Follows γ f f') :
    ∃ g', Follows γ g g' ∧ Prim y f' g' := by
  obtain ⟨U, hu, h0, h1⟩ := h
  obtain ⟨V, hv, v0, v⟩ := integrate γ.continuous hu (g := g)
    (by simpa using p.congr h0.symm)
  exact ⟨V 1, ⟨V, hv, by simpa using v0, .rfl⟩, Prim.congr (by simpa using v 1) h1⟩

lemma integral (hd : IsOpen D) (hf : Good D n f) (hg : ∀ z ∈ D, HasDerivAt g (f z) z) :
    Good D (n+1) g := by
  have pr (z) (hz : z ∈ D) : Prim z f g := by
    filter_upwards [hd.mem_nhds hz] with t ht using hg t ht
  obtain ⟨_, E, he, w, r⟩ := hf
  refine ⟨fun z hz => (pr z hz).an, E, he, ?_, ?_⟩
  · intro x hx y p c
    obtain ⟨_, e⟩ := w x hx p c
    obtain ⟨g', h', _⟩ := primitiveFollow (pr x hx) e
    exact ⟨_, h'⟩
  · rintro x hx _ ⟨a, ha, b, hb, rfl⟩ c
    have shift (p) (hp : p ∈ L x n) (cp : Clear E p) :
        ∃ d : ℂ, Follows p g (fun z => g z + d) := by
      obtain ⟨_, h', p'⟩ := primitiveFollow (pr x hx) (r x hx p hp cp)
      obtain ⟨d, e⟩ := p'.diff (pr x hx)
      exact ⟨d, follow_congr h' .rfl e⟩
    obtain ⟨_, pa⟩ := shift a ha (clear_comm.mp c).1
    obtain ⟨_, pb⟩ := shift b hb (clear_comm.mp c).2
    exact addBack pa pb


local instance : ContractibleSpace J :=
  (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩

local instance : LocallyPathConnectedSpace J :=
  (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace

lemma sheetFollow (hp : Regular P) (cov : IsCoveringMapOn P {0}ᶜ)
    (nz : Safe D S f True) (hx : x ∈ D) (c : Clear S γ)
    (s : Sheet P f x (g x) g) (h : Follows γ f f') :
    ∃ g', Follows γ g g' ∧ Sheet P f' y (g' y) g' ∧ P (g' y) ≠ 0 := by
  obtain ⟨U, hu, h0, h1⟩ := h
  have hn (t : J) : U t (γ t) ≠ 0 := nz x hx γ c hu h0 t trivial
  have he : P (g x) = U 0 (γ 0) := by
    rw [γ.source, h0.self_of_nhds]
    exact s.2.2.self_of_nhds
  obtain ⟨u, ⟨e0, eu⟩, _⟩ := cov.existsUnique_continuousMap_lifts
    ⟨_, valueContinuous γ.continuous hu⟩ (a₀ := 0) (e₀ := g x) he hn
  obtain ⟨V, hv, hs⟩ := liftSheets hp γ.continuous hu u.continuous
    (fun t => ⟨congrFun eu t, hn t⟩)
  have a := hs 0
  have b := hs 1
  rw [γ.source, e0] at a
  rw [γ.target] at b
  refine ⟨V 1, ⟨V, hv, sheet_unique hp (he.symm ▸ hn 0) a s h0, .rfl⟩,
    ⟨b.1, rfl, b.2.2.trans h1⟩, ?_⟩
  rw [b.2.1, show P (u 1) = U 1 (γ 1) from congrFun eu 1]
  exact hn 1

/-- A root or logarithm. Its possible changes when the input returns are
commuting transformations, respectively multiplication and translation. -/
lemma sheetStep (hd : IsOpen D) (cv : Convex ℝ D) (hp : Regular P)
    (cov : IsCoveringMapOn P {0}ᶜ) (hf : Good D n f)
    (nz : ¬ EqOn f 0 D) (hg : AnalyticOnNhd ℂ g D) (e : ∀ z ∈ D, P (g z) = f z)
    (back : ∀ {x} {a b : Path x x} {u v}, Sheet P f x (g x) g →
      Follows a g u → Sheet P f x (u x) u → P (u x) ≠ 0 →
      Follows b g v → Sheet P f x (v x) v → P (v x) ≠ 0 → Follows (comm a b) g g) :
    Good D (n+1) g := by
  obtain ⟨a, E, he, w, r⟩ := hf
  obtain ⟨S, hs, ns⟩ := safe hd cv a (need := True) (fun _ => nz)
  have sheet (x) (hx : x ∈ D) : Sheet P f x (g x) g :=
    ⟨hg x hx, rfl, eventuallyEq_of_mem (hd.mem_nhds hx) (fun {z} hz => e z hz)⟩
  refine ⟨hg, E ∪ S, he.union hs, ?_, ?_⟩
  · intro x hx y p c
    obtain ⟨_, hr⟩ := w x hx p (smaller c subset_union_left)
    obtain ⟨_, h', _⟩ := sheetFollow hp cov ns hx (smaller c subset_union_right) (sheet x hx) hr
    exact ⟨_, h'⟩
  · rintro x hx _ ⟨p, hp', q, hq', rfl⟩ c
    have step {l : Path x x} (hl : l ∈ L x n) (cl : Clear (E ∪ S) l) :=
      sheetFollow hp cov ns hx (smaller cl subset_union_right) (sheet x hx)
        (r x hx l hl (smaller cl subset_union_left))
    obtain ⟨_, u, su, nu⟩ := step hp' (clear_comm.mp c).1
    obtain ⟨_, v, sv, nv⟩ := step hq' (clear_comm.mp c).2
    exact back (sheet x hx) u su nu v sv nv

lemma mult {p : Path x x} {m : ℕ} (hm : 0 < m)
    (hg : Sheet (· ^ m) f x (g x) g) (hr : Follows p g h)
    (hh : Sheet (· ^ m) f x (h x) h) (hn : h x ^ m ≠ 0) :
    ∃ c : ℂ, Follows p g (fun z => g z * c) := by
  have he : g x ^ m = h x ^ m := hg.2.2.self_of_nhds.trans hh.2.2.self_of_nhds.symm
  have hn' : g x ≠ 0 := by intro hz; rw [← he, hz, zero_pow hm.ne'] at hn; contradiction
  let c := h x / g x
  have hc : c^m = 1 := by rw [div_pow, he, div_self hn]
  refine ⟨c, follow_congr hr .rfl
    (sheet_unique (power hm) hn hh (G := f) ⟨hg.1.mul analyticAt_const,
      mul_div_cancel₀ _ hn', ?_⟩ .rfl)⟩
  filter_upwards [hg.2.2] with z hz
  change (g z * c)^m = f z
  rw [mul_pow, hc, mul_one]
  exact hz

lemma translation {p : Path x x}
    (hg : Sheet exp f x (g x) g) (hr : Follows p g h)
    (hh : Sheet exp f x (h x) h) (hn : exp (h x) ≠ 0) :
    ∃ c : ℂ, Follows p g (fun z => g z + c) := by
  have he : exp (g x) = exp (h x) := hg.2.2.self_of_nhds.trans hh.2.2.self_of_nhds.symm
  let c := h x - g x
  have hc : exp c = 1 := by rw [exp_sub, he, div_self hn]
  refine ⟨c, follow_congr hr .rfl
    (sheet_unique exponential hn hh (G := f) ⟨hg.1.add analyticAt_const,
      add_sub_cancel _ _, ?_⟩ .rfl)⟩
  filter_upwards [hg.2.2] with z hz
  change exp (g z + c) = f z
  rw [exp_add, hc, mul_one]
  exact hz

theorem good (hd : IsOpen D) (cv : Convex ℝ D) (ne : D.Nonempty) (hf : Line D n f) :
    Good D n f := by
  induction hf with
  | num => exact whole fun _ => analyticAt_const
  | var => exact whole fun _ => analyticAt_id
  | add _ _ h k =>
    exact binary hd cv ne (· + ·) False
      (fun a b _ => a.add b) h k (fun _ _ => False.elim)
  | sub _ _ h k =>
    exact binary hd cv ne (· - ·) False
      (fun a b _ => a.sub b) h k (fun _ _ => False.elim)
  | mul _ _ h k =>
    exact binary hd cv ne (· * ·) False
      (fun a b _ => a.mul b) h k (fun _ _ => False.elim)
  | div _ _ e h k =>
    exact binary hd cv ne (· / ·) True
      (fun a b hn => a.div b (hn trivial)) h k (fun z hz _ => e z hz)
  | entire _ e h => exact compose (fun z => e.analyticAt z) h
  | @root n f g m hm _ a e h =>
    by_cases hz : EqOn f 0 D
    · apply replace hd (whole (f := fun _ => 0) (fun _ => analyticAt_const))
      intro z h
      exact (eq_zero_of_pow_eq_zero (show g z ^ m = 0 from (e z h).trans (hz h))).symm
    · apply sheetStep hd cv (power hm) (isCoveringMapOn_npow m (by exact_mod_cast hm.ne')) h hz a e
      intro x p q u v hg hp su nu hq sv nv
      obtain ⟨_, r⟩ := mult hm hg hp su nu
      obtain ⟨_, s⟩ := mult hm hg hq sv nv
      exact mulBack r s
  | @log n f g _ a e h =>
    have hz : ¬ EqOn f 0 D := by
      obtain ⟨z, hz⟩ := ne
      exact fun he => exp_ne_zero (g z) ((e z hz).trans (he hz))
    apply sheetStep hd cv exponential isCoveringMapOn_exp h hz a e
    intro x p q u v hg hp su nu hq sv nv
    obtain ⟨_, r⟩ := translation hg hp su nu
    obtain ⟨_, s⟩ := translation hg hq sv nv
    exact addBack r s
  | integral _ e h => exact integral hd h e
  | eq _ e h => exact replace hd h e
  | up _ h => exact deepen h

end Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Lines
