import Arche.Lessons.EntirePaths.Monodromy
import Mathlib
import Arche.Lessons.RiemannSurfaces.AlgebraicPoly

/-! Local representatives of analytic continuations. A representative is used only
as a germ at the current point of the path. The equivalence below restores the
centred discs in the library definition of continuation. -/

noncomputable section
namespace Arche.Lessons.Astra.FldFormulas1.Shared
open Set Filter Metric
open scoped Topology unitInterval
open Arche.Lessons.EntirePaths.Shared
open Arche.Lessons.EntirePaths.Monodromy (onePath)

abbrev Fn := ℂ → ℂ
abbrev Family := I → Fn

/-- Count the isolated zeros by intersecting with compact subdiscs. -/
theorem countableZeros {c : ℂ} {r : ℝ} {f : Fn}
    (hf : AnalyticOnNhd ℂ f (ball c r)) (hn : ¬ EqOn f 0 (ball c r)) :
    {z ∈ ball c r | f z = 0}.Countable := by
  have h := (hf.eqOn_zero_or_eventually_ne_zero_of_preconnected
    (convex_ball c r).isPreconnected).resolve_left hn
  let Z (q : ℚ) := closedBall c (q : ℝ) \ {z | f z ≠ 0}
  have fin (q : ℚ) (hq : (q : ℝ) < r) : (Z q).Finite :=
    (isCompact_closedBall _ _).finite_sdiff_of_mem_codiscreteWithin
      (Filter.codiscreteWithin_mono (closedBall_subset_ball hq) h)
  refine ((Set.to_countable {q : ℚ | (q : ℝ) < r}).biUnion
    (t := fun q _ => Z q) fun q hq => (fin q hq).countable).mono ?_
  rintro z ⟨hz, hzero⟩
  obtain ⟨q, hq, hr⟩ := exists_rat_btwn (mem_ball.mp hz)
  exact mem_iUnion₂.mpr ⟨q, hr, mem_closedBall.mpr hq.le, fun hne => hne hzero⟩

/-- The locally coherent germs along a path. -/
structure Follows (γ : I → ℂ) (F : Family) : Prop where
  analytic : ∀ t, AnalyticAt ℂ (F t) (γ t)
  near : ∀ t, ∀ᶠ s in 𝓝 t, F s =ᶠ[𝓝 (γ s)] F t

variable {γ : I → ℂ} {F G : Family} {f g h : Fn} {a b c : ℂ}
  {p : Path a b} {q : Path b c}

theorem follows_iff (hc : Continuous γ) :
    (Follows γ F ∧ F 0 =ᶠ[𝓝 (γ 0)] f) ↔ ∃ r, Continuation f γ F r := by
  constructor
  · rintro ⟨H, e⟩
    choose r hr an using fun t =>
      Metric.eventually_nhds_iff_ball.mp (H.analytic t).eventually_analyticAt
    exact ⟨r, hr, fun t z hz => (an t z hz).differentiableAt.differentiableWithinAt, e,
      fun t => (hc.continuousAt.eventually (ball_mem_nhds _ (hr t))).and (H.near t)⟩
  · rintro ⟨r, H⟩
    exact ⟨⟨fun t => (H.hol t).analyticOnNhd isOpen_ball _ (mem_ball_self (H.pos t)),
      fun t => (H.near t).mono fun _ e => e.2⟩, H.start⟩

theorem Follows.reparam (H : Follows γ F) {w : I → I} (hw : Continuous w) :
    Follows (γ ∘ w) (F ∘ w) :=
  ⟨fun t => H.analytic (w t), fun t => hw.continuousAt.eventually (H.near (w t))⟩

/-- Continue the germ of f at a to the germ of g at b. -/
def Along (p : Path a b) (f g : Fn) : Prop :=
  ∃ F : Family, Follows p F ∧ F 0 =ᶠ[𝓝 a] f ∧ F 1 =ᶠ[𝓝 b] g

theorem along_iff :
    Along p f g ↔ ∃ F r, Continuation f p F r ∧ F 1 =ᶠ[𝓝 b] g := by
  constructor
  · rintro ⟨F, H, e, k⟩
    obtain ⟨r, hr⟩ := (follows_iff p.continuous).mp
      (show Follows p F ∧ F 0 =ᶠ[𝓝 (p 0)] f from ⟨H, by rwa [p.source]⟩)
    exact ⟨F, r, hr, k⟩
  · rintro ⟨F, r, H, k⟩
    obtain ⟨hF, h0⟩ := (follows_iff p.continuous).mpr ⟨r, H⟩
    rw [p.source] at h0
    exact ⟨F, hF, h0, k⟩

theorem Along.unique (H : Along p f g) (K : Along p f h) : g =ᶠ[𝓝 b] h := by
  obtain ⟨_, _, hF, e⟩ := along_iff.mp H
  obtain ⟨_, _, hG, k⟩ := along_iff.mp K
  have m := onePath hF hG
  rw [p.target] at m
  exact e.symm.trans (m.trans k)

theorem Along.symm (H : Along p f g) : Along p.symm g f := by
  obtain ⟨F, hF, e, k⟩ := H
  refine ⟨F ∘ unitInterval.symm, hF.reparam (by fun_prop), ?_, ?_⟩
  · simpa using k
  · simpa using e

theorem Along.trans (H : Along p f g) (K : Along q g h) : Along (p.trans q) f h := by
  obtain ⟨F, hF, e₀, e₁⟩ := H
  obtain ⟨G, hG, k₀, k₁⟩ := K
  let l : I → I := fun t => projIcc 0 1 zero_le_one (2 * t.1)
  let r : I → I := fun t => projIcc 0 1 zero_le_one (2 * t.1 - 1)
  let J : Family := fun t => if t.1 ≤ 1/2 then F (l t) else G (r t)
  have cl : Continuous l := by unfold l; fun_prop
  have cr : Continuous r := by unfold r; fun_prop
  have left {t : I} (ht : t.1 ≤ 1/2) : p.trans q t = p (l t) := by
    simp only [Path.trans, Path.coe_mk_mk, Function.comp_apply, ht, ite_true]
    rfl
  have right {t : I} (ht : ¬ t.1 ≤ 1/2) : p.trans q t = q (r t) := by
    simp only [Path.trans, Path.coe_mk_mk, Function.comp_apply, ht, ite_false]
    rfl
  refine ⟨J, ⟨fun t => ?_, fun t => ?_⟩, ?_, ?_⟩
  · by_cases ht : t.1 ≤ 1/2
    · simp only [J, ht, ite_true, left ht]; exact hF.analytic _
    · simp only [J, ht, ite_false, right ht]; exact hG.analytic _
  · rcases lt_trichotomy t.1 (1/2) with ht | ht | ht
    · have low : ∀ᶠ s : I in 𝓝 t, s.1 < 1/2 :=
        (isOpen_lt continuous_subtypeVal continuous_const).mem_nhds ht
      filter_upwards [low, cl.continuousAt.eventually (hF.near (l t))] with s hs k
      simp only [J, hs.le, ht.le, ite_true, left hs.le]; exact k
    · have hl : l t = 1 := by ext; simp [l, ht]
      have hr : r t = 0 := by ext; simp [r, ht]
      have glue : G (r t) =ᶠ[𝓝 (q (r t))] F (l t) := by
        rw [hl, hr, q.source]; exact k₀.trans e₁.symm
      have nb := (q.continuous.comp cr).continuousAt.eventually glue.eventuallyEq_nhds
      filter_upwards [cl.continuousAt.eventually (hF.near (l t)),
        cr.continuousAt.eventually (hG.near (r t)), nb] with s sl sr se
      by_cases hs : s.1 ≤ 1/2
      · simp only [J, hs, ht.le, ite_true, left hs]; exact sl
      · simp only [J, hs, ht.le, ite_true, ite_false, right hs]; exact sr.trans se
    · have high : ∀ᶠ s : I in 𝓝 t, 1/2 < s.1 :=
        (isOpen_lt continuous_const continuous_subtypeVal).mem_nhds ht
      filter_upwards [high, cr.continuousAt.eventually (hG.near (r t))] with s hs k
      simp only [J, not_le.mpr hs, not_le.mpr ht, ite_false, right (not_le.mpr hs)]
      exact k
  · have hl : l 0 = 0 := by ext; simp [l]
    simpa [J, hl] using e₀
  · have hr : r 1 = 1 := by ext; norm_num [r]
    have hn : ¬ ((1:I):ℝ) ≤ 1/2 := by norm_num
    simpa only [J, hn, ite_false, hr] using k₁

end Arche.Lessons.Astra.FldFormulas1.Shared

namespace Arche.Lessons.Astra.FldFormulas1.Shared
open Set Filter Metric
open scoped Topology unitInterval

/-! A list is indexed from 0. Only its first N entries are used.
The types of the operands enforce that every reference points backwards. -/

inductive Direct (i : ℕ) where
  | const (a : ℂ)
  | param
  | add (j k : Fin i)
  | sub (j k : Fin i)
  | mul (j k : Fin i)
  | div (j k : Fin i)
  | entire (φ : Fn) (hol : Differentiable ℂ φ) (j : Fin i)

inductive Pick where
  | root (m : ℕ) (pos : 0 < m)
  | log
  | integral

inductive Step (i : ℕ) where
  | direct (d : Direct i)
  | pick (k : Pick) (j : Fin i)

abbrev Steps := ∀ i, Step i

variable {i : ℕ}

def Direct.value (u : ℕ → Fn) : Direct i → Fn
  | .const a => fun _ => a
  | .param => id
  | .add j k => u j + u k
  | .sub j k => u j - u k
  | .mul j k => u j * u k
  | .div j k => u j / u k
  | .entire φ _ j => φ ∘ u j

def Direct.den (u : ℕ → Fn) : Direct i → Fn
  | .div _ k => u k
  | _ => 1

def Pick.op : Pick → Fn → Fn
  | .root m _ => fun f z => (f z)^m
  | .log => fun f => Complex.exp ∘ f
  | .integral => deriv

def Step.Holds (u : ℕ → Fn) (w : Fn) (z : ℂ) : Step i → Prop
  | .direct d => d.den u z ≠ 0 ∧ w z = d.value u z
  | .pick k j => k.op w z = u j z

def Formula (N : ℕ) (D : Set ℂ) (s : Steps) (u : ℕ → Fn) : Prop :=
  ∀ i < N, DifferentiableOn ℂ (u i) D ∧ ∀ z ∈ D, (s i).Holds u (u i) z

variable {a b : ℂ}

/-- The same steps on common smaller discs at every point of the path. -/
def Continues (N : ℕ) (p : Path a b) (s : Steps) (u : ℕ → Fn) (U : ℕ → Family) : Prop :=
  (∀ i < N, Follows p (U i) ∧ U i 0 =ᶠ[𝓝 a] u i) ∧
  ∀ t, ∃ r : ℝ, 0 < r ∧ Formula N (ball (p t) r) s (fun i => U i t)

def Avoids (N : ℕ) (D : Set ℂ) (s : Steps) (u : ℕ → Fn) (A : Set ℂ) : Prop :=
  A.Countable ∧ ∀ ⦃x y : ℂ⦄, x ∈ D → ∀ p : Path x y, (∀ t, p t ∉ A) →
    ∃ U, Continues N p s u U

/-- All of the first i germs have returned to their starting values as germs. -/
def Home (i : ℕ) (p : Path a a) (u : ℕ → Fn) : Prop :=
  ∀ j < i, Along p (u j) (u j)

def comm (p q : Path a a) : Path a a := (p.trans q).trans (p.symm.trans q.symm)

end Arche.Lessons.Astra.FldFormulas1.Shared

namespace Arche.Lessons.Astra.FldFormulas1.Shared
open Set Filter Metric Polynomial
open scoped Topology unitInterval
open Arche.Lessons.RiemannSurfaces.AlgebraicPoly

/-! Polynomial equations. The outer variable is x, the inner variable t.
We keep the excluded set exact when clearing denominators. -/

abbrev K := RatFunc ℂ
abbrev Poly := ℂ[X][X]
abbrev rat := algebraMap ℂ[X] K

structure Represents (F : K[X]) (P : Poly) : Prop where
  lead : P.leadingCoeff ≠ 0
  equation : P.map rat = C (rat P.leadingCoeff) * F
  poles : ∀ a : ℂ, P.leadingCoeff.eval a ≠ 0 ↔ ∀ i, (F.coeff i).denom.eval a ≠ 0

def Regular (P : Poly) (a : ℂ) : Prop :=
  P.leadingCoeff.eval a ≠ 0 ∧ ∀ x : ℂ, P.evalEval a x = 0 → (derivative P).evalEval a x ≠ 0

abbrev Fiber (P : Poly) (a : ℂ) := {x : ℂ // P.evalEval a x = 0}

variable {F : K[X]} {P : Poly} {a b c : ℂ} {p : Path a b} {q : Path b c}
    {x : Fiber P a} {y : Fiber P b} {z : Fiber P c}

/-- Continuous tracking of a root, with the two endpoint values specified. -/
def Tracks (p : Path a b) (x : Fiber P a) (y : Fiber P b) : Prop :=
  ∃ l : Path x.val y.val, ∀ t, P.evalEval (p t) (l t) = 0

def Inside (P : Poly) (p : Path a b) := ∀ t, Regular P (p t)

lemma Tracks.refl (x : Fiber P a) : Tracks (Path.refl a) x x :=
  ⟨Path.refl x.val, fun _ => x.property⟩

lemma Tracks.trans (h : Tracks p x y) (k : Tracks q y z) : Tracks (p.trans q) x z := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨m, hm⟩ := k
  refine ⟨l.trans m, fun t => ?_⟩
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · exact hl _
  · exact hm _

lemma Tracks.symm (h : Tracks p x y) : Tracks p.symm y x := by
  obtain ⟨l, hl⟩ := h
  exact ⟨l.symm, fun t => hl (unitInterval.symm t)⟩

lemma paths {R : ℂ → Prop} (hp : ∀ t, R (p t)) (hq : ∀ t, R (q t)) :
    ∀ t, R (p.trans q t) := by
  intro t
  rw [Path.trans_apply]
  split_ifs
  · exact hp _
  · exact hq _

lemma Inside.trans (hp : Inside P p) (hq : Inside P q) : Inside P (p.trans q) :=
  paths hp hq

lemma Inside.symm (hp : Inside P p) : Inside P p.symm := fun t => hp (unitInterval.symm t)

def Realizes (p : Path a b) (perm : Fiber P a ≃ Fiber P b) := ∀ x, Tracks p x (perm x)

/-- A permutation belongs exactly when *one loop* tracks every sheet accordingly. -/
def monodromy (ha : Regular P a) : Subgroup (Equiv.Perm (Fiber P a)) where
  carrier := {perm | ∃ p : Path a a, Inside P p ∧ Realizes p perm}
  one_mem' := ⟨Path.refl a, fun _ => ha, Tracks.refl⟩
  mul_mem' := by
    rintro perm other ⟨p, hp, sp⟩ ⟨q, hq, tq⟩
    exact ⟨q.trans p, hq.trans hp, fun x => (tq x).trans (sp (other x))⟩
  inv_mem' := by
    rintro perm ⟨p, hp, sp⟩
    refine ⟨p.symm, hp.symm, fun x => ?_⟩
    have := sp (perm.symm x)
    rw [perm.apply_symm_apply] at this
    exact this.symm

end Arche.Lessons.Astra.FldFormulas1.Shared

namespace Arche.Lessons.Astra.FldFormulas1.Shared
open Set Filter Metric Polynomial
open scoped Topology unitInterval

/-! The field of meromorphic germs. Equality is on a punctured neighbourhood,
so a removable singularity does not introduce a spurious new element. -/

variable {a b c : ℂ} {f g : Fn}

abbrev Punctured (a : ℂ) := Germ (𝓝[≠] a) ℂ

def meroRing (a : ℂ) : Subring (Punctured a) where
  carrier := {u | ∃ f : Fn, MeromorphicAt f a ∧ (f : Punctured a) = u}
  zero_mem' := ⟨0, MeromorphicAt.const 0 a, rfl⟩
  one_mem' := ⟨1, MeromorphicAt.const 1 a, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, hf.add hg, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, hf.mul hg, rfl⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨-f, hf.neg, rfl⟩

abbrev Mer (a : ℂ) := ↥(meroRing a)

def localMer (hf : MeromorphicAt f a) : Mer a := ⟨f, f, hf, rfl⟩

theorem merField (a : ℂ) : IsField (Mer a) := by
  refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, ?_⟩
  rintro ⟨_, f, hf, rfl⟩ ne
  rcases hf.eventually_eq_zero_or_eventually_ne_zero with hz | hn
  · exact (ne (Subtype.ext (Germ.coe_eq.mpr (show f =ᶠ[𝓝[≠] a] (0 : Fn) from hz)))).elim
  · refine ⟨localMer hf.inv, Subtype.ext ?_⟩
    change ((f * f⁻¹ : Fn) : Punctured a) = ((1 : Fn) : Punctured a)
    exact Germ.coe_eq.mpr (hn.mono fun _ he => mul_inv_cancel₀ he)

instance (a : ℂ) : Field (Mer a) := (merField a).toField

def localHol (hf : AnalyticAt ℂ f a) : Mer a := localMer hf.meromorphicAt

lemma localHol_eq {df : AnalyticAt ℂ f a} {dg : AnalyticAt ℂ g a} :
    localHol df = localHol dg ↔ f =ᶠ[𝓝 a] g := by
  exact (Subtype.ext_iff.trans Germ.coe_eq).trans
    (df.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE dg.continuousAt)

lemma poly_nonzero {q : ℂ[X]} (hq : q ≠ 0) : ∀ᶠ z in 𝓝[≠] a, q.eval z ≠ 0 := by
  classical
  filter_upwards [((q.roots.toFinset.eventually_cofinite_notMem).filter_mono
    (nhdsNE_le_cofinite a))] with z hz
  exact fun h => hz (Multiset.mem_toFinset.mpr ((mem_roots hq).mpr h))

def asMer (a : ℂ) (r : K) : Mer a := localMer (f := fun z => RatFunc.eval (RingHom.id ℂ) z r)
  ((r.num.differentiable.analyticAt a).meromorphicAt.div
    (r.denom.differentiable.analyticAt a).meromorphicAt)

def rational (a : ℂ) : K →+* Mer a where
  toFun := asMer a
  map_zero' := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun z => RatFunc.eval_zero _ _
  map_one' := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun z => RatFunc.eval_one _ _
  map_add' u v := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [poly_nonzero (RatFunc.denom_ne_zero u),
      poly_nonzero (RatFunc.denom_ne_zero v)] with z hu hv
    exact RatFunc.eval_add _ _ hu hv
  map_mul' u v := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [poly_nonzero (RatFunc.denom_ne_zero u),
      poly_nonzero (RatFunc.denom_ne_zero v)] with z hu hv
    exact RatFunc.eval_mul _ _ hu hv

instance (a : ℂ) : Algebra K (Mer a) := (rational a).toAlgebra

lemma base_poly (a : ℂ) (q : ℂ[X]) :
    algebraMap K (Mer a) (rat q) = localHol (q.differentiable.analyticAt a) := by
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  filter_upwards with z
  change RatFunc.eval (RingHom.id ℂ) z (rat q) = q.eval z
  simp [rat, RatFunc.eval, RatFunc.num_algebraMap, RatFunc.denom_algebraMap]

end Arche.Lessons.Astra.FldFormulas1.Shared

namespace Arche.Lessons.Astra.FldFormulas1.Shared
open Set Filter Metric Polynomial
open scoped Topology unitInterval
variable {a b c : ℂ} {f g h k : Fn} {p : Path a b} {q : Path b c}
  {x : Mer a} {y y' : Mer b} {z : Mer c}

def Carried (p : Path a b) (x : Mer a) (y : Mer b) : Prop :=
  ∃ (f g : Fn) (df : AnalyticAt ℂ f a) (dg : AnalyticAt ℂ g b),
    localHol df = x ∧ localHol dg = y ∧ Along p f g

lemma Along.change (H : Along p f g) (hf : f =ᶠ[𝓝 a] h) (hg : g =ᶠ[𝓝 b] k) :
    Along p h k := by
  obtain ⟨F, hF, e, e'⟩ := H
  exact ⟨F, hF, e.trans hf, e'.trans hg⟩

lemma carried_iff {df : AnalyticAt ℂ f a} {dg : AnalyticAt ℂ g b} :
    Carried p (localHol df) (localHol dg) ↔ Along p f g := by
  constructor
  · rintro ⟨_, _, _, _, ef, eg, H⟩
    exact H.change (localHol_eq.mp ef) (localHol_eq.mp eg)
  · exact fun H => ⟨_, _, _, _, rfl, rfl, H⟩

lemma Carried.unique (h : Carried p x y) (k : Carried p x y') : y = y' := by
  obtain ⟨f, g, df, dg, rfl, rfl, H⟩ := h
  obtain ⟨u, v, du, dv, eu, rfl, K⟩ := k
  exact localHol_eq.mpr (H.unique (K.change (localHol_eq.mp eu) (.refl _ _)))

lemma Carried.symm (h : Carried p x y) : Carried p.symm y x := by
  obtain ⟨_, _, _, _, rfl, rfl, H⟩ := h
  exact carried_iff.mpr H.symm

lemma Carried.trans (h : Carried p x y) (k : Carried q y z) : Carried (p.trans q) x z := by
  obtain ⟨_, _, _, _, rfl, rfl, H⟩ := h
  obtain ⟨_, _, _, _, eu, rfl, K⟩ := k
  exact carried_iff.mpr (H.trans (K.change (localHol_eq.mp eu) (.refl _ _)))

lemma Carried.add {x' : Mer a} (h : Carried p x y) (k : Carried p x' y') :
    Carried p (x+x') (y+y') := by
  obtain ⟨f, g, df, dg, rfl, rfl, F, hF, e, e'⟩ := h
  obtain ⟨u, v, du, dv, rfl, rfl, G, hG, d, d'⟩ := k
  refine ⟨_, _, df.add du, dg.add dv, rfl, rfl, F+G, ⟨?_, ?_⟩, e.add d, e'.add d'⟩
  · exact fun t => (hF.analytic t).add (hG.analytic t)
  · exact fun t => ((hF.near t).and (hG.near t)).mono fun _ m => m.1.add m.2

lemma Carried.mul {x' : Mer a} (h : Carried p x y) (k : Carried p x' y') :
    Carried p (x*x') (y*y') := by
  obtain ⟨f, g, df, dg, rfl, rfl, F, hF, e, e'⟩ := h
  obtain ⟨u, v, du, dv, rfl, rfl, G, hG, d, d'⟩ := k
  refine ⟨_, _, df.mul du, dg.mul dv, rfl, rfl, F*G, ⟨?_, ?_⟩, e.mul d, e'.mul d'⟩
  · exact fun t => (hF.analytic t).mul (hG.analytic t)
  · exact fun t => ((hF.near t).and (hG.near t)).mono fun _ m => m.1.mul m.2

def polyMer (a : ℂ) (q : ℂ[X]) := algebraMap K (Mer a) (rat q)

lemma poly_ne {q : ℂ[X]} (hq : q ≠ 0) : polyMer a q ≠ 0 :=
  (_root_.map_ne_zero (algebraMap K (Mer a))).mpr (RatFunc.algebraMap_ne_zero hq)

lemma carry_poly (p : Path a b) (q : ℂ[X]) : Carried p (polyMer a q) (polyMer b q) := by
  rw [polyMer, polyMer, base_poly, base_poly, carried_iff]
  exact ⟨fun _ => q.eval, ⟨fun _ => q.differentiable.analyticAt _,
    fun _ => .of_forall fun _ => .refl _ _⟩, .refl _ _, .refl _ _⟩

/-- Representing the germ of a specified root on a single local sheet. -/
structure Sheet (P : Poly) (a x : ℂ) (f : Fn) : Prop where
  an : AnalyticAt ℂ f a
  val : f a = x
  root : ∀ᶠ t in 𝓝 a, P.evalEval t (f t) = 0

end Arche.Lessons.Astra.FldFormulas1.Shared

namespace Arche.Lessons.Astra.FldFormulas1.Shared
open Set Filter Metric

/-- The sublanguage allowed in only-roots (b). -/
def Step.basic {i : ℕ} : Step i → Prop
  | .direct (.entire ..) => False
  | .direct _ => True
  | .pick (.root ..) _ => True
  | .pick _ _ => False

/-- A function given by an actual nonempty list of steps. Requiring basic steps
excludes the entire-function, logarithm and primitive instructions. -/
def Output (basic : Prop) (D : Set ℂ) (f : Fn) :=
  ∃ (i : ℕ) (s : Steps) (u : ℕ → Fn), Formula (i+1) D s u ∧
    (∀ j < i+1, basic → (s j).basic) ∧ u i = f

structure Disc where
  center : ℂ
  radius : ℝ
  pos : 0 < radius

def Disc.set (D : Disc) := ball D.center D.radius

lemma Disc.mem (D : Disc) : D.center ∈ D.set := mem_ball_self D.pos

end Arche.Lessons.Astra.FldFormulas1.Shared

namespace Arche.Lessons.Astra.FldFormulas1.Shared
open Set Filter Metric Polynomial

/-! Formulas in n letters. A run records numbers at one point. No coherence
of choices between different points is built into the definition. -/

abbrev Coeff (n : ℕ) := Fin n → ℂ
abbrev MapN (n : ℕ) := Coeff n → ℂ

inductive Rule (n i : ℕ) where
  | const (a : ℂ)
  | letter (j : Fin n)
  | add (j k : Fin i)
  | sub (j k : Fin i)
  | mul (j k : Fin i)
  | div (j k : Fin i)
  | entire (φ : Fn) (hol : Differentiable ℂ φ) (j : Fin i)
  | root (m : ℕ) (pos : 0 < m) (j : Fin i)
  | log (j : Fin i)

abbrev Rules (n : ℕ) := ∀ i, Rule n i

variable {n i : ℕ}

def Rule.Holds (a : Coeff n) (u : ℕ → ℂ) (w : ℂ) : Rule n i → Prop
  | .const c => w = c
  | .letter j => w = a j
  | .add j k => w = u j + u k
  | .sub j k => w = u j - u k
  | .mul j k => w = u j * u k
  | .div j k => u k ≠ 0 ∧ w = u j / u k
  | .entire φ _ j => w = φ (u j)
  | .root m _ j => w^m = u j
  | .log j => Complex.exp w = u j

def Run (N : ℕ) (s : Rules n) (a : Coeff n) (u : ℕ → ℂ) :=
  ∀ i < N, (s i).Holds a u (u i)

def Value (i : ℕ) (s : Rules n) (a : Coeff n) (w : ℂ) :=
  ∃ u, Run (i+1) s a u ∧ u i = w

/-- Descending coefficient order. Index 0 is the coefficient of x^(n-1). -/
def equation (a : Coeff n) : ℂ[X] :=
  X^n + ∑ j : Fin n, C (a j) * X^(n-1-j.val)

end Arche.Lessons.Astra.FldFormulas1.Shared
