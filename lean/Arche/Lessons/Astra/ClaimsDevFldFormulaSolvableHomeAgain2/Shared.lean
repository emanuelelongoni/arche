import Arche.Lessons.EntirePaths.Monodromy
import Arche.Lessons.MissingAlgebra.Parameters.NoFormula
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Topology.Homotopy.Lifting

/-! Continuation of actual holomorphic germs along continuous paths. A representative
is allowed to have arbitrary values outside the neighbourhood where it is used. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain2.Shared

open Set Metric Filter Topology
open scoped unitInterval
open Arche.Lessons.EntirePaths

abbrev Fn := ℂ → ℂ

/-- The two local conditions in an analytic continuation. -/
structure Along (γ : I → ℂ) (F : I → Fn) : Prop where
  hol : ∀ t, AnalyticAt ℂ (F t) (γ t)
  near : ∀ t, ∀ᶠ s in 𝓝 t, F s =ᶠ[𝓝 (γ s)] F t

variable {γ : I → ℂ} {F G : I → Fn} {f g : Fn}

lemma disc {x : ℂ} (h : AnalyticAt ℂ f x) :
    ∃ r : ℝ, 0 < r ∧ DifferentiableOn ℂ f (ball x r) := by
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp h.eventually_analyticAt
  exact ⟨r, hr, fun _ hy => (sub hy).differentiableAt.differentiableWithinAt⟩

/-- Equivalence with the discs in the library definition of analytic continuation. -/
theorem continuation_iff (c : Continuous γ) :
    (∃ r, Shared.Continuation f γ F r) ↔ Along γ F ∧ F 0 =ᶠ[𝓝 (γ 0)] f := by
  constructor
  · rintro ⟨r, h⟩
    exact ⟨⟨fun t => (h.hol t).analyticOnNhd isOpen_ball _ (mem_ball_self (h.pos t)),
      fun t => (h.near t).mono fun _ e => e.2⟩, h.start⟩
  · rintro ⟨h, e⟩
    choose r hr hd using fun t => disc (h.hol t)
    exact ⟨r, hr, hd, e, fun t =>
      (c.continuousAt.eventually (ball_mem_nhds (γ t) (hr t))).and (h.near t)⟩

lemma Along.unique (h : Along γ F) (k : Along γ G) (c : Continuous γ)
    (e : F 0 =ᶠ[𝓝 (γ 0)] G 0) : F 1 =ᶠ[𝓝 (γ 1)] G 1 := by
  obtain ⟨_, a⟩ := (continuation_iff c).2 ⟨h, e⟩
  obtain ⟨_, b⟩ := (continuation_iff c).2 ⟨k, EventuallyEq.refl _ (G 0)⟩
  exact Monodromy.onePath a b

lemma Along.values (h : Along γ F) (c : Continuous γ) :
    Continuous (fun t => F t (γ t)) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  exact ((h.hol t).continuousAt.comp c.continuousAt).congr
    ((h.near t).mono fun _ e => e.eq_of_nhds.symm)

lemma Along.fixed (h : ∀ t, AnalyticAt ℂ f (γ t)) : Along γ (fun _ => f) :=
  ⟨h, fun _ => Eventually.of_forall fun _ => EventuallyEq.refl _ _⟩

lemma Along.add (h : Along γ F) (k : Along γ G) :
    Along γ (fun t z => F t z + G t z) :=
  ⟨fun t => (h.hol t).add (k.hol t), fun t =>
    ((h.near t).and (k.near t)).mono fun _ e => e.1.add e.2⟩

lemma Along.sub (h : Along γ F) (k : Along γ G) :
    Along γ (fun t z => F t z - G t z) :=
  ⟨fun t => (h.hol t).sub (k.hol t), fun t =>
    ((h.near t).and (k.near t)).mono fun _ e => e.1.sub e.2⟩

lemma Along.mul (h : Along γ F) (k : Along γ G) :
    Along γ (fun t z => F t z * G t z) :=
  ⟨fun t => (h.hol t).mul (k.hol t), fun t =>
    ((h.near t).and (k.near t)).mono fun _ e => e.1.mul e.2⟩

lemma Along.div (h : Along γ F) (k : Along γ G) (nz : ∀ t, G t (γ t) ≠ 0) :
    Along γ (fun t z => F t z / G t z) :=
  ⟨fun t => (h.hol t).div (k.hol t) (nz t), fun t =>
    ((h.near t).and (k.near t)).mono fun _ e => e.1.div e.2⟩

lemma Along.pow (h : Along γ F) (m : ℕ) :
    Along γ (fun t z => F t z ^ m) :=
  ⟨fun t => (h.hol t).pow m, fun t =>
    (h.near t).mono fun _ e => e.fun_comp (fun z => z ^ m)⟩

lemma Along.comp (h : Along γ F) (a : ∀ t, AnalyticAt ℂ f (F t (γ t))) :
    Along γ (fun t z => f (F t z)) :=
  ⟨fun t => (a t).comp (h.hol t), fun t =>
    (h.near t).mono fun _ e => e.fun_comp f⟩

lemma Along.derivative (h : Along γ F) :
    Along γ (fun t => deriv (F t)) :=
  ⟨fun t => (h.hol t).deriv, fun t =>
    (h.near t).mono fun _ e => e.deriv⟩

variable {a b d : ℂ} {p : Path a b} {q : Path b d}

/-- Starting and ending germs. In particular returning means equality *near*
the base point. A value alone would not determine the returned germ. -/
def Carry (p : Path a b) (f g : Fn) : Prop :=
  ∃ F, Along p F ∧ F 0 =ᶠ[𝓝 a] f ∧ F 1 =ᶠ[𝓝 b] g

lemma Carry.unique (h : Carry p f g) {v : Fn} (k : Carry p f v) : g =ᶠ[𝓝 b] v := by
  obtain ⟨F, hF, f₀, f₁⟩ := h
  obtain ⟨G, hG, g₀, g₁⟩ := k
  have e := hF.unique hG p.continuous (by rw [p.source]; exact f₀.trans g₀.symm)
  rw [p.target] at e
  exact (f₁.symm.trans e).trans g₁

lemma Carry.symm (h : Carry p f g) : Carry p.symm g f := by
  obtain ⟨F, hF, h₀, h₁⟩ := h
  refine ⟨fun t => F (unitInterval.symm t), ⟨fun _ => hF.hol _, fun t =>
    unitInterval.continuous_symm.continuousAt.eventually (hF.near _)⟩, ?_, ?_⟩
  · simpa using h₁
  · simpa using h₀

lemma Carry.trans {v : Fn} (h : Carry p f g) (k : Carry q g v) :
    Carry (p.trans q) f v := by
  obtain ⟨F, hF, f₀, f₁⟩ := h
  obtain ⟨G, hG, g₀, g₁⟩ := k
  let l := fun t : I => projIcc 0 1 zero_le_one (2 * t.1)
  let r := fun t : I => projIcc 0 1 zero_le_one (2 * t.1 - 1)
  have cl : Continuous l := by unfold l; fun_prop
  have cr : Continuous r := by unfold r; fun_prop
  let H := fun t : I => if t.1 ≤ 1/2 then F (l t) else G (r t)
  have left {t : I} (ht : t.1 ≤ 1/2) : p.trans q t = p (l t) := by
    simp only [Path.trans, Path.coe_mk_mk, Function.comp_apply, ite_eq_left ht]; rfl
  have right {t : I} (ht : ¬t.1 ≤ 1/2) : p.trans q t = q (r t) := by
    simp only [Path.trans, Path.coe_mk_mk, Function.comp_apply, ite_eq_right ht]; rfl
  refine ⟨H, ⟨fun t => ?_, fun t => ?_⟩, ?_, ?_⟩
  · by_cases ht : t.1 ≤ 1/2
    · simp only [H, ite_eq_left ht, left ht]; exact hF.hol _
    · simp only [H, ite_eq_right ht, right ht]; exact hG.hol _
  · have L := cl.continuousAt.eventually (hF.near (l t))
    have R := cr.continuousAt.eventually (hG.near (r t))
    rcases lt_trichotomy t.1 (1/2) with ht | ht | ht
    · have lt : ∀ᶠ s : I in 𝓝 t, s.1 < 1/2 :=
        (isOpen_lt continuous_subtypeVal continuous_const).mem_nhds ht
      filter_upwards [lt, L] with s hs e
      simp only [H, ite_eq_left hs.le, ite_eq_left ht.le, left hs.le]; exact e
    · have lt : l t = 1 := by ext; simp [l, ht]
      have rt : r t = 0 := by ext; norm_num [r, ht]
      have join : G (r t) =ᶠ[𝓝 (q (r t))] F (l t) := by
        rw [rt, lt, q.source]; exact g₀.trans f₁.symm
      have J := (q.continuous.comp cr).continuousAt.eventually join.eventuallyEq_nhds
      filter_upwards [L, R, J] with s el er ej
      by_cases hs : s.1 ≤ 1/2
      · simp only [H, ite_eq_left hs, ite_eq_left ht.le, left hs]; exact el
      · simp only [H, ite_eq_right hs, ite_eq_left ht.le, right hs]; exact er.trans ej
    · have gt : ∀ᶠ s : I in 𝓝 t, 1/2 < s.1 :=
        (isOpen_lt continuous_const continuous_subtypeVal).mem_nhds ht
      filter_upwards [gt, R] with s hs e
      simp only [H, ite_eq_right hs.not_ge, ite_eq_right ht.not_ge, right hs.not_ge]; exact e
  · have zl : l 0 = 0 := by ext; simp [l]
    simpa [H, zl] using f₀
  · have orr : r 1 = 1 := by ext; norm_num [r]
    norm_num [H, orr]
    exact g₁

/-- A regular inverse is determined by the value and the germ downstairs. -/
lemma inverse_unique {P : Fn} (hf : ContinuousAt f a) (hg : ContinuousAt g a)
    (an : AnalyticAt ℂ P (f a)) (reg : deriv P (f a) ≠ 0)
    (e : f a = g a) (h : P ∘ f =ᶠ[𝓝 a] P ∘ g) : f =ᶠ[𝓝 a] g := by
  have inv := an.hasStrictDerivAt.eventually_left_inverse reg
  have tg : Tendsto g (𝓝 a) (𝓝 (f a)) := by rw [e]; exact hg
  filter_upwards [hf.eventually inv, tg.eventually inv, h] with z u v eq
  change P (f z) = P (g z) at eq
  rw [← u, ← v, eq]

/-- At each time, invert the sign locally at the chosen value of its lift.
Continuity of the lift makes the resulting germs agree for nearby times. -/
lemma Along.lift (h : Along γ F) (c : Continuous γ) {P : Fn} {w : I → ℂ}
    (cw : Continuous w) (hw : ∀ t, P (w t) = F t (γ t))
    (an : ∀ t, AnalyticAt ℂ P (w t)) (reg : ∀ t, deriv P (w t) ≠ 0) :
    ∃ G, Along γ G ∧ (∀ t, G t (γ t) = w t) ∧ (∀ t, P ∘ G t =ᶠ[𝓝 (γ t)] F t) := by
  let inv t := HasStrictDerivAt.localInverse P _ _ (an t).hasStrictDerivAt (reg t)
  let G t := inv t ∘ F t
  have val (t) : G t (γ t) = w t := by
    change inv t (F t (γ t)) = _
    rw [← hw t]
    exact ((an t).hasStrictDerivAt.eventually_left_inverse (reg t)).self_of_nhds
  have hol (t) : AnalyticAt ℂ (G t) (γ t) := by
    have H : AnalyticAt ℂ (inv t) (P (w t)) := (an t).analyticAt_localInverse (reg t)
    rw [hw] at H
    exact H.comp (h.hol t)
  have down (t) : P ∘ G t =ᶠ[𝓝 (γ t)] F t := by
    have T : Tendsto (F t) (𝓝 (γ t)) (𝓝 (P (w t))) := by
      rw [hw]; exact (h.hol t).continuousAt
    exact T.eventually ((an t).hasStrictDerivAt.eventually_right_inverse (reg t))
  refine ⟨G, ⟨hol, fun t => ?_⟩, val, down⟩
  have l := cw.continuousAt.eventually ((an t).hasStrictDerivAt.eventually_left_inverse (reg t))
  filter_upwards [h.near t, l, c.continuousAt.eventually (hol t).eventually_analyticAt,
    c.continuousAt.eventually (down t).eventuallyEq_nhds] with s e el hs eq
  apply inverse_unique (P := P) (hol s).continuousAt hs.continuousAt
  · rw [val]; exact an _
  · rw [val]; exact reg _
  · rw [val]
    change w s = inv t (F t (γ s))
    rw [← e.eq_of_nhds, ← hw]
    exact el.symm
  · exact ((down s).trans e).trans eq.symm

lemma power_regular {m : ℕ} (hm : m ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    deriv (fun w : ℂ => w ^ m) z ≠ 0 := by
  rw [deriv_pow_field]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hm) (pow_ne_zero _ hz)

lemma exp_regular (z : ℂ) : deriv Complex.exp z ≠ 0 := by
  rw [(Complex.hasDerivAt_exp z).deriv]
  exact Complex.exp_ne_zero z

/-! ### The three kinds of choices -/

open Arche.Lessons.MissingAlgebra.Parameters.NoFormula (comm)

def Primitive (x : ℂ) (u v : Fn) := ∀ᶠ z in 𝓝 x, HasDerivAt v (u z) z

lemma Primitive.analytic (h : Primitive a f g) : AnalyticAt ℂ g a :=
  Complex.analyticAt_iff_eventually_differentiableAt.mpr (h.mono fun _ e => e.differentiableAt)

lemma Primitive.shift {v : Fn} (h : Primitive a f g) (k : Primitive a f v) :
    ∃ c : ℂ, g =ᶠ[𝓝 a] (fun z => v z + c) := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (h.and k)
  obtain ⟨c, hc⟩ := isOpen_ball.exists_eq_add_of_deriv_eq (convex_ball a r).isPreconnected
    (f := g) (g := v)
    (fun _ hz => (hsub hz).1.differentiableAt.differentiableWithinAt)
    (fun _ hz => (hsub hz).2.differentiableAt.differentiableWithinAt)
    (fun _ hz => (hsub hz).1.deriv.trans (hsub hz).2.deriv.symm)
  exact ⟨c, eventuallyEq_of_mem (ball_mem_nhds _ hr) hc⟩

/-- A primitive on a short interval of the path, simultaneously for all the
integrand germs there. -/
lemma Along.local_primitive (h : Along γ F) (c : Continuous γ) (t : I) :
    ∃ v : Fn, ∀ᶠ s in 𝓝 t, Primitive (γ s) (F s) v := by
  obtain ⟨r, hr, hd⟩ := disc (h.hol t)
  obtain ⟨v, hv⟩ := hd.isExactOn_ball
  refine ⟨v, ?_⟩
  filter_upwards [h.near t, c.continuousAt.eventually (ball_mem_nhds (γ t) hr)] with s es hs
  unfold Primitive
  filter_upwards [es, isOpen_ball.mem_nhds hs] with z ez hz
  rw [ez]
  exact hv z hz

/-- Extend across one subinterval by matching the additive constant at its
left endpoint. The old representatives remain in use up to the join. -/
private def Through (γ : I → ℂ) (F : I → Fn) (v : Fn) (a : I) : Prop :=
  ∃ G : I → Fn, G 0 =ᶠ[𝓝 (γ 0)] v ∧ ∀ t ≤ a,
    Primitive (γ t) (F t) (G t) ∧ ∀ᶠ s in 𝓝 t, G s =ᶠ[𝓝 (γ s)] G t

private lemma extend_primitive {u v : Fn} {x y : I} (c : Continuous γ) (le : x ≤ y)
    (before : Through γ F v x) (next : ∀ s ∈ Icc x y, Primitive (γ s) (F s) u) :
    Through γ F v y := by
  obtain ⟨G, h₀, h⟩ := before
  obtain ⟨k, hk⟩ := (h x le_rfl).1.shift (next x (left_mem_Icc.mpr le))
  let H := fun s : I => if s ≤ x then G s else (fun z => u z + k)
  refine ⟨H, by simpa [H, unitInterval.nonneg] using h₀, fun t ht => ?_⟩
  rcases lt_trichotomy t x with lt | rfl | gt
  · refine ⟨by simpa [H, lt.le] using (h t lt.le).1, ?_⟩
    filter_upwards [gt_mem_nhds lt, (h t lt.le).2] with s hs e
    simpa only [H, ite_eq_left (le_of_lt hs), ite_eq_left lt.le] using e
  · refine ⟨by simpa [H] using (h t le_rfl).1, ?_⟩
    filter_upwards [(h t le_rfl).2, c.continuousAt.eventually hk.eventuallyEq_nhds] with s e j
    by_cases b : s ≤ t
    · simpa [H, b] using e
    · simpa [H, b] using j.symm
  · constructor
    · simp only [H, ite_eq_right gt.not_ge]
      exact (next t ⟨gt.le, ht⟩).mono fun _ hz => hz.add_const k
    · filter_upwards [lt_mem_nhds gt] with s hs
      simp only [H, ite_eq_right gt.not_ge, ite_eq_right (not_le_of_gt hs)]
      exact .refl _ _

lemma Along.integrate (h : Along γ F) (c : Continuous γ) (start : Primitive (γ 0) (F 0) g) :
    ∃ G, Along γ G ∧ G 0 =ᶠ[𝓝 (γ 0)] g ∧ ∀ t, Primitive (γ t) (F t) (G t) := by
  choose v hv using h.local_primitive c
  choose U hu op mem using fun t => _root_.eventually_nhds_iff.mp (hv t)
  obtain ⟨r, z, mono, ⟨n, hn⟩, cover⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval op
      (fun t _ => mem_iUnion.mpr ⟨t, mem t⟩)
  have extend (j : ℕ) : Through γ F g (r j) := by
    induction j with
    | zero =>
      rw [z]
      refine ⟨fun _ => g, .refl _ _, fun t ht => ?_⟩
      obtain rfl : t = 0 := le_antisymm ht (unitInterval.nonneg t)
      exact ⟨start, Eventually.of_forall fun _ => .refl _ _⟩
    | succ j ih =>
      obtain ⟨t, ht⟩ := cover j
      exact extend_primitive (u := v t) c (mono (Nat.le_succ j)) ih fun s hs => hu t s (ht hs)
  obtain ⟨G, e, k⟩ := extend n
  rw [hn n le_rfl] at k
  exact ⟨G, ⟨fun t => (k t (unitInterval.le_one t)).1.analytic,
    fun t => (k t (unitInterval.le_one t)).2⟩, e, fun t => (k t (unitInterval.le_one t)).1⟩

lemma Carry.map {T : Fn} (h : Carry p f g) (entire : ∀ z, AnalyticAt ℂ T z) :
    Carry p (T ∘ f) (T ∘ g) := by
  obtain ⟨F, hF, s, t⟩ := h
  exact ⟨_, hF.comp (f := T) (fun _ => entire _), s.fun_comp T, t.fun_comp T⟩

lemma Carry.add {u v : Fn} (h : Carry p f g) (k : Carry p u v) :
    Carry p (fun z => f z + u z) (fun z => g z + v z) := by
  obtain ⟨_, h, e, j⟩ := h
  obtain ⟨_, k, e', j'⟩ := k
  exact ⟨_, h.add k, e.add e', j.add j'⟩

lemma Carry.fixed (h : ∀ s, AnalyticAt ℂ f (p s)) : Carry p f f :=
  ⟨_, Along.fixed h, .refl _ _, .refl _ _⟩

variable {α β : Path a a}

lemma turns {T S : Fn} (h : Carry α f (T ∘ f)) (k : Carry β f (S ∘ f))
    (t : ∀ z, AnalyticAt ℂ T z) (s : ∀ z, AnalyticAt ℂ S z) (eq : Function.Commute T S) :
    Carry (comm α β) f f := by
  have third := (h.map s).symm
  rw [show S ∘ (T ∘ f) = T ∘ (S ∘ f) from funext fun _ => (eq _).symm] at third
  exact ((h.trans (k.map t)).trans third).trans k.symm

def Shift (α : Path a a) (f : Fn) : Prop := ∃ c : ℂ, Carry α f (fun z => f z + c)

def Scale (α : Path a a) (f : Fn) : Prop := ∃ c : ℂ, Carry α f (fun z => c * f z)

lemma Shift.commutes (h : Shift α f) (k : Shift β f) : Carry (comm α β) f f := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨d, hd⟩ := k
  exact turns (T := fun z => z + c) (S := fun z => z + d) hc hd
    (fun _ => analyticAt_id.add analyticAt_const) (fun _ => analyticAt_id.add analyticAt_const)
    (fun z => add_right_comm z d c)

lemma Scale.commutes (h : Scale α f) (k : Scale β f) : Carry (comm α β) f f := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨d, hd⟩ := k
  exact turns (T := fun z => c * z) (S := fun z => d * z) hc hd
    (fun _ => analyticAt_const.mul analyticAt_id) (fun _ => analyticAt_const.mul analyticAt_id)
    (fun z => mul_left_comm c d z)

lemma integral_shift (h : Carry α f f) (pr : Primitive a f g) : Shift α g := by
  obtain ⟨F, hF, e, j⟩ := h
  have init : Primitive (α 0) (F 0) g := by
    rw [α.source]
    exact (e.and pr).mono fun _ b => b.1.symm ▸ b.2
  obtain ⟨G, hG, e', pr'⟩ := hF.integrate α.continuous init
  have last := pr' 1
  rw [α.target] at last
  have fin : Primitive a f (G 1) := (j.and last).mono fun _ b => b.1 ▸ b.2
  obtain ⟨c, hc⟩ := fin.shift pr
  rw [α.source] at e'
  exact ⟨c, G, hG, e', hc⟩

/-- A continuation of the argument which returns and is nowhere zero
along this path. -/
def RegularReturn (α : Path a a) (f : Fn) : Prop :=
  ∃ F, Along α F ∧ F 0 =ᶠ[𝓝 a] f ∧ F 1 =ᶠ[𝓝 a] f ∧ ∀ t, F t (α t) ≠ 0

lemma RegularReturn.fixed (an : ∀ t, AnalyticAt ℂ f (α t)) (nz : ∀ t, f (α t) ≠ 0) :
    RegularReturn α f := ⟨_, Along.fixed an, .refl _ _, .refl _ _, nz⟩

lemma RegularReturn.inverse {P : Fn} (h : RegularReturn α f)
    (cov : IsCoveringMapOn P {0}ᶜ) (an : ∀ z, AnalyticAt ℂ P z)
    (reg : ∀ z, P z ≠ 0 → deriv P z ≠ 0) (hg : AnalyticAt ℂ g a)
    (pg : P ∘ g =ᶠ[𝓝 a] f) :
    ∃ v, Carry α g v ∧ AnalyticAt ℂ v a ∧ P ∘ v =ᶠ[𝓝 a] f := by
  obtain ⟨F, hF, s, t, nz⟩ := h
  let c : C(I, ℂ) := ⟨_, hF.values α.continuous⟩
  have init : P (g a) = c 0 := by
    change _ = F 0 (α 0)
    rw [α.source]; exact (pg.trans s.symm).eq_of_nhds
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace ℝ
  obtain ⟨w, ⟨e, l⟩, -⟩ := cov.existsUnique_continuousMap_lifts c init nz
  have pow (r : I) : P (w r) = F r (α r) := congrFun l r
  have d (r : I) := reg (w r) (by rw [pow]; exact nz r)
  obtain ⟨G, hG, val, down⟩ := hF.lift α.continuous w.continuous pow (fun _ => an _) d
  have g₀ := hG.hol 0
  have g₁ := hG.hol 1
  have v₀ := val 0
  have d₀ := down 0
  have d₁ := down 1
  rw [α.source] at g₀ v₀ d₀
  rw [α.target] at g₁ d₁
  refine ⟨G 1, ⟨G, hG, ?_, .refl _ _⟩, g₁, d₁.trans t⟩
  exact inverse_unique g₀.continuousAt hg.continuousAt (an _) (by rw [v₀]; exact d 0)
    (v₀.trans e) ((d₀.trans s).trans pg.symm)

lemma RegularReturn.log (h : RegularReturn α f) (hg : AnalyticAt ℂ g a)
    (pg : Complex.exp ∘ g =ᶠ[𝓝 a] f) : Shift α g := by
  obtain ⟨v, ⟨G, hG, s, t⟩, hv, pv⟩ := h.inverse Complex.isCoveringMapOn_exp
    (fun _ => analyticAt_cexp) (fun z _ => exp_regular z) hg pg
  let k := v a - g a
  have e : Complex.exp (v a) = Complex.exp (g a) := (pv.trans pg.symm).eq_of_nhds
  have ek : Complex.exp k = 1 := by
    rw [show k = v a - g a from rfl, Complex.exp_sub, e, div_self (Complex.exp_ne_zero _)]
  refine ⟨k, G, hG, s, t.trans ?_⟩
  apply inverse_unique (P := Complex.exp) hv.continuousAt
    (hg.continuousAt.add continuousAt_const) analyticAt_cexp (exp_regular _)
  · simp
  · filter_upwards [pv.trans pg.symm] with z hz
    change Complex.exp (v z) = Complex.exp (g z + k)
    rw [Complex.exp_add, ek, mul_one]
    exact hz

lemma RegularReturn.root (h : RegularReturn α f) {m : ℕ} (hm : m ≠ 0)
    (hg : AnalyticAt ℂ g a) (pg : (fun z => g z ^ m) =ᶠ[𝓝 a] f) : Scale α g := by
  have reg (z : ℂ) (nz : z ^ m ≠ 0) : deriv (fun w : ℂ => w ^ m) z ≠ 0 :=
    power_regular hm (fun hz => nz (by rw [hz, zero_pow hm]))
  obtain ⟨v, ⟨G, hG, s, t⟩, hv, pv⟩ :=
    h.inverse (isCoveringMapOn_npow m (Nat.cast_ne_zero.mpr hm)) (fun _ => analyticAt_id.pow m)
      reg hg pg
  have nf : f a ≠ 0 := by
    obtain ⟨F, _, u, _, nz⟩ := h
    simpa [u.eq_of_nhds] using nz 0
  have ng : g a ^ m ≠ 0 := by rw [show g a ^ m = f a from pg.eq_of_nhds]; exact nf
  have nv : v a ^ m ≠ 0 := by rw [show v a ^ m = f a from pv.eq_of_nhds]; exact nf
  let k := v a / g a
  have e : v a ^ m = g a ^ m := (pv.trans pg.symm).eq_of_nhds
  have ek : k ^ m = 1 := by unfold k; rw [div_pow, e, div_self ng]
  refine ⟨k, G, hG, s, t.trans ?_⟩
  apply inverse_unique (P := fun w => w ^ m) hv.continuousAt
    (continuousAt_const.mul hg.continuousAt) (analyticAt_id.pow m) (reg _ nv)
  · exact (div_mul_cancel₀ _ (fun hz => ng (by rw [hz, zero_pow hm]))).symm
  · filter_upwards [pv.trans pg.symm] with z hz
    change v z ^ m = (k * g z) ^ m
    rw [mul_pow, ek, one_mul]
    exact hz

/-! ### Formulas on discs

The constructors give the earlier lines used at each step. A finite list
can be unfolded at its last line, duplicating a previous line when needed.
Conversely, appending the lists for the arguments and then this step gives
the corresponding list. The set Φ restricts which entire functions can be used.
The last constructor only changes a representative outside D. -/

inductive Formula (D : Set ℂ) (Φ : Set Fn) : Fn → Prop
  | const (z : ℂ) : Formula D Φ (fun _ => z)
  | var : Formula D Φ id
  | add {f g : Fn} : Formula D Φ f → Formula D Φ g → Formula D Φ (fun z => f z + g z)
  | sub {f g : Fn} : Formula D Φ f → Formula D Φ g → Formula D Φ (fun z => f z - g z)
  | mul {f g : Fn} : Formula D Φ f → Formula D Φ g → Formula D Φ (fun z => f z * g z)
  | div {f g : Fn} : Formula D Φ f → Formula D Φ g → (∀ z ∈ D, g z ≠ 0) →
      Formula D Φ (fun z => f z / g z)
  | apply {f φ : Fn} : Formula D Φ f → φ ∈ Φ → Differentiable ℂ φ → Formula D Φ (φ ∘ f)
  | root {f g : Fn} (m : ℕ) : m ≠ 0 → Formula D Φ f → DifferentiableOn ℂ g D →
      (∀ z ∈ D, g z ^ m = f z) → Formula D Φ g
  | log {f g : Fn} : Formula D Φ f → DifferentiableOn ℂ g D → (∀ z ∈ D, Complex.exp (g z) = f z) →
      Formula D Φ g
  | integral {f g : Fn} : Formula D Φ f → (∀ z ∈ D, HasDerivAt g (f z) z) → Formula D Φ g
  | congr {f g : Fn} : Formula D Φ f → EqOn f g D → Formula D Φ g

def Solves (Φ : Set Fn) (P : ℂ → ℂ → Prop) : Prop :=
  ∃ (a : ℂ) (r : ℝ), 0 < r ∧ ∃ f, Formula (ball a r) Φ f ∧ ∀ t ∈ ball a r, P t (f t)

def calculator : Set Fn := {Complex.exp, Complex.sin}

variable {D D' : Set ℂ} {Φ : Set Fn}

lemma Formula.restrict (h : Formula D Φ f) (s : D' ⊆ D) : Formula D' Φ f := by
  induction h with
  | const z => exact .const z
  | var => exact .var
  | add _ _ h k => exact .add h k
  | sub _ _ h k => exact .sub h k
  | mul _ _ h k => exact .mul h k
  | div _ _ e h k => exact .div h k (fun z hz => e z (s hz))
  | apply _ a e h => exact .apply h a e
  | root m hm _ d e h => exact .root m hm h (d.mono s) (fun z hz => e z (s hz))
  | log _ d e h => exact .log h (d.mono s) (fun z hz => e z (s hz))
  | integral _ e h => exact .integral h (fun z hz => e z (s hz))
  | congr _ e h => exact .congr h (e.mono s)

lemma Formula.hol (h : Formula D Φ f) : DifferentiableOn ℂ f D := by
  induction h with
  | const _ => exact differentiableOn_const _
  | var => exact differentiableOn_id
  | add _ _ h k => exact h.add k
  | sub _ _ h k => exact h.sub k
  | mul _ _ h k => exact h.mul k
  | div _ _ e h k => exact h.div k e
  | apply _ _ e h => exact e.comp_differentiableOn h
  | root _ _ _ d _ _ | log _ d _ _ => exact d
  | integral _ e _ => exact fun z hz => (e z hz).differentiableAt.differentiableWithinAt
  | congr _ e h => exact h.congr e.symm

/-- A formula for f on some neighbourhood of a. Shrinking to a disc
makes the common domain of finitely many local choices explicit. -/
def Built (Φ : Set Fn) (a : ℂ) (f : Fn) := ∃ D ∈ 𝓝 a, Formula D Φ f

lemma Built.hol (h : Built Φ a f) : AnalyticAt ℂ f a := by
  obtain ⟨_, mem, formula⟩ := h
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp mem
  exact (formula.restrict sub).hol.analyticOnNhd isOpen_ball _ (mem_ball_self hr)

lemma Built.const (z : ℂ) : Built Φ a (fun _ => z) := ⟨_, univ_mem, .const z⟩
lemma Built.var : Built Φ a id := ⟨_, univ_mem, .var⟩

lemma Built.add (h : Built Φ a f) (j : Built Φ a g) : Built Φ a (fun t => f t + g t) := by
  obtain ⟨_, mem, x⟩ := h
  obtain ⟨_, mem', y⟩ := j
  exact ⟨_, inter_mem mem mem', .add (x.restrict inter_subset_left) (y.restrict inter_subset_right)⟩

lemma Built.sub (h : Built Φ a f) (j : Built Φ a g) : Built Φ a (fun t => f t - g t) := by
  obtain ⟨_, mem, x⟩ := h
  obtain ⟨_, mem', y⟩ := j
  exact ⟨_, inter_mem mem mem', .sub (x.restrict inter_subset_left) (y.restrict inter_subset_right)⟩

lemma Built.mul (h : Built Φ a f) (j : Built Φ a g) : Built Φ a (fun t => f t * g t) := by
  obtain ⟨_, mem, x⟩ := h
  obtain ⟨_, mem', y⟩ := j
  exact ⟨_, inter_mem mem mem', .mul (x.restrict inter_subset_left) (y.restrict inter_subset_right)⟩

lemma Built.pow (h : Built Φ a f) (m : ℕ) : Built Φ a (fun t => f t ^ m) := by
  induction m with
  | zero => simpa using (Built.const (Φ := Φ) (a := a) 1)
  | succ m ih => simpa only [pow_succ] using ih.mul h

lemma Built.div (h : Built Φ a f) (j : Built Φ a g) (nz : g a ≠ 0) :
    Built Φ a (fun t => f t / g t) := by
  have ne := j.hol.continuousAt.eventually_ne nz
  obtain ⟨_, mem, x⟩ := h
  obtain ⟨_, mem', y⟩ := j
  exact ⟨_, inter_mem mem (inter_mem mem' ne), .div (x.restrict inter_subset_left)
    (y.restrict (inter_subset_right.trans inter_subset_left)) (fun _ e => e.2.2)⟩

lemma Built.comp {φ : Fn} (h : Built Φ a f) (allowed : φ ∈ Φ) (entire : Differentiable ℂ φ) :
    Built Φ a (φ ∘ f) := by
  obtain ⟨_, mem, x⟩ := h
  exact ⟨_, mem, .apply x allowed entire⟩

lemma Built.log (h : Built Φ a f) (an : AnalyticAt ℂ g a)
    (e : Complex.exp ∘ g =ᶠ[𝓝 a] f) : Built Φ a g := by
  obtain ⟨_, mem, x⟩ := h
  obtain ⟨ρ, hr, d⟩ := disc an
  exact ⟨_, inter_mem mem (inter_mem (ball_mem_nhds _ hr) e),
    .log (x.restrict inter_subset_left) (d.mono (inter_subset_right.trans inter_subset_left))
      (fun _ hz => hz.2.2)⟩

lemma Built.root {m : ℕ} (hm : m ≠ 0) (h : Built Φ a f) (an : AnalyticAt ℂ g a)
    (e : (fun t => g t ^ m) =ᶠ[𝓝 a] f) : Built Φ a g := by
  obtain ⟨_, mem, x⟩ := h
  obtain ⟨ρ, hr, d⟩ := disc an
  exact ⟨_, inter_mem mem (inter_mem (ball_mem_nhds _ hr) e),
    .root m hm (x.restrict inter_subset_left) (d.mono (inter_subset_right.trans inter_subset_left))
      (fun _ hz => hz.2.2)⟩

lemma Built.takeRoot (h : Built Φ a f) (m : ℕ) (hm : m ≠ 0) (nz : f a ≠ 0) :
    ∃ g, Built Φ a g ∧ (∀ᶠ z in 𝓝 a, g z ^ m = f z) ∧ g a ≠ 0 := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (f a) (Nat.one_le_iff_ne_zero.mpr hm)
  have nw : w ≠ 0 := fun e => nz (by rw [← hw, e, zero_pow hm])
  have an : AnalyticAt ℂ (fun z : ℂ => z ^ m) w := analyticAt_id.pow m
  have d := power_regular hm nw
  let L := HasStrictDerivAt.localInverse _ _ _ an.hasStrictDerivAt d
  have hol : AnalyticAt ℂ L (f a) := hw ▸ an.analyticAt_localInverse d
  have T : Tendsto f (𝓝 a) (𝓝 (w ^ m)) := by rw [hw]; exact h.hol.continuousAt
  have eq : ∀ᶠ z in 𝓝 a, L (f z) ^ m = f z :=
    T.eventually (an.hasStrictDerivAt.eventually_right_inverse d)
  exact ⟨L ∘ f, h.root hm (hol.comp h.hol) eq, eq, fun e =>
    nz (by rw [← eq.self_of_nhds, show L (f a) = 0 from e, zero_pow hm])⟩

lemma Built.solves {P : ℂ → ℂ → Prop} (h : Built Φ a f)
    (eq : ∀ᶠ z in 𝓝 a, P z (f z)) : Solves Φ P := by
  obtain ⟨D, mem, form⟩ := h
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem mem eq)
  exact ⟨a, r, hr, f, form.restrict (hsub.trans inter_subset_left), fun _ hz => (hsub hz).2⟩

end Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain2.Shared
