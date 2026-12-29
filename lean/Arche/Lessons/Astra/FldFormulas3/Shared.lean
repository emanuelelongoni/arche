import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer
import Mathlib.Tactic.Group
import Mathlib.Tactic.FinCases

/-! Analytic continuation by chains of overlapping open sets.

The five labelled functions are continued together with an auxiliary list of
functions. The list is padded with zeros at the start. Only finitely many
instructions are used to produce any formula. A change of labels acts on the
five functions alone.
-/

noncomputable section
namespace Arche.Lessons.Astra.FldFormulas3.Shared

open Set Metric Topology Filter Equiv

abbrev Fn := ℂ → ℂ
abbrev Labels := Fin 5
abbrev Sym := Perm Labels
abbrev Stack := ℕ → Fn

/-- A locally constant truth value on a preconnected set is constant. -/
lemma propagate {s : Set ℂ} (hs : IsPreconnected s) (P : ℂ → Prop)
    (hl : ∀ x ∈ s, ∀ᶠ y in 𝓝 x, P x ↔ P y)
    {x y : ℂ} (hx : x ∈ s) (hy : y ∈ s) : P x ↔ P y :=
  hs.induction₂ (fun a b ↦ P a ↔ P b) (fun a ha ↦ (hl a ha).filter_mono nhdsWithin_le_nhds)
    (fun _ _ _ _ _ _ ↦ Iff.trans) (fun _ _ _ _ ↦ Iff.symm) hx hy

lemma punctured {x : ℂ} {r : ℝ} (hr : 0 < r) :
    IsPreconnected (ball x r \ {x}) := by
  let e : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univBall x r
  have he : e.target = ball x r := OpenPartialHomeomorph.univBall_target x hr
  have hs : ∀ z, z ∈ e.source := by simp [e]
  have hc : Continuous e := OpenPartialHomeomorph.continuous_univBall x r
  have himg : e '' ({0}ᶜ : Set ℂ) = ball x r \ {x} := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨he ▸ e.map_source (hs y), fun hz ↦ hy ?_⟩
      exact e.injOn (hs y) (hs 0) (by simpa [e] using (show e y = x from hz))
    · rintro ⟨hz, hne⟩
      have eq := e.right_inv (he.symm ▸ hz)
      refine ⟨e.symm z, fun h ↦ hne ?_, eq⟩
      change e.symm z = 0 at h
      rw [h] at eq
      simpa [e] using eq.symm
  rw [← himg]
  exact ((countable_singleton (0 : ℂ)).isConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)).isPreconnected.image _ hc.continuousOn

/-- A discrete set of exceptions cannot separate an open plane domain.
Compare the truth values in punctured neighbourhoods, including at the
exceptional points. -/
lemma propagate_off {s : Set ℂ} (ho : IsOpen s) (hs : IsPreconnected s)
    (R P : ℂ → Prop) (hR : ∀ x ∈ s, ∀ᶠ y in 𝓝[≠] x, R y)
    (hl : ∀ x ∈ s, R x → ∀ᶠ y in 𝓝 x, P x ↔ P y)
    {x y : ℂ} (hx : x ∈ s) (hy : y ∈ s) (rx : R x) (ry : R y) : P x ↔ P y := by
  let Q : ℂ → Prop := fun z ↦ ∀ᶠ t in 𝓝[≠] z, P t
  have agree (a : ℂ) (ha : a ∈ s) (ra : R a) : Q a ↔ P a := by
    have l := (hl a ha ra).filter_mono (nhdsWithin_le_nhds (s := {a}ᶜ))
    exact ⟨fun h ↦ (l.and h).exists.elim fun _ e ↦ e.1.mpr e.2,
      fun h ↦ l.mono fun _ e ↦ e.mp h⟩
  rw [← agree x hx rx, ← agree y hy ry]
  apply propagate hs Q _ hx hy
  intro a ha
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp
    ((ho.eventually_mem ha).and (eventually_nhdsWithin_iff.mp (hR a ha)))
  have hb (b : ℂ) (hb : b ∈ ball a r \ {a}) : b ∈ s ∧ R b :=
    ⟨(h hb.1).1, (h hb.1).2 hb.2⟩
  have hm : ∀ᶠ t in 𝓝[≠] a, t ∈ ball a r \ {a} :=
    ((eventually_mem_set.mpr (ball_mem_nhds a hr)).filter_mono nhdsWithin_le_nhds).and
      self_mem_nhdsWithin
  filter_upwards [ball_mem_nhds a hr] with b hb'
  by_cases e : b = a
  · subst b; rfl
  have mem : b ∈ ball a r \ {a} := ⟨hb', e⟩
  rw [agree b (hb b mem).1 (hb b mem).2]
  have heq : ∀ᶠ t in 𝓝[≠] a, P b ↔ P t :=
    hm.mono fun t ht ↦ propagate (punctured hr) P
      (fun z hz ↦ hl z (hb z hz).1 (hb z hz).2) mem ht
  exact ⟨fun q ↦ (heq.and q).exists.elim fun _ h' ↦ h'.1.mpr h'.2,
    fun p ↦ heq.mono fun _ eq ↦ eq.mp p⟩

/-- One simultaneous analytic element. -/
@[ext] structure Chart where
  U : Set ℂ
  op : IsOpen U
  conn : IsConnected U
  r : Labels → Fn
  s : Stack
  ar : ∀ i, AnalyticOnNhd ℂ (r i) U
  an : ∀ i, AnalyticOnNhd ℂ (s i) U

namespace Chart

def perm (A : Chart) (σ : Sym) : Chart :=
  { A with r := fun i ↦ A.r (σ i), ar := fun i ↦ A.ar (σ i) }

def put (A : Chart) (f : Fn) (h : AnalyticOnNhd ℂ f A.U) : Chart :=
  { A with s := fun i ↦ Nat.casesOn i f A.s, an := by rintro (_|i); exact h; exact A.an i }

def cut (A : Chart) {V : Set ℂ} (o : IsOpen V) (c : IsConnected V) (h : V ⊆ A.U) : Chart :=
  ⟨V, o, c, A.r, A.s, fun i ↦ (A.ar i).mono h, fun i ↦ (A.an i).mono h⟩

def Same (A B : Chart) (z : ℂ) : Prop :=
  (∀ i, A.r i z = B.r i z) ∧ (∀ i, A.s i z = B.s i z)

/-- Each link identifies all functions on a neighbourhood in an overlap.
The equivalence is the finite chain of such links. -/
inductive Chain : Chart → Chart → Prop
  | link {A B : Chart} {x : ℂ} (ha : x ∈ A.U) (hb : x ∈ B.U)
      (h : ∀ᶠ z in 𝓝 x, Same A B z) : Chain A B
  | trans {A B C : Chart} (a : Chain A B) (b : Chain B C) : Chain A C

variable {A B C : Chart}

lemma Chain.refl (A : Chart) : Chain A A := by
  obtain ⟨x, hx⟩ := A.conn.nonempty
  exact .link hx hx (.of_forall fun _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩)

lemma Chain.symm (h : Chain A B) : Chain B A := by
  induction h with
  | link ha hb e => exact .link hb ha (e.mono fun _ h ↦
      ⟨fun i ↦ (h.1 i).symm, fun i ↦ (h.2 i).symm⟩)
  | trans _ _ i j => exact j.trans i

lemma Chain.perm (h : Chain A B) (σ : Sym) : Chain (A.perm σ) (B.perm σ) := by
  induction h with
  | link ha hb e => exact .link ha hb (e.mono fun _ h ↦ ⟨fun i ↦ h.1 (σ i), h.2⟩)
  | trans _ _ i j => exact i.trans j

lemma Chain.eq (h : Chain A B) (i : Labels) (j : ℕ) (e : EqOn (A.r i) (A.s j) A.U) :
    EqOn (B.r i) (B.s j) B.U := by
  induction h with
  | @link a b x ha hb he =>
    apply (b.ar i).eqOn_of_preconnected_of_eventuallyEq (b.an j) b.conn.isPreconnected hb
    filter_upwards [he, a.op.mem_nhds ha] with y hy hy'
    exact (hy.1 i).symm.trans ((e hy').trans (hy.2 j))
  | trans _ _ i j => exact j (i e)

@[simp] lemma perm_one (A : Chart) : A.perm 1 = A := rfl
lemma perm_mul (A : Chart) (σ τ : Sym) : (A.perm σ).perm τ = A.perm (σ * τ) := rfl

/-- Permutations obtainable while restoring every auxiliary function. -/
def group (A : Chart) : Subgroup Sym where
  carrier := {σ | Chain A (A.perm σ)}
  one_mem' := Chain.refl _
  mul_mem' {σ τ} h k := Chain.trans k (Chain.perm h τ)
  inv_mem' {σ} h := by
    change Chain A (A.perm σ) at h
    have he := (h.perm σ⁻¹).symm
    rw [perm_mul, mul_inv_cancel, perm_one] at he
    exact he

def Strong (A : Chart) : Prop := alternatingGroup Labels ≤ A.group

lemma Strong.run (h : A.Strong) {σ : Sym} (hs : σ ∈ alternatingGroup Labels) :
    Chain A (A.perm σ) := h hs

lemma Strong.transfer (h : A.Strong) (e : Chain A B) : B.Strong :=
  fun _ hs ↦ e.symm.trans ((h.run hs).trans (e.perm _))

lemma Strong.cut (h : A.Strong) {V : Set ℂ} (o : IsOpen V) (c : IsConnected V)
    (sub : V ⊆ A.U) : (A.cut o c sub).Strong := by
  obtain ⟨x, hx⟩ := c.nonempty
  exact h.transfer (.link (sub hx) hx (.of_forall fun _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩))

end Chart

/-- Local inversion, with the value and both identities retained. -/
lemma inverse_germ {p : Fn} {a : ℂ} (ha : AnalyticAt ℂ p a) (hn : deriv p a ≠ 0) :
    ∃ r : Fn, AnalyticAt ℂ r (p a) ∧ r (p a) = a ∧
      (∀ᶠ z in 𝓝 (p a), p (r z) = z) ∧ ∀ᶠ z in 𝓝 a, r (p z) = z :=
  ⟨_, ha.analyticAt_localInverse hn, (ha.hasStrictDerivAt.eventually_left_inverse hn).self_of_nhds,
    ha.hasStrictDerivAt.eventually_right_inverse hn,
    ha.hasStrictDerivAt.eventually_left_inverse hn⟩

lemma branches_eq {p u v : Fn} {x : ℂ} (hu : ContinuousAt u x) (hv : ContinuousAt v x)
    (he : u x = v x) (ha : AnalyticAt ℂ p (u x)) (hn : deriv p (u x) ≠ 0)
    (hp : ∀ᶠ z in 𝓝 x, p (u z) = p (v z)) : u =ᶠ[𝓝 x] v := by
  obtain ⟨r, -, -, -, hr⟩ := inverse_germ ha hn
  have ht : Tendsto v (𝓝 x) (𝓝 (u x)) := he.symm ▸ hv
  filter_upwards [hu.eventually hr, ht.eventually hr, hp] with z h1 h2 h3
  exact h1.symm.trans ((congrArg r h3).trans h2)

lemma inverse_over {p f : Fn} {a x : ℂ} (hp : AnalyticAt ℂ p a) (hn : deriv p a ≠ 0)
    (hf : AnalyticAt ℂ f x) (he : p a = f x) :
    ∃ g : Fn, AnalyticAt ℂ g x ∧ g x = a ∧ ∀ᶠ z in 𝓝 x, p (g z) = f z := by
  obtain ⟨r, hr, h0, hpr, -⟩ := inverse_germ hp hn
  rw [he] at hr h0 hpr
  exact ⟨r ∘ f, hr.comp hf, h0, hf.continuousAt.eventually hpr⟩

lemma exp_an (z : ℂ) : AnalyticAt ℂ Complex.exp z :=
  Complex.differentiable_exp.analyticAt z

lemma exp_reg (z : ℂ) : deriv Complex.exp z ≠ 0 := by
  rw [(Complex.hasDerivAt_exp z).deriv]
  exact Complex.exp_ne_zero z

lemma pow_an (m : ℕ) (z : ℂ) : AnalyticAt ℂ (fun w : ℂ ↦ w ^ m) z :=
  analyticAt_id.fun_pow m

lemma pow_reg {m : ℕ} (hm : 0 < m) {z : ℂ} (hz : z ^ m ≠ 0) :
    deriv (fun w : ℂ ↦ w ^ m) z ≠ 0 := by
  rw [(hasDerivAt_pow m z).deriv]
  have h : z ≠ 0 := fun h ↦ hz (by rw [h, zero_pow hm.ne'])
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (pow_ne_zero _ h)

open Chart

/-- The four instructions which may require shrinking the current disc or
making a choice. The denominator or the argument is on top of the stack. -/
inductive Op
  | quotient
  | root (m : ℕ) (hm : 0 < m)
  | logarithm
  | integral

namespace Op

def guard (k : Op) (s : Stack) : Fn :=
  match k with
  | .integral => fun _ ↦ 1
  | _ => s 0

def Eqn (k : Op) (s : Stack) (u : Fn) (z : ℂ) : Prop :=
  match k with
  | .quotient => u z = s 1 z / s 0 z
  | .root m _ => u z ^ m = s 0 z
  | .logarithm => Complex.exp (u z) = s 0 z
  | .integral => HasDerivAt u (s 0 z) z

def act (k : Op) (c : ℂ) : Fn :=
  match k with
  | .root _ _ => fun z ↦ c * z
  | _ => fun z ↦ c + z

lemma act_an (k : Op) (c z : ℂ) : AnalyticAt ℂ (k.act c) z := by
  cases k
  · exact analyticAt_const.fun_add analyticAt_id
  · exact analyticAt_const.fun_mul analyticAt_id
  · exact analyticAt_const.fun_add analyticAt_id
  · exact analyticAt_const.fun_add analyticAt_id

lemma act_comm (k : Op) (c d z : ℂ) : k.act c (k.act d z) = k.act d (k.act c z) := by
  cases k <;> simp only [act] <;> ring

lemma guard_an (k : Op) (P : Chart) : AnalyticOnNhd ℂ (k.guard P.s) P.U := by
  cases k <;> first | exact P.an 0 | exact fun _ _ ↦ analyticAt_const

lemma guard_congr (k : Op) {s t : Stack} {z : ℂ} (e : ∀ i, s i z = t i z) :
    k.guard s z = k.guard t z := by
  cases k <;> first | rfl | exact e 0

lemma eqn_congr (k : Op) {s t : Stack} {z : ℂ} {u : Fn} (e : ∀ i, s i z = t i z)
    (h : k.Eqn s u z) : k.Eqn t u z := by
  cases k <;> simp only [Eqn, e] at h ⊢ <;> exact h

lemma local_solution (k : Op) (P : Chart) {x : ℂ} (hx : x ∈ P.U) (hn : k.guard P.s x ≠ 0) :
    ∃ g : Fn, AnalyticAt ℂ g x ∧ ∀ᶠ z in 𝓝 x, k.Eqn P.s g z := by
  cases k with
  | quotient => exact ⟨_, (P.an 1 x hx).fun_div (P.an 0 x hx) hn, .of_forall fun _ ↦ rfl⟩
  | root m hm =>
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (P.s 0 x) hm
    obtain ⟨g, hg, -, h⟩ :=
      inverse_over (pow_an m a) (pow_reg hm (ha ▸ hn : a ^ m ≠ 0)) (P.an 0 x hx) ha
    exact ⟨g, hg, h⟩
  | logarithm =>
    obtain ⟨g, hg, -, h⟩ := inverse_over (exp_an _) (exp_reg _) (P.an 0 x hx)
      (Complex.exp_log hn)
    exact ⟨g, hg, h⟩
  | integral =>
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (P.op.mem_nhds hx)
    obtain ⟨g, hg⟩ := ((P.an 0).differentiableOn.mono hsub).isExactOn_ball
    have d : DifferentiableOn ℂ g (ball x r) :=
      fun z hz ↦ (hg z hz).differentiableAt.differentiableWithinAt
    exact ⟨g, d.analyticOnNhd isOpen_ball _ (mem_ball_self hr),
      (eventually_mem_set.mpr (ball_mem_nhds x hr)).mono hg⟩

/-- On an overlap, match the old germ by one constant change of the new
choice. The same change is valid throughout the new disc. -/
lemma fit (k : Op) {s : Stack} {x : ℂ} {u v : Fn} (hn : k.guard s x ≠ 0)
    (au : AnalyticAt ℂ u x) (av : AnalyticAt ℂ v x)
    (hu : ∀ᶠ z in 𝓝 x, k.Eqn s u z) (hv : ∀ᶠ z in 𝓝 x, k.Eqn s v z) :
    ∃ c : ℂ, u =ᶠ[𝓝 x] k.act c ∘ v ∧
      ∀ z, k.Eqn s v z → k.Eqn s (k.act c ∘ v) z := by
  cases k with
  | quotient =>
    refine ⟨0, ?_, ?_⟩
    · filter_upwards [hu, hv] with z h1 h2
      simpa only [act, Function.comp_apply, zero_add] using
        (show u z = s 1 z / s 0 z from h1).trans (Eq.symm h2)
    · simp [act, Eqn]
  | root m hm =>
    simp only [Eqn, guard] at hu hv hn
    have vx : v x ≠ 0 := fun e ↦ hn (by rw [← hv.self_of_nhds, e, zero_pow hm.ne'])
    let c := u x / v x
    have hc : c ^ m = 1 := by
      rw [show c = _ from rfl, div_pow, hu.self_of_nhds, hv.self_of_nhds, div_self hn]
    have h : ∀ z, v z ^ m = s 0 z → (c * v z) ^ m = s 0 z := by
      intro z e; rw [mul_pow, hc, one_mul, e]
    refine ⟨c, ?_, h⟩
    exact branches_eq au.continuousAt ((act_an (.root m hm) c _).comp av).continuousAt
      (div_mul_cancel₀ _ vx).symm (pow_an m _) (pow_reg hm (by rw [hu.self_of_nhds]; exact hn))
      ((hu.and hv).mono fun z h' ↦ h'.1.trans (h z h'.2).symm)
  | logarithm =>
    simp only [Eqn, guard] at hu hv hn
    let c := u x - v x
    have hc : Complex.exp c = 1 := by
      rw [show c = _ from rfl, Complex.exp_sub, hu.self_of_nhds, hv.self_of_nhds, div_self hn]
    have h : ∀ z, Complex.exp (v z) = s 0 z → Complex.exp (c + v z) = s 0 z := by
      intro z e; rw [Complex.exp_add, hc, one_mul, e]
    refine ⟨c, ?_, h⟩
    exact branches_eq au.continuousAt ((act_an .logarithm c _).comp av).continuousAt
      (sub_add_cancel _ _).symm (exp_an _) (exp_reg _)
      ((hu.and hv).mono fun z h' ↦ h'.1.trans (h z h'.2).symm)
  | integral =>
    simp only [Eqn] at hu hv
    let c := u x - v x
    have h : ∀ z, HasDerivAt v (s 0 z) z → HasDerivAt (fun t ↦ c + v t) (s 0 z) z :=
      fun _ e ↦ e.const_add c
    refine ⟨c, ?_, h⟩
    obtain ⟨r, hr, hs⟩ := Metric.eventually_nhds_iff.mp (hu.and hv)
    have he : EqOn u (fun t ↦ c + v t) (ball x r) :=
      isOpen_ball.eqOn_of_deriv_eq Metric.isPreconnected_ball
        (fun _ hz ↦ (hs hz).1.differentiableAt.differentiableWithinAt)
        (fun _ hz ↦ (h _ (hs hz).2).differentiableAt.differentiableWithinAt)
        (fun _ hz ↦ (hs hz).1.deriv.trans (h _ (hs hz).2).deriv.symm)
        (mem_ball_self hr) (sub_add_cancel _ _).symm
    exact (eventually_mem_set.mpr (ball_mem_nhds x hr)).mono fun _ hz ↦ he hz


/-- The enlarged list can reach a germ of a solution over the old list
`P` at `x`. We keep the original enlarged list `A` fixed throughout. -/
def Got (k : Op) (A P : Chart) (x : ℂ) : Prop :=
  ∃ L : Chart, Chain A L ∧ x ∈ L.U ∧ ∀ᶠ z in 𝓝 x,
    (∀ i, L.r i z = P.r i z) ∧ (∀ i, L.s (i+1) z = P.s i z) ∧ k.Eqn P.s (L.s 0) z

variable {k : Op} {A B P Q : Chart} {x y : ℂ}

lemma Got.congr (h : k.Got A P x) (e : ∀ᶠ z in 𝓝 x, Same P Q z) :
    k.Got A Q x := by
  obtain ⟨L, hL, hx, hg⟩ := h
  refine ⟨L, hL, hx, ?_⟩
  filter_upwards [hg, e] with z h h'
  exact ⟨fun i ↦ (h.1 i).trans (h'.1 i), fun i ↦ (h.2.1 i).trans (h'.2 i),
    k.eqn_congr h'.2 h.2.2⟩

lemma starts {f : Fn} (hf : AnalyticOnNhd ℂ f P.U) (h : ∀ z ∈ P.U, k.Eqn P.s f z)
    (hx : x ∈ P.U) (hc : Chain A (P.put f hf)) : k.Got A P x :=
  ⟨_, hc, hx, (P.op.eventually_mem hx).mono fun z hz ↦
    ⟨fun _ ↦ rfl, fun _ ↦ rfl, h z hz⟩⟩

/-- Extend across one whole patch on which a fixed solution is available. -/
lemma Got.match_on (h : k.Got A P x) (hx : x ∈ P.U) (hn : k.guard P.s x ≠ 0)
    {f : Fn} (hf : AnalyticOnNhd ℂ f P.U) (e : ∀ z ∈ P.U, k.Eqn P.s f z) :
    ∃ c : ℂ, (∀ z ∈ P.U, k.Eqn P.s (k.act c ∘ f) z) ∧
      Chain A (P.put (k.act c ∘ f) (fun z hz ↦ (k.act_an c _).comp (hf z hz))) := by
  obtain ⟨L, hL, hl, hg⟩ := h
  obtain ⟨c, he, hc⟩ := k.fit hn (L.an 0 x hl) (hf x hx) (hg.mono fun _ e ↦ e.2.2)
    ((P.op.eventually_mem hx).mono e)
  refine ⟨c, fun z hz ↦ hc z (e z hz), hL.trans (.link hl hx ?_)⟩
  filter_upwards [hg, he] with z h1 h2
  exact ⟨h1.1, by rintro (_|i); exact h2; exact h1.2.1 i⟩

lemma Got.local_iff (k : Op) (A P : Chart) (hx : x ∈ P.U) (hn : k.guard P.s x ≠ 0) :
    ∀ᶠ y in 𝓝 x, k.Got A P x ↔ k.Got A P y := by
  obtain ⟨f, hf, he⟩ := k.local_solution P hx hn
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp
    ((P.op.eventually_mem hx).and (hf.eventually_analyticAt.and
      (he.and ((k.guard_an P x hx).continuousAt.eventually_ne hn))))
  let Q := P.cut (V := ball x r) isOpen_ball (isConnected_ball hr) (fun _ hz ↦ (h hz).1)
  have af : AnalyticOnNhd ℂ f Q.U := fun _ hz ↦ (h hz).2.1
  have ef : ∀ z ∈ Q.U, k.Eqn Q.s f z := fun _ hz ↦ (h hz).2.2.1
  have move {t w : ℂ} (ht : t ∈ Q.U) (hw : w ∈ Q.U) (g : k.Got A P t) :
      k.Got A P w := by
    have g' : k.Got A Q t := g
    obtain ⟨c, ec, cc⟩ := g'.match_on ht (h ht).2.2.2 af ef
    exact starts (P := Q) _ ec hw cc
  filter_upwards [ball_mem_nhds x hr] with y hy
  exact ⟨move (mem_ball_self hr) hy, move hy (mem_ball_self hr)⟩

lemma Got.punctured_guard (hx : x ∈ P.U) (hn : k.guard P.s x ≠ 0)
    (y : ℂ) (hy : y ∈ P.U) : ∀ᶠ t in 𝓝[≠] y, k.guard P.s t ≠ 0 := by
  refine ((k.guard_an P y hy).eventually_eq_zero_or_eventually_ne_zero).resolve_left ?_
  intro he
  exact hn ((k.guard_an P).eqOn_of_preconnected_of_eventuallyEq
    (g := fun _ ↦ 0) (fun _ _ ↦ analyticAt_const) P.conn.isPreconnected hy he hx)

/-- Lift a whole chain. Isolated zeros of denominators, logarithm arguments
and radicands can be bypassed in each domain. -/
lemma transport (c : Chain P Q)
    (h : ∃ t ∈ P.U, k.guard P.s t ≠ 0 ∧ k.Got A P t) :
    ∃ t ∈ Q.U, k.guard Q.s t ≠ 0 ∧ k.Got A Q t := by
  induction c with
  | @link a b w ha hb he =>
    obtain ⟨t, ht, hn, g⟩ := h
    have hR := Got.punctured_guard ht hn
    obtain ⟨z, hz, haz, hbz, hez⟩ := ((hR w ha).and
      (((a.op.eventually_mem ha).and ((b.op.eventually_mem hb).and he.eventually_nhds)).filter_mono
        nhdsWithin_le_nhds)).exists
    have gz := (propagate_off a.op a.conn.isPreconnected _ (k.Got A a) hR
      (fun _ ↦ Got.local_iff k A a) ht haz hn hz).mp g
    exact ⟨z, hbz, (k.guard_congr hez.self_of_nhds.2).symm ▸ hz, gz.congr hez⟩
  | trans _ _ i j => exact j (i h)

end Op

namespace Chart

variable {A B : Chart}

/-- Apply the same entire change to the top entry everywhere in a chain. -/
def shift (A : Chart) (k : Op) (c : ℂ) : Chart :=
  { A with
    s := fun n ↦ Nat.casesOn n (k.act c ∘ A.s 0) (fun i ↦ A.s (i+1))
    an := by
      rintro (_|i)
      · exact fun z hz ↦ (k.act_an c _).comp (A.an 0 z hz)
      · exact A.an _ }

lemma Chain.shift (h : Chain A B) (k : Op) (c : ℂ) :
    Chain (A.shift k c) (B.shift k c) := by
  induction h with
  | link ha hb e =>
    refine .link ha hb (e.mono fun _ h ↦ ⟨h.1, ?_⟩)
    rintro (_|i)
    · exact congrArg (k.act c) (h.2 0)
    · exact h.2 _
  | trans _ _ i j => exact i.trans j

lemma shift_comm (A : Chart) (k : Op) (c d : ℂ) :
    (A.shift k c).shift k d = (A.shift k d).shift k c := by
  apply Chart.ext
  · rfl
  · rfl
  · funext n z
    cases n with
    | zero => exact k.act_comm d c _
    | succ i => rfl

/-- Composing lifts in the two orders gives the same change to the top
function. Thus the commutator restores it. No choice of a canonical lift
or of a branch cut is needed. -/
lemma commutes (k : Op) {σ τ : Sym} {c d : ℂ}
    (h : Chain A ((A.perm σ).shift k c)) (g : Chain A ((A.perm τ).shift k d)) :
    σ⁻¹ * τ⁻¹ * σ * τ ∈ A.group := by
  have h1 : Chain A (((A.perm (σ * τ)).shift k c).shift k d) :=
    g.trans ((h.perm τ).shift k d)
  have h2 : Chain A (((A.perm (τ * σ)).shift k d).shift k c) :=
    h.trans ((g.perm σ).shift k c)
  let ρ := σ⁻¹ * τ⁻¹ * σ * τ
  have h3 : Chain (A.perm ρ) (((A.perm (τ * σ * ρ)).shift k d).shift k c) :=
    h2.perm ρ
  rw [show τ * σ * ρ = σ * τ by unfold ρ; group, shift_comm] at h3
  exact h1.trans h3.symm

lemma Strong.step (hs : A.Strong) (k : Op) {f : Fn} (hf : AnalyticOnNhd ℂ f A.U)
    (he : ∀ z ∈ A.U, k.Eqn A.s f z) (hn : ∃ x ∈ A.U, k.guard A.s x ≠ 0) :
    (A.put f hf).Strong := by
  let B := A.put f hf
  have lift (σ : Sym) (hσ : σ ∈ alternatingGroup Labels) :
      ∃ c, Chain B ((B.perm σ).shift k c) := by
    obtain ⟨x, hx, hnx⟩ := hn
    obtain ⟨y, hy, hny, gy⟩ := Op.transport (A := B) (k := k) (hs.run hσ)
      ⟨x, hx, hnx, Op.starts hf he hx (.refl _)⟩
    obtain ⟨c, -, h⟩ := gy.match_on hy hny hf he
    exact ⟨c, h⟩
  unfold Strong
  rw [← commutator_alternatingGroup_eq_self (by simp [Labels]), Subgroup.commutator_le]
  intro σ hσ τ hτ
  obtain ⟨c, hc⟩ := lift σ⁻¹ (Subgroup.inv_mem _ hσ)
  obtain ⟨d, hd⟩ := lift τ⁻¹ (Subgroup.inv_mem _ hτ)
  simpa only [inv_inv, commutatorElement_def] using commutes k hc hd

end Chart


namespace Chart

/-- Evaluate a single-valued instruction and discard the first n temporary
entries. The operation must work on every analytic tuple and be pointwise. -/
def compute (P : Chart) (n : ℕ) (F : ℂ → (ℕ → ℂ) → ℂ)
    (h : ∀ Q : Chart, AnalyticOnNhd ℂ (fun z ↦ F z (fun i ↦ Q.s i z)) Q.U) : Chart :=
  { P with
    s := fun m ↦ Nat.casesOn m (fun z ↦ F z (fun i ↦ P.s i z)) (fun i ↦ P.s (i+n))
    an := by rintro (_|i); exact h P; exact P.an _ }

lemma Chain.compute {A B : Chart} (c : Chain A B) (n : ℕ) (F : ℂ → (ℕ → ℂ) → ℂ)
    (h : ∀ Q : Chart, AnalyticOnNhd ℂ (fun z ↦ F z (fun i ↦ Q.s i z)) Q.U) :
    Chain (A.compute n F h) (B.compute n F h) := by
  induction c with
  | link ha hb e =>
    refine .link ha hb (e.mono fun z hx ↦ ⟨hx.1, ?_⟩)
    rintro (_|i)
    · exact congrArg (F z) (funext hx.2)
    · exact hx.2 _
  | trans _ _ i j => exact i.trans j

lemma Strong.compute {A : Chart} (hs : A.Strong) (n : ℕ) (F : ℂ → (ℕ → ℂ) → ℂ)
    (h : ∀ Q : Chart, AnalyticOnNhd ℂ (fun z ↦ F z (fun i ↦ Q.s i z)) Q.U) :
    (A.compute n F h).Strong := fun _ hσ ↦ (hs.run hσ).compute n F h

lemma Strong.keep {A : Chart} (hs : A.Strong) (n : ℕ) :
    (A.compute n (fun _ s ↦ s 0) (fun P ↦ P.an 0)).Strong :=
  hs.compute n _ _

lemma Strong.congr {A : Chart} {f g : Fn} {hf : AnalyticOnNhd ℂ f A.U}
    (h : (A.put f hf).Strong) (hg : AnalyticOnNhd ℂ g A.U) (e : EqOn f g A.U) :
    (A.put g hg).Strong := by
  obtain ⟨x, hx⟩ := A.conn.nonempty
  refine h.transfer (.link hx hx ((A.op.eventually_mem hx).mono fun z hz ↦ ⟨fun _ ↦ rfl, ?_⟩))
  rintro (_|i)
  · exact e hz
  · rfl

end Chart

/-- A finite formula as in fld.formula.formula. Unfolding earlier references
gives a finite tree, and conversely listing the nodes in postorder gives
the list. Congruence ignores the arbitrary values outside the domain. -/
inductive Formula (U : Set ℂ) : Fn → Prop
  | const (c : ℂ) : Formula U (fun _ ↦ c)
  | var : Formula U id
  | add {f g} : Formula U f → Formula U g → Formula U (fun z ↦ f z + g z)
  | sub {f g} : Formula U f → Formula U g → Formula U (fun z ↦ f z - g z)
  | mul {f g} : Formula U f → Formula U g → Formula U (fun z ↦ f z * g z)
  | div {f g} : Formula U f → Formula U g → (∀ z ∈ U, g z ≠ 0) →
      Formula U (fun z ↦ f z / g z)
  | entire {f} (p : Fn) : (∀ x, AnalyticAt ℂ p x) → Formula U f → Formula U (p ∘ f)
  | root {f g} (m : ℕ) : 0 < m → Formula U f → AnalyticOnNhd ℂ g U →
      (∀ z ∈ U, g z ^ m = f z) → Formula U g
  | log {f g} : Formula U f → AnalyticOnNhd ℂ g U →
      (∀ z ∈ U, Complex.exp (g z) = f z) → Formula U g
  | integral {f g} : Formula U f → AnalyticOnNhd ℂ g U →
      (∀ z ∈ U, HasDerivAt g (f z) z) → Formula U g
  | congr {f g} : Formula U f → EqOn f g U → Formula U g

namespace Formula

variable {U V : Set ℂ} {f g : Fn}

lemma mono (h : Formula U f) (s : V ⊆ U) : Formula V f := by
  induction h with
  | const c => exact .const c
  | var => exact .var
  | add _ _ i j => exact .add i j
  | sub _ _ i j => exact .sub i j
  | mul _ _ i j => exact .mul i j
  | div _ _ e i j => exact .div i j fun z hz ↦ e z (s hz)
  | entire p hp _ i => exact .entire p hp i
  | root m hm _ a e i => exact .root m hm i (a.mono s) fun z hz ↦ e z (s hz)
  | log _ a e i => exact .log i (a.mono s) fun z hz ↦ e z (s hz)
  | integral _ a e i => exact .integral i (a.mono s) fun z hz ↦ e z (s hz)
  | congr _ e i => exact .congr i (e.mono s)

lemma analytic (h : Formula U f) (o : IsOpen U) : AnalyticOnNhd ℂ f U := by
  induction h with
  | const => exact fun _ _ ↦ analyticAt_const
  | var => exact fun _ _ ↦ analyticAt_id
  | add _ _ i j => exact fun z hz ↦ (i z hz).fun_add (j z hz)
  | sub _ _ i j => exact fun z hz ↦ (i z hz).fun_sub (j z hz)
  | mul _ _ i j => exact fun z hz ↦ (i z hz).fun_mul (j z hz)
  | div _ _ e i j => exact fun z hz ↦ (i z hz).fun_div (j z hz) (e z hz)
  | entire p hp _ i => exact fun z hz ↦ (hp _).comp (i z hz)
  | root _ _ _ a _ _ | log _ a _ _ | integral _ a _ _ => exact a
  | congr _ e i =>
    exact fun z hz ↦ (i z hz).congr ((o.eventually_mem hz).mono fun _ ht ↦ e ht)

lemma pow (h : Formula U f) (n : ℕ) : Formula U (fun z ↦ f z ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (const (U := U) 1)
  | succ n ih => simpa only [pow_succ] using ih.mul h

/-- The nonabelian part of the continuation action survives every finite
formula. In the zero-radicand case the root is itself identically zero. -/
theorem preserves (h : Formula U f) (P : Chart) (sub : P.U ⊆ U) (s : P.Strong) :
    ∃ a : AnalyticOnNhd ℂ f P.U, (P.put f a).Strong := by
  induction h generalizing P with
  | const c =>
    exact ⟨fun _ _ ↦ analyticAt_const,
      s.compute 0 (fun _ _ ↦ c) (fun _ _ _ ↦ analyticAt_const)⟩
  | var =>
    exact ⟨fun _ _ ↦ analyticAt_id,
      s.compute 0 (fun z _ ↦ z) (fun _ _ _ ↦ analyticAt_id)⟩
  | add _ _ i j =>
    obtain ⟨a, h1⟩ := i P sub s
    obtain ⟨b, h2⟩ := j (P.put _ a) sub h1
    exact ⟨fun z hz ↦ (a z hz).fun_add (b z hz),
      h2.compute 2 (fun _ t ↦ t 1 + t 0) fun Q z hz ↦ (Q.an 1 z hz).fun_add (Q.an 0 z hz)⟩
  | sub _ _ i j =>
    obtain ⟨a, h1⟩ := i P sub s
    obtain ⟨b, h2⟩ := j (P.put _ a) sub h1
    exact ⟨fun z hz ↦ (a z hz).fun_sub (b z hz),
      h2.compute 2 (fun _ t ↦ t 1 - t 0) fun Q z hz ↦ (Q.an 1 z hz).fun_sub (Q.an 0 z hz)⟩
  | mul _ _ i j =>
    obtain ⟨a, h1⟩ := i P sub s
    obtain ⟨b, h2⟩ := j (P.put _ a) sub h1
    exact ⟨fun z hz ↦ (a z hz).fun_mul (b z hz),
      h2.compute 2 (fun _ t ↦ t 1 * t 0) fun Q z hz ↦ (Q.an 1 z hz).fun_mul (Q.an 0 z hz)⟩
  | div _ _ hn i j =>
    obtain ⟨a, h1⟩ := i P sub s
    obtain ⟨b, h2⟩ := j (P.put _ a) sub h1
    obtain ⟨x, hx⟩ := P.conn.nonempty
    have d := fun z hz ↦ (a z hz).fun_div (b z hz) (hn z (sub hz))
    exact ⟨d, (h2.step .quotient d (fun _ _ ↦ rfl) ⟨x, hx, hn x (sub hx)⟩).keep 3⟩
  | entire p hp _ i =>
    obtain ⟨a, h1⟩ := i P sub s
    exact ⟨fun z hz ↦ (hp _).comp (a z hz),
      h1.compute 1 (fun _ t ↦ p (t 0)) fun Q z hz ↦ (hp _).comp (Q.an 0 z hz)⟩
  | @root u v m hm _ a e i =>
    obtain ⟨b, h1⟩ := i P sub s
    refine ⟨a.mono sub, ?_⟩
    by_cases hn : ∃ x ∈ P.U, u x ≠ 0
    · exact (h1.step (.root m hm) (a.mono sub) (fun z hz ↦ e z (sub hz)) hn).keep 2
    · push Not at hn
      have h0 : (P.put (fun _ ↦ 0) (fun _ _ ↦ analyticAt_const)).Strong :=
        s.compute 0 (fun _ _ ↦ 0) (fun _ _ _ ↦ analyticAt_const)
      exact h0.congr _ fun z hz ↦
        ((pow_eq_zero_iff hm.ne').mp ((e z (sub hz)).trans (hn z hz))).symm
  | log _ a e i =>
    obtain ⟨b, h1⟩ := i P sub s
    obtain ⟨x, hx⟩ := P.conn.nonempty
    exact ⟨a.mono sub, (h1.step .logarithm (a.mono sub) (fun z hz ↦ e z (sub hz))
      ⟨x, hx, fun h ↦ Complex.exp_ne_zero _ ((e x (sub hx)).trans h)⟩).keep 2⟩
  | integral _ a e i =>
    obtain ⟨b, h1⟩ := i P sub s
    obtain ⟨x, hx⟩ := P.conn.nonempty
    exact ⟨a.mono sub, (h1.step .integral (a.mono sub) (fun z hz ↦ e z (sub hz))
      ⟨x, hx, one_ne_zero⟩).keep 2⟩
  | congr _ e i =>
    obtain ⟨a, h1⟩ := i P sub s
    have ag := fun z hz ↦ (a z hz).congr ((P.op.eventually_mem hz).mono fun _ ht ↦ e (sub ht))
    exact ⟨ag, h1.congr ag (e.mono sub)⟩

end Formula

end Arche.Lessons.Astra.FldFormulas3.Shared
