import Mathlib
import Arche.Lessons.EntirePaths.Monodromy
import Arche.Lessons.ComplexDynamics.Koenigs
import Arche.Lessons.Conformal.Star
import Arche.Lessons.Astra.FldFormulas3.Shared

/-! Continuation of expressions by local inversion along continuous lifts. -/

noncomputable section
namespace Arche.Lessons.Astra.FldFormulas5.Shared
open Set Filter Metric
open scoped Topology unitInterval
open Arche.Lessons.EntirePaths.Shared (Continuation)
open Arche.Lessons.EntirePaths.Monodromy (onePath)
open Arche.Lessons.ComplexDynamics.Koenigs (inverse)

abbrev Fn := ℂ → ℂ
abbrev Family := I → Fn
abbrev Formula := Arche.Lessons.Astra.FldFormulas3.Shared.Formula

def period : ℂ := 2 * Real.pi * Complex.I

lemma period_ne : period ≠ 0 := by
  unfold period
  exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero

lemma exp_period (k : ℤ) : Complex.exp (k * period) = 1 :=
  Complex.exp_int_mul_two_pi_mul_I k

variable {a b c x y z : ℂ} {p : Path a b} {q : Path b c}
    {f g h F : Fn} {U V : Family}

/-- Germ representatives along a path. -/
structure Live (p : Path a b) (U : Family) : Prop where
  an : ∀ t, AnalyticAt ℂ (U t) (p t)
  near : ∀ t, ∀ᶠ s in 𝓝 t, U s =ᶠ[𝓝 (p s)] U t

def Carries (p : Path a b) (f g : Fn) :=
  ∃ (U : Family) (r : I → ℝ), Continuation f p U r ∧ U 1 =ᶠ[𝓝 b] g

lemma Live.use (l : Live p U) (start : U 0 =ᶠ[𝓝 a] f) (finish : U 1 =ᶠ[𝓝 b] g) :
    Carries p f g := by
  choose r hr d using fun t => Metric.eventually_nhds_iff_ball.mp (l.an t).eventually_analyticAt
  exact ⟨U, r, ⟨hr, fun t z hz => (d t z hz).differentiableAt.differentiableWithinAt,
    by rwa [p.source], fun t =>
      (p.continuous.continuousAt.eventually (ball_mem_nhds _ (hr t))).and (l.near t)⟩, finish⟩

lemma Carries.unique (h : Carries p f g) (k : Carries p f F) : g =ᶠ[𝓝 b] F := by
  obtain ⟨U, _, x, e⟩ := h
  obtain ⟨V, _, y, e'⟩ := k
  have eq := onePath x y
  rw [p.target] at eq
  exact e.symm.trans (eq.trans e')

lemma Live.trace (l : Live p U) : Continuous (fun t => U t (p t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact ((l.an t).continuousAt.comp p.continuous.continuousAt).congr
    ((l.near t).mono fun _ e => e.eq_of_nhds.symm)

lemma Live.fixed (p : Path a b) (df : ∀ t, AnalyticAt ℂ f (p t)) : Live p (fun _ => f) :=
  ⟨df, fun _ => .of_forall fun _ => .refl _ _⟩

lemma Live.const (p : Path a b) (c : ℂ) : Live p (fun _ _ => c) :=
  .fixed p fun _ => analyticAt_const

lemma Live.add (u : Live p U) (v : Live p V) : Live p (U + V) :=
  ⟨fun t => (u.an t).add (v.an t),
    fun t => ((u.near t).and (v.near t)).mono fun _ e => e.1.add e.2⟩

lemma Live.sub (u : Live p U) (v : Live p V) : Live p (U - V) :=
  ⟨fun t => (u.an t).sub (v.an t),
    fun t => ((u.near t).and (v.near t)).mono fun _ e => e.1.sub e.2⟩

lemma Live.mul (u : Live p U) (v : Live p V) : Live p (U * V) :=
  ⟨fun t => (u.an t).mul (v.an t),
    fun t => ((u.near t).and (v.near t)).mono fun _ e => e.1.mul e.2⟩

lemma Live.div (u : Live p U) (v : Live p V) (ne : ∀ t, V t (p t) ≠ 0) : Live p (U / V) :=
  ⟨fun t => (u.an t).div (v.an t) (ne t),
    fun t => ((u.near t).and (v.near t)).mono fun _ e => e.1.div e.2⟩

/-- Two local inverses through the same nonsingular value give the same germ. -/
lemma unique {d : ℂ} (an : AnalyticAt ℂ F d) (ne : deriv F d ≠ 0)
    (df : AnalyticAt ℂ f a) (dg : AnalyticAt ℂ g a) (va : f a = d) (vb : g a = d)
    (e : F ∘ f =ᶠ[𝓝 a] F ∘ g) : f =ᶠ[𝓝 a] g := by
  obtain ⟨r, _, _, _, left, _⟩ := inverse an ne
  have tf : Tendsto f (𝓝 a) (𝓝 d) := va ▸ df.continuousAt
  have tg : Tendsto g (𝓝 a) (𝓝 d) := vb ▸ dg.continuousAt
  filter_upwards [tf.eventually left, tg.eventually left, e] with z h k l
  exact h.symm.trans ((congrArg r l).trans k)

lemma Live.lift (l : Live p U) {v : I → ℂ} (cont : Continuous v)
    (eq : ∀ t, F (v t) = U t (p t))
    (reg : ∀ t, AnalyticAt ℂ F (v t) ∧ deriv F (v t) ≠ 0) :
    ∃ V : Family, Live p V ∧ (∀ t, V t (p t) = v t) ∧
      ∀ t, F ∘ V t =ᶠ[𝓝 (p t)] U t := by
  choose r dr vr _ left right using fun t => inverse (reg t).1 (reg t).2
  let V (t : I) := r t ∘ U t
  have val (t : I) : V t (p t) = v t := by
    change r t (U t (p t)) = v t
    rw [← eq t, vr]
  have an (t : I) : AnalyticAt ℂ (V t) (p t) := (dr t).comp_of_eq (l.an t) (eq t).symm
  have ok (t : I) : F ∘ V t =ᶠ[𝓝 (p t)] U t := by
    have tend : Tendsto (U t) (𝓝 (p t)) (𝓝 (F (v t))) := by
      rw [eq]; exact (l.an t).continuousAt
    exact tend.eventually (right t)
  refine ⟨V, ⟨an, fun t => ?_⟩, val, ok⟩
  have tend : Tendsto (V t ∘ p) (𝓝 t) (𝓝 (v t)) := by
    rw [← val]
    exact (an t).continuousAt.comp p.continuous.continuousAt
  have ct := p.continuous.continuousAt (x := t)
  filter_upwards [l.near t, ct.eventually (an t).eventually_analyticAt,
    ct.eventually (ok t).eventuallyEq_nhds, tend.eventually (left t),
    cont.continuousAt.eventually (left t)] with s h ds hs lr ls
  have id' : V t (p s) = v s :=
    lr.symm.trans ((congrArg (r t) ((hs.trans h.symm).eq_of_nhds.trans (eq s).symm)).trans ls)
  exact unique (reg s).1 (reg s).2 (an s) ds (val s) id' (((ok s).trans h).trans hs.symm)

/-- Change of logarithm of p(t)-x. This definition uses a continuous lift
and needs no smoothness of the path. -/
def Change (p : Path a b) (x d : ℂ) :=
  a ≠ x ∧ ∃ v : Path (0 : ℂ) d, ∀ t, (a-x) * Complex.exp (v t) = p t - x

def Winds (p : Path a a) (x : ℂ) (k : ℤ) := Change p x (k * period)

def Misses (p : Path a b) (A : Set ℂ) := ∀ t, p t ∉ A

lemma Change.out {d : ℂ} (h : Change p x d) (t : I) : p t ≠ x := by
  obtain ⟨ne, v, hv⟩ := h
  exact sub_ne_zero.mp ((hv t) ▸ mul_ne_zero (sub_ne_zero.mpr ne) (Complex.exp_ne_zero (v t)))

lemma Change.last {d : ℂ} (h : Change p x d) : (a-x) * Complex.exp d = b-x := by
  obtain ⟨_, v, e⟩ := h
  simpa using e 1

lemma Change.trans {d e : ℂ} (h : Change p x d) (k : Change q x e) :
    Change (p.trans q) x (d+e) := by
  have endp := h.last
  obtain ⟨ne, v, hv⟩ := h
  obtain ⟨_, w, hw⟩ := k
  let W : Path d (d+e) := ⟨⟨fun s => d+w s, by fun_prop⟩, by simp, by simp⟩
  refine ⟨ne, v.trans W, fun t => ?_⟩
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · exact hv _
  · dsimp only [W, Path.coe_mk_mk]
    rw [Complex.exp_add, ← mul_assoc, endp]
    exact hw _

lemma Change.rev {d : ℂ} (h : Change p x d) : Change p.symm x (-d) := by
  have ne : b ≠ x := by simpa using h.out 1
  have endp := h.last
  obtain ⟨_, v, hv⟩ := h
  refine ⟨ne, ⟨⟨fun s => v.symm s - d, by fun_prop⟩, by simp, by simp⟩, fun t => ?_⟩
  change (b-x) * Complex.exp (v.symm t - d) = _
  rw [← endp, mul_assoc, ← Complex.exp_add, ← add_sub_assoc, add_comm d, add_sub_cancel_right]
  exact hv (unitInterval.symm t)

local instance intervalContractible : ContractibleSpace I :=
  (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, left_mem_Icc.mpr zero_le_one⟩

local instance intervalLocal : LocallyPathConnectedSpace I :=
  (isQuotientMap_projIcc (h := (zero_le_one : (0 : ℝ) ≤ 1))).locallyPathConnectedSpace

lemma Change.exists_of_ne (h : ∀ t, p t ≠ x) : ∃ d, Change p x d := by
  have ne : a ≠ x := by simpa using h 0
  let f : C(I, ℂ) := ⟨fun t => (p t - x) / (a-x), by fun_prop⟩
  have e : Complex.exp 0 = f 0 := by
    change Complex.exp 0 = (p 0 - x) / (a-x)
    rw [p.source, div_self (sub_ne_zero.mpr ne), Complex.exp_zero]
  obtain ⟨v, ⟨v0, eq⟩, _⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    f (a₀ := 0) (e₀ := 0) e (fun t => div_ne_zero (sub_ne_zero.mpr (h t)) (sub_ne_zero.mpr ne))
  refine ⟨v 1, ne, ⟨v, v0, rfl⟩, fun t => ?_⟩
  have et : Complex.exp (v t) = (p t - x) / (a-x) := congrFun eq t
  change (a-x) * Complex.exp (v t) = _
  rw [et, mul_div_cancel₀ _ (sub_ne_zero.mpr ne)]

lemma Winds.trans {q : Path a a} {p : Path a a} {i j : ℤ}
    (h : Winds p x i) (k : Winds q x j) : Winds (p.trans q) x (i+j) := by
  unfold Winds
  rw [Int.cast_add, add_mul]
  exact Change.trans h k

lemma Misses.trans {A : Set ℂ} (h : Misses p A) (k : Misses q A) : Misses (p.trans q) A := by
  intro t
  rw [Path.trans_apply]
  split_ifs
  · exact h _
  · exact k _

lemma Misses.rev {A : Set ℂ} (h : Misses p A) : Misses p.symm A :=
  fun t => h (unitInterval.symm t)

lemma pow_reg {m : ℕ} (hm : m ≠ 0) (hz : z ≠ 0) :
    AnalyticAt ℂ (fun w : ℂ => w^m) z ∧ deriv (fun w : ℂ => w^m) z ≠ 0 := by
  refine ⟨analyticAt_id.pow m, ?_⟩
  rw [(hasDerivAt_pow m z).deriv]
  exact mul_ne_zero (by exact_mod_cast hm) (pow_ne_zero _ hz)

lemma Live.root (l : Live p U) {m : ℕ} (hm : 0 < m)
    (nz : ∀ t, U t (p t) ≠ 0) (df : AnalyticAt ℂ f a)
    (eq : (fun z => f z ^ m) =ᶠ[𝓝 a] U 0) :
    ∃ V : Family, Live p V ∧ V 0 =ᶠ[𝓝 a] f ∧
      ∀ t, (fun z => V t z ^ m) =ᶠ[𝓝 (p t)] U t := by
  let c : C(I, ℂ) := ⟨_, l.trace⟩
  have h : f a ^ m = c 0 := by
    change f a ^ m = U 0 (p 0)
    rw [p.source]
    exact eq.eq_of_nhds
  obtain ⟨v, ⟨v0, ev⟩, _⟩ :=
    (isCoveringMapOn_npow (𝕜 := ℂ) m (by exact_mod_cast hm.ne')).existsUnique_continuousMap_lifts
      c (a₀ := 0) (e₀ := f a) h (fun t => nz t)
  have he (t : I) : v t ^ m = U t (p t) := congrFun ev t
  have nv (t) : v t ≠ 0 := fun e => nz t ((he t).symm.trans (by rw [e, zero_pow hm.ne']))
  obtain ⟨V, lv, val, ev'⟩ := l.lift (F := fun z => z^m) v.continuous he
    (fun t => pow_reg hm.ne' (nv t))
  have an := lv.an 0
  have v₀ := val 0
  have e₀ := ev' 0
  rw [p.source] at an v₀ e₀
  exact ⟨V, lv, unique (pow_reg hm.ne' (nv 0)).1 (pow_reg hm.ne' (nv 0)).2
    an df v₀ v0.symm (e₀.trans eq.symm), ev'⟩

/-- A root on a whole disc, with its initial value prescribed. -/
lemma on_disc {r : ℝ} (hr : 0 < r) (df : DifferentiableOn ℂ f (ball a r))
    (nz : ∀ z ∈ ball a r, f z ≠ 0) {m : ℕ} (hm : m ≠ 0) (init : x^m = f a) :
    ∃ g : Fn, DifferentiableOn ℂ g (ball a r) ∧ g a = x ∧
      ∀ z ∈ ball a r, g z ^ m = f z := by
  obtain ⟨l, dl, el⟩ := Arche.Lessons.Conformal.Star.logarithm isOpen_ball (mem_ball_self hr)
    ((convex_ball _ _).starConvex (mem_ball_self hr)) df nz
  let h (z : ℂ) := Complex.exp (l z / m)
  have eq (z) (hz : z ∈ ball a r) : h z ^ m = f z := by
    have ne : (m : ℂ) ≠ 0 := by exact_mod_cast hm
    dsimp only [h]
    rw [← Complex.exp_natCast_mul, mul_div_cancel₀ _ ne, ← el z hz]
  have ne : h a ≠ 0 := Complex.exp_ne_zero _
  refine ⟨fun z => x / h a * h z, (dl.div_const _).cexp.const_mul _,
    div_mul_cancel₀ _ ne, fun z hz => ?_⟩
  rw [mul_pow, div_pow, init, eq a (mem_ball_self hr), div_self (nz a (mem_ball_self hr)),
    one_mul, eq z hz]

end Arche.Lessons.Astra.FldFormulas5.Shared

namespace Arche.Lessons.Astra.FldFormulas5.Shared
open Set Filter Metric
open scoped Topology unitInterval

lemma angle_cont (k : ℤ) : Continuous (fun t : I => (t.val : ℂ) * ((k : ℂ) * period)) :=
  (Complex.continuous_ofReal.comp continuous_subtypeVal).mul continuous_const

def circle (x : ℂ) (r : ℝ) (k : ℤ) : Path (x+r) (x+r) :=
  ⟨⟨fun t => x + r * Complex.exp (t.val * (k * period)),
      continuous_const.add (continuous_const.mul (Complex.continuous_exp.comp (angle_cont k)))⟩,
    by simp, by simp [exp_period]⟩

lemma circle_dist {x : ℂ} {r : ℝ} (k : ℤ) (hr : 0 < r) (t : I) :
    dist (circle x r k t) x = r := by
  change dist (x + r * Complex.exp (t.val * (k * period))) x = _
  rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr, Complex.norm_exp]
  simp [period]

lemma around (x : ℂ) {r : ℝ} (hr : 0 < r) (k : ℤ) : Winds (circle x r k) x k := by
  refine ⟨by simp [hr.ne'], ⟨⟨fun t => t.val * (k * period), angle_cont k⟩,
    by simp, by simp⟩, fun t => ?_⟩
  simp [circle]

lemma no_turn {x y : ℂ} {r : ℝ} (hr : 0 < r) (k : ℤ) (lt : r < dist x y) :
    Winds (circle x r k) y 0 := by
  let p := circle x r k
  let D := ball x (dist x y)
  have incl (t : I) : p t ∈ D := (circle_dist k hr t).trans_lt lt
  have ne (z : ℂ) (hz : z ∈ D) : z-y ≠ 0 :=
    sub_ne_zero.mpr (fun e : z = y => by
      subst z
      exact (lt_irrefl _) ((dist_comm y x).symm.trans_lt (mem_ball.mp hz)))
  have hx : x ∈ D := mem_ball_self (hr.trans lt)
  obtain ⟨l, dl, el⟩ := Arche.Lessons.Conformal.Star.logarithm isOpen_ball hx
    ((convex_ball _ _).starConvex hx) (f := fun z => z-y) (by fun_prop) ne
  have cm : x+r ∈ D := by simpa using incl 0
  have cont : Continuous (l ∘ p) := dl.continuousOn.comp_continuous p.continuous incl
  refine ⟨sub_ne_zero.mp (ne _ cm), ⟨⟨fun t => l (p t) - l (x+r), cont.sub continuous_const⟩,
    by simp, by simp⟩, fun t => ?_⟩
  change (x+r-y) * Complex.exp (l (p t) - l (x+r)) = p t-y
  rw [el _ cm, mul_comm, ← Complex.exp_add, sub_add_cancel, ← el _ (incl t)]

lemma Winds.stem {x y z : ℂ} {p : Path x y} {q : Path y y}
    (h : ∀ t, p t ≠ z) {k : ℤ} (w : Winds q z k) : Winds ((p.trans q).trans p.symm) z k := by
  obtain ⟨d, change⟩ := Change.exists_of_ne h
  have e := (change.trans w).trans change.rev
  rwa [show d + k * period + -d = k * period by ring] at e

end Arche.Lessons.Astra.FldFormulas5.Shared
