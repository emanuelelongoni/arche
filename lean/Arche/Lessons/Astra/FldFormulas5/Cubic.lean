import Arche.Lessons.Astra.FldFormulas5.Shared

/-! Cardano's twelve entries on the disc of centre 3 and radius 1. -/

noncomputable section
namespace Arche.Lessons.Astra.FldFormulas5.Cubic
open Set Filter Metric
open scoped Topology unitInterval
open Arche.Lessons.Astra.FldFormulas5.Shared

open Polynomial

def D := ball (3 : ℂ) 1

def rad (z : ℂ) := z^2 - 4
def half (s : Fn) (z : ℂ) := (s z - z) * (1/2)
def out (v : Fn) (z : ℂ) := v z + 1 / v z

/-- Only indices 1 through 12 are used. -/
def entries (s v : Fn) : ℕ → Fn
  | 1 => id
  | 2 => fun _ => 4
  | 3 => fun z => z*z
  | 4 => rad
  | 5 => s
  | 6 => fun z => s z - z
  | 7 => fun _ => 1/2
  | 8 => half s
  | 9 => v
  | 10 => fun _ => 1
  | 11 => fun z => 1 / v z
  | 12 => out v
  | _ => 0

structure Choice (s v : Fn) : Prop where
  ds : AnalyticOnNhd ℂ s D
  sq : ∀ z ∈ D, s z ^ 2 = rad z
  dv : AnalyticOnNhd ℂ v D
  cube : ∀ z ∈ D, v z ^ 3 = half s z

def Steps (u : ℕ → Fn) (z : ℂ) :=
  u 1 z = z ∧ u 2 z = 4 ∧ u 3 z = u 1 z * u 1 z ∧ u 4 z = u 3 z - u 2 z ∧
  u 5 z ^ 2 = u 4 z ∧ u 6 z = u 5 z - u 1 z ∧ u 7 z = 1/2 ∧ u 8 z = u 6 z * u 7 z ∧
  u 9 z ^ 3 = u 8 z ∧ u 10 z = 1 ∧ u 9 z ≠ 0 ∧ u 11 z = u 10 z / u 9 z ∧
  u 12 z = u 9 z + u 11 z

variable {s v w u : Fn} {z : ℂ}

lemma center : (3 : ℂ) ∈ D := mem_ball_self one_pos

lemma fac (z : ℂ) : rad z = (z-2)*(z-(-2)) := by unfold rad; ring

lemma avoids (hz : z ∈ D) : rad z ≠ 0 := by
  rw [fac]
  intro e
  rw [D, mem_ball, dist_eq_norm] at hz
  rcases mul_eq_zero.mp e with h | h <;> rw [sub_eq_zero.mp h] at hz
  · norm_num [show (2 : ℂ) - 3 = -1 by norm_num] at hz
  · norm_num [show (-2 : ℂ) - 3 = -5 by norm_num] at hz

lemma product {a z : ℂ} (h : a^2 = rad z) :
    ((a-z) * (1/2)) * ((-a-z) * (1/2)) = 1 := by
  unfold rad at h
  linear_combination -h/4

lemma nz {a z : ℂ} (h : a^2 = rad z) : (a-z) * (1/2) ≠ 0 :=
  left_ne_zero_of_mul_eq_one (product h)

lemma Choice.neq (h : Choice s v) (hz : z ∈ D) : v z ≠ 0 :=
  fun e => nz (h.sq z hz) ((h.cube z hz).symm.trans (by simp [e]))

lemma Choice.steps (h : Choice s v) (hz : z ∈ D) : Steps (entries s v) z := by
  exact ⟨rfl, rfl, rfl, by simp only [entries, rad, pow_two], h.sq z hz, rfl, rfl,
    rfl, h.cube z hz, rfl, h.neq hz, rfl, rfl⟩

lemma Choice.list (h : Choice s v) : ∀ j, 1 ≤ j → j ≤ 12 → Formula D (entries s v j) := by
  have t : Formula D id := .var
  have d : Formula D rad := .sub (t.pow 2) (.const 4)
  have f : Formula D s := .root 2 (by decide) d h.ds h.sq
  have g : Formula D (half s) := .mul (.sub f t) (.const _)
  have k : Formula D v := .root 3 (by decide) g h.dv h.cube
  have l : Formula D (fun z => 1 / v z) := .div (.const 1) k (fun _ hz => h.neq hz)
  intro j hj hj'
  interval_cases j
  · exact t
  · exact .const 4
  · exact .mul t t
  · exact d
  · exact f
  · exact .sub f t
  · exact .const _
  · exact g
  · exact k
  · exact .const 1
  · exact l
  · exact .add k l

lemma Choice.answer (h : Choice s v) (hz : z ∈ D) :
    out v z ^ 3 - 3 * out v z + z = 0 := by
  have nv := h.neq hz
  have inv : 1 / half s z = (-s z - z) * (1/2) := by
    exact (div_eq_iff (nz (h.sq z hz))).mpr (by rw [mul_comm]; exact (product (h.sq z hz)).symm)
  calc
    _ = v z^3 + 1/(v z^3) + z := by unfold out; field_simp; ring
    _ = 0 := by rw [h.cube z hz, inv]; unfold half; ring

lemma prescribe {a b : ℂ} (sa : a^2 = rad 3)
    (vb : b^3 = (a-3) * (1/2)) : ∃ s v, Choice s v ∧ s 3 = a ∧ v 3 = b := by
  have dr : DifferentiableOn ℂ rad D := by unfold rad; fun_prop
  obtain ⟨s, ds, e, sq⟩ := on_disc one_pos dr (fun _ hz => avoids hz) (by decide : 2 ≠ 0) sa
  have dg : DifferentiableOn ℂ (half s) D := (ds.sub differentiableOn_id).mul_const _
  obtain ⟨v, dv, v0, cube⟩ := on_disc one_pos dg (fun z hz => nz (sq z hz)) (by decide : 3 ≠ 0)
    (show b^3 = half s 3 by rwa [half, e])
  exact ⟨s, v, ⟨ds.analyticOnNhd isOpen_ball, sq, dv.analyticOnNhd isOpen_ball, cube⟩, e, v0⟩

def choices := {w : ℂ × ℂ | ∃ s v, Choice s v ∧ s 3 = w.1 ∧ v 3 = w.2}

lemma card_roots {a : ℂ} (ne : a ≠ 0) {m : ℕ} (hm : 0 < m) :
    (nthRootsFinset m a).card = m := by
  classical
  have ζ := Complex.isPrimitiveRoot_exp m hm.ne'
  rw [nthRootsFinset_def, Multiset.toFinset_card_of_nodup (ζ.nthRoots_nodup ne),
    ζ.card_nthRoots, ite_eq_left (IsAlgClosed.exists_pow_nat_eq a hm)]

lemma six : choices.ncard = 6 := by
  classical
  let S := nthRootsFinset 2 (rad 3)
  let V (a : ℂ) := (nthRootsFinset 3 ((a - 3)*(1/2))).image (Prod.mk a)
  have eq : choices = (↑(S.biUnion V) : Set (ℂ × ℂ)) := by
    ext ⟨a, b⟩
    simp only [choices, mem_ofPred_eq, Finset.mem_coe, Finset.mem_biUnion, V, S,
      Finset.mem_image, mem_nthRootsFinset (by decide : 0 < 2), mem_nthRootsFinset (by decide : 0 < 3)]
    constructor
    · rintro ⟨s, v, h, rfl, rfl⟩
      exact ⟨s 3, h.sq 3 center, v 3, h.cube 3 center, rfl⟩
    · rintro ⟨x, hx, y, hy, pair⟩
      cases pair
      exact prescribe hx hy
  have dis : (S : Set ℂ).PairwiseDisjoint V := by
    intro x _ y _ ne
    apply Finset.disjoint_left.mpr
    intro z hz h
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨u, _, he⟩ := Finset.mem_image.mp h
    exact ne (congrArg Prod.fst he).symm
  have cv (x : ℂ) (hx : x ∈ S) : (V x).card = 3 := by
    rw [show V x = _ from rfl, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
    exact card_roots (nz ((mem_nthRootsFinset (by decide : 0 < 2) _).mp hx)) (by decide)
  rw [eq, ncard_coe_finset, Finset.card_biUnion dis, Finset.sum_congr rfl cv, Finset.sum_const,
    show S.card = 2 from card_roots (avoids center) (by decide)]
  rfl

lemma determined (h : Choice s v) (k : Choice w u)
    (es : s 3 = w 3) (ev : v 3 = u 3) : EqOn s w D ∧ EqOn v u D := by
  have n : s 3 ≠ 0 := fun e => avoids center ((h.sq _ center).symm.trans (by simp [e]))
  have rg := pow_reg (by decide : 2 ≠ 0) n
  have eq : EqOn s w D :=
    (Arche.Lessons.EntirePaths.Monodromy.germ isOpen_ball (convex_ball _ _)
      h.ds.differentiableOn k.ds.differentiableOn center).mp
    (unique rg.1 rg.2 (h.ds _ center) (k.ds _ center) rfl es.symm
      (eventuallyEq_of_mem (isOpen_ball.mem_nhds center)
        (fun z hz => (h.sq z hz).trans (k.sq z hz).symm)))
  have reg := pow_reg (by decide : 3 ≠ 0) (h.neq center)
  refine ⟨eq, (Arche.Lessons.EntirePaths.Monodromy.germ isOpen_ball (convex_ball _ _)
    h.dv.differentiableOn k.dv.differentiableOn center).mp
    (unique reg.1 reg.2 (h.dv _ center) (k.dv _ center) rfl ev.symm ?_)⟩
  filter_upwards [isOpen_ball.mem_nhds center] with z hz
  change v z^3 = u z^3
  rw [h.cube z hz, k.cube z hz, half, half, eq hz]

def Once (p : Path (3 : ℂ) 3) :=
  (Winds p 2 1 ∨ Winds p 2 (-1)) ∧ Winds p (-2) 0

def RadTurn (p : Path (3 : ℂ) 3) :=
  ∃ k : ℤ, (k = 1 ∨ k = -1) ∧ ∃ v : Path (0 : ℂ) (k * period),
    ∀ t, rad 3 * Complex.exp (v t) = rad (p t)

variable {p : Path (3 : ℂ) 3} {S V : Family}

lemma turns (h : Once p) : RadTurn p := by
  obtain ⟨k, hk, w⟩ : ∃ k : ℤ, (k = 1 ∨ k = -1) ∧ Winds p 2 k :=
    h.1.elim (fun w => ⟨1, .inl rfl, w⟩) (fun w => ⟨-1, .inr rfl, w⟩)
  obtain ⟨_, a, ea⟩ := w
  obtain ⟨_, b, eb⟩ := h.2
  refine ⟨k, hk, ⟨⟨fun t => a t+b t, by fun_prop⟩, by simp, by simp⟩, fun t => ?_⟩
  change rad 3 * Complex.exp (a t+b t) = _
  rw [fac, fac, Complex.exp_add, mul_mul_mul_comm, ea, eb]

lemma first (h : Choice s v) (r : RadTurn p) :
    ∃ S : Family, Live p S ∧ S 0 =ᶠ[𝓝 (3 : ℂ)] s ∧ S 1 =ᶠ[𝓝 (3 : ℂ)] -s ∧
      ∀ t, (fun z => S t z ^ 2) =ᶠ[𝓝 (p t)] rad := by
  obtain ⟨k, hk, w, ew⟩ := r
  let c (t : I) := s 3 * Complex.exp (w t/2)
  have nc : ∀ t, c t ≠ 0 := fun t =>
    mul_ne_zero (fun e => avoids center ((h.sq _ center).symm.trans (by simp [e])))
      (Complex.exp_ne_zero _)
  have pow (t) : c t ^ 2 = rad (p t) := by
    unfold c
    rw [mul_pow, h.sq _ center, ← Complex.exp_natCast_mul, ← ew]
    norm_num
    exact .inl (congrArg Complex.exp (by ring))
  have l : Live p (fun _ => rad) := .fixed _ (fun _ => by unfold rad; fun_prop)
  obtain ⟨S, ls, val, sq⟩ := l.lift (F := fun z => z^2) (v := c)
    (by unfold c; fun_prop) pow (fun t => pow_reg (by decide) (nc t))
  have base : c 0 = s 3 := by simp [c]
  have finish : c 1 = -s 3 := by
    have e : Complex.exp (k * period / 2) = -1 := by
      rcases hk with rfl | rfl
      · rw [show (↑(1 : ℤ) : ℂ)*period/2 = Real.pi*Complex.I by unfold period; push_cast; ring,
          Complex.exp_pi_mul_I]
      · rw [show (↑(-1 : ℤ) : ℂ)*period/2 = -(Real.pi*Complex.I) by unfold period; push_cast; ring,
          Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
    simp [c, e]
  have s0 := ls.an 0
  have s1 := ls.an 1
  have v0 := val 0
  have v1 := val 1
  have q0 := sq 0
  have q1 := sq 1
  rw [p.source] at s0 v0 q0
  rw [p.target] at s1 v1 q1
  have reg (t) := pow_reg (by decide : 2 ≠ 0) (nc t)
  refine ⟨S, ls, unique (reg 0).1 (reg 0).2 s0 (h.ds _ center) v0 base.symm ?_,
    unique (reg 1).1 (reg 1).2 s1 (h.ds _ center).neg v1 finish.symm ?_, sq⟩
  · filter_upwards [q0, isOpen_ball.mem_nhds center] with z hz hz'
    exact hz.trans (h.sq z hz').symm
  · filter_upwards [q1, isOpen_ball.mem_nhds center] with z hz hz'
    exact hz.trans (by simp only [Function.comp_apply, Pi.neg_apply, neg_sq, h.sq z hz'])

lemma next (h : Choice s v) (l : Live p S) (start : S 0 =ᶠ[𝓝 (3 : ℂ)] s)
    (sq : ∀ t, (fun z => S t z ^ 2) =ᶠ[𝓝 (p t)] rad) :
    ∃ V : Family, Live p V ∧ V 0 =ᶠ[𝓝 (3 : ℂ)] v ∧
      ∀ t, (fun z => V t z ^ 3) =ᶠ[𝓝 (p t)] half (S t) := by
  have g : Live p (fun t => half (S t)) :=
    (l.sub (Live.fixed p (f := id) (fun _ => analyticAt_id))).mul (Live.const p (1/2))
  refine g.root (by decide : 0 < 3) (fun t => nz (sq t).eq_of_nhds) (h.dv _ center) ?_
  filter_upwards [isOpen_ball.mem_nhds center, start] with z hz h'
  exact (h.cube z hz).trans (by rw [half, half, h'])

lemma reciprocal (h : Choice s v) (endS : S 1 =ᶠ[𝓝 (3 : ℂ)] -s) :
    half (S 1) =ᶠ[𝓝 (3 : ℂ)] (fun z => 1 / half s z) := by
  filter_upwards [endS, isOpen_ball.mem_nhds center] with z e hz
  change (S 1 z - z) * (1/2) = 1 / half s z
  rw [e, Pi.neg_apply, half, eq_div_iff (nz (h.sq z hz)), mul_comm]
  exact product (h.sq z hz)

lemma end_cube (h : Choice s v) (du : AnalyticAt ℂ u 3)
    (cube : (fun z => u z ^ 3) =ᶠ[𝓝 (3 : ℂ)] (fun z => 1 / half s z)) :
    ∃ ω : ℂ, ω^3 = 1 ∧ out u =ᶠ[𝓝 (3 : ℂ)] (fun z => ω * v z + 1 / (ω * v z)) := by
  let ω := 1 / (u 3 * v 3)
  have vn := h.neq center
  have un : u 3 ≠ 0 := by
    intro e
    have q : u 3 ^ 3 = 1 / half s 3 := cube.eq_of_nhds
    rw [e, zero_pow (by decide : 3 ≠ 0)] at q
    exact (one_div_ne_zero (nz (h.sq 3 center))) q.symm
  have e : ω^3 = 1 := by
    rw [show ω = 1 / (u 3 * v 3) from rfl, div_pow, one_pow, mul_pow, cube.eq_of_nhds,
      h.cube 3 center, div_mul_cancel₀ _ (show half s 3 ≠ 0 from nz (h.sq 3 center)), div_one]
  have wn : ω ≠ 0 := one_div_ne_zero (mul_ne_zero un vn)
  let r (z : ℂ) := 1 / (ω * v z)
  have dr : AnalyticAt ℂ r 3 :=
    analyticAt_const.fun_div (analyticAt_const.fun_mul (h.dv _ center)) (mul_ne_zero wn vn)
  have rr : r 3 = u 3 := by unfold r ω; field_simp
  have reg := pow_reg (by decide : 3 ≠ 0) un
  have eq : u =ᶠ[𝓝 (3 : ℂ)] r := by
    refine unique reg.1 reg.2 du dr rfl rr ?_
    filter_upwards [cube, isOpen_ball.mem_nhds center] with z hz hz'
    change u z^3 = (1 / (ω * v z))^3
    rw [div_pow, one_pow, mul_pow, e, one_mul, h.cube z hz']
    exact hz
  refine ⟨ω, e, ?_⟩
  filter_upwards [eq] with z hz
  simp only [out, hz, r, one_div, inv_inv, add_comm]

lemma carried (l : Live p S) (m : Live p V)
    (start : S 0 =ᶠ[𝓝 (3 : ℂ)] s) (initial : V 0 =ᶠ[𝓝 (3 : ℂ)] v)
    (sq : ∀ t, (fun z => S t z ^ 2) =ᶠ[𝓝 (p t)] rad)
    (cube : ∀ t, (fun z => V t z ^ 3) =ᶠ[𝓝 (p t)] half (S t)) :
    (∀ t, ∀ᶠ z in 𝓝 (p t), Steps (entries (S t) (V t)) z) ∧
    ∀ j, 1 ≤ j → j ≤ 12 → Carries p (entries s v j) (entries (S 1) (V 1) j) := by
  have good (t) : ∀ᶠ z in 𝓝 (p t), Steps (entries (S t) (V t)) z := by
    filter_upwards [sq t, cube t] with z d r
    have ne : V t z ≠ 0 := fun e => nz d (r.symm.trans (by simp [e]))
    exact ⟨rfl, rfl, rfl, by simp only [entries, rad, pow_two], d, rfl, rfl, rfl, r, rfl, ne,
      rfl, rfl⟩
  have variableFn : Live p (fun _ => id) := .fixed _ (fun _ => analyticAt_id)
  have f : Live p (fun t => half (S t)) := (l.sub variableFn).mul (.const p (1/2))
  have inv : Live p (fun t z => 1 / V t z) := (Live.const p 1).div m (fun t e =>
    nz (sq t).eq_of_nhds ((cube t).eq_of_nhds.symm.trans (by simp [e])))
  have hl (j) (hj : 1 ≤ j) (hj' : j ≤ 12) : Live p (fun t => entries (S t) (V t) j) := by
    interval_cases j
    · exact variableFn
    · exact .const _ _
    · exact variableFn.mul variableFn
    · exact .fixed _ (fun _ => by change AnalyticAt ℂ rad _; unfold rad; fun_prop)
    · exact l
    · exact l.sub variableFn
    · exact .const _ _
    · exact f
    · exact m
    · exact .const _ _
    · exact inv
    · exact m.add inv
  refine ⟨good, fun j hj hj' => (hl j hj hj').use ?_ (.refl _ _)⟩
  filter_upwards [start, initial] with z es ev
  interval_cases j <;> simp [entries, half, out, es, ev]

def Result (p : Path (3 : ℂ) 3) (s v : Fn) :=
  RadTurn p ∧ ∃ S V : Family, Live p S ∧ Live p V ∧
    S 0 =ᶠ[𝓝 (3 : ℂ)] s ∧ V 0 =ᶠ[𝓝 (3 : ℂ)] v ∧
    (∀ t, ∀ᶠ z in 𝓝 (p t), Steps (entries (S t) (V t)) z) ∧
    (∀ j, 1 ≤ j → j ≤ 12 → Carries p (entries s v j) (entries (S 1) (V 1) j)) ∧
    S 1 =ᶠ[𝓝 (3 : ℂ)] -s ∧ half (S 1) =ᶠ[𝓝 (3 : ℂ)] (fun z => 1 / half s z) ∧
    ∃ ω : ℂ, ω^3 = 1 ∧ out (V 1) =ᶠ[𝓝 (3 : ℂ)] (fun z => ω * v z + 1 / (ω * v z))

lemma loop (h : Choice s v) (w : Once p) : Result p s v := by
  obtain ⟨S, l, e, f, sq⟩ := first h (turns w)
  obtain ⟨V, m, d, cube⟩ := next h l e sq
  obtain ⟨hs, hc⟩ := carried l m e d sq cube
  have inv := reciprocal h f
  have an := m.an 1
  have u := cube 1
  rw [p.target] at an u
  exact ⟨turns w, S, V, l, m, e, d, hs, hc, f, inv, end_cube h an (u.trans inv)⟩

/-- All six choices are attained, extend over the disc and are determined
there by their values at 3. Either orientation of a single turn is allowed. -/
theorem certificate :
    (∀ z ∈ D, rad z ≠ 0) ∧ choices.ncard = 6 ∧
    (∀ a b : ℂ, a^2 = rad 3 → b^3 = (a-3) * (1/2) →
      ∃ s v, Choice s v ∧ s 3 = a ∧ v 3 = b) ∧
    (∀ s v w u, Choice s v → Choice w u → s 3 = w 3 → v 3 = u 3 → EqOn s w D ∧ EqOn v u D) ∧
    ∀ s v, Choice s v →
      (∀ j, 1 ≤ j → j ≤ 12 → Formula D (entries s v j)) ∧
      (∀ z ∈ D, Steps (entries s v) z ∧ half s z * ((-s z - z) * (1/2)) = 1 ∧
        half s z ≠ 0 ∧ out v z ^ 3 - 3 * out v z + z = 0) ∧
      ∀ p : Path (3 : ℂ) 3, Once p → Result p s v :=
  ⟨fun _ => avoids, six, fun _ _ => prescribe, fun _ _ _ _ => determined,
    fun _ _ h => ⟨h.list, fun z hz => ⟨h.steps hz, product (h.sq z hz), nz (h.sq z hz),
      h.answer hz⟩, fun _ => loop h⟩⟩

end Arche.Lessons.Astra.FldFormulas5.Cubic
