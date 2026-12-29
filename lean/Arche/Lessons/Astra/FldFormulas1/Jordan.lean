import Arche.Lessons.Astra.FldFormulas1.Equation

/-! Jordan's theorem for arbitrary monic separable polynomials over ℂ(t). -/

noncomputable section
namespace Arche.Lessons.Astra.FldFormulas1.Jordan
open Set Filter Metric
open scoped Topology unitInterval
open Arche.Lessons.Astra.FldFormulas1.Shared
open Polynomial Arche.Lessons.Astra.FldFormulas1.Equation
open Arche.Lessons.RiemannSurfaces.AlgebraicPoly
variable {F : K[X]} {P : Poly} {a b c : ℂ} {p : Path a b} {q : Path b c}
  {x x' : Mer a} {y y' : Mer b} {z : Mer c}

/-! Step 1. Continue polynomial numerators. Clearing a common denominator
lets us compare two representations even if that denominator vanishes at the base. -/

def Move (p : Path a b) (x : Mer a) (y : Mer b) : Prop :=
  ∃ d : ℂ[X], d ≠ 0 ∧ Carried p (polyMer a d * x) (polyMer b d * y)

lemma move_of_carry (h : Carried p x y) : Move p x y :=
  ⟨1, one_ne_zero, by simpa [polyMer] using h⟩

lemma clear_base (a : ℂ) (r : K) :
    polyMer a r.denom * algebraMap K (Mer a) r = polyMer a r.num := by
  unfold polyMer
  rw [← map_mul]
  congr 1
  exact (mul_comm _ _).trans ((eq_div_iff (RatFunc.algebraMap_ne_zero
    (RatFunc.denom_ne_zero r))).mp (RatFunc.num_div_denom r).symm)

lemma move_base (p : Path a b) (r : K) :
    Move p (algebraMap K (Mer a) r) (algebraMap K (Mer b) r) :=
  ⟨r.denom, RatFunc.denom_ne_zero r, by rw [clear_base, clear_base]; exact carry_poly p _⟩

lemma Move.symm (h : Move p x y) : Move p.symm y x := by
  obtain ⟨d, hd, m⟩ := h
  exact ⟨d, hd, m.symm⟩

lemma scale (d e : ℂ[X]) (h : Carried p (polyMer a d * x) (polyMer b d * y)) :
    Carried p (polyMer a (d*e) * x) (polyMer b (d*e) * y) := by
  simpa only [polyMer, map_mul, mul_left_comm, mul_comm, mul_assoc] using (carry_poly p e).mul h

lemma Move.unique (h : Move p x y) (k : Move p x y') : y = y' := by
  obtain ⟨d, hd, m⟩ := h
  obtain ⟨e, he, n⟩ := k
  have n' := scale e d n
  rw [mul_comm e d] at n'
  exact mul_left_cancel₀ (poly_ne (mul_ne_zero hd he)) ((scale d e m).unique n')

lemma Move.trans (h : Move p x y) (k : Move q y z) : Move (p.trans q) x z := by
  obtain ⟨d, hd, m⟩ := h
  obtain ⟨e, he, n⟩ := k
  have n' := scale e d n
  rw [mul_comm e d] at n'
  exact ⟨d*e, mul_ne_zero hd he, (scale d e m).trans n'⟩

lemma Move.add (h : Move p x y) (k : Move p x' y') : Move p (x+x') (y+y') := by
  obtain ⟨d, hd, m⟩ := h
  obtain ⟨e, he, n⟩ := k
  have n' := scale e d n
  rw [mul_comm e d] at n'
  exact ⟨d*e, mul_ne_zero hd he, by rw [mul_add, mul_add]; exact (scale d e m).add n'⟩

lemma Move.mul (h : Move p x y) (k : Move p x' y') : Move p (x*x') (y*y') := by
  obtain ⟨d, hd, m⟩ := h
  obtain ⟨e, he, n⟩ := k
  exact ⟨d*e, mul_ne_zero hd he, by
    simpa only [polyMer, map_mul, mul_mul_mul_comm] using m.mul n⟩

variable (h : Represents F P) (ne : F ≠ 0) (hd : P.natDegree ≠ 0)
    (fin : {a | ¬ Regular P a}.Finite)
    {ha : Regular P a} {hb : Regular P b} {hc : Regular P c}

include h ne hd fin in
lemma move_exists (hp : Inside P p) (x : L ha) : ∃ y : L hb, Move p x.val y.val := by
  obtain ⟨e, he⟩ := transport hd fin hp
  have aux (u : Mer a) (hu : u ∈ L ha) : ∃ y : L hb, Move p u y.val := by
    replace hu := generated h ne ha hu
    induction hu using Algebra.adjoin_induction with
    | mem u hu =>
      obtain ⟨w, rfl⟩ := hu
      exact ⟨gen hb (e w), move_of_carry (carry_root ha hb hp (he w))⟩
    | algebraMap r => exact ⟨algebraMap K (L hb) r, move_base p r⟩
    | add _ _ _ _ ix iy =>
      obtain ⟨u, mu⟩ := ix
      obtain ⟨v, mv⟩ := iy
      exact ⟨u+v, mu.add mv⟩
    | mul _ _ _ _ ix iy =>
      obtain ⟨u, mu⟩ := ix
      obtain ⟨v, mv⟩ := iy
      exact ⟨u*v, mu.mul mv⟩
  exact aux _ x.property

include h ne hd fin in
lemma equivalence (ha : Regular P a) (hb : Regular P b) (hp : Inside P p) :
    ∃ e : L ha ≃ₐ[K] L hb, ∀ x, Move p x.val (e x).val := by
  choose e he using move_exists h ne hd fin (ha := ha) (hb := hb) hp
  choose d vd using move_exists h ne hd fin (ha := hb) (hb := ha) hp.symm
  have left : Function.LeftInverse d e := fun x => Subtype.ext ((vd _).unique (he x).symm)
  have right : Function.RightInverse d e := by
    intro x
    have H := (vd x).symm
    rw [Path.symm_symm] at H
    exact Subtype.ext ((he _).unique H)
  exact ⟨{ toEquiv := ⟨e, d, left, right⟩
           map_mul' := fun x y => Subtype.ext ((he _).unique ((he x).mul (he y)))
           map_add' := fun x y => Subtype.ext ((he _).unique ((he x).add (he y)))
           map_smul' := by
             intro r x
             rw [Algebra.smul_def, Algebra.smul_def]
             exact Subtype.ext ((he _).unique ((move_base p r).mul (he x))) }, he⟩

/-! Step 2. Loop automorphisms form a subgroup. -/

def loops (ha : Regular P a) : Subgroup (L ha ≃ₐ[K] L ha) where
  carrier := {e | ∃ p : Path a a, Inside P p ∧ ∀ x : L ha, Move p x.val (e x).val}
  one_mem' := by
    refine ⟨Path.refl a, fun _ => ha, fun x => ?_⟩
    change Move (Path.refl a) x.val x.val
    -- A meromorphic germ has a holomorphic numerator over a power of t - a.
    obtain ⟨u, f, df, rfl⟩ := x.val
    obtain ⟨n, an⟩ := df
    refine ⟨(X - C a)^n, pow_ne_zero _ (X_sub_C_ne_zero _), ?_⟩
    have E : polyMer a ((X-C a)^n) * (⟨_, f, ⟨n, an⟩, rfl⟩ : Mer a) = localHol an := by
      rw [polyMer, base_poly]
      apply Subtype.ext
      apply Germ.coe_eq.mpr
      filter_upwards with z
      change ((X-C a)^n).eval z * f z = (z-a)^n • f z
      simp
    rw [E, carried_iff]
    exact ⟨fun _ => _, ⟨fun _ => an, fun _ => .of_forall fun _ => .refl _ _⟩,
      .refl _ _, .refl _ _⟩
  mul_mem' := by
    rintro e d ⟨p, hp, mp⟩ ⟨q, hq, mq⟩
    exact ⟨q.trans p, hq.trans hp, fun x => (mq x).trans (mp (d x))⟩
  inv_mem' := by
    rintro e ⟨p, hp, mp⟩
    refine ⟨p.symm, hp.symm, fun x => ?_⟩
    have H := mp (e.symm x)
    rw [e.apply_symm_apply] at H
    exact H.symm

/-! Step 3. Use a power of the leading coefficient when clearing the branches.
This cancels the denominators in the root bound simultaneously at every finite
pole, before applying the removable singularity theorem. -/

open Asymptotics Bornology
open Arche.Lessons.RiemannSurfaces.AlgebraicCover (le_bound bound)

structure Weight (w : ℂ → ℝ) : Prop where
  cont : Continuous w
  nn : ∀ t, 0 ≤ w t
  growth : ∃ n : ℕ, w =O[cobounded ℂ] (fun t => t^n)

variable {v w : ℂ → ℝ}

lemma Weight.add (hv : Weight v) (hw : Weight w) : Weight (fun t => v t + w t) := by
  obtain ⟨i, hi⟩ := hv.growth
  obtain ⟨j, hj⟩ := hw.growth
  exact ⟨hv.cont.add hw.cont, fun t => add_nonneg (hv.nn t) (hw.nn t), max i j,
    (hi.trans (isBigO_pow_pow_cobounded_of_le (le_max_left _ _))).add
      (hj.trans (isBigO_pow_pow_cobounded_of_le (le_max_right _ _)))⟩

lemma Weight.mul (hv : Weight v) (hw : Weight w) : Weight (fun t => v t * w t) := by
  obtain ⟨i, hi⟩ := hv.growth
  obtain ⟨j, hj⟩ := hw.growth
  exact ⟨hv.cont.mul hw.cont, fun t => mul_nonneg (hv.nn t) (hw.nn t), i+j,
    by simpa only [pow_add] using hi.mul hj⟩

lemma weight_poly (q : ℂ[X]) : Weight (fun t => ‖q.eval t‖) :=
  ⟨q.continuous.norm, fun _ => norm_nonneg _, _, q.isBigO_cobounded_pow_natDegree.norm_left⟩

lemma weight_sum (s : Finset ℕ) (u : ℕ → ℂ[X]) :
    Weight (fun t => ∑ i ∈ s, ‖(u i).eval t‖) := by
  induction s using Finset.induction_on with
  | empty => simpa using weight_poly 0
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (weight_poly (u i)).add ih

def Bounded (P : Poly) (x : Mer a) : Prop :=
  ∃ w, Weight w ∧ ∀ {b : ℂ} (p : Path a b), Inside P p →
    ∃ (g : Fn) (dg : AnalyticAt ℂ g b), Carried p x (localHol dg) ∧ ‖g b‖ ≤ w b

lemma Bounded.add (hx : Bounded P x) (hy : Bounded P x') : Bounded P (x+x') := by
  obtain ⟨v, hv, xv⟩ := hx
  obtain ⟨w, hw, yw⟩ := hy
  refine ⟨_, hv.add hw, ?_⟩
  intro b p hp
  obtain ⟨g, dg, G, bg⟩ := xv p hp
  obtain ⟨u, du, U, bu⟩ := yw p hp
  exact ⟨_, dg.add du, G.add U, (norm_add_le _ _).trans (add_le_add bg bu)⟩

lemma Bounded.mul (hx : Bounded P x) (hy : Bounded P x') : Bounded P (x*x') := by
  obtain ⟨v, hv, xv⟩ := hx
  obtain ⟨w, hw, yw⟩ := hy
  refine ⟨_, hv.mul hw, ?_⟩
  intro b p hp
  obtain ⟨g, dg, G, bg⟩ := xv p hp
  obtain ⟨u, du, U, bu⟩ := yw p hp
  exact ⟨_, dg.mul du, G.mul U, by
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul bg bu (norm_nonneg _) (hv.nn b)⟩

lemma bounded_poly (P : Poly) (a : ℂ) (d : ℂ[X]) : Bounded P (polyMer a d) := by
  refine ⟨_, weight_poly d, ?_⟩
  intro b p _
  exact ⟨d.eval, d.differentiable.analyticAt _, by
    rw [← base_poly]; exact carry_poly p d, le_rfl⟩

include hd fin in
lemma bounded_root (ha : Regular P a) (x : Fiber P a) :
    Bounded P (polyMer a P.leadingCoeff * root ha x) := by
  have hw := (weight_sum (Finset.range P.natDegree) P.coeff).add (weight_poly P.leadingCoeff)
  refine ⟨_, hw, ?_⟩
  intro b p hp
  obtain ⟨y, tr⟩ := lift hd fin hp x
  have hb := inside_right hp
  have sy := branch_sheet hb y
  have m := (carry_poly p P.leadingCoeff).mul (carry_root ha hb hp tr)
  rw [show polyMer b P.leadingCoeff = _ from base_poly b P.leadingCoeff] at m
  refine ⟨_, (P.leadingCoeff.differentiable.analyticAt _).mul sy.an, m, ?_⟩
  rw [Pi.mul_apply, norm_mul, sy.val]
  apply le_trans (mul_le_mul_of_nonneg_left (le_bound hb.1 y.property) (norm_nonneg _))
  rw [bound, mul_add, Finset.mul_sum, mul_one]
  refine le_of_eq (congrArg (· + ‖P.leadingCoeff.eval b‖) (Finset.sum_congr rfl ?_))
  intro i _
  rw [norm_div, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hb.1)]

def Controlled (P : Poly) (x : Mer a) : Prop :=
  ∃ d : ℂ[X], d ≠ 0 ∧ Bounded P (polyMer a d * x)

lemma Controlled.add (hx : Controlled P x) (hy : Controlled P x') : Controlled P (x+x') := by
  obtain ⟨d, hd, m⟩ := hx
  obtain ⟨e, he, n⟩ := hy
  refine ⟨d*e, mul_ne_zero hd he, ?_⟩
  simpa only [polyMer, map_mul, mul_add, add_mul, mul_assoc, mul_comm, mul_left_comm] using
    ((bounded_poly P a e).mul m).add ((bounded_poly P a d).mul n)

lemma Controlled.mul (hx : Controlled P x) (hy : Controlled P x') : Controlled P (x*x') := by
  obtain ⟨d, hd, m⟩ := hx
  obtain ⟨e, he, n⟩ := hy
  exact ⟨d*e, mul_ne_zero hd he, by simpa only [polyMer, map_mul, mul_mul_mul_comm] using m.mul n⟩

include h ne hd fin in
lemma controlled (x : L ha) : Controlled P x.val := by
  have mem := generated h ne ha x.property
  generalize x.val = u at mem ⊢
  induction mem using Algebra.adjoin_induction with
  | mem u hu =>
    obtain ⟨w, rfl⟩ := hu
    exact ⟨P.leadingCoeff, h.lead, bounded_root hd fin ha w⟩
  | algebraMap r =>
    exact ⟨_, RatFunc.denom_ne_zero r, by rw [clear_base]; exact bounded_poly P _ _⟩
  | add _ _ _ _ ix iy => exact ix.add iy
  | mul _ _ _ _ ix iy => exact ix.mul iy

def Fixed (x : L ha) := ∀ e ∈ loops ha, e x = x

include h ne hd fin in
lemma independent (x : L ha) (fix : Fixed x) {q : Path a b}
    (hp : Inside P p) (hq : Inside P q) (mp : Move p x.val y) (mq : Move q x.val y') :
    y = y' := by
  obtain ⟨v, mv⟩ := move_exists h ne hd fin (hb := inside_right hp) hp x
  obtain ⟨u, mu⟩ := move_exists h ne hd fin (hb := ha) hq.symm v
  obtain ⟨e, he⟩ := equivalence h ne hd fin ha ha (hp.trans hq.symm)
  have ex := fix e ⟨_, hp.trans hq.symm, he⟩
  have eq : u = e x := Subtype.ext ((mv.trans mu).unique (he x))
  rw [eq, ex] at mu
  have m := mu.symm
  rw [Path.symm_symm] at m
  exact (mp.unique mv).trans (m.unique mq)

def EndAt (P : Poly) (x : Mer a) (b : ℂ) (g : Fn) :=
  ∃ (p : Path a b) (_ : Inside P p) (dg : AnalyticAt ℂ g b), Carried p x (localHol dg)

variable {d : ℂ[X]} {f g : Fn}

include h ne hd fin in
lemma same_end (x : L ha) (fix : Fixed x) (nd : d ≠ 0)
    (u : EndAt P (polyMer a d * x.val) b f) (v : EndAt P (polyMer a d * x.val) b g) :
    f =ᶠ[𝓝 b] g := by
  obtain ⟨p, hp, df, ef⟩ := u
  obtain ⟨q, hq, dg, eg⟩ := v
  have fp : Move p x.val (localHol df / polyMer b d) :=
    ⟨d, nd, by rw [mul_div_cancel₀ _ (poly_ne nd)]; exact ef⟩
  have gq : Move q x.val (localHol dg / polyMer b d) :=
    ⟨d, nd, by rw [mul_div_cancel₀ _ (poly_ne nd)]; exact eg⟩
  exact localHol_eq.mp ((div_left_inj₀ (poly_ne nd)).mp
    (independent h ne hd fin x fix hp hq fp gq))

include fin in
lemma nearby (e : EndAt P x b g) : ∀ᶠ z in 𝓝 b, EndAt P x z g := by
  obtain ⟨p, hp, dg, ce⟩ := e
  have hb : b ∈ {z | Regular P z} := inside_right hp
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.mp
    (dg.eventually_analyticAt.and (eventually_mem_set.mpr ((open_regular fin).mem_nhds hb)))
  filter_upwards [ball_mem_nhds b hr] with z hz
  have seg (t : I) := h (Path.segment b z t) ((convex_ball b r).segment_subset (mem_ball_self hr) hz
    (by rw [← Path.range_segment]; exact mem_range_self t))
  exact ⟨p.trans (Path.segment b z), hp.trans (fun t => (seg t).2), (h z hz).1,
    ce.trans (carried_iff.mpr ⟨fun _ => g, ⟨fun t => (seg t).1,
      fun _ => .of_forall fun _ => .refl _ _⟩, .refl _ _, .refl _ _⟩)⟩

include fin in
lemma path_between (ha : Regular P a) (hb : Regular P b) :
    ∃ p : Path a b, Inside P p := by
  have conn := fin.countable.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)
  simp only [compl_ofPred, not_not] at conn
  exact conn.joinedIn a ha b hb

set_option maxHeartbeats 500000 in
include h ne hd fin in
lemma single_valued (x : L ha) (fix : Fixed x) (nd : d ≠ 0)
    (bd : Bounded P (polyMer a d * x.val)) :
    ∃ (H : Fn) (w : ℂ → ℝ), Weight w ∧
      (∀ b, Regular P b → AnalyticAt ℂ H b ∧ ‖H b‖ ≤ w b) ∧
      ∃ dh : AnalyticAt ℂ H a, localHol dh = polyMer a d * x.val := by
  obtain ⟨w, hw, bw⟩ := bd
  have existsH (b : ℂ) (hb : Regular P b) :
      ∃ g, EndAt P (polyMer a d * x.val) b g ∧ ‖g b‖ ≤ w b := by
    obtain ⟨p, hp⟩ := path_between fin ha hb
    obtain ⟨g, dg, cg, bg⟩ := bw p hp
    exact ⟨g, ⟨p, hp, dg, cg⟩, bg⟩
  choose! g hg bg using existsH
  let H (z : ℂ) := g z z
  have eq (b : ℂ) (hb : Regular P b) : H =ᶠ[𝓝 b] g b := by
    filter_upwards [nearby fin (hg b hb), (open_regular fin).mem_nhds hb] with z ez hz
    exact (same_end h ne hd fin x fix nd (hg z hz) ez).eq_of_nhds
  have an (b : ℂ) (hb : Regular P b) : AnalyticAt ℂ H b := by
    obtain ⟨_, _, dg, _⟩ := hg b hb
    exact dg.congr (eq b hb).symm
  refine ⟨H, w, hw, fun b hb => ⟨an b hb, bg b hb⟩, an a ha, ?_⟩
  obtain ⟨f, df, c, _⟩ := bw (Path.refl a) (fun _ => ha)
  have ef : EndAt P (polyMer a d * x.val) a f := ⟨Path.refl a, fun _ => ha, df, c⟩
  have cf : Carried (Path.refl a) (localHol df) (localHol df) :=
    carried_iff.mpr ⟨fun _ => f, ⟨fun _ => df, fun _ => .of_forall fun _ => .refl _ _⟩,
      .refl _ _, .refl _ _⟩
  exact ((localHol_eq (df := an a ha) (dg := df)).mpr ((eq _ ha).trans
    (same_end h ne hd fin x fix nd (hg _ ha) ef))).trans (cf.symm.unique c.symm)

include fin in
lemma rational_of_bound (H : Fn) (hw : Weight w)
    (an : ∀ b, Regular P b → AnalyticAt ℂ H b ∧ ‖H b‖ ≤ w b) :
    ∃ r q : ℂ[X], r ≠ 0 ∧ ∀ z, r.eval z * H z = q.eval z := by
  obtain ⟨r, hr, cut⟩ := good_cut fin
  let G (z : ℂ) := r.eval z * H z
  have vanish (z : ℂ) (hz : ¬ Regular P z) : r.eval z = 0 := not_not.mp (mt (cut z).mp hz)
  have size (z : ℂ) : ‖G z‖ ≤ ‖r.eval z‖ * w z := by
    by_cases hz : Regular P z
    · simp only [G, norm_mul]
      exact mul_le_mul_of_nonneg_left (an z hz).2 (norm_nonneg _)
    · simp [G, vanish z hz]
  have entire : Differentiable ℂ G := by
    have reg (z : ℂ) (hz : Regular P z) : DifferentiableAt ℂ G z :=
      (r.differentiable z).mul (an z hz).1.differentiableAt
    intro z
    by_cases hz : Regular P z
    · exact reg z hz
    refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
    · have hreg : ∀ᶠ t in cofinite, Regular P t := eventually_cofinite.mpr fin
      exact (hreg.filter_mono (nhdsNE_le_cofinite z)).mono reg
    · change Tendsto G (𝓝 z) (𝓝 (G z))
      rw [show G z = 0 by simp [G, vanish z hz]]
      apply squeeze_zero_norm' (a := fun t => ‖r.eval t‖ * w t) (.of_forall size)
      have ct := (r.continuous.norm.mul hw.cont).tendsto z
      simpa only [Pi.mul_apply, vanish z hz, norm_zero, zero_mul] using! ct
  obtain ⟨n, bg⟩ := ((weight_poly r).mul hw).growth
  have big : G =O[cobounded ℂ] (fun z => z^n) :=
    (isBigO_of_le _ (fun z => (size z).trans (Real.le_norm_self _))).trans bg
  obtain ⟨q, _, he⟩ := entire.exists_eq_polynomial_eval_of_isBigO_pow big
  exact ⟨r, q, hr.ne, congrFun he⟩

include h ne hd fin in
lemma fixed_base (x : L ha) (fix : Fixed x) :
    ∃ r : K, algebraMap K (L ha) r = x := by
  obtain ⟨d, nd, bx⟩ := controlled h ne hd fin x
  obtain ⟨H, w, hw, an, dh, eh⟩ := single_valued h ne hd fin x fix nd bx
  obtain ⟨r, q, nr, eq⟩ := rational_of_bound fin H hw an
  have er : polyMer a r * localHol dh = polyMer a q := by
    rw [polyMer, polyMer, base_poly, base_poly]
    exact (localHol_eq (df := (r.differentiable.analyticAt _).mul dh)).mpr (.of_forall eq)
  rw [eh, ← mul_assoc] at er
  refine ⟨rat q / (rat r * rat d), Subtype.ext ?_⟩
  change algebraMap K (Mer a) (rat q / (rat r * rat d)) = x.val
  rw [map_div₀, map_mul]
  change polyMer a q / (polyMer a r * polyMer a d) = x.val
  rw [div_eq_iff (mul_ne_zero (poly_ne nr) (poly_ne nd)), mul_comm]
  exact er.symm

include h ne hd fin in
lemma full (ha : Regular P a) : loops ha = ⊤ := by
  have := splitting h ne ha
  have := IsSplittingField.finiteDimensional (L ha) F
  have bot : IntermediateField.fixedField (loops ha) = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    exact IntermediateField.mem_bot.mpr
      (fixed_base h ne hd fin x ((IntermediateField.mem_fixedField_iff _ _).mp hx))
  rw [← IntermediateField.fixingSubgroup_fixedField (loops ha), bot,
    IntermediateField.fixingSubgroup_bot]

/-! Step 4. Restrict a loop automorphism to the roots. -/

def Acts (ha : Regular P a) (e : L ha ≃ₐ[K] L ha) (perm : Equiv.Perm (Fiber P a)) :=
  ∀ x, e (gen ha x) = gen ha (perm x)

lemma same_perm {e : L ha ≃ₐ[K] L ha} {u v : Equiv.Perm (Fiber P a)}
    (hu : Acts ha e u) (hv : Acts ha e v) : u = v := by
  ext x
  exact congrArg Subtype.val (root_injective ha
    (congrArg (fun z : L ha => z.val) ((hu x).symm.trans (hv x))))

lemma same_auto {e d : L ha ≃ₐ[K] L ha} {u : Equiv.Perm (Fiber P a)}
    (he : Acts ha e u) (hd : Acts ha d u) : e = d := by
  have eq : e.toAlgHom = d.toAlgHom := by
    apply IntermediateField.adjoin_algHom_ext
    rintro _ ⟨x, rfl⟩
    exact (he x).trans (hd x).symm
  exact AlgEquiv.ext fun x => DFunLike.congr_fun eq x

lemma compatible {p : Path a a} {e : L ha ≃ₐ[K] L ha} {u : Equiv.Perm (Fiber P a)}
    (hp : Inside P p) (mu : Realizes p u) (me : ∀ x : L ha, Move p x.val (e x).val) :
    Acts ha e u :=
  fun x => Subtype.ext ((me (gen ha x)).unique (move_of_carry (carry_root ha ha hp (mu x))))

include h ne hd fin in
lemma realizes_automorphism (ha : Regular P a) (u : Equiv.Perm (Fiber P a))
    (hu : u ∈ monodromy ha) : ∃ e, Acts ha e u := by
  obtain ⟨_, hp, mu⟩ := hu
  obtain ⟨e, me⟩ := equivalence h ne hd fin ha ha hp
  exact ⟨e, compatible hp mu me⟩

include h ne hd fin in
lemma arises (e : L ha ≃ₐ[K] L ha) : ∃ u ∈ monodromy ha, Acts ha e u := by
  have mem : e ∈ loops ha := by rw [full h ne hd fin]; exact Subgroup.mem_top _
  obtain ⟨p, hp, me⟩ := mem
  obtain ⟨u, mu⟩ := transport hd fin hp
  exact ⟨u, ⟨p, hp, mu⟩, compatible hp mu me⟩

include h ne hd fin in
lemma correspondence (ha : Regular P a) :
    (∀ u, u ∈ monodromy ha ↔ ∃ e, Acts ha e u) ∧
    ∃ iso : monodromy ha ≃* (L ha ≃ₐ[K] L ha), ∀ u, Acts ha (iso u) u.val := by
  have criterion (u : Equiv.Perm (Fiber P a)) : u ∈ monodromy ha ↔ ∃ e, Acts ha e u := by
    refine ⟨realizes_automorphism h ne hd fin ha u, ?_⟩
    rintro ⟨e, he⟩
    obtain ⟨v, hv, he'⟩ := arises h ne hd fin e
    rwa [same_perm he he']
  choose f hf using fun u : monodromy ha => (criterion u).mp u.property
  have bij : Function.Bijective f := by
    constructor
    · intro u v eq
      exact Subtype.ext (same_perm (hf u) (eq.symm ▸ hf v))
    · intro e
      obtain ⟨v, hv, he⟩ := arises h ne hd fin e
      exact ⟨⟨v, hv⟩, same_auto (hf _) he⟩
  have mul (u v : monodromy ha) : f (u*v) = f u * f v := by
    refine same_auto (hf _) ?_
    intro x
    change f u (f v (gen ha x)) = gen ha (u.val (v.val x))
    rw [hf v x, hf u (v.val x)]
  exact ⟨criterion, { Equiv.ofBijective f bij with map_mul' := mul }, hf⟩

/-! Step 5. Descent of the orbit polynomial, and preservation of each factor. -/

include h in
lemma gen_eval (ha : Regular P a) (x : Fiber P a) : aeval (gen ha x) F = 0 := by
  apply (L ha).val.injective
  change (L ha).val (aeval (gen ha x) F) = (L ha).val 0
  rw [← aeval_algHom_apply (L ha).val, map_zero]
  exact sheet_aeval h (branch_sheet ha x).an (branch_sheet ha x).root

lemma gen_injective (ha : Regular P a) : Function.Injective (gen ha) :=
  fun _ _ he => root_injective ha (congrArg (fun z : L ha => z.val) he)

include h ne hd fin in
lemma orbit (ha : Regular P a) (x : Fiber P a) :
    ∃ B : K[X], ∀ z : L ha, aeval z B = 0 ↔ ∃ e : L ha ≃ₐ[K] L ha, e (gen ha x) = z := by
  classical
  have := splitting h ne ha
  have := IsSplittingField.finiteDimensional (L ha) F
  let S := (finite_range (fun e : L ha ≃ₐ[K] L ha => e (gen ha x))).toFinset
  have mem (z : L ha) : z ∈ S ↔ ∃ e : L ha ≃ₐ[K] L ha, e (gen ha x) = z :=
    Set.Finite.mem_toFinset _
  let B : (L ha)[X] := ∏ z ∈ S, (X - C z)
  have fixed (e : L ha ≃ₐ[K] L ha) : B.map e.toRingEquiv.toRingHom = B := by
    have equiv (z : L ha) : z ∈ S ↔ e z ∈ S := by
      rw [mem, mem]
      constructor
      · rintro ⟨d, rfl⟩
        exact ⟨e*d, rfl⟩
      · rintro ⟨d, hd⟩
        exact ⟨e.symm*d, by change e.symm (d _) = _; rw [hd, e.symm_apply_apply]⟩
    unfold B
    rw [Polynomial.map_prod]
    exact Finset.prod_equiv e.toEquiv equiv fun z _ => by
      rw [Polynomial.map_sub, map_X, map_C]
      rfl
  have descent : B ∈ Polynomial.lifts (algebraMap K (L ha)) := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro i
    apply fixed_base h ne hd fin
    intro e _
    have eq := congrArg (fun G : (L ha)[X] => G.coeff i) (fixed e)
    rw [coeff_map] at eq
    exact eq
  obtain ⟨Q, hQ⟩ := (mem_lifts _).mp descent
  refine ⟨Q, fun z => ?_⟩
  rw [← eval_map_algebraMap, hQ, ← mem]
  simp [B, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]

def Transitive (ha : Regular P a) :=
  ∀ x y : Fiber P a, ∃ u ∈ monodromy ha, u x = y

include h ne hd fin in
lemma transitive (ha : Regular P a) (irr : Irreducible F) : Transitive ha := by
  intro x y
  obtain ⟨B, hb⟩ := orbit h ne hd fin ha x
  have bx := (hb _).mpr ⟨1, rfl⟩
  have dvd : F ∣ B := by
    by_contra nf
    rcases aeval_ne_zero_of_isCoprime (irr.coprime_iff_not_dvd.mpr nf) (gen ha x) with f | f
    · exact f (gen_eval h _ _)
    · exact f bx
  have by' : aeval (gen ha y) B = 0 := aeval_eq_zero_of_dvd_aeval_eq_zero dvd (gen_eval h ha y)
  obtain ⟨e, ey⟩ := (hb _).mp by'
  obtain ⟨u, hu, eu⟩ := arises h ne hd fin e
  exact ⟨u, hu, gen_injective ha ((eu x).symm.trans ey)⟩

include h ne in
lemma factor_root (ha : Regular P a) {R : K[X]} (dvd : R ∣ F) (nu : ¬ IsUnit R) :
    ∃ x : Fiber P a, aeval (gen ha x) R = 0 := by
  have sp := (splits_germ h ne ha).of_dvd (Polynomial.map_ne_zero ne)
    ((map_dvd_map' _).mpr dvd)
  obtain ⟨z, hz⟩ := sp.exists_eval_eq_zero (by
    rw [degree_map]
    exact mt isUnit_iff_degree_eq_zero.mpr nu)
  rw [eval_map_algebraMap] at hz
  have mz := (mem_rootSet_of_ne ne).mpr (aeval_eq_zero_of_dvd_aeval_eq_zero dvd hz)
  rw [← rootSet_eq h ne ha] at mz
  obtain ⟨x, rfl⟩ := mz
  refine ⟨x, (L ha).val.injective ?_⟩
  change (L ha).val (aeval (gen ha x) R) = (L ha).val 0
  rw [← aeval_algHom_apply (L ha).val, map_zero]
  exact hz

include h ne hd fin in
lemma irreducible (ha : Regular P a) (sep : F.Separable) (tr : Transitive ha) :
    Irreducible F := by
  refine ⟨?_, ?_⟩
  · intro hu
    exact hd ((degree h).trans (natDegree_eq_zero_iff_degree_le_zero.mpr
      (isUnit_iff_degree_eq_zero.mp hu).le))
  intro R T fac
  by_contra! contra
  obtain ⟨x, hx⟩ := factor_root h ne ha (show R ∣ F from ⟨T, fac⟩) contra.1
  obtain ⟨y, hy⟩ := factor_root h ne ha (show T ∣ F from ⟨R, fac.trans (mul_comm _ _)⟩) contra.2
  obtain ⟨u, hu, eu⟩ := tr x y
  obtain ⟨e, he⟩ := realizes_automorphism h ne hd fin ha u hu
  have ry : aeval (gen ha y) R = 0 := by
    rw [← eu, ← he, aeval_algHom_apply, hx, map_zero]
  rw [fac] at sep
  exact (aeval_ne_zero_of_isCoprime sep.isCoprime (gen ha y)).elim (· ry) (· hy)

def Conclusion (F : K[X]) (ha : Regular P a) : Prop :=
  F.IsSplittingField K (L ha) ∧
  (∀ u, u ∈ monodromy ha ↔ ∃ e, Acts ha e u) ∧
  (∃ iso : monodromy ha ≃* (L ha ≃ₐ[K] L ha), ∀ u, Acts ha (iso u) u.val) ∧
  (Irreducible F ↔ Transitive ha)

theorem for_model (model : Represents F P) (pos : F.natDegree ≠ 0) (sep : F.Separable)
    (ha : Regular P a) : Conclusion F ha := by
  have nz : F ≠ 0 := fun eq => pos (by simp [eq])
  have deg : P.natDegree ≠ 0 := by rw [degree model]; exact pos
  have small := finiteBad model sep
  obtain ⟨criterion, iso⟩ := correspondence model nz deg small ha
  exact ⟨splitting model nz ha, criterion, iso,
    transitive model nz deg small ha, irreducible model nz deg small ha sep⟩

/-- All basepoints. Each point of a fibre indexes the unique local holomorphic
root of that value, and the extension field is generated by those very germs. -/
theorem certificate (F : K[X]) (hm : F.Monic) (pos : 1 ≤ F.natDegree) (sep : F.Separable) :
    ∃ P : Poly, Represents F P ∧ {a | ¬ Regular P a}.Finite ∧
      ∀ a (ha : Regular P a), Conclusion F ha := by
  obtain ⟨P, model⟩ := representing hm
  exact ⟨P, model, finiteBad model sep, fun _ => for_model model (by omega) sep⟩

end Arche.Lessons.Astra.FldFormulas1.Jordan
