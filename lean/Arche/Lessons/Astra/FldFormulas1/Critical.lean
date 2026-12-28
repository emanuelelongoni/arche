import Arche.Lessons.Astra.FldFormulas1.Solvable
import Arche.Lessons.RiemannSurfaces.MonodromyStandard

/-! Polynomials with distinct critical values have full symmetric monodromy. -/

noncomputable section
namespace Arche.Lessons.Astra.FldFormulas1.Critical
open Set Filter Metric
open scoped Topology unitInterval
open Arche.Lessons.Astra.FldFormulas1.Shared
open Polynomial Arche.Lessons.Astra.FldFormulas1.Equation
open Arche.Lessons.Astra.FldFormulas1.Jordan (Transitive path_between)
open Arche.Lessons.RiemannSurfaces.AlgebraicPoly (spec)
variable {f g : ℂ[X]} {a b c v : ℂ} {n : ℕ}

def family (f : ℂ[X]) : Poly := f.map C - C X

def crit (f : ℂ[X]) : Set ℂ := f.eval '' {x | f.derivative.eval x = 0}

lemma family_degree (f : ℂ[X]) : (family f).natDegree = f.natDegree := by
  rw [family, natDegree_sub_C, natDegree_map]

lemma values (f : ℂ[X]) (a x : ℂ) :
    (family f).evalEval a x = 0 ↔ f.eval x = a := by
  simp [family, evalEval_sub, evalEval_map_C, evalEval_C, sub_eq_zero]

lemma differential (f : ℂ[X]) (a x : ℂ) :
    (derivative (family f)).evalEval a x = f.derivative.eval x := by
  simp [family, derivative_map, evalEval_map_C]

lemma leading (hd : f.natDegree ≠ 0) : (family f).leadingCoeff = C f.leadingCoeff := by
  rw [family, leadingCoeff_sub_of_degree_lt, leadingCoeff_map]
  apply degree_C_le.trans_lt
  rw [degree_map]
  exact (not_le.mp (mt natDegree_eq_zero_iff_degree_le_zero.mpr hd))

lemma regular (hd : f.natDegree ≠ 0) : Regular (family f) a ↔ a ∉ crit f := by
  have ne : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (fun e => hd (by simp [e]))
  simp only [Regular, leading hd, eval_C, values, differential]
  exact ⟨fun h ⟨x, hx, ex⟩ => h.2 x ex hx, fun h => ⟨ne, fun x ex hx => h ⟨x, hx, ex⟩⟩⟩

lemma finite_zeros (ne : f ≠ 0) : {x : ℂ | f.eval x = 0}.Finite := by
  classical
  exact f.roots.toFinset.finite_toSet.subset fun x hx =>
    Multiset.mem_toFinset.mpr ((mem_roots ne).mpr hx)

lemma derivative_ne (hd : f.natDegree ≠ 0) : f.derivative ≠ 0 :=
  fun e => hd (derivative_eq_zero.mp e)

lemma finite_crit (hd : f.natDegree ≠ 0) : (crit f).Finite :=
  (finite_zeros (derivative_ne hd)).image _

lemma finite_bad (hd : f.natDegree ≠ 0) : {a | ¬ Regular (family f) a}.Finite :=
  (finite_crit hd).subset fun _ h => not_not.mp fun ha => h ((regular hd).mpr ha)

lemma finite_pre (hd : f.natDegree ≠ 0) : (f.eval ⁻¹' crit f).Finite := by
  refine ((finite_crit hd).biUnion (t := fun a => {x | (f-C a).eval x = 0})
    fun a _ => finite_zeros (fun e => hd ?_)).subset ?_
  · rw [← natDegree_sub_C (p := f) (a := a), e, natDegree_zero]
  · intro x hx
    exact mem_iUnion₂.mpr ⟨f.eval x, hx, by simp⟩

/-- Step 1. Join the roots upstairs, avoiding the inverse images of critical values. -/
lemma transitive (hd : f.natDegree ≠ 0) (ha : Regular (family f) a) : Transitive ha := by
  intro x y
  have ex := (values _ _ _).mp x.property
  have ey := (values _ _ _).mp y.property
  have nt := (regular hd).mp ha
  have con := (finite_pre hd).countable.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)
  obtain ⟨l, hl⟩ := con.joinedIn x.val (by simpa [ex] using nt) y.val
    (by simpa [ey] using nt)
  let p : Path a a := (l.map f.continuous).cast ex.symm ey.symm
  have hp : Inside (family f) p := fun t => (regular hd).mpr (hl t)
  obtain ⟨e, he⟩ := transport (by rwa [family_degree]) (finite_bad hd) hp
  exact ⟨e, ⟨p, hp, he⟩, unique hp (he x) ⟨l, fun t => (values _ _ _).mpr rfl⟩⟩

lemma zeros_card (ne : f ≠ 0) :
    {x | f.eval x = 0}.ncard ≤ f.natDegree ∧
    ({x | f.eval x = 0}.ncard = f.natDegree ↔ f.Separable) := by
  classical
  have eq : {x | f.eval x = 0} = (f.roots.toFinset : Set ℂ) := by
    ext x; simp [ne]
  rw [eq, ncard_coe_finset, (IsAlgClosed.splits f).natDegree_eq_card_roots,
    ← nodup_roots_iff_of_splits ne (IsAlgClosed.splits f)]
  exact ⟨Multiset.toFinset_card_le _, Multiset.toFinset_card_eq_card_iff_nodup⟩

lemma simple (hd : f.natDegree ≠ 0) (num : (crit f).ncard = f.natDegree-1) :
    f.derivative.Separable ∧ InjOn f.eval {z | f.derivative.eval z = 0} := by
  have ne := derivative_ne hd
  have n := (zeros_card ne).1
  have m : (crit f).ncard ≤ {z | f.derivative.eval z = 0}.ncard :=
    ncard_image_le (finite_zeros ne)
  have eq := le_antisymm n (by rw [natDegree_derivative, ← num]; exact m)
  exact ⟨(zeros_card ne).2.mp eq, injOn_of_ncard_image_eq
    (by rw [eq, natDegree_derivative]; exact num) (finite_zeros ne)⟩

/-- Extract the double root. The remaining polynomial has distinct roots, each
a simple point of the original fibre. -/
lemma deflate (hd : f.natDegree ≠ 0) (num : (crit f).ncard = f.natDegree-1)
    (hc : f.derivative.eval c = 0) :
    ∃ g : ℂ[X], f - C (f.eval c) = (X-C c)^2 * g ∧ g.eval c ≠ 0 ∧
      {z | g.eval z = 0}.ncard = f.natDegree-2 ∧
      ∀ z, g.eval z = 0 → f.eval z = f.eval c ∧ f.derivative.eval z ≠ 0 := by
  obtain ⟨sep, inj⟩ := simple hd num
  have one : rootMultiplicity c f.derivative = 1 :=
    le_antisymm (rootMultiplicity_le_one_of_separable sep c)
      ((rootMultiplicity_pos (derivative_ne hd)).mpr hc)
  let v := f.eval c
  have deg : (f - C v).natDegree = f.natDegree := natDegree_sub_C
  have ne : f - C v ≠ 0 := fun h => hd (by rw [← deg, h, natDegree_zero])
  have two : rootMultiplicity c (f - C v) = 2 := by
    have d := derivative_rootMultiplicity_of_root
      (show (f-C v).IsRoot c by simp [v, IsRoot])
    rw [derivative_sub, derivative_C, sub_zero, one] at d
    omega
  obtain ⟨g, fact, nd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ ne c
  rw [two] at fact
  have gc : g.eval c ≠ 0 := fun hz => nd (dvd_iff_isRoot.mpr hz)
  have ng : g ≠ 0 := fun h => gc (by rw [h, eval_zero])
  have reg (z : ℂ) (hz : g.eval z = 0) : f.eval z = v ∧ f.derivative.eval z ≠ 0 := by
    have val := congrArg (eval z) fact
    simp only [eval_sub, eval_C, eval_mul, hz, mul_zero, sub_eq_zero] at val
    refine ⟨val, fun dh => ?_⟩
    have zc : z = c := inj dh hc val
    exact gc (zc ▸ hz)
  refine ⟨g, fact, gc, ?_, reg⟩
  have sg : g.Separable := by
    rw [separable_def, Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
    simp only [coe_aeval_eq_eval]
    intro z
    by_cases hz : g.eval z = 0
    · refine .inr fun dz => (reg z hz).2 ?_
      have e := congrArg (fun p : ℂ[X] => p.derivative.eval z) fact
      simp only [derivative_sub, derivative_C, sub_zero, derivative_mul, eval_add, eval_mul,
        hz, dz, mul_zero, add_zero] at e
      exact e
    · exact .inl hz
  have dg := congrArg natDegree fact
  rw [deg, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) ng, natDegree_pow,
    natDegree_X_sub_C] at dg
  rw [(zeros_card ng).2.mpr sg]
  omega

/-- All the simple points give disjoint local sections. -/
lemma sections (hd : f.natDegree ≠ 0) (num : (crit f).ncard = f.natDegree-1)
    (hc : f.derivative.eval c = 0) :
    ∃ (R : ℝ) (s : Fin (f.natDegree-2) → Fn), 0 < R ∧
      (∀ j, ContinuousOn (s j) (ball (f.eval c) R)) ∧ ∀ t ∈ ball (f.eval c) R,
        Function.Injective (fun j => s j t) ∧ ∀ j, f.eval (s j t) = t := by
  obtain ⟨g, _, _, card, reg⟩ := deflate hd num hc
  have ng : g ≠ 0 := by
    intro h
    obtain ⟨_, nz⟩ := reg c (by simp [h])
    exact nz hc
  let Z := {z | g.eval z = 0}
  let : Fintype Z := (finite_zeros ng).fintype
  let e : Fin (f.natDegree-2) ≃ Z :=
    (Fintype.equivFinOfCardEq (show Fintype.card Z = _ by
      rw [← Nat.card_eq_fintype_card]; exact card)).symm
  have roots (j : Fin (f.natDegree-2)) := reg _ (e j).property
  choose s hs _ using fun j => implicit_at ((values f (f.eval c) _).mpr (roots j).1)
    (by rw [differential]; exact (roots j).2)
  have both : ∀ᶠ t in 𝓝 (f.eval c), (∀ j, AnalyticAt ℂ (s j) t ∧ f.eval (s j t) = t) ∧
      Function.Injective (fun j => s j t) := by
    refine .and (eventually_all.mpr fun j => (hs j).an.eventually_analyticAt.and ?_) ?_
    · exact (hs j).root.mono fun _ h => (values _ _ _).mp h
    · change ∀ᶠ t in 𝓝 (f.eval c), ∀ ⦃j k⦄, s j t = s k t → j = k
      apply eventually_all.mpr
      intro j
      apply eventually_all.mpr
      intro k
      by_cases hj : j = k
      · exact .of_forall fun _ _ => hj
      have neq : s j (f.eval c) ≠ s k (f.eval c) := by
        rw [(hs j).val, (hs k).val]
        exact fun h => hj (e.injective (Subtype.ext h))
      exact (((hs j).an.continuousAt.ne_iff_eventually_ne
        (hs k).an.continuousAt).mp neq).mono fun _ ne eq => (ne eq).elim
  obtain ⟨R, hr, h⟩ := Metric.eventually_nhds_iff_ball.mp both
  exact ⟨R, s, hr, fun j t ht => (h t ht).1 j |>.1.continuousAt.continuousWithinAt,
    fun t ht => ⟨(h t ht).2, fun j => ((h t ht).1 j).2⟩⟩

/-- Step 2. A local inverse to the square-root coordinate at a simple critical point. -/
lemma square_chart (fact : f - C v = (X-C c)^2 * g) (gc : g.eval c ≠ 0) :
    ∃ (R : ℝ) (r : Fn), 0 < R ∧ ContinuousOn r (ball 0 R) ∧ InjOn r (ball 0 R) ∧
      ∀ w ∈ ball (0 : ℂ) R, f.eval (r w) = v + w^2 := by
  obtain ⟨δ, hδ, nz⟩ := Metric.eventually_nhds_iff_ball.mp
    (g.continuous.continuousAt.eventually_ne gc)
  have hc := mem_ball_self (x := c) hδ
  obtain ⟨_, h, _, dh, eh⟩ :=
    (Arche.Lessons.Conformal.Star.star isOpen_ball hc ((convex_ball _ _).starConvex hc)
      g.differentiable.differentiableOn).2 nz
  have nh : h c ≠ 0 := fun he => gc (by rw [(eh c hc).2, he]; norm_num)
  let q (z : ℂ) := (z-c)*h z
  have qc : q c = 0 := by simp [q]
  have dq : HasDerivAt q (h c) c := by
    simpa [q] using! ((hasDerivAt_id' c).sub_const c).mul
      (dh.differentiableAt (ball_mem_nhds _ hδ)).hasDerivAt
  have aq : AnalyticAt ℂ q c := (analyticAt_id.sub analyticAt_const).mul
    (dh.analyticOnNhd isOpen_ball _ hc)
  have sd := (aq.contDiffAt (n := 1)).hasStrictDerivAt dq one_ne_zero
  have sf := sd.hasStrictFDerivAt_equiv nh
  let e := sf.toOpenPartialHomeomorph q
  have h₀ : (0 : ℂ) ∈ e.target := qc ▸ sf.image_mem_toOpenPartialHomeomorph_target
  have e₀ : e.symm 0 = c := by rw [← qc]; exact e.left_inv sf.mem_toOpenPartialHomeomorph_source
  have inner : ∀ᶠ w in 𝓝 (0 : ℂ), e.symm w ∈ ball c δ :=
    (e.continuousAt_symm h₀).eventually (isOpen_ball.mem_nhds (e₀.symm ▸ hc))
  obtain ⟨R, hr, sub⟩ := Metric.eventually_nhds_iff_ball.mp
    ((eventually_mem_set.mpr (e.open_target.mem_nhds h₀)).and inner)
  have se : ball (0:ℂ) R ⊆ e.target := fun _ hz => (sub _ hz).1
  refine ⟨R, e.symm, hr, e.continuousOn_symm.mono se, e.symm.injOn.mono se, ?_⟩
  intro w hw
  have eq := congrArg (eval (e.symm w)) fact
  rw [eval_sub, eval_C, eval_mul, eval_pow, eval_sub, eval_X, eval_C,
    (eh _ (sub w hw).2).2, ← mul_pow] at eq
  have inv : q (e.symm w) = w := e.right_inv (se hw)
  exact sub_eq_iff_eq_add'.mp (eq.trans (congrArg (· ^ 2) inv))

open Arche.Lessons.RiemannSurfaces.PuncturesDisc (norm_turn)

def turn (v : ℂ) (ρ : ℝ) (t : I) := v + ρ * Complex.I *
    Complex.exp (2 * Real.pi * Complex.I * (t : ℝ))

lemma turn_dist (v : ℂ) {ρ : ℝ} (pos : 0 < ρ) (t : I) : dist (turn v ρ t) v = ρ := by
  rw [turn, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_turn, norm_mul,
    Complex.norm_I, mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos pos]

open scoped Classical

private lemma half_turn {R ρ : ℝ} (pos : 0 < ρ) (hr : 0 < R) (small : ρ < R^2)
    (r : Fn) (cr : ContinuousOn r (ball 0 R)) (ir : InjOn r (ball 0 R))
    (er : ∀ w ∈ ball (0 : ℂ) R, f.eval (r w) = v + w^2)
    {p : Path a a} (e : ∀ t, p t = turn v ρ t) :
    ∃ x y : Fiber (family f) a, x ≠ y ∧ Tracks p x y := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq ((ρ : ℂ)*Complex.I) (show 0 < 2 by decide)
  have size := congrArg norm hw
  rw [norm_pow, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos pos] at size
  have nonzero : w ≠ 0 := by
    intro he
    rw [he, norm_zero, zero_pow (by decide : 2 ≠ 0)] at size
    exact pos.ne size
  let l (t : I) := w * Complex.exp (Real.pi * Complex.I * (t : ℝ))
  have inR (t : I) : l t ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff]
    have eq : ‖Complex.exp (Real.pi * Complex.I * (t : ℝ))‖ = 1 := by
      convert norm_turn ((t : ℝ) / 2) using 3
      push_cast
      ring
    simp only [l, norm_mul, eq, mul_one]
    nlinarith
  have pr (t : I) : f.eval (r (l t)) = p t := by
    rw [er _ (inR t), e, turn]
    simp only [l, mul_pow, hw, ← Complex.exp_natCast_mul]
    push_cast
    ring_nf
  have diff : r (l 0) ≠ r (l 1) := by
    intro h
    have comp := ir (inR 0) (inR 1) h
    simp [l, Complex.exp_pi_mul_I] at comp
    exact nonzero (by linear_combination comp / 2)
  have ct : Continuous l := by unfold l; fun_prop
  refine ⟨⟨r (l 0), (values _ _ _).mpr ((pr _).trans p.source)⟩,
    ⟨r (l 1), (values _ _ _).mpr ((pr _).trans p.target)⟩,
    (fun h => diff (congrArg Subtype.val h)), ?_⟩
  exact ⟨⟨⟨r ∘ l, cr.comp_continuous ct inR⟩, rfl, rfl⟩, fun t => (values _ _ _).mpr (pr t)⟩

private lemma only_two {α : Type} [Finite α] [DecidableEq α] (e : Equiv.Perm α)
    (ne : e ≠ 1) (k : ℕ) (card : Nat.card α = k)
    (j : Fin (k-2) → α) (inj : Function.Injective j) (fix : ∀ i, e (j i) = j i) :
    e.IsSwap := by
  let := Fintype.ofFinite α
  have incl : ∀ i, j i ∈ e.supportFinsetᶜ := fun i =>
    Finset.mem_compl.mpr (Equiv.Perm.notMem_supportFinset_iff.mpr (fix i))
  have size := Fintype.card_le_of_injective
    (fun i => (⟨j i, incl i⟩ : ↥(e.supportFinsetᶜ)))
    (fun _ _ h => inj (congrArg Subtype.val h))
  have le := Finset.card_le_univ e.supportFinset
  rw [Fintype.card_fin, Fintype.card_coe, Finset.card_compl] at size
  rw [Nat.card_eq_fintype_card] at card
  apply Equiv.Perm.card_supportFinset_eq_two.mp
  have := Equiv.Perm.two_le_card_supportFinset_of_ne_one ne
  omega

lemma circle_swap (hd : f.natDegree ≠ 0) (num : (crit f).ncard = f.natDegree-1)
    (hv : v ∈ crit f) {ε : ℝ} (pos : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < ε ∧ ∀ {a : ℂ} (p : Path a a), Inside (family f) p →
      (∀ t, p t = turn v ρ t) → ∀ e : Equiv.Perm (Fiber (family f) a), Realizes p e → e.IsSwap := by
  obtain ⟨c, hc, rfl⟩ := hv
  obtain ⟨g, fact, gc, _, _⟩ := deflate hd num hc
  obtain ⟨R, r, hr, cr, ir, er⟩ := square_chart fact gc
  obtain ⟨δ, s, hδ, cs, es⟩ := sections hd num hc
  obtain ⟨ρ, hρ, small⟩ := exists_between (show 0 < min ε (min (R^2) δ) by positivity)
  obtain ⟨eps, sm⟩ := lt_min_iff.mp small
  obtain ⟨smr, smd⟩ := lt_min_iff.mp sm
  refine ⟨ρ, hρ, eps, ?_⟩
  intro a p hp circ e tr
  obtain ⟨x, y, ne, xy⟩ := half_turn hρ hr smr r cr ir er circ
  have e₀ : e ≠ 1 := by
    intro eq
    exact ne (by simpa [eq] using unique hp (tr x) xy)
  have pm (t : I) : p t ∈ ball (f.eval c) δ := by
    rw [mem_ball, circ, turn_dist _ hρ]; exact smd
  have am : a ∈ ball (f.eval c) δ := by simpa using pm 0
  let j (i : Fin (f.natDegree-2)) : Fiber (family f) a :=
    ⟨s i a, (values _ _ _).mpr ((es _ am).2 i)⟩
  have card : Nat.card (Fiber (family f) a) = f.natDegree :=
    (Equation.card (inside_left hp)).trans (family_degree _)
  have : Finite (Fiber (family f) a) := Nat.finite_of_card_ne_zero (by rwa [card])
  refine only_two e e₀ _ card j (fun _ _ he => (es _ am).1 (congrArg Subtype.val he)) ?_
  intro i
  apply unique hp (tr (j i))
  exact ⟨⟨⟨s i ∘ p, (cs i).comp_continuous p.continuous pm⟩,
    congrArg (s i) p.source, congrArg (s i) p.target⟩,
    fun t => (values _ _ _).mpr ((es _ (pm t)).2 i)⟩

/-! Step 3. Use the free generators of the punctured plane. Moving the punctures
by a homeomorphism that is a translation near each one means the small circles
in those generators are exactly circles in the equation's parameter. -/

open Arche.Lessons.RiemannSurfaces.AlgebraicCover
open Arche.Lessons.RiemannSurfaces.Functions (toC)
open FundamentalGroup (fromPath)
open Path.Homotopic.Quotient (mk)
variable {P : Poly}

private def bridge (P : Poly) {d : ℂ[X]} {u : ↥(bad d)ᶜ} {z : ℂ} (e : toC u.val = z) :
    Fiber P z ≃ ((fst : Curve P d → _) ⁻¹' {u}) where
  toFun x := ⟨⟨(z, x.val), x.property, e ▸ (not_bad u.property).2⟩, toC_inj e.symm⟩
  invFun x := ⟨x.val.val.2, by
    have eq : x.val.val.1 = z :=
      (congrArg (fun y : ↥(bad d)ᶜ => toC y.val) (show fst x.val = u from x.property)).trans e
    rw [← eq]; exact x.val.property.1⟩
  left_inv _ := rfl
  right_inv x := by
    have eq : x.val.val.1 = z :=
      (congrArg (fun y : ↥(bad d)ᶜ => toC y.val) (show fst x.val = u from x.property)).trans e
    exact Subtype.ext (Subtype.ext (Prod.ext eq.symm rfl))

lemma path_action {V : Type} [TopologicalSpace V] {φ : V → ℂ} (ct : Continuous φ)
    (reg : ∀ t, Regular P (φ t)) (hd : P.natDegree ≠ 0) (fin : {t | ¬ Regular P t}.Finite)
    (u : V) :
    ∃ M : FundamentalGroup V u →* Equiv.Perm (Fiber P (φ u)),
      ∀ p : Path u u, Realizes (p.map ct) (M (fromPath (mk p))) := by
  obtain ⟨d, good, cut⟩ := good_cut fin
  let base : C(V, ↥(bad d)ᶜ) := ⟨fun z =>
    ⟨φ z, coe_not_bad.mpr ((cut _).mpr (reg z))⟩,
    (OnePoint.continuous_coe.comp ct).subtype_mk _⟩
  let e := bridge P (show toC (base u).val = φ u from rfl)
  let cov := cover hd good
  refine ⟨e.symm.permCongrHom.toMonoidHom.comp
    ((cov.monodromyPerm (base u)).comp (FundamentalGroup.map base u)), ?_⟩
  intro p x
  have hp : Inside P (p.map ct) := fun t => reg _
  obtain ⟨y, l, el⟩ := lift hd fin hp x
  let L : C(I, Curve P d) := ⟨fun t => ⟨(φ (p t), l t), el t, (cut _).mpr (reg _)⟩,
    ((ct.comp p.continuous).prodMk l.continuous).subtype_mk _⟩
  have ep : fst ∘ L = p.map base.continuous := rfl
  have es : L 0 = (e x).val := Subtype.ext (Prod.ext (congrArg φ p.source) l.source)
  have et : L 1 = (e y).val := Subtype.ext (Prod.ext (congrArg φ p.target) l.target)
  have eq : cov.monodromy (mk (p.map base.continuous)) (e x) = e y :=
    Subtype.ext ((cov.monodromy_eq_apply_one ep es).trans et)
  change Tracks (p.map ct) x (e.symm (cov.monodromy (mk (p.map base.continuous)) (e x)))
  rw [eq, e.symm_apply_apply]
  exact ⟨l, el⟩

lemma conjugate {p : Path a b} {q : Path b b} {e : Fiber P a ≃ Fiber P b}
    {d : Equiv.Perm (Fiber P b)} (he : Realizes p e) (hd : Realizes q d) :
    Realizes ((p.trans q).trans p.symm) (e.symm.permCongr d) := by
  intro x
  have back := he (e.symm (d (e x)))
  rw [e.apply_symm_apply] at back
  exact ((he x).trans (hd _)).trans back.symm

lemma swap_conjugate {α β : Type} [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    {d : Equiv.Perm α} (hd : d.IsSwap) : (e.permCongr d).IsSwap := by
  obtain ⟨x, y, ne, rfl⟩ := hd
  refine ⟨e x, e y, e.injective.ne ne, ?_⟩
  apply Equiv.ext
  intro z
  obtain ⟨w, rfl⟩ := e.surjective z
  simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.swap_apply_def, e.injective.eq_iff]
  split_ifs <;> rfl

open Arche.Lessons.RiemannSurfaces.MonodromyPlane
open Arche.Lessons.RiemannSurfaces.MonodromyTwo
open Arche.Lessons.RiemannSurfaces.MonodromyFree
open Arche.Lessons.RiemannSurfaces.MonodromyLoops
open Arche.Lessons.RiemannSurfaces.RiemannHurwitzMove (move)
variable {k : ℕ}

lemma place (hd : f.natDegree ≠ 0) (t : Fin k ≃ crit f) :
    ∃ (φ : Pl k → ℂ) (ct : Continuous φ), (∀ x, Regular (family f) (φ x)) ∧
      (∀ i : Fin k, ∃ ε : ℝ, 0 < ε ∧ ∀ x : Pl k, dist x.val (-(i : ℂ)) < ε →
        φ x = x.val + ((t i).val - -(i : ℂ))) ∧
      ∀ (u : Pl k) (p : Path (φ u) (φ u)), Inside (family f) p →
        ∃ q : Path u u, q.map ct = p := by
  obtain ⟨ψ, near, _⟩ := move (a := fun i : Fin k => -(i : ℂ)) (b := fun i => (t i).val)
    (fun i j h => by simpa [Fin.ext_iff] using h) (Subtype.val_injective.comp t.injective)
  have ψi (i : Fin k) : ψ (-(i : ℂ)) = (t i).val := by rw [(near i).self_of_nhds]; ring
  let φ (x : Pl k) := ψ x.val
  have ct : Continuous φ := ψ.continuous.comp continuous_subtypeVal
  refine ⟨φ, ct, ?_, ?_, ?_⟩
  · intro x
    apply (regular hd).mpr
    intro hx
    obtain ⟨i, hi⟩ := t.surjective ⟨φ x, hx⟩
    exact x.property i (ψ.injective ((congrArg Subtype.val hi).symm.trans (ψi i).symm))
  · intro i
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp (near i)
    exact ⟨ε, hε, fun _ hx => h hx⟩
  · intro u p hp
    have inv (s : I) (i : Fin k) : ψ.symm (p s) ≠ -(i : ℂ) := by
      intro he
      apply (regular hd).mp (hp s)
      rw [← ψ.apply_symm_apply (p s), he, ψi]
      exact (t i).property
    let l (s : I) : Pl k := ⟨ψ.symm (p s), inv s⟩
    have cl : Continuous l := (ψ.symm.continuous.comp p.continuous).subtype_mk _
    let q : Path u u := ⟨⟨l, cl⟩,
      Subtype.ext ((congrArg ψ.symm p.source).trans (ψ.symm_apply_apply _)),
      Subtype.ext ((congrArg ψ.symm p.target).trans (ψ.symm_apply_apply _))⟩
    exact ⟨q, Path.ext (funext fun s => ψ.apply_symm_apply (p s))⟩

private lemma swaps (hd : f.natDegree ≠ 0) (num : (crit f).ncard = f.natDegree-1)
    {φ : Pl k → ℂ} (ct : Continuous φ) (reg : ∀ t, Regular (family f) (φ t))
    {u w : Pl k} (hu : u ∈ cut k 1) (hw : w ∈ cut k (-1))
    {e : Fin (k+1) → Path.Homotopic.Quotient u w}
    (he : ∀ j, Cross (cut k 1) (cut k (-1)) (strip k) j (e j))
    (M : FundamentalGroup (Pl k) u →* Equiv.Perm (Fiber (family f) (φ u)))
    (act : ∀ p : Path u u, Realizes (p.map ct) (M (fromPath (mk p))))
    (i : Fin k) (v : ℂ) (hv : v ∈ crit f) {ε : ℝ} (pos : 0 < ε)
    (near : ∀ x : Pl k, dist x.val (-(i : ℂ)) < ε → φ x = x.val + (v - -(i : ℂ))) :
    (M (turnLoop e i)).IsSwap := by
  obtain ⟨ρ, hρ, small, exchange⟩ := circle_swap hd num hv (lt_min pos zero_lt_one)
  obtain ⟨x, δ, ⟨p⟩, circ, conj⟩ := small_circle hu hw he i hρ (lt_min_iff.mp small).2
  have shape (s : I) : δ.map ct s = turn v ρ s := by
    have d : dist (δ s).val (-(i : ℂ)) < ε := by
      rw [circ, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_turn, norm_mul,
        Complex.norm_I, mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
      exact (lt_min_iff.mp small).1
    change φ (δ s) = _
    rw [near _ d, circ, turn]
    ring
  have hp : Inside (family f) (p.map ct) := fun s => reg _
  have hδ : Inside (family f) (δ.map ct) := fun s => reg _
  have nd : (family f).natDegree ≠ 0 := by rwa [family_degree]
  obtain ⟨l, hl⟩ := transport nd (finite_bad hd) hp
  obtain ⟨m, hm⟩ := transport nd (finite_bad hd) hδ
  have hm' := exchange _ hδ shape m hm
  let loop := (p.trans δ).trans p.symm
  have eq : fromPath (mk loop) = turnLoop e i := by
    unfold loop
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm]
    exact congrArg fromPath conj
  have moves := act loop
  rw [eq, show loop.map ct = ((p.map ct).trans (δ.map ct)).trans (p.map ct).symm by
    unfold loop; rw [Path.map_trans, Path.map_trans, Path.map_symm]] at moves
  have same : M (turnLoop e i) = l.symm.permCongr m :=
    Equiv.ext fun z => unique ((hp.trans hδ).trans hp.symm) (moves z) (conjugate hl hm z)
  rw [same]
  exact swap_conjugate _ hm'

lemma by_swaps (hd : f.natDegree ≠ 0) (num : (crit f).ncard = f.natDegree-1) :
    ∃ (a : ℂ) (ha : Regular (family f) a) (S : Set (Equiv.Perm (Fiber (family f) a))),
      (∀ e ∈ S, e.IsSwap) ∧ monodromy ha = Subgroup.closure S := by
  classical
  let k := (crit f).ncard
  let := (finite_crit hd).fintype
  let t : Fin k ≃ crit f :=
    (Fintype.equivFinOfCardEq (show Fintype.card (crit f) = k by
      rw [← Nat.card_eq_fintype_card]; rfl)).symm
  obtain ⟨φ, ct, reg, near, allPaths⟩ := place hd t
  let u : Pl k := ⟨Complex.I, fun i h => by simpa using (eq_point h).2⟩
  let w : Pl k := ⟨-Complex.I, fun i h => by simpa using (eq_point h).2⟩
  have hu : u ∈ cut k 1 := fun i _ => by simp [u]
  have hw : w ∈ cut k (-1) := fun i _ => by simp [w]
  choose e he using fun j => cross_exists (strips (k := k)) j hu hw
  obtain ⟨M, act⟩ := path_action ct reg (by rwa [family_degree]) (finite_bad hd) u
  let S := range (fun i => M (turnLoop e i))
  refine ⟨φ u, reg u, S, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨ε, hε, near'⟩ := near i
    exact swaps hd num ct reg hu hw he M act i _ (t i).property hε near'
  · have eq : M.range = monodromy (reg u) := by
      apply le_antisymm
      · rintro _ ⟨⟨⟨p⟩⟩, rfl⟩
        exact ⟨p.map ct, fun _ => reg _, act p⟩
      · rintro m ⟨p, hp, mp⟩
        obtain ⟨q, rfl⟩ := allPaths u p hp
        exact ⟨fromPath (mk q), Equiv.ext fun x => unique hp (act q x) (mp x)⟩
    rw [← eq, show S = range (M ∘ turnLoop e) from rfl, ← FreeGroup.range_lift_eq_closure]
    have lift : FreeGroup.lift (M ∘ turnLoop e) = M.comp (FreeGroup.lift (turnLoop e)) := by
      ext i
      simp
    rw [lift]
    apply le_antisymm
    · rintro _ ⟨g, rfl⟩
      obtain ⟨d, rfl⟩ := (free strips he hu hw).2 g
      exact ⟨d, rfl⟩
    · rintro _ ⟨g, rfl⟩
      exact ⟨_, rfl⟩

/-- Step 4. In a group generated by swaps, vertices in the same orbit
are joined by a swap (successive edges give the shortcut by conjugation). -/
lemma symmetric (hd : f.natDegree ≠ 0) (num : (crit f).ncard = f.natDegree-1)
    (ha : Regular (family f) a) : monodromy ha = ⊤ := by
  obtain ⟨b, hb, S, sw, he⟩ := by_swaps hd num
  have nd : (family f).natDegree ≠ 0 := by rwa [family_degree]
  have : Finite (Fiber (family f) b) := Nat.finite_of_card_ne_zero (by rwa [card hb])
  have all (e : Equiv.Perm (Fiber (family f) b)) : e ∈ monodromy hb := by
    induction e using Equiv.Perm.swap_induction_on with
    | one => exact Subgroup.one_mem _
    | swap_mul e x y _ ih =>
      apply Subgroup.mul_mem _ _ ih
      obtain ⟨d, m, eq⟩ := transitive hd hb y x
      rw [he] at m ⊢
      exact (swap_mem_closure_isSwap sw).mpr ⟨⟨d, m⟩, eq⟩
  obtain ⟨p, hp⟩ := path_between (finite_bad hd) ha hb
  obtain ⟨e, he⟩ := transport nd (finite_bad hd) hp
  apply eq_top_iff.mpr
  intro d _
  obtain ⟨q, hq, m⟩ := all (e.permCongr d)
  have h := conjugate he m
  rw [← Equiv.permCongr_symm, Equiv.symm_apply_apply] at h
  exact ⟨_, (hp.trans hq).trans hp.symm, h⟩

/-- Step 5. The transitivity used in the obstruction is already given by step 1. -/
lemma impossible (hn : 5 ≤ f.natDegree) (num : (crit f).ncard = f.natDegree-1)
    {r : ℝ} (hr : 0 < r) {i : ℕ} {u : ℕ → Fn} {s : Steps}
    (hu : Formula (i+1) (ball c r) s u) (eq : ∀ t ∈ ball c r, f.eval (u i t) = t) :
    False := by
  have hd : f.natDegree ≠ 0 := by omega
  obtain ⟨a, _, ha, _, sol⟩ := Solvable.obstruction hr hu
    (P := family f) (fun t ht => (values _ _ _).mpr (eq t ht))
    (by rwa [family_degree]) (finite_bad hd) (fun _ => transitive hd)
  have size : 5 ≤ Nat.card (Fiber (family f) a) := by rw [card ha, family_degree]; exact hn
  have : Finite (Fiber (family f) a) := Nat.finite_of_card_ne_zero (by omega)
  apply Equiv.Perm.not_isSolvable (Fiber (family f) a)
  · let := Fintype.ofFinite (Fiber (family f) a)
    rw [Cardinal.mk_fintype]
    rw [Nat.card_eq_fintype_card] at size
    exact_mod_cast size
  · apply Group.isSolvable_of_surjective (f := (monodromy ha).subtype)
    exact fun e => ⟨⟨e, by rw [symmetric hd num ha]; exact Subgroup.mem_top _⟩, rfl⟩

def star (n : ℕ) : ℂ[X] := C (n : ℂ) * X - X^n

lemma degree_star (hn : 2 ≤ n) : (star n).natDegree = n := by
  rw [star, natDegree_sub_eq_right_of_natDegree_lt, natDegree_X_pow]
  exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by rw [natDegree_X, natDegree_X_pow]; omega)

lemma star_critical (hn : 2 ≤ n) : (crit (star n)).ncard = n-1 := by
  have pos : 0 < n-1 := by omega
  have h₀ : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have h₁ : (n : ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 1 by omega))
  let p : ℂ[X] := X^(n-1) - C 1
  have sep : p.Separable := separable_X_pow_sub_C _ (by exact_mod_cast pos.ne') one_ne_zero
  have zeros : {z | p.eval z = 0}.ncard = n-1 := by
    rw [(zeros_card sep.ne_zero).2.mpr sep]
    exact natDegree_X_pow_sub_C _
  have zset : {z | (star n).derivative.eval z = 0} = {z | p.eval z = 0} := by
    ext z
    have e : (star n).derivative.eval z = (n:ℂ) * (1-z^(n-1)) := by
      simp [star, derivative_X_pow]; ring
    simp only [mem_ofPred_eq, e, p, eval_sub, eval_pow, eval_X, eval_C,
      mul_eq_zero, h₀, false_or, sub_eq_zero]
    exact eq_comm
  have formula (z : ℂ) (hz : p.eval z = 0) : (star n).eval z = ((n:ℂ)-1)*z := by
    have pow : z^(n-1) = 1 := by simpa [p, sub_eq_zero] using hz
    have eq : z^n = z := by
      calc
        z^n = z^((n-1)+1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
        _ = z := by rw [pow_succ, pow, one_mul]
    simp [star, eq]
    ring
  rw [crit, zset, InjOn.ncard_image, zeros]
  intro z hz y hy e
  change (star n).eval z = (star n).eval y at e
  rw [formula z hz, formula y hy] at e
  exact mul_left_cancel₀ h₁ e

def HasInverse (f : ℂ[X]) : Prop :=
  ∃ (c : ℂ) (r : ℝ) (i : ℕ) (s : Steps) (u : ℕ → Fn),
    0 < r ∧ Formula (i+1) (ball c r) s u ∧ ∀ t ∈ ball c r, f.eval (u i t) = t

/-- All basepoints and all permutations, the formula obstruction, and
the explicit polynomial nx - x^n. -/
theorem certificate (n : ℕ) (hn : 2 ≤ n) :
    (∀ f : ℂ[X], f.natDegree = n → (crit f).ncard = n-1 →
      (∀ a (ha : Regular (family f) a), monodromy ha = ⊤) ∧ (5 ≤ n → ¬ HasInverse f)) ∧
    ((star n).natDegree = n ∧ (crit (star n)).ncard = n-1 ∧
      (5 ≤ n → ¬ ∃ (c : ℂ) (r : ℝ) (i : ℕ) (s : Steps) (u : ℕ → Fn),
        0 < r ∧ Formula (i+1) (ball c r) s u ∧
          ∀ t ∈ ball c r, (u i t)^n - (n:ℂ)*u i t + t = 0)) := by
  refine ⟨?_, degree_star hn, star_critical hn, ?_⟩
  · intro f df num
    have h : (crit f).ncard = f.natDegree-1 := by rw [df, num]
    refine ⟨fun _ => symmetric (by omega) h, ?_⟩
    rintro h5 ⟨c, r, i, s, u, hr, hu, eq⟩
    exact impossible (by omega) h hr hu eq
  · rintro h5 ⟨c, r, i, s, u, hr, hu, eq⟩
    apply impossible (f := star n) (by rwa [degree_star hn])
      (by rw [degree_star hn, star_critical hn]) hr hu
    intro t ht
    simp only [star, eval_sub, eval_pow, eval_X, eval_mul, eval_C]
    linear_combination -(eq t ht)

end Arche.Lessons.Astra.FldFormulas1.Critical
