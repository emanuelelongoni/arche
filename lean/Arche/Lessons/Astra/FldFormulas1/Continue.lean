import Arche.Lessons.Astra.FldFormulas1.Branches
import Arche.Lessons.Conformal.Star

/-! Continuation of formulas, by subdivision and induction through the list. -/

noncomputable section
namespace Arche.Lessons.Astra.FldFormulas1.Continue
open Set Filter Metric
open scoped Topology unitInterval
open Arche.Lessons.Astra.FldFormulas1.Shared
open Arche.Lessons.EntirePaths.Monodromy (germ)
open Arche.Lessons.Conformal.Star (primitive logarithm)

variable {a b c : ℂ} {r : ℝ} {D : Set ℂ} {f g v : Fn} {p : Path a b}
  {F G : Family} {k : Pick}

/-! Step 1. Differences between choices on a disc. -/

def allowed : Pick → ℂ → Prop
  | .root m _ => fun w => w ^ m = 1
  | .log => fun w => Complex.exp w = 1
  | .integral => fun _ => True

def act : Pick → ℂ → Fn
  | .root _ _ => fun w z => w * z
  | _ => fun w z => z + w

lemma act_entire (k : Pick) (w : ℂ) : Differentiable ℂ (act k w) := by
  cases k <;> simp only [act] <;> fun_prop

lemma act_preserves {w : ℂ} (hw : allowed k w) (g : Fn) :
    k.op (act k w ∘ g) = k.op g := by
  funext z
  cases k with
  | root m hm =>
    change w ^ m = 1 at hw
    simp [Pick.op, act, mul_pow, hw]
  | log =>
    change Complex.exp w = 1 at hw
    simp [Pick.op, act, Complex.exp_add, hw]
  | integral =>
    change deriv (fun z => g z + w) z = deriv g z
    exact deriv_add_const _

lemma op_congr (k : Pick) (h : f =ᶠ[𝓝 c] g) : k.op f =ᶠ[𝓝 c] k.op g := by
  cases k with
  | root m hm => exact h.fun_comp (fun z => z^m)
  | log => exact h.fun_comp _
  | integral => exact h.deriv

private lemma fixed {S : Set ℂ} (hc : S.Countable) (h : ContinuousOn f (ball c r))
    (hm : ∀ z ∈ ball c r, f z ∈ S) {x y : ℂ} (hx : x ∈ ball c r) (hy : y ∈ ball c r) :
    f x = f y :=
  hc.isTotallyDisconnected _ (image_subset_iff.mpr hm)
    ((convex_ball c r).isPreconnected.image f h) (mem_image_of_mem f hx) (mem_image_of_mem f hy)

private lemma roots {m : ℕ} (hm : 0 < m) (hr : 0 < r)
    (df : DifferentiableOn ℂ f (ball c r)) (dg : DifferentiableOn ℂ g (ball c r))
    (e : ∀ z ∈ ball c r, (f z)^m = (g z)^m) :
    ∃ w : ℂ, w^m = 1 ∧ f =ᶠ[𝓝 c] (fun z => w * g z) := by
  by_cases gz : EqOn g 0 (ball c r)
  · refine ⟨1, one_pow _, ?_⟩
    filter_upwards [ball_mem_nhds c hr] with z hz
    have eq : g z = 0 := gz hz
    have ez := e z hz
    rw [eq, zero_pow hm.ne'] at ez
    simp [eq, eq_zero_of_pow_eq_zero ez]
  obtain ⟨x, hx, hg⟩ : ∃ x ∈ ball c r, g x ≠ 0 := by
    by_contra! h
    exact gz fun _ hz => h _ hz
  obtain ⟨δ, hδ, sub⟩ := Metric.eventually_nhds_iff_ball.mp
    ((eventually_mem_set.mpr (isOpen_ball.mem_nhds hx)).and
      ((dg.continuousOn.continuousAt (isOpen_ball.mem_nhds hx)).eventually_ne hg))
  have sub' : ball x δ ⊆ ball c r := fun z hz => (sub z hz).1
  have pow (z : ℂ) (hz : z ∈ ball x δ) : (f z / g z)^m = 1 := by
    rw [div_pow, e z (sub' hz), div_self (pow_ne_zero _ (sub z hz).2)]
  have ct := (df.continuousOn.mono sub').div (dg.continuousOn.mono sub')
    (fun z hz => (sub z hz).2)
  have hc := (Polynomial.nthRootsFinset m (1 : ℂ)).finite_toSet.countable
  have ex := mem_ball_self (x := x) hδ
  refine ⟨f x / g x, pow x ex, ?_⟩
  apply eventuallyEq_of_mem (ball_mem_nhds c hr)
  apply (germ isOpen_ball (convex_ball _ _) df (dg.const_mul _) hx).mp
  filter_upwards [ball_mem_nhds x hδ] with z hz
  exact (div_eq_iff (sub z hz).2).mp (fixed hc ct
    (fun y hy => (Polynomial.mem_nthRootsFinset hm _).mpr (pow y hy)) hz ex)

lemma differ (df : AnalyticAt ℂ f c) (dg : AnalyticAt ℂ g c)
    (e : k.op f =ᶠ[𝓝 c] k.op g) :
    ∃ w, allowed k w ∧ f =ᶠ[𝓝 c] act k w ∘ g := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.mp
    (e.and (df.eventually_analyticAt.and dg.eventually_analyticAt))
  have h₀ := mem_ball_self (x := c) hr
  have df' : DifferentiableOn ℂ f (ball c r) := fun z hz =>
    (h z hz).2.1.differentiableAt.differentiableWithinAt
  have dg' : DifferentiableOn ℂ g (ball c r) := fun z hz =>
    (h z hz).2.2.differentiableAt.differentiableWithinAt
  cases k with
  | root m hm => exact roots hm hr df' dg' (fun z hz => (h z hz).1)
  | log =>
    have ex (z : ℂ) (hz : z ∈ ball c r) : Complex.exp (f z - g z) = 1 := by
      have ez : Complex.exp (f z) = Complex.exp (g z) := (h z hz).1
      rw [Complex.exp_sub, ez, div_self (Complex.exp_ne_zero _)]
    let R : ℤ → ℂ := fun n => n * (2 * Real.pi * Complex.I)
    refine ⟨f c - g c, ex c h₀, ?_⟩
    filter_upwards [ball_mem_nhds c hr] with z hz
    have u := fixed (countable_range R) (df'.continuousOn.sub dg'.continuousOn)
      (fun y hy => by
        obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (ex y hy)
        exact ⟨n, hn.symm⟩) hz h₀
    exact (sub_eq_iff_eq_add'.mp u)
  | integral =>
    refine ⟨f c - g c, trivial, ?_⟩
    filter_upwards [ball_mem_nhds c hr] with z hz
    apply sub_eq_iff_eq_add'.mp
    apply isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c r).isPreconnected
      (df'.sub dg') _ hz h₀
    intro x hx
    rw [deriv_sub ((h x hx).2.1.differentiableAt) ((h x hx).2.2.differentiableAt)]
    exact sub_eq_zero.mpr (h x hx).1

private lemma solution (dv : AnalyticAt ℂ v c) (ok : k = .integral ∨ v c ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ g : Fn, DifferentiableOn ℂ g (ball c r) ∧
      EqOn (k.op g) v (ball c r) := by
  have good : ∀ᶠ z in 𝓝 c, k = .integral ∨ v z ≠ 0 := by
    rcases ok with h | h
    · exact .of_forall fun _ => .inl h
    · exact (dv.continuousAt.eventually_ne h).mono fun _ hz => .inr hz
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.mp (dv.eventually_analyticAt.and good)
  have d : DifferentiableOn ℂ v (ball c r) := fun z hz =>
    (h z hz).1.differentiableAt.differentiableWithinAt
  have cm := mem_ball_self (x := c) hr
  have st := (convex_ball c r).starConvex cm
  have lx (nk : k ≠ .integral) := logarithm isOpen_ball cm st d
    (fun z hz => (h z hz).2.resolve_left nk)
  refine ⟨r, hr, ?_⟩
  cases k with
  | integral =>
    have dh := primitive isOpen_ball st d
    exact ⟨_, fun z hz => (dh z hz).differentiableAt.differentiableWithinAt,
      fun z hz => (dh z hz).deriv⟩
  | log =>
    obtain ⟨g, dg, eq⟩ := lx (by simp)
    exact ⟨g, dg, fun z hz => (eq z hz).symm⟩
  | root m hm =>
    obtain ⟨g, dg, eq⟩ := lx (by simp)
    refine ⟨fun z => Complex.exp (g z / m), (dg.div_const _).cexp, ?_⟩
    intro z hz
    change Complex.exp (g z / m) ^ m = v z
    have ne : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    rw [eq z hz, ← Complex.exp_natCast_mul, mul_div_cancel₀ _ ne]

private lemma extend (o : IsOpen D) (df : AnalyticAt ℂ f c)
    (dg : DifferentiableOn ℂ g D) (hc : c ∈ D)
    (eq : EqOn (k.op g) v D) (ef : k.op f =ᶠ[𝓝 c] v) :
    ∃ h : Fn, DifferentiableOn ℂ h D ∧ EqOn (k.op h) v D ∧ h =ᶠ[𝓝 c] f := by
  obtain ⟨w, hw, e⟩ := differ df (dg.analyticOnNhd o _ hc)
    (ef.trans (eventuallyEq_of_mem (o.mem_nhds hc) eq.symm))
  exact ⟨_, (act_entire k w).comp_differentiableOn dg, by rwa [act_preserves hw], e.symm⟩

/-- A partial lift. Only the part up to the moving endpoint matters. -/
private structure LiftTo (k : Pick) (p : Path a b) (F : Family) (f : Fn) (t : I)
    (G : Family) : Prop where
  start : G 0 =ᶠ[𝓝 a] f
  solves : ∀ s ≤ t, AnalyticAt ℂ (G s) (p s) ∧ k.op (G s) =ᶠ[𝓝 (p s)] F s
  near : ∀ s ≤ t, ∀ᶠ u in 𝓝 s, u ≤ t → G u =ᶠ[𝓝 (p u)] G s

private lemma LiftTo.append {t u : I} (L : LiftTo k p F f t G) (le : t ≤ u)
    (o : IsOpen D) (dg : DifferentiableOn ℂ g D) (eq : EqOn (k.op g) v D)
    (sub : ∀ s ∈ Icc t u, p s ∈ D ∧ F s =ᶠ[𝓝 (p s)] v) :
    ∃ H, LiftTo k p F f u H := by
  obtain ⟨ht, et⟩ := sub t (left_mem_Icc.mpr le)
  obtain ⟨h, dh, eh, glue⟩ := extend o (L.solves t le_rfl).1 dg ht eq
    ((L.solves t le_rfl).2.trans et)
  let H : Family := fun s => if s ≤ t then G s else h
  refine ⟨H, by simpa [H, unitInterval.nonneg] using L.start, ?_, ?_⟩
  · intro s hs
    by_cases hst : s ≤ t
    · simpa only [H, hst, ite_true] using L.solves s hst
    obtain ⟨hm, em⟩ := sub s ⟨le_of_not_ge hst, hs⟩
    simp only [H, hst, ite_false]
    exact ⟨dh.analyticOnNhd o _ hm, (eventuallyEq_of_mem (o.mem_nhds hm) eh).trans em.symm⟩
  · intro s hs
    rcases lt_trichotomy s t with hst | rfl | hst
    · filter_upwards [gt_mem_nhds hst, L.near _ hst.le] with x hx hxe _
      have hxt : x ≤ t := le_of_lt hx
      simp only [H, hxt, hst.le, ite_true]
      exact hxe hxt
    · filter_upwards [L.near _ le_rfl, p.continuous.continuousAt.eventually
        glue.eventuallyEq_nhds] with x hxe hx _
      by_cases hxs : x ≤ s
      · simpa only [H, hxs, le_refl, ite_true] using hxe hxs
      · simpa only [H, hxs, le_refl, ite_false, ite_true] using hx
    · filter_upwards [lt_mem_nhds hst] with x hx _
      have hxt : ¬ x ≤ t := not_le.mpr hx
      simp only [H, hxt, not_le.mpr hst, ite_false]
      exact .refl _ _

theorem lift (H : Follows p F) (ok : ∀ t, k = .integral ∨ F t (p t) ≠ 0)
    (df : AnalyticAt ℂ f a) (e : k.op f =ᶠ[𝓝 a] F 0) :
    ∃ G, Follows p G ∧ G 0 =ᶠ[𝓝 a] f ∧ ∀ t, k.op (G t) =ᶠ[𝓝 (p t)] F t := by
  choose r hr g dg eq using fun t => solution (H.analytic t) (ok t)
  let V (t : I) := interior {s | p s ∈ ball (p t) (r t) ∧ F s =ᶠ[𝓝 (p s)] F t}
  have cover (t : I) : t ∈ V t := by
    apply mem_interior_iff_mem_nhds.mpr
    exact (p.continuous.continuousAt.eventually (ball_mem_nhds _ (hr t))).and (H.near t)
  obtain ⟨t, t0, mt, ⟨n, hn⟩, cap⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (c := V) (fun _ => isOpen_interior)
      fun x _ => mem_iUnion.mpr ⟨x, cover x⟩
  have reach (i : ℕ) : ∃ G, LiftTo k p F f (t i) G := by
    induction i with
    | zero =>
      rw [t0]
      refine ⟨fun _ => f, .refl _ _, ?_, fun _ _ => .of_forall fun _ _ => .refl _ _⟩
      intro s hs
      have es : s = 0 := le_antisymm hs (unitInterval.nonneg _)
      rw [es, p.source]
      exact ⟨df, e⟩
    | succ i ih =>
      obtain ⟨G, L⟩ := ih
      obtain ⟨u, hu⟩ := cap i
      exact L.append (mt (Nat.le_succ i)) isOpen_ball (dg u) (eq u)
        (fun _ hs => interior_subset (hu hs))
  obtain ⟨G, L⟩ := reach n
  rw [hn n le_rfl] at L
  exact ⟨G, ⟨fun s => (L.solves s (unitInterval.le_one _)).1,
    fun s => (L.near s (unitInterval.le_one _)).mono fun u hu => hu (unitInterval.le_one _)⟩,
    L.start, fun s => (L.solves s (unitInterval.le_one _)).2⟩

/-! Step 2. The exceptional set only grows at a division, a root or a logarithm. -/

variable {i N : ℕ} {s : Steps} {u w : ℕ → Fn} {U : ℕ → Family}

def Good (N : ℕ) (p : Path a b) (s : Steps) (u : ℕ → Fn) (U : ℕ → Family) : Prop :=
  ∀ i < N, Follows p (U i) ∧ U i 0 =ᶠ[𝓝 a] u i ∧
    ∀ t, ∀ᶠ z in 𝓝 (p t), (s i).Holds (fun j => U j t) (U i t) z

lemma good_iff : Good N p s u U ↔ Continues N p s u U := by
  constructor
  · intro H
    refine ⟨fun i hi => ⟨(H i hi).1, (H i hi).2.1⟩, ?_⟩
    intro t
    have common : ∀ᶠ z in 𝓝 (p t), ∀ i ∈ Iio N, AnalyticAt ℂ (U i t) z ∧
        (s i).Holds (fun j => U j t) (U i t) z := by
      apply (eventually_all_finite (finite_Iio _)).mpr
      exact fun i hi => ((H i hi).1.analytic t).eventually_analyticAt.and ((H i hi).2.2 t)
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.mp common
    exact ⟨r, hr, fun i hi =>
      ⟨fun z hz => (h z hz i hi).1.differentiableAt.differentiableWithinAt,
       fun z hz => (h z hz i hi).2⟩⟩
  · intro H i hi
    refine ⟨(H.1 i hi).1, (H.1 i hi).2, ?_⟩
    intro t
    obtain ⟨r, hr, hr'⟩ := H.2 t
    exact Metric.eventually_nhds_iff_ball.mpr ⟨r, hr, (hr' i hi).2⟩

lemma part (H : Follows p F) (e : F 0 =ᶠ[𝓝 a] f) (t : I) :
    ∃ q : Path a (p t), Along q f (F t) := by
  let w : I → I := fun s => s * t
  have hw : Continuous w := by unfold w; fun_prop
  have z : w 0 = 0 := zero_mul _
  have o : w 1 = t := one_mul _
  let q : Path a (p t) := ⟨⟨p ∘ w, p.continuous.comp hw⟩,
    by change p (w 0) = a; rw [z, p.source], by change p (w 1) = p t; rw [o]⟩
  exact ⟨q, F ∘ w, H.reparam hw, by simpa only [Function.comp_apply, z] using e,
    by rw [Function.comp_apply, o]⟩

lemma nonzero (H : Follows p F) (e : F 0 =ᶠ[𝓝 a] f) (ha : a ∈ D)
    (out : ∀ t, p t ∉ Branches.zeros D f) (t : I) : F t (p t) ≠ 0 := by
  intro ez
  obtain ⟨q, hq⟩ := part H e t
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.mp
    (H.analytic t).eventually_analyticAt
  have h₀ := mem_ball_self (x := p t) hr
  exact out t ⟨ball (p t) r, F t, ⟨⟨_, _, rfl⟩,
    fun z hz => (h z hz).differentiableAt.differentiableWithinAt,
    a, p t, ha, h₀, q, hq⟩, h₀, ez⟩

lemma zero (H : Follows p F) (e : F 0 =ᶠ[𝓝 a] f) (hf : f =ᶠ[𝓝 a] 0)
    (t : I) : F t =ᶠ[𝓝 (p t)] 0 := by
  obtain ⟨q, hq⟩ := part H e t
  exact hq.unique ⟨fun _ => 0, ⟨fun _ => analyticAt_const,
    fun _ => .of_forall fun _ => .refl _ _⟩, hf.symm, .refl _ _⟩

lemma value_congr (d : Direct i) (e : ∀ j < i, u j =ᶠ[𝓝 c] w j) :
    d.value u =ᶠ[𝓝 c] d.value w := by
  cases d with
  | const _ | param => exact .refl _ _
  | add j k => exact (e _ j.isLt).add (e _ k.isLt)
  | sub j k => exact (e _ j.isLt).sub (e _ k.isLt)
  | mul j k => exact (e _ j.isLt).mul (e _ k.isLt)
  | div j k => exact (e _ j.isLt).div (e _ k.isLt)
  | entire φ _ j => exact (e _ j.isLt).fun_comp φ

lemma same_step (d : Step i) (e : ∀ j < i, u j = w j) :
    d.Holds u f c ↔ d.Holds w f c := by
  cases d with
  | pick k j => simp only [Step.Holds, e _ j.isLt]
  | direct d =>
    have ve : d.value u = d.value w := by
      funext z
      exact (value_congr (c := z) d (fun j hj => by rw [e j hj])).eq_of_nhds
    have de : d.den u = d.den w := by
      cases d <;> simp [Direct.den, e]
    simp only [Step.Holds, ve, de]

lemma direct (d : Direct i) (H : Good i p s u U) (init : f =ᶠ[𝓝 a] d.value u)
    (nz : ∀ t, d.den (fun j => U j t) (p t) ≠ 0) :
    ∃ G, Follows p G ∧ G 0 =ᶠ[𝓝 a] f ∧
      ∀ t, ∀ᶠ z in 𝓝 (p t), (Step.direct d).Holds (fun j => U j t) (G t) z := by
  let G t := d.value (fun j => U j t)
  refine ⟨G, ⟨fun t => ?_, fun t => ?_⟩,
    (value_congr d (fun j hj => (H j hj).2.1)).trans init.symm, ?_⟩
  · have an (j : Fin i) := (H j j.isLt).1.analytic t
    cases d with
    | const _ => exact analyticAt_const
    | param => exact analyticAt_id
    | add j k => exact (an j).add (an k)
    | sub j k => exact (an j).sub (an k)
    | mul j k => exact (an j).mul (an k)
    | div j k => exact (an j).div (an k) (nz t)
    | entire φ hφ j => exact (hφ.analyticAt _).comp (an j)
  · have near : ∀ᶠ x in 𝓝 t, ∀ j ∈ Iio i, U j x =ᶠ[𝓝 (p x)] U j t :=
      (eventually_all_finite (finite_Iio _)).mpr fun j hj => (H j hj).1.near t
    exact near.mono fun _ eq => value_congr d eq
  · intro t
    have ct : ContinuousAt (d.den (fun j => U j t)) (p t) := by
      cases d <;> simp only [Direct.den]
      all_goals first | exact continuousAt_const | exact ((H _ (Fin.isLt _)).1.analytic t).continuousAt
    exact (ct.eventually_ne (nz t)).mono fun _ hz => ⟨hz, rfl⟩

lemma add_step (H : Good i p s u U) (hg : Follows p G) (start : G 0 =ᶠ[𝓝 a] u i)
    (ok : ∀ t, ∀ᶠ z in 𝓝 (p t), (s i).Holds (fun j => U j t) (G t) z) :
    ∃ V, Good (i+1) p s u V := by
  let V := Function.update U i G
  have E (j : ℕ) (hj : j < i) : V j = U j := Function.update_of_ne hj.ne _ _
  refine ⟨V, ?_⟩
  intro l hl
  have same (t : I) (j : ℕ) (hj : j < l) : V j t = U j t := by rw [E j (by omega)]
  rcases Nat.lt_succ_iff_lt_or_eq.mp hl with lt | rfl
  · rw [E _ lt]
    refine ⟨(H l lt).1, (H l lt).2.1, fun t => ?_⟩
    exact ((H l lt).2.2 t).mono fun _ hz => (same_step _ (same t)).mpr hz
  · have vi : V l = G := Function.update_self _ _ _
    rw [vi]
    exact ⟨hg, start, fun t => (ok t).mono fun _ hz => (same_step _ (same t)).mpr hz⟩

private lemma direct_obstacle (d : Direct i) (hr : 0 < r)
    (hu : Formula i (ball c r) s u) (nz : d.den u c ≠ 0) :
    ∃ B : Set ℂ, B.Countable ∧ ∀ ⦃a b : ℂ⦄, a ∈ ball c r → ∀ p : Path a b,
      (∀ t, p t ∉ B) → ∀ U, Good i p s u U → ∀ t, d.den (fun j => U j t) (p t) ≠ 0 := by
  cases d with
  | div j k =>
    have ne : ¬ EqOn (u k) 0 (ball c r) := fun h => nz (h (mem_ball_self hr))
    refine ⟨Branches.zeros (ball c r) (u k),
      ((Branches.certificate hr _ (hu _ k.isLt).1).2 ne).2, ?_⟩
    intro a b ha p out U H
    exact nonzero (H _ k.isLt).1 (H _ k.isLt).2.1 ha out
  | _ => exact ⟨∅, countable_empty, fun _ _ _ _ _ _ _ _ => one_ne_zero⟩

private lemma pick_obstacle (k : Pick) (hr : 0 < r) (hv : DifferentiableOn ℂ v (ball c r))
    (hf : DifferentiableOn ℂ f (ball c r)) (e : EqOn (k.op f) v (ball c r)) :
    ∃ B : Set ℂ, B.Countable ∧ ∀ ⦃a b : ℂ⦄, a ∈ ball c r → ∀ p : Path a b,
      (∀ t, p t ∉ B) → ∀ F, Follows p F → F 0 =ᶠ[𝓝 a] v →
      ∃ G, Follows p G ∧ G 0 =ᶠ[𝓝 a] f ∧ ∀ t, k.op (G t) =ᶠ[𝓝 (p t)] F t := by
  by_cases ki : k = .integral
  · refine ⟨∅, countable_empty, ?_⟩
    intro a b ha p _ F H init
    exact lift H (fun _ => .inl ki) (hf.analyticOnNhd isOpen_ball _ ha)
      ((eventuallyEq_of_mem (isOpen_ball.mem_nhds ha) e).trans init.symm)
  by_cases vz : EqOn v 0 (ball c r)
  · cases k with
    | integral => exact (ki rfl).elim
    | log => exact (Complex.exp_ne_zero _ ((e (mem_ball_self hr)).trans
        (vz (mem_ball_self hr)))).elim
    | root m hm =>
      refine ⟨∅, countable_empty, ?_⟩
      intro a b ha p _ F H init
      have fz : EqOn f 0 (ball c r) := fun z hz =>
        eq_zero_of_pow_eq_zero (show (f z)^m = 0 from (e hz).trans (vz hz))
      refine ⟨fun _ => 0, ⟨fun _ => analyticAt_const, fun _ => .of_forall fun _ => .refl _ _⟩,
        eventuallyEq_of_mem (isOpen_ball.mem_nhds ha) fz.symm, ?_⟩
      intro t
      have h := zero H init (eventuallyEq_of_mem (isOpen_ball.mem_nhds ha) vz) t
      exact EventuallyEq.trans (.of_eq (by ext z; simp [Pick.op, zero_pow hm.ne'])) h.symm
  · refine ⟨Branches.zeros (ball c r) v, ((Branches.certificate hr _ hv).2 vz).2, ?_⟩
    intro a b ha p out F H init
    exact lift H (fun t => .inr (nonzero H init ha out t)) (hf.analyticOnNhd isOpen_ball _ ha)
      ((eventuallyEq_of_mem (isOpen_ball.mem_nhds ha) e).trans init.symm)

theorem certificate (hr : 0 < r) (hu : Formula N (ball c r) s u) :
    ∃ A, Avoids N (ball c r) s u A := by
  induction N with
  | zero =>
    exact ⟨∅, countable_empty, fun _ _ _ p _ =>
      ⟨fun _ _ => 0, good_iff.mp fun _ hi => (Nat.not_lt_zero _ hi).elim⟩⟩
  | succ i ih =>
    have prev : Formula i (ball c r) s u := fun j hj => hu j (Nat.lt_succ_of_lt hj)
    obtain ⟨A, count, cont⟩ := ih prev
    obtain ⟨di, eq⟩ := hu i (Nat.lt_succ_self _)
    cases hi : s i with
    | direct d =>
      rw [hi] at eq
      obtain ⟨B, cb, nb⟩ := direct_obstacle d hr prev (eq _ (mem_ball_self hr)).1
      refine ⟨A ∪ B, count.union cb, ?_⟩
      intro a b ha p out
      obtain ⟨U, hU⟩ := cont ha p (fun t h => out t (.inl h))
      have H := good_iff.mpr hU
      obtain ⟨G, hg, init, ok⟩ := direct d H (f := u i)
        (eventuallyEq_of_mem (isOpen_ball.mem_nhds ha) (fun z hz => (eq z hz).2))
        (nb ha p (fun t h => out t (.inr h)) U H)
      obtain ⟨V, hV⟩ := add_step H hg init (by rw [hi]; exact ok)
      exact ⟨V, good_iff.mp hV⟩
    | pick k j =>
      rw [hi] at eq
      obtain ⟨B, cb, lift'⟩ := pick_obstacle k hr (prev _ j.isLt).1 di (fun z hz => eq z hz)
      refine ⟨A ∪ B, count.union cb, ?_⟩
      intro a b ha p out
      obtain ⟨U, hU⟩ := cont ha p (fun t h => out t (.inl h))
      obtain ⟨G, hg, init, ok⟩ := lift' ha p (fun t h => out t (.inr h)) (U j)
        (hU.1 _ j.isLt).1 (hU.1 _ j.isLt).2
      obtain ⟨V, hV⟩ := add_step (good_iff.mpr hU) hg init (by rw [hi]; exact ok)
      exact ⟨V, good_iff.mp hV⟩

end Arche.Lessons.Astra.FldFormulas1.Continue
