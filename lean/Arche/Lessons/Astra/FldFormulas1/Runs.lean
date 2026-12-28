import Arche.Lessons.Astra.FldFormulas1.Thin

/-! Countably many holomorphic charts for all numerical choices outside a thin set. -/

noncomputable section
namespace Arche.Lessons.Astra.FldFormulas1.Runs
open Set Filter Metric
open scoped Topology unitInterval
open Arche.Lessons.Astra.FldFormulas1.Shared

open Thin
open Arche.Lessons.SeveralComplex.Cauchy (analytic_iff)
open MeasureTheory

variable {n i N : ℕ} {a b : Coeff n} {U : Set (Coeff n)} {f g : MapN n}
    {s : Rules n} {u : ℕ → MapN n} {r : ℝ}

lemma analytic (o : IsOpen U) (d : DifferentiableOn ℂ f U) : AnalyticOnNhd ℂ f U := by
  refine (analytic_iff o).mp ⟨d.continuousOn, fun a ha j => ?_⟩
  have du : DifferentiableAt ℂ (fun t => Function.update a j t) (a j) := by
    refine differentiableAt_pi.mpr fun k => ?_
    by_cases h : k = j
    · subst k
      simp only [Function.update_self]
      exact differentiableAt_id
    · simp only [Function.update_of_ne h]
      exact differentiableAt_const _
  exact (d.differentiableAt (o.mem_nhds (by simpa using ha :
    Function.update a j (a j) ∈ U))).comp _ du

lemma proj (j : Fin n) (z : Coeff n) : AnalyticAt ℂ (fun v : Coeff n => v j) z :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).analyticAt z

/-! Step 1. The radial integral of dh/h. The segment integral theorem for closed
one-forms gives its derivative directly. The symmetry comes from the Hessian
of h and the product dh(x) dh(y). -/
def form (f : MapN n) (z : Coeff n) : Coeff n →L[ℂ] ℂ :=
  (f z)⁻¹ • fderiv ℂ f z

lemma symmetric (df : AnalyticAt ℂ f a) (ne : f a ≠ 0) :
    ∀ x y, fderiv ℝ (form f) a x y = fderiv ℝ (form f) a y x := by
  have dv := ((hasDerivAt_inv ne).comp_hasFDerivAt a df.differentiableAt.hasFDerivAt).smul
    df.fderiv.differentiableAt.hasFDerivAt
  have eq := (dv.restrictScalars ℝ).fderiv
  intro x y
  unfold form
  change fderiv ℝ ((fun z => (f z)⁻¹) • fderiv ℂ f) a x y =
    fderiv ℝ ((fun z => (f z)⁻¹) • fderiv ℂ f) a y x
  rw [show fderiv ℝ ((fun z => (f z)⁻¹) • fderiv ℂ f) a = _ from eq]
  have sym := df.contDiffAt.isSymmSndFDerivAt_of_omega x y
  simp [sym]
  ring

lemma logarithm (hr : 0 < r) (df : AnalyticOnNhd ℂ f (ball b r))
    (nz : ∀ z ∈ ball b r, f z ≠ 0) :
    ∃ g : MapN n, AnalyticOnNhd ℂ g (ball b r) ∧ ∀ z ∈ ball b r, Complex.exp (g z) = f z := by
  have hb : b ∈ ball b r := mem_ball_self hr
  let G (z : Coeff n) := Complex.log (f b) + curveIntegral (form f) (Path.segment b z)
  have dω (a : Coeff n) (ha : a ∈ ball b r) :
      HasFDerivWithinAt (form f) (fderiv ℝ (form f) a) (ball b r) a := by
    have d : DifferentiableAt ℂ (form f) a :=
      ((df a ha).inv (nz a ha)).differentiableAt.smul (df a ha).fderiv.differentiableAt
    exact (d.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  have dg (a) (ha : a ∈ ball b r) : HasFDerivAt G (form f a) a :=
    ((convex_ball b r).hasFDerivWithinAt_curveIntegral_segment_of_hasFDerivWithinAt_symmetric
      dω (fun w hw x _ y _ => symmetric (df w hw) (nz w hw) x y) hb ha).hasFDerivAt
        (isOpen_ball.mem_nhds ha) |>.const_add _
  let k := fun z => f z * Complex.exp (-G z)
  have dk (a) (ha : a ∈ ball b r) : HasFDerivAt k (0 : Coeff n →L[ℂ] ℂ) a := by
    have d := (df a ha).differentiableAt.hasFDerivAt.mul (dg a ha).neg.cexp
    convert d using 1
    ext x
    simp [form]
    field_simp [nz a ha]
    ring
  have fixed (z) (hz : z ∈ ball b r) : k z = k b :=
    isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball b r).isPreconnected
      (fun a ha => (dk a ha).differentiableAt.differentiableWithinAt)
      (fun {a} ha => (dk a ha).fderiv) hz hb
  refine ⟨G, analytic isOpen_ball (fun z hz => (dg z hz).differentiableAt.differentiableWithinAt),
    fun z hz => ?_⟩
  have h := fixed z hz
  have g0 : G b = Complex.log (f b) := by simp [G, curveIntegral_segment]
  unfold k at h
  rw [g0, Complex.exp_neg, Complex.exp_neg, Complex.exp_log (nz b hb),
    mul_inv_cancel₀ (nz b hb), ← div_eq_mul_inv, div_eq_iff (Complex.exp_ne_zero _), one_mul] at h
  exact h.symm

/-! Step 2. First solve a single instruction on sufficiently small balls. -/
structure Region (n : ℕ) where
  center : Coeff n
  radius : ℝ
  pos : 0 < radius

def Region.set (B : Region n) := ball B.center B.radius

lemma Region.mem (B : Region n) : B.center ∈ B.set := mem_ball_self B.pos

variable {B : Region n} {R : Coeff n → ℂ → Prop}

def Solutions (B : Region n) (R : Coeff n → ℂ → Prop) : Prop :=
  ∃ V : Set (MapN n), V.Countable ∧
    (∀ v ∈ V, AnalyticOnNhd ℂ v B.set ∧ ∀ z ∈ B.set, R z (v z)) ∧
    ∀ z ∈ B.set, ∀ w, R z w → ∃ v ∈ V, v z = w

lemma direct (df : AnalyticOnNhd ℂ f B.set)
    (e : ∀ a ∈ B.set, ∀ w, R a w ↔ w = f a) : Solutions B R :=
  ⟨{f}, countable_singleton _, by
    rintro _ rfl
    exact ⟨df, fun z hz => (e z hz _).mpr rfl⟩,
    fun z hz w h => ⟨f, rfl, ((e z hz w).mp h).symm⟩⟩

lemma none (h : ∀ a ∈ B.set, ∀ w, ¬ R a w) : Solutions B R :=
  ⟨∅, countable_empty, fun _ e => e.elim, fun z hz w e => (h z hz w e).elim⟩

lemma logs (df : AnalyticOnNhd ℂ f B.set) (nz : ∀ a ∈ B.set, f a ≠ 0) :
    Solutions B (fun a w => Complex.exp w = f a) := by
  obtain ⟨g, dg, eq⟩ := logarithm B.pos df nz
  let v (k : ℤ) := fun z => g z + (k : ℂ) * (2 * Real.pi * Complex.I)
  refine ⟨range v, countable_range _, ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact ⟨fun z hz => (dg z hz).add analyticAt_const, fun z hz =>
      (Complex.exp_eq_exp_iff_exists_int.mpr ⟨k, rfl⟩).trans (eq z hz)⟩
  · intro z hz w hw
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (hw.trans (eq z hz).symm)
    exact ⟨v k, mem_range_self k, hk.symm⟩

lemma roots (df : AnalyticOnNhd ℂ f B.set) (nz : ∀ a ∈ B.set, f a ≠ 0)
    (m : ℕ) (hm : 0 < m) : Solutions B (fun a w => w^m = f a) := by
  have nm : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  obtain ⟨V, ct, hv, all⟩ := logs df nz
  let v (g : MapN n) := fun z => Complex.exp (g z / m)
  refine ⟨v '' V, ct.image _, ?_, ?_⟩
  · rintro _ ⟨g, hg, rfl⟩
    refine ⟨fun z hz => (((hv g hg).1 z hz).div analyticAt_const nm).cexp, ?_⟩
    intro z hz
    dsimp only [v]
    rw [← Complex.exp_natCast_mul, mul_div_cancel₀ _ nm, (hv g hg).2 z hz]
  · intro z hz w hw
    have ne : w ≠ 0 := fun h => nz z hz (hw.symm.trans (by rw [h, zero_pow hm.ne']))
    obtain ⟨g, hg, e⟩ := all z hz ((m : ℂ) * Complex.log w)
      (by simp only [Complex.exp_natCast_mul, Complex.exp_log ne, hw])
    exact ⟨v g, mem_image_of_mem v hg, by simp only [v, e, mul_div_cancel_left₀ _ nm,
      Complex.exp_log ne]⟩

def Locally (B : Region n) (R : Coeff n → ℂ → Prop) :=
  ∃ T : Set (Coeff n), IsThin T ∧ ∀ z ∈ B.set, z ∉ T →
    ∃ C : Region n, z ∈ C.set ∧ C.set ⊆ B.set ∧ Solutions C R

lemma thin_empty : IsThin (∅ : Set (Coeff n)) := ⟨∅, countable_empty, fun _ e => e.elim⟩

lemma ready (h : Solutions B R) : Locally B R :=
  ⟨∅, thin_empty, fun _ hz _ => ⟨B, hz, Subset.rfl, h⟩⟩

lemma discard (df : AnalyticOnNhd ℂ f B.set)
    (zero : EqOn f 0 B.set → Solutions B R)
    (nz : ∀ C : Region n, C.set ⊆ B.set → (∀ a ∈ C.set, f a ≠ 0) → Solutions C R) :
    Locally B R := by
  by_cases e : EqOn f 0 B.set
  · exact ready (zero e)
  let p : Patch n := ⟨B.center, B.radius, B.pos, f, (analytic_iff isOpen_ball).mpr df, e⟩
  refine ⟨p.zeros, ⟨{p}, countable_singleton _, fun z hz => ⟨p, rfl, hz⟩⟩, ?_⟩
  intro z hz out
  have ne : f z ≠ 0 := fun h => out ⟨hz, h⟩
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.mp
    ((eventually_mem_set.mpr (isOpen_ball.mem_nhds hz)).and ((df z hz).continuousAt.eventually_ne ne))
  let C : Region n := ⟨z, r, hr⟩
  have sub : C.set ⊆ B.set := fun a ha => (h a ha).1
  exact ⟨C, C.mem, sub, nz C sub (fun a ha => (h a ha).2)⟩

def atPoint (u : ℕ → MapN n) (z : Coeff n) (i : ℕ) := u i z

lemma rule (d : Rule n i) (du : ∀ j < i, AnalyticOnNhd ℂ (u j) B.set) :
    Locally B (fun a w => d.Holds a (atPoint u a) w) := by
  cases d with
  | const c => exact ready (direct (f := fun _ => c) (fun _ _ => analyticAt_const)
      (fun _ _ _ => .rfl))
  | letter j => exact ready (direct (fun z _ => proj j z) (fun _ _ _ => .rfl))
  | add j k => exact ready (direct (fun z hz => (du j j.isLt z hz).add (du k k.isLt z hz))
      (fun _ _ _ => .rfl))
  | sub j k => exact ready (direct (fun z hz => (du j j.isLt z hz).sub (du k k.isLt z hz))
      (fun _ _ _ => .rfl))
  | mul j k => exact ready (direct (fun z hz => (du j j.isLt z hz).mul (du k k.isLt z hz))
      (fun _ _ _ => .rfl))
  | entire φ hol j => exact ready (direct (fun z hz =>
      (hol.analyticAt _).comp (du j j.isLt z hz)) (fun _ _ _ => .rfl))
  | div j k =>
    refine discard (du k k.isLt) (fun e => none fun _ hz _ hw => hw.1 (e hz)) ?_
    exact fun _ sub nz => direct (fun z hz => (du j j.isLt z (sub hz)).div
      (du k k.isLt z (sub hz)) (nz z hz)) (fun z hz _ => and_iff_right (nz z hz))
  | root m hm j =>
    refine discard (du j j.isLt) ?_ (fun _ sub nz => roots ((du j j.isLt).mono sub) nz m hm)
    intro e
    refine direct (f := 0) (fun _ _ => analyticAt_const) ?_
    intro z hz w
    change w^m = u j z ↔ w = 0
    rw [show u j z = 0 from e hz, pow_eq_zero_iff hm.ne']
  | log j =>
    refine discard (du j j.isLt) ?_ (fun _ sub nz => logs ((du j j.isLt).mono sub) nz)
    exact fun e => none (fun _ hz w hw => Complex.exp_ne_zero w (hw.trans (e hz)))

lemma holds_congr (d : Rule n i) {x y : ℕ → ℂ} {w : ℂ} (e : ∀ j < i, x j = y j) :
    d.Holds a x w ↔ d.Holds a y w := by
  cases d <;> simp only [Rule.Holds, e, Fin.isLt]

/-- A ball with an analytic realization of the entire prefix, preserving shared
intermediate choices. -/
structure Chart (s : Rules n) (N : ℕ) where
  B : Region n
  u : ℕ → MapN n
  hol : ∀ j < N, AnalyticOnNhd ℂ (u j) B.set
  run : ∀ a ∈ B.set, Run N s a (atPoint u a)

def Matches (p : Chart s N) (a : Coeff n) (x : ℕ → ℂ) :=
  a ∈ p.B.set ∧ ∀ j < N, p.u j a = x j

def append (p : Chart s N) (sub : B.set ⊆ p.B.set) (df : AnalyticOnNhd ℂ f B.set)
    (ok : ∀ z ∈ B.set, (s N).Holds z (atPoint p.u z) (f z)) : Chart s (N+1) where
  B := B
  u := Function.update p.u N f
  hol := by
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with lt | rfl
    · rw [Function.update_of_ne lt.ne]
      exact (p.hol j lt).mono sub
    · rw [Function.update_self]
      exact df
  run := by
    intro z hz j hj
    have old (k : ℕ) (hk : k < N) : atPoint (Function.update p.u N f) z k =
        atPoint p.u z k := by simp only [atPoint, Function.update_of_ne hk.ne]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with lt | rfl
    · rw [old j lt]
      exact (holds_congr _ (fun k hk => old k (hk.trans lt))).mpr (p.run z (sub hz) j lt)
    · rw [holds_congr _ old]
      simpa only [atPoint, Function.update_self] using ok z hz

lemma extend (p : Chart s N) :
    ∃ T : Set (Coeff n), IsThin T ∧ ∃ Q : Set (Chart s (N+1)), Q.Countable ∧
      ∀ a ∉ T, ∀ x, Run (N+1) s a x → Matches p a x → ∃ q ∈ Q, Matches q a x := by
  obtain ⟨T, thin, step⟩ := rule (s N) p.hol
  let W := p.B.set \ T
  choose C mem sub sol using fun z : W => step z.val z.property.1 z.property.2
  obtain ⟨S, ct, cov⟩ := TopologicalSpace.isOpen_iUnion_countable (fun z : W => (C z).set)
    (fun _ => isOpen_ball)
  choose V cv hv all using sol
  let q (z : W) (v : V z) := append p (sub z) (hv z _ v.property).1 (hv z _ v.property).2
  have count (z : W) : (range (q z)).Countable := by
    have : Countable (V z) := (cv z).to_subtype
    exact countable_range _
  refine ⟨T, thin, ⋃ z ∈ S, range (q z), ct.biUnion (fun z _ => count z), ?_⟩
  intro a ha x hx matchp
  have incl : a ∈ ⋃ z ∈ S, (C z).set := by
    rw [cov]
    exact mem_iUnion.mpr ⟨⟨a, matchp.1, ha⟩, mem _⟩
  obtain ⟨z, hz, az⟩ := mem_iUnion₂.mp incl
  have ok : (s N).Holds a (atPoint p.u a) (x N) :=
    (holds_congr _ matchp.2).mpr (hx N (Nat.lt_succ_self N))
  obtain ⟨v, h, e⟩ := all z a az (x N) ok
  refine ⟨q z ⟨v, h⟩, mem_iUnion₂.mpr ⟨z, hz, mem_range_self _⟩, az, fun j hj => ?_⟩
  change Function.update p.u N v j a = x j
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with lt | rfl
  · rw [Function.update_of_ne lt.ne, matchp.2 _ lt]
  · rwa [Function.update_self]

lemma thin_union {T V : Set (Coeff n)} (h : IsThin T) (k : IsThin V) : IsThin (T ∪ V) := by
  obtain ⟨P, cp, hp⟩ := h
  obtain ⟨Q, cq, hq⟩ := k
  refine ⟨P ∪ Q, cp.union cq, ?_⟩
  rintro z (h | h)
  · obtain ⟨p, m, e⟩ := hp z h
    exact ⟨p, .inl m, e⟩
  · obtain ⟨q, m, e⟩ := hq z h
    exact ⟨q, .inr m, e⟩

theorem charts (s : Rules n) (N : ℕ) :
    ∃ T : Set (Coeff n), IsThin T ∧ ∃ P : Set (Chart s N), P.Countable ∧
      ∀ a ∉ T, ∀ x, Run N s a x → ∃ p ∈ P, Matches p a x := by
  induction N with
  | zero =>
    let p (k : ℕ) : Chart s 0 :=
      ⟨⟨0, k+1, by positivity⟩, 0, fun _ hj => False.elim (Nat.not_lt_zero _ hj),
        fun _ _ _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
    refine ⟨∅, thin_empty, range p, countable_range _, fun a _ _ _ => ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_gt ‖a‖
    exact ⟨p k, mem_range_self k, mem_ball_zero_iff.mpr (show ‖a‖ < (k : ℝ)+1 by linarith),
      fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ N ih =>
    obtain ⟨T, thin, P, ct, h⟩ := ih
    have : Countable P := ct.to_subtype
    choose V tv Q cq cover using fun p : P => extend p.val
    refine ⟨T ∪ ⋃ p, V p, thin_union thin (thin_iUnion tv), ⋃ p, Q p,
      countable_iUnion cq, ?_⟩
    intro a ha x hx
    obtain ⟨p, hp, m⟩ := h a (fun e => ha (.inl e)) x
      (fun j hj => hx j (Nat.lt_succ_of_lt hj))
    obtain ⟨q, hq, mq⟩ := cover ⟨p, hp⟩ a (fun e => ha (.inr (mem_iUnion.mpr ⟨_, e⟩))) x hx m
    exact ⟨q, mem_iUnion.mpr ⟨_, hq⟩, mq⟩

end Arche.Lessons.Astra.FldFormulas1.Runs
