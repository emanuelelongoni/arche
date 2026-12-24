import Mathlib
import Arche.Lessons.SeveralComplex.ZeroSums

/-! Steps 1 and 2 of the proof are in ZeroSums.lean. -/

namespace Arche.Lessons.SeveralComplex.Preparation
noncomputable section
open Set Metric Filter Topology Polynomial Function
open scoped Real
open Arche.Lessons.SeveralComplex.Cauchy
open Arche.Lessons.SeveralComplex.DiscZeros
open Arche.Lessons.SeveralComplex.ZeroSums

variable {n m : ℕ} {F : Point n × ℂ → ℂ} {ρ δ : ℝ}

/-! ### Step 3 -/

/-- The quotient as an integral. -/
def factor (F : Point n × ℂ → ℂ) (ρ : ℝ) (p : Point n × ℂ) : ℂ := 1 / (2 * π * Complex.I) *
  ∮ η in C(0, ρ), F (p.1, η) / ((P (at' F p.1) ρ).eval η * (η - p.2))

lemma P_ne (d : Disc F ρ δ m) {z : Point n} (hz : ‖z‖ < δ) {w : ℂ} (hw : ‖w‖ = ρ) :
    (P (at' F z) ρ).eval w ≠ 0 := fun h =>
  d.circle z hz w hw ((d.good hz).mem.mp (root h)).2

theorem factor_an (d : Disc F ρ δ m) {z : Point n} (hz : ‖z‖ < δ) {w : ℂ} (hw : ‖w‖ < ρ) :
    AnalyticAt ℂ (factor F ρ) (z, w) := by
  refine analyticAt_const.mul (TauCeti.analyticAt_circleIntegral (f := fun q : (Point n × ℂ) × ℂ =>
    F (q.1.1, q.2) / ((P (at' F q.1.1) ρ).eval q.2 * (q.2 - q.1.2))) fun η hη => ?_)
  have hη : ‖η‖ = ρ := by simpa [abs_of_pos d.rho] using hη
  have pr : AnalyticAt ℂ (fun q : (Point n × ℂ) × ℂ => (q.1.1, q.2)) ((z, w), η) :=
    (analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd
  have h1 : AnalyticAt ℂ (fun q : (Point n × ℂ) × ℂ => F (q.1.1, q.2)) ((z, w), η) :=
    AnalyticAt.comp (g := F) (f := fun q : (Point n × ℂ) × ℂ => (q.1.1, q.2))
      (x := ((z, w), η)) (d.an z hz η hη.le) pr
  have h2 : AnalyticAt ℂ (fun q : (Point n × ℂ) × ℂ => (P (at' F q.1.1) ρ).eval q.2)
      ((z, w), η) :=
    AnalyticAt.comp (g := fun p : Point n × ℂ => (P (at' F p.1) ρ).eval p.2)
      (f := fun q : (Point n × ℂ) × ℂ => (q.1.1, q.2)) (x := ((z, w), η)) (d.P_an hz η) pr
  have h3 : AnalyticAt ℂ (fun q : (Point n × ℂ) × ℂ => q.2 - q.1.2) ((z, w), η) :=
    analyticAt_snd.sub (analyticAt_snd.comp analyticAt_fst)
  refine h1.div (h2.mul h3) ?_
  refine mul_ne_zero (P_ne d hz hη) (sub_ne_zero.mpr ?_)
  intro h
  have h : η = w := h
  exact hw.ne (h ▸ hη)

/-- ana.several-complex.preparation.proof, step 3: f = uP, and u has no zeros. -/
theorem factor_eq (d : Disc F ρ δ m) {z : Point n} (hz : ‖z‖ < δ) {w : ℂ} (hw : ‖w‖ < ρ) :
    factor F ρ (z, w) ≠ 0 ∧ F (z, w) = factor F ρ (z, w) * (P (at' F z) ρ).eval w := by
  obtain ⟨G, aG, hG⟩ := (d.good hz).quotient
  have e : factor F ρ (z, w) = G w := by
    have c := DifferentiableOn.circleIntegral_sub_inv_smul (c := 0) (R := ρ) (w := w) (f := G)
      (fun x hx => (aG x hx).differentiableAt.differentiableWithinAt) (by simpa using hw)
    have i : (∮ η in C(0, ρ), F (z, η) / ((P (at' F z) ρ).eval η * (η - w))) =
        ∮ η in C(0, ρ), (η - w)⁻¹ • G η := by
      refine circleIntegral.integral_congr d.rho.le fun η hη => ?_
      have h1 := (hG η (sphere_subset_closedBall hη)).2
      have h2 := P_ne d hz (w := η) (by simpa using hη)
      have h1 : F (z, η) = (P (at' F z) ρ).eval η * G η := h1
      simp only [h1, smul_eq_mul]
      rw [mul_div_mul_left _ _ h2, div_eq_inv_mul]
    have hpi : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    rw [factor, i, c, smul_eq_mul, ← mul_assoc, one_div, inv_mul_cancel₀ hpi, one_mul]
  have h := hG w (by simpa using hw.le)
  rw [e]
  exact ⟨h.1, h.2.trans (mul_comm _ _)⟩

/-! ### Step 4 -/

/-- All zeros of a polynomial with small coefficients are small. -/
lemma small_roots {a : Fin m → ℂ} {ε : ℝ} (hε : 0 < ε)
    (ha : ∑ j : Fin m, ‖a j‖ * (ε⁻¹) ^ ((j : ℕ) + 1) < 1) {w : ℂ} (hw : (weier a).eval w = 0) :
    ‖w‖ < ε := by
  by_contra! h
  have w0 : 0 < ‖w‖ := hε.trans_le h
  rw [weier_eval, add_eq_zero_iff_eq_neg] at hw
  have : ‖w‖ ^ m ≤ ‖w‖ ^ m * ∑ j : Fin m, ‖a j‖ * (ε⁻¹) ^ ((j : ℕ) + 1) := by
    calc ‖w‖ ^ m = ‖∑ j : Fin m, a j * w ^ (m - 1 - (j : ℕ))‖ := by rw [← norm_pow, hw, norm_neg]
      _ ≤ ∑ j : Fin m, ‖a j * w ^ (m - 1 - (j : ℕ))‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin m, ‖w‖ ^ m * (‖a j‖ * (ε⁻¹) ^ ((j : ℕ) + 1)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have e : ‖w‖ ^ m = ‖w‖ ^ (m - 1 - (j : ℕ)) * ‖w‖ ^ ((j : ℕ) + 1) := by
            rw [← pow_add]; congr 1; omega
          have one : 1 ≤ ‖w‖ ^ ((j : ℕ) + 1) * (ε⁻¹) ^ ((j : ℕ) + 1) := by
            rw [← mul_pow]
            exact one_le_pow₀ (by rwa [← div_eq_mul_inv, one_le_div hε])
          rw [norm_mul, norm_pow, e]
          have nn : 0 ≤ ‖a j‖ * ‖w‖ ^ (m - 1 - (j : ℕ)) := by positivity
          nlinarith [mul_le_mul_of_nonneg_left one nn]
      _ = _ := by rw [Finset.mul_sum]
  have p : 0 < ‖w‖ ^ m := pow_pos w0 m
  nlinarith

/-- The point (z',w). -/
def pt (z : Point n) (w : ℂ) : Point (n + 1) := Fin.snoc z w

lemma pt_an (p : Point n × ℂ) : AnalyticAt ℂ (fun p : Point n × ℂ => pt p.1 p.2) p := by
  refine AnalyticAt.pi fun i => ?_
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simpa [pt] using analyticAt_snd
  · have h : AnalyticAt ℂ (fun p : Point n × ℂ => p.1 i) p :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).comp
        (ContinuousLinearMap.fst ℂ (Point n) ℂ)).analyticAt p
    refine h.congr (.of_forall fun p => ?_)
    simp [pt]

lemma pt_mem {r : ℝ} (hr : 0 < r) {z : Point n} {w : ℂ} :
    pt z w ∈ openPoly 0 r ↔ ‖z‖ < r ∧ ‖w‖ < r := by
  rw [pi_norm_lt_iff hr]
  simp [openPoly, pt, Fin.forall_fin_succ']

lemma pt_split (x : Point (n + 1)) : pt (Fin.init x) (x (Fin.last n)) = x := Fin.snoc_init_self x

lemma openPoly_open {N : ℕ} (r : ℝ) : IsOpen (openPoly (0 : Point N) r) := by
  have : openPoly (0 : Point N) r = ⋂ j, {x | dist (x j) 0 < r} := by ext; simp [openPoly]
  rw [this]
  exact isOpen_iInter_of_finite fun j => isOpen_lt (by fun_prop) continuous_const

/-- The representation f = u·(wᵐ + a₁(z')wᵐ⁻¹ + ⋯ + aₘ(z')) for |zⱼ| < r. Here a j is a_{j+1}. -/
structure Factors (f : Point (n + 1) → ℂ) (r : ℝ) (a : Fin m → Point n → ℂ)
    (u : Point (n + 1) → ℂ) : Prop where
  pos : 0 < r
  hola : ∀ j, holomorphic (openPoly 0 r) (a j)
  zero : ∀ j, a j 0 = 0
  holu : holomorphic (openPoly 0 r) u
  ne : ∀ x ∈ openPoly 0 r, u x ≠ 0
  eq : ∀ z w, pt z w ∈ openPoly 0 r →
    f (pt z w) = u (pt z w) * (w ^ m + ∑ j : Fin m, a j z * w ^ (m - 1 - (j : ℕ)))

variable {f : Point (n + 1) → ℂ}

/-- The function f in the variables (z',w). -/
abbrev pull (f : Point (n + 1) → ℂ) : Point n × ℂ → ℂ := fun p => f (pt p.1 p.2)

/-- In any representation the polynomial is P: its zeros for small z' are small. -/
theorem polynomial (d : Disc (pull f) ρ δ m) {s : ℝ} {b : Fin m → Point n → ℂ}
    {v : Point (n + 1) → ℂ} (h : Factors f s b v) :
    ∀ᶠ z in 𝓝 0, weier (fun j => b j z) = P (at' (pull f) z) ρ := by
  let ε := min ρ s
  have hε : 0 < ε := lt_min d.rho h.pos
  have small : ∀ᶠ z in 𝓝 (0 : Point n), ∑ j : Fin m, ‖b j z‖ * (ε⁻¹) ^ ((j : ℕ) + 1) < 1 := by
    have c : ContinuousAt (fun z => ∑ j : Fin m, ‖b j z‖ * (ε⁻¹) ^ ((j : ℕ) + 1)) 0 :=
      tendsto_finsetSum _ fun j _ => (((h.hola j).1.continuousAt
        ((openPoly_open s).mem_nhds (by simp [openPoly, h.pos]))).norm).mul_const _
    exact c.eventually_lt continuousAt_const (by simp [h.zero])
  filter_upwards [small, ball_mem_nhds 0 (lt_min d.del h.pos)] with z hz hz'
  have hz' : ‖z‖ < δ ∧ ‖z‖ < s := by simpa using hz'
  refine (d.good hz'.1).identify (weier_monic _) ((weier_degree _).trans (d.card hz'.1).symm)
    fun w hw => ?_
  have hw := lt_min_iff.mp (small_roots hε hz hw)
  have near : ∀ᶠ y : ℂ in 𝓝 w, ‖y‖ < s :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const hw.2
  have m0 : pt z w ∈ openPoly 0 s := (pt_mem h.pos).mpr ⟨hz'.2, hw.2⟩
  refine ⟨by simpa using hw.1.le, fun y => v (pt z y), ?_, h.ne _ m0, ?_⟩
  · exact slice_an (F := pull v) (AnalyticAt.comp (g := v)
      ((analytic_iff (openPoly_open s)).mp h.holu _ m0) (pt_an (z, w)))
  · filter_upwards [near] with y hy
    rw [weier_eval, mul_comm]
    exact h.eq z y ((pt_mem h.pos).mpr ⟨hz'.2, hy⟩)

/-- ana.several-complex.preparation.proof, step 4. -/
theorem unique (d : Disc (pull f) ρ δ m) {r s : ℝ} {a b : Fin m → Point n → ℂ}
    {u v : Point (n + 1) → ℂ} (h : Factors f r a u) (h' : Factors f s b v) :
    (∀ j, ∀ᶠ z in 𝓝 0, a j z = b j z) ∧ ∀ᶠ x in 𝓝 0, u x = v x := by
  have same : ∀ᶠ z in 𝓝 0, weier (fun j => a j z) = weier fun j => b j z := by
    filter_upwards [polynomial d h, polynomial d h'] with z h1 h2 using h1.trans h2.symm
  refine ⟨fun j => same.mono fun z hz => ?_, ?_⟩
  · rw [← weier_coeff (fun j => a j z) j, hz, weier_coeff]
  obtain ⟨t, ht, ball_t⟩ := Metric.eventually_nhds_iff_ball.mp same
  let q := min t (min r s)
  have hq : 0 < q := lt_min ht (lt_min h.pos h'.pos)
  filter_upwards [(openPoly_open q).mem_nhds (by simp [openPoly, hq] : (0 : Point (n+1)) ∈ _)]
    with x hx
  rw [← pt_split x] at hx ⊢
  generalize Fin.init x = z at hx ⊢
  generalize x (Fin.last n) = w at hx ⊢
  obtain ⟨hz, hw⟩ := (pt_mem hq).mp hx
  have rs {y : ℝ} (hy : y < q) : y < t ∧ y < r ∧ y < s := by
    simpa [q, lt_min_iff] using hy
  have near : ∀ᶠ y : ℂ in 𝓝 w, ‖y‖ < q :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const hw
  -- the two factors agree where the polynomial is not 0, and they are continuous
  have ev : ∀ᶠ y in 𝓝[≠] w, u (pt z y) = v (pt z y) := by
    filter_upwards [poly_ne (weier_monic fun j => a j z).ne_zero w, nhdsWithin_le_nhds near]
      with y hy hy'
    have e1 := h.eq z y ((pt_mem h.pos).mpr ⟨(rs hz).2.1, (rs hy').2.1⟩)
    have e2 := h'.eq z y ((pt_mem h'.pos).mpr ⟨(rs hz).2.2, (rs hy').2.2⟩)
    rw [← weier_eval] at e1 e2
    rw [← ball_t z (by simpa using (rs hz).1)] at e2
    exact mul_right_cancel₀ hy (e1.symm.trans e2)
  have cp : ContinuousAt (fun y => pt z y) w :=
    ((pt_an (z, w)).continuousAt.comp (f := fun y : ℂ => (z, y)) (by fun_prop))
  have cu := (h.holu.1.continuousAt ((openPoly_open r).mem_nhds
    ((pt_mem h.pos).mpr ⟨(rs hz).2.1, (rs hw).2.1⟩))).comp cp
  have cv := (h'.holu.1.continuousAt ((openPoly_open s).mem_nhds
    ((pt_mem h'.pos).mpr ⟨(rs hz).2.2, (rs hw).2.2⟩))).comp cp
  exact tendsto_nhds_unique_of_eventuallyEq (cu.tendsto.mono_left nhdsWithin_le_nhds)
    (cv.tendsto.mono_left nhdsWithin_le_nhds) ev

/-- ana.several-complex.preparation.proof (Weierstrass): if w ↦ f(0,w) has a zero of the finite
order m at 0, then near 0 the function f is a holomorphic function without zeros times a polynomial in w of
degree m; both factors are unique near 0. The variables are (z',w) in ℂⁿ × ℂ; the case m = 0
is not excluded. -/
theorem preparation {n m : ℕ} {U : Set (Point (n + 1))} (ho : IsOpen U)
    (h0 : 0 ∈ U) {f : Point (n + 1) → ℂ} (hf : holomorphic U f)
    (order : analyticOrderAt (fun w : ℂ => f (Fin.snoc (0 : Point n) w)) 0 = m) :
    (∃ (r : ℝ) (a : Fin m → Point n → ℂ) (u : Point (n + 1) → ℂ),
      openPoly 0 r ⊆ U ∧ Factors f r a u) ∧
    ∀ (r s : ℝ) (a b : Fin m → Point n → ℂ) (u v : Point (n + 1) → ℂ),
      Factors f r a u → Factors f s b v →
      (∀ j, ∀ᶠ z in 𝓝 0, a j z = b j z) ∧ ∀ᶠ x in 𝓝 0, u x = v x := by
  have p0 : pt (0 : Point n) 0 = 0 := by
    funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [pt]
  have aF : AnalyticAt ℂ (pull f) (0, 0) := by
    refine AnalyticAt.comp (g := f) ?_ (pt_an (0, 0))
    rw [p0]; exact (analytic_iff ho).mp hf 0 h0
  obtain ⟨ρ, δ, d⟩ := isolatingCircle aF (m := m) order
  refine ⟨?_, fun r s a b u v h h' => unique d h h'⟩
  obtain ⟨t, ht, sub⟩ := polyNhds ho h0
  let r := min t (min δ ρ)
  have hr : 0 < r := lt_min ht (lt_min d.del d.rho)
  have rs {y : ℝ} (hy : y < r) : y < δ ∧ y < ρ := by
    have := (lt_min_iff.mp hy).2; exact lt_min_iff.mp this
  have ps (x : Point (n + 1)) (hx : x ∈ openPoly 0 r) :
      ‖Fin.init (α := fun _ => ℂ) x‖ < δ ∧ ‖x (Fin.last n)‖ < ρ := by
    rw [← pt_split x, pt_mem hr] at hx
    exact ⟨(rs hx.1).1, (rs hx.2).2⟩
  have an_split (x : Point (n + 1)) : AnalyticAt ℂ (fun x : Point (n + 1) =>
      ((Fin.init x : Point n), x (Fin.last n))) x :=
    (AnalyticAt.pi fun i : Fin n => (ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : Fin (n + 1) => ℂ) i.castSucc).analyticAt x).prod
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ)
        (Fin.last n)).analyticAt x)
  refine ⟨r, coefficient (pull f) ρ m, fun x => factor (pull f) ρ (Fin.init x, x (Fin.last n)),
    fun x hx => sub fun j => ((hx j).trans_le (min_le_left _ _)).le, hr, fun j => ?_,
    d.coefficient_zero, ?_, fun x hx => (factor_eq d (ps x hx).1 (ps x hx).2).1, ?_⟩
  · refine (analytic_iff (openPoly_open r)).mpr fun z hz => d.coefficient_an j z ?_
    have : ‖z‖ < r := (pi_norm_lt_iff hr).mpr fun i => by simpa using hz i
    simpa using (rs this).1
  · refine (analytic_iff (openPoly_open r)).mpr fun x hx => ?_
    exact AnalyticAt.comp (g := factor (pull f) ρ) (factor_an d (ps x hx).1 (ps x hx).2)
      (an_split x)
  · intro z w hx
    have h := (pt_mem hr).mp hx
    have e := (factor_eq d (rs h.1).1 (rs h.2).2).2
    rw [d.P_eval (rs h.1).1] at e
    have i1 : Fin.init (α := fun _ => ℂ) (pt z w) = z := Fin.init_snoc _ _
    have i2 : pt z w (Fin.last n) = w := Fin.snoc_last _ _
    simp only [i1, i2]
    exact e

end
end Arche.Lessons.SeveralComplex.Preparation
