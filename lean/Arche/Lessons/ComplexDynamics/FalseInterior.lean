import Arche.Lessons.ComplexDynamics.Doubling

/-! A rational map of the sphere whose Julia set is the whole sphere: the function `℘` of
Weierstrass carries the doubling `u ↦ 2 u` to a rational map of degree `4`. -/

open Set Metric Filter Topology Polynomial PeriodPair OnePoint
open Arche.Lessons.ComplexDynamics
noncomputable section
namespace Arche.Lessons.ComplexDynamics.FalseInterior

/-! ### The claim -/

/-- The chordal distance on the sphere `ℂ ∪ {∞}`. -/
def χ : OnePoint ℂ → OnePoint ℂ → ℝ
  | .some z, .some w => 2*‖z-w‖/(√(1+‖z‖^2)*√(1+‖w‖^2))
  | .some z, ∞ => 2/√(1+‖z‖^2)
  | ∞, .some w => 2/√(1+‖w‖^2)
  | ∞, ∞ => 0

/-- The map of the sphere given by the quotient `N / D` of two polynomials without common zeros.
At a zero of `D` the value is `∞`; at `∞` it is `∞` or the quotient of the coefficients of
degree `deg D`, which is the limit. -/
def ratMap (N D : ℂ[X]) : OnePoint ℂ → OnePoint ℂ
  | .some z => if D.eval z = 0 then ∞ else ((N.eval z / D.eval z : ℂ) : OnePoint ℂ)
  | ∞ => if D.natDegree < N.natDegree then ∞
      else ((N.coeff D.natDegree / D.leadingCoeff : ℂ) : OnePoint ℂ)

/-- The points at which the iterates of `R` are not equicontinuous for the chordal distance. -/
def J (R : OnePoint ℂ → OnePoint ℂ) : Set (OnePoint ℂ) :=
  {z₀ | ∃ ε > 0, ∀ δ > 0, ∃ z, ∃ n ≥ 1, χ z z₀ < δ ∧ ε ≤ χ (R^[n] z) (R^[n] z₀)}

/-- The claim: the Julia set of a rational map of degree at least `2` has no interior points. -/
def Claim : Prop :=
  ∀ N D : ℂ[X], IsCoprime N D → 2 ≤ max N.natDegree D.natDegree → interior (J (ratMap N D)) = ∅

/-! ### The rational map -/

variable (L : PeriodPair)

def num : ℂ[X] := (X^2 + C (L.g₂/4))^2 + C (2*L.g₃)*X

def den : ℂ[X] := C 4*X^3 - C L.g₂*X - C L.g₃

lemma num_eval (z : ℂ) : (num L).eval z = (z^2 + L.g₂/4)^2 + 2*L.g₃*z := by simp [num]

lemma den_eval (z : ℂ) : (den L).eval z = 4*z^3 - L.g₂*z - L.g₃ := by simp [den]

lemma num_degree : (num L).natDegree = 4 := by unfold num; compute_degree!

lemma den_degree : (den L).natDegree = 3 := by unfold den; compute_degree!

-- A common zero would be a double zero of the denominator.
lemma coprime : IsCoprime (num L) (den L) := by
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
  intro e
  by_contra! h
  simp only [coe_aeval_eq_eval, num_eval, den_eval] at h
  refine Doubling.simple_root L h.2 (sq_eq_zero_iff.mp ?_)
  linear_combination 16*h.1 + 32*e*h.2

/-- `℘` as a map to the sphere, with the value `∞` on the lattice. -/
def W (u : ℂ) : OnePoint ℂ :=
  open Classical in if u ∈ L.lattice then ∞ else (℘[L] u : OnePoint ℂ)

variable {L}

lemma W_mem {u : ℂ} (h : u ∈ L.lattice) : W L u = ∞ := ite_eq_left h
lemma W_not_mem {u : ℂ} (h : u ∉ L.lattice) : W L u = (℘[L] u : OnePoint ℂ) := ite_eq_right h

lemma ratMap_coe (N D : ℂ[X]) (z : ℂ) : ratMap N D (z : OnePoint ℂ) =
    if D.eval z = 0 then ∞ else ((N.eval z / D.eval z : ℂ) : OnePoint ℂ) := rfl

lemma semiconj (u : ℂ) : W L (2*u) = ratMap (num L) (den L) (W L u) := by
  rw [two_mul]
  by_cases hu : u ∈ L.lattice
  · rw [W_mem hu, W_mem (add_mem hu hu)]
    have : (den L).natDegree < (num L).natDegree := by rw [num_degree, den_degree]; decide
    exact (ite_eq_left this).symm
  rw [W_not_mem hu, ratMap_coe, den_eval, num_eval]
  by_cases h2 : u+u ∈ L.lattice
  · rw [W_mem h2, ite_eq_left (Elliptic.Equation.halfRoot L u hu h2).2]
  · have dup := Doubling.duplication L hu h2
    rw [Elliptic.Equation.cubic L u hu] at dup
    have ne : 4*℘[L] u^3 - L.g₂*℘[L] u - L.g₃ ≠ 0 := by
      intro h
      rw [h, mul_zero] at dup
      refine Doubling.simple_root L h (sq_eq_zero_iff.mp ?_)
      linear_combination -16*dup + 32*℘[L] u*h
    rw [W_not_mem h2, ite_eq_right ne, ← dup, mul_div_cancel_right₀ _ ne]

lemma iterate (n : ℕ) (u : ℂ) : (ratMap (num L) (den L))^[n] (W L u) = W L (2^n*u) := by
  induction n with
  | zero => simp
  | succ n h => rw [Function.iterate_succ_apply', h, ← semiconj]; congr 1; ring

lemma W_surjective (z : OnePoint ℂ) : ∃ u, W L u = z := by
  induction z using OnePoint.rec with
  | infty => exact ⟨0, W_mem (zero_mem _)⟩
  | coe c =>
    obtain ⟨u, hu, rfl⟩ := Doubling.surjective L c
    exact ⟨u, W_not_mem hu⟩

lemma W_add (u : ℂ) {w : ℂ} (hw : w ∈ L.lattice) : W L (u+w) = W L u := by
  have e : u+w ∈ L.lattice ↔ u ∈ L.lattice := L.lattice.add_mem_iff_left hw
  have p : ℘[L] (u+w) = ℘[L] u := L.weierstrassP_add_coe u ⟨w, hw⟩
  by_cases h : u ∈ L.lattice
  · rw [W_mem h, W_mem (e.mpr h)]
  · rw [W_not_mem h, W_not_mem (mt e.mp h), p]

/-! ### Every point belongs to the Julia set -/

lemma χ_coe (z w : ℂ) : χ z w = 2*‖z-w‖/(√(1+‖z‖^2)*√(1+‖w‖^2)) := rfl
lemma χ_coe_infty (z : ℂ) : χ z ∞ = 2/√(1+‖z‖^2) := rfl
lemma χ_infty_coe (z : ℂ) : χ ∞ z = 2/√(1+‖z‖^2) := rfl
lemma χ_infty : χ ∞ ∞ = 0 := rfl

lemma one_le_root (z : ℂ) : 1 ≤ √(1+‖z‖^2) := Real.one_le_sqrt.mpr (by nlinarith [norm_nonneg z])

/-- `℘` is continuous as a map to the sphere with the chordal distance. -/
lemma W_continuous (u₀ : ℂ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ u in 𝓝 u₀, χ (W L u) (W L u₀) < δ := by
  by_cases h : u₀ ∈ L.lattice
  · rw [W_mem h, ← nhdsNE_sup_pure, eventually_sup]
    refine ⟨?_, by rw [eventually_pure, W_mem h, χ_infty]; exact hδ⟩
    filter_upwards [(Doubling.pole_unbounded L h).eventually_gt_atTop (2/δ)] with u hu
    by_cases hm : u ∈ L.lattice
    · rw [W_mem hm, χ_infty]; exact hδ
    · rw [W_not_mem hm, χ_coe_infty, div_lt_comm₀ (by linarith [one_le_root (℘[L] u)]) hδ]
      exact hu.trans_le (Real.le_sqrt_of_sq_le (by linarith))
  · have c := (L.analyticOnNhd_weierstrassP u₀ h).continuousAt
    filter_upwards [Doubling.off L h, Metric.continuousAt_iff'.mp c (δ/2) (by positivity)]
      with u hm hu
    rw [W_not_mem hm, W_not_mem h, χ_coe]
    rw [dist_eq_norm] at hu
    calc _ ≤ 2*‖℘[L] u - ℘[L] u₀‖/1 := by
          gcongr
          exact one_le_mul_of_one_le_of_one_le (one_le_root _) (one_le_root _)
      _ < δ := by linarith

/-- Every number has a bounded distance to the lattice. -/
lemma cocompact (L : PeriodPair) : ∃ K : ℝ, ∀ x : ℂ, ∃ w ∈ L.lattice, ‖x - w‖ ≤ K := by
  refine ⟨∑ i, ‖L.basis i‖, fun x => ⟨ZSpan.floor L.basis x, ?_, ?_⟩⟩
  · rw [L.lattice_eq_span_range_basis]
    exact (ZSpan.floor L.basis x).2
  · rw [← ZSpan.fract_apply]
    exact ZSpan.norm_fract_le L.basis x

/-- Large iterates of a small disc cover the sphere. -/
lemma covers (u₀ : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ n ≥ 1, ∀ y, ∃ u ∈ ball u₀ ρ, W L (2^n*u) = y := by
  obtain ⟨K, hK⟩ := cocompact L
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (K/ρ) (one_lt_two (α := ℝ))
  refine ⟨m+1, by omega, fun y => ?_⟩
  obtain ⟨v, rfl⟩ := W_surjective (L := L) y
  obtain ⟨w, hw, h⟩ := hK (2^(m+1)*u₀ - v)
  have big : K < 2^(m+1)*ρ := by
    rw [div_lt_iff₀ hρ] at hm
    rw [pow_succ]
    nlinarith [mul_pos (pow_pos (two_pos (α := ℝ)) m) hρ]
  have ne : (2:ℂ)^(m+1) ≠ 0 := by positivity
  refine ⟨(v+w)/2^(m+1), ?_, by rw [mul_div_cancel₀ _ ne, W_add v hw]⟩
  rw [mem_ball, dist_comm, dist_eq_norm,
    show u₀ - (v+w)/2^(m+1) = (2^(m+1)*u₀ - v - w)/2^(m+1) by field_simp; ring,
    norm_div, norm_pow, Complex.norm_ofNat, div_lt_iff₀ (by positivity)]
  linarith

lemma far (y : OnePoint ℂ) : 1 ≤ χ ((0:ℂ) : OnePoint ℂ) y ∨ 1 ≤ χ ∞ y := by
  induction y using OnePoint.rec with
  | infty => left; rw [χ_coe_infty]; norm_num
  | coe w =>
    have hs := one_le_root w
    have sq : √(1+‖w‖^2)^2 = 1+‖w‖^2 := Real.sq_sqrt (by positivity)
    by_contra! h
    have pos : 0 < √(1+‖w‖^2) := by linarith
    have r0 : √(1+‖(0:ℂ)‖^2) = 1 := by simp
    rw [χ_coe, χ_infty_coe, r0, one_mul, zero_sub, norm_neg, div_lt_one pos, div_lt_one pos] at h
    nlinarith [norm_nonneg w]

lemma julia_univ (L : PeriodPair) : J (ratMap (num L) (den L)) = univ := by
  refine eq_univ_of_forall fun z₀ => ⟨1, one_pos, fun δ hδ => ?_⟩
  obtain ⟨u₀, rfl⟩ := W_surjective (L := L) z₀
  obtain ⟨ρ, hρ, hV⟩ := Metric.eventually_nhds_iff_ball.mp (W_continuous (L := L) u₀ hδ)
  obtain ⟨n, hn, cov⟩ := covers (L := L) u₀ hρ
  rcases far ((ratMap (num L) (den L))^[n] (W L u₀)) with h | h
  · obtain ⟨u, hu, e⟩ := cov ((0:ℂ) : OnePoint ℂ)
    exact ⟨W L u, n, hn, hV u hu, by rwa [iterate n u, e]⟩
  · obtain ⟨u, hu, e⟩ := cov ∞
    exact ⟨W L u, n, hn, hV u hu, by rwa [iterate n u, e]⟩

/-- The lattice of the Gaussian integers. -/
def gauss : PeriodPair where
  ω₁ := 1
  ω₂ := Complex.I
  indep := by
    have := Complex.basisOneI.linearIndependent
    rwa [Complex.coe_basisOneI] at this

/-- ana.complex-dynamics.false-interior.witness. For every lattice, `℘` carries the doubling to a
quotient of coprime polynomials of the degrees `4` and `3`, whose Julia set is the whole sphere. So
the claim is false, and also with interior points defined by the chordal distance. -/
theorem false_interior :
    (∀ L : PeriodPair, IsCoprime (num L) (den L) ∧ (num L).natDegree = 4 ∧
      (den L).natDegree = 3 ∧ (∀ u, W L (2*u) = ratMap (num L) (den L) (W L u)) ∧
      J (ratMap (num L) (den L)) = univ) ∧
    ¬ Claim ∧
    ¬ ∀ N D : ℂ[X], IsCoprime N D → 2 ≤ max N.natDegree D.natDegree →
      ¬ ∃ z₀, ∃ δ > 0, ∀ z, χ z z₀ < δ → z ∈ J (ratMap N D) := by
  have deg : 2 ≤ max (num gauss).natDegree (den gauss).natDegree := by
    rw [num_degree, den_degree]; decide
  refine ⟨fun L => ⟨coprime L, num_degree L, den_degree L, semiconj, julia_univ L⟩,
    fun h => ?_, fun h => ?_⟩
  · have := h _ _ (coprime gauss) deg
    rw [julia_univ, interior_univ] at this
    exact univ_nonempty.ne_empty this
  · exact h _ _ (coprime gauss) deg ⟨∞, 1, one_pos, fun z _ => by rw [julia_univ]; trivial⟩

end Arche.Lessons.ComplexDynamics.FalseInterior
