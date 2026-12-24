import Arche.Lessons.EntirePaths.Hadamard

open Set Filter Metric Complex Polynomial
open scoped Topology Real Nat
noncomputable section
namespace Arche.Lessons.EntirePaths.FractionalOrder
open Hadamard Canonical

/-- The numbers `ρ > 0` for which `|f(z)| ≤ C e^{c|z|^ρ}` holds with some `C, c > 0`. -/
def Rates (f : ℂ → ℂ) : Set ℝ :=
  {ρ | 0 < ρ ∧ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ z, ‖f z‖ ≤ C * Real.exp (c * ‖z‖^ρ)}

/-- The order of `f`. It is finite if `Rates f` is not empty. -/
def order (f : ℂ → ℂ) : ℝ := sInf (Rates f)

lemma below (f : ℂ → ℂ) : BddBelow (Rates f) := ⟨0, fun _ h => h.1.le⟩

section Finite
variable {g : ℂ → ℂ}

/-- A zero other than `0`, repeated as often as its order says. -/
abbrev Places (g : ℂ → ℂ) := Σ w : {w : ℂ // w ≠ 0 ∧ g w = 0}, Fin (analyticOrderNatAt g w)

lemma listed (dg : Differentiable ℂ g) (g0 : g ≠ 0) (w : ℂ) (hw : w ≠ 0) :
    {i : Places g | (i.1 : ℂ) = w}.encard = analyticOrderAt g w := by
  have top : analyticOrderAt g w ≠ ⊤ := fun h => g0 (funext fun z =>
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (fun z _ => dg.analyticAt z)
      isPreconnected_univ (mem_univ w) (analyticOrderAt_eq_top.1 h) (mem_univ z))
  by_cases z : g w = 0
  · let W : {w : ℂ // w ≠ 0 ∧ g w = 0} := ⟨w, hw, z⟩
    have : {i : Places g | (i.1 : ℂ) = w} = Sigma.mk W '' univ := by
      ext ⟨v, j⟩
      simp only [mem_ofPred_eq, image_univ, mem_range]
      constructor
      · intro h
        have : v = W := Subtype.ext h
        subst this; exact ⟨j, rfl⟩
      · rintro ⟨k, hk⟩; exact congrArg (fun i : Places g => (i.1 : ℂ)) hk.symm
    rw [this, sigma_mk_injective.encard_image, Set.encard_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin, Nat.cast_analyticOrderNatAt top]
  · rw [(dg.analyticAt w).analyticOrderAt_eq_zero.2 z, Set.encard_eq_zero]
    exact eq_empty_iff_forall_notMem.2 fun i hi => z (by
      rw [← show (i.1 : ℂ) = w from hi]; exact i.1.2.2)

/-- Step 1: with finitely many zeros `g = q e^S`, where `q` does not depend on `ρ` and the degree
of `S` is at most `ρ`. -/
lemma shape (dg : Differentiable ℂ g) (g0 : g ≠ 0) (fin : {z | g z = 0}.Finite) :
    ∃ q : ℂ[X], q ≠ 0 ∧ ∀ ρ ∈ Rates g, ∃ S : ℂ[X], S.natDegree ≤ ⌊ρ⌋₊ ∧
      ∀ z, g z = q.eval z * exp (S.eval z) := by
  have : Finite {w : ℂ // w ≠ 0 ∧ g w = 0} := 
    (show {w : ℂ | w ≠ 0 ∧ g w = 0}.Finite from fin.subset fun w h => h.2).to_subtype
  have := Fintype.ofFinite {w : ℂ // w ≠ 0 ∧ g w = 0}
  let a : Places g → ℂ := fun i => i.1
  have a0 i : a i ≠ 0 := i.1.2.1
  refine ⟨X^(analyticOrderNatAt g 0) * ∏ i, (1 - Polynomial.C (a i)⁻¹ * X), ?_, ?_⟩
  · refine mul_ne_zero (pow_ne_zero _ X_ne_zero) (Finset.prod_ne_zero_iff.2 fun i _ h => ?_)
    have := congrArg (eval 0) h
    simp at this
  · rintro ρ ⟨hρ, C, c, hC, hc, gr⟩
    obtain ⟨_, _, Q, dQ, e⟩ := hadamard dg g0 hρ hC hc gr a a0 (listed dg g0)
    refine ⟨Q + ∑ i, ∑ k ∈ Finset.range ⌊ρ⌋₊,
      Polynomial.C ((a i)⁻¹^(k+1) / (k+1)) * X^(k+1), ?_, fun z => ?_⟩
    · refine natDegree_add_le_of_degree_le dQ (natDegree_sum_le_of_forall_le _ _ fun i _ =>
        natDegree_sum_le_of_forall_le _ _ fun k hk => (natDegree_C_mul_X_pow_le _ _).trans ?_)
      exact Finset.mem_range.1 hk
    · rw [e z, tprod_fintype]
      simp only [E, Finset.prod_mul_distrib, eval_mul, eval_pow, eval_X, eval_prod, eval_sub,
        eval_one, eval_C, eval_add, eval_finsetSum, exp_add, exp_sum, div_eq_mul_inv, mul_pow]
      have h1 : ∏ i, (1 - z * (a i)⁻¹) = ∏ i, (1 - (a i)⁻¹ * z) :=
        Finset.prod_congr rfl fun i _ => by ring
      have h2 : ∏ i, ∏ k ∈ Finset.range ⌊ρ⌋₊, exp (z^(k+1) * (a i)⁻¹^(k+1) * ((k:ℂ)+1)⁻¹) =
          ∏ i, ∏ k ∈ Finset.range ⌊ρ⌋₊, exp ((a i)⁻¹^(k+1) * ((k:ℂ)+1)⁻¹ * z^(k+1)) :=
        Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun k _ => by ring_nf
      rw [h1, h2]; ring

/-- Step 1: the exponent is determined up to a constant. -/
lemma sameDegree {q S T : ℂ[X]} (q0 : q ≠ 0)
    (e : ∀ z, q.eval z * exp (S.eval z) = q.eval z * exp (T.eval z)) :
    S.natDegree = T.natDegree := by
  have dense : Dense {z : ℂ | q.eval z ≠ 0} := by
    have : {z : ℂ | q.eval z = 0}.Finite :=
      (q.roots.toFinset.finite_toSet).subset fun z hz => by simpa [q0] using hz
    exact this.countable.dense_compl ℝ
  have one : (fun z => exp ((S - T).eval z)) = fun _ => 1 := by
    refine Continuous.ext_on dense ((S - T).continuous.cexp) continuous_const fun z hz => ?_
    have := mul_left_cancel₀ hz (e z)
    simp only [eval_sub, exp_sub, this, div_self (exp_ne_zero _)]
  have der : (S - T).derivative = 0 := Polynomial.funext fun z => by
    have h1 := ((S - T).hasDerivAt z).cexp
    rw [one] at h1
    have := h1.unique (hasDerivAt_const z (1:ℂ))
    rw [eval_zero]
    exact (mul_eq_zero.1 this).resolve_left (exp_ne_zero _)
  have c := derivative_eq_zero.1 der
  obtain ⟨k, hk⟩ := natDegree_eq_zero.1 c
  rw [show S = T + Polynomial.C k by rw [hk]; ring, natDegree_add_C]

lemma between {x : ℝ} (hx : 0 ≤ x) {s t : ℝ} (hs : 0 ≤ s) (st : s ≤ t) : x^s ≤ 1 + x^t := by
  rcases le_total x 1 with h | h
  · linarith [Real.rpow_le_one hx h hs, Real.rpow_nonneg hx t]
  · linarith [Real.rpow_le_rpow_of_exponent_le h st]

/-- `|S(z)| ≤ K (1 + |z|^d)`. -/
lemma polyBound (S : ℂ[X]) : ∃ K : ℝ, 0 ≤ K ∧ ∀ z, ‖S.eval z‖ ≤ K * (1 + ‖z‖^S.natDegree) := by
  refine ⟨∑ i ∈ Finset.range (S.natDegree+1), ‖S.coeff i‖, by positivity, fun z => ?_⟩
  rw [eval_eq_sum_range, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_mul, norm_pow]
  gcongr
  have := between (norm_nonneg z) (s := i) (t := S.natDegree) (by positivity)
    (by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  simpa using this

/-- A power is at most a constant times `e^{x^ε}`. -/
lemma powBound (e : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 0 ≤ x → x^e ≤ K * Real.exp (x^ε) := by
  obtain ⟨n, hn⟩ := exists_nat_ge (e/ε)
  rw [div_le_iff₀ hε] at hn
  refine ⟨1 + n !, by positivity, fun x hx => ?_⟩
  have h1 := between hx (s := e) (t := n*ε) (by positivity) hn
  rw [mul_comm, Real.rpow_mul hx, Real.rpow_natCast, Real.rpow_natCast] at h1
  have h2 := Real.pow_div_factorial_le_exp (x^ε) (by positivity) n
  rw [div_le_iff₀ (by positivity)] at h2
  have h3 : 1 ≤ Real.exp (x^ε) := Real.one_le_exp (by positivity)
  nlinarith

/-- Step 1: `q e^S` satisfies the bound for every `ρ > d`. -/
lemma upper {q S : ℂ[X]} (e : ∀ z, g z = q.eval z * exp (S.eval z)) {ρ : ℝ} (h0 : 0 < ρ)
    (h : (S.natDegree : ℝ) ≤ ρ) : ρ ∈ Rates g := by
  obtain ⟨K, K0, hK⟩ := polyBound S
  obtain ⟨L, L0, hL⟩ := polyBound q
  obtain ⟨M, M0, hM⟩ := powBound q.natDegree h0
  refine ⟨h0, (L * (1 + M) + 1) * Real.exp (2*K), 1 + K, by positivity, by positivity,
    fun z => ?_⟩
  let x := ‖z‖
  have hx : 0 ≤ x := norm_nonneg z
  have one : 1 ≤ Real.exp (x^ρ) := Real.one_le_exp (by positivity)
  have b1 : ‖q.eval z‖ ≤ (L * (1 + M) + 1) * Real.exp (x^ρ) := by
    have : L * (1 + x^q.natDegree) ≤ L * ((1 + M) * Real.exp (x^ρ)) := by
      gcongr; linarith [hM x hx]
    refine (hL z).trans (this.trans ?_)
    nlinarith [Real.exp_pos (x^ρ)]
  have b2 : ‖exp (S.eval z)‖ ≤ Real.exp (2*K + K * x^ρ) := by
    rw [norm_exp]
    refine Real.exp_le_exp.2 ((re_le_norm _).trans ((hK z).trans ?_))
    have := between hx (s := S.natDegree) (t := ρ) (by positivity) h
    rw [Real.rpow_natCast] at this
    nlinarith
  rw [e, norm_mul]
  refine (mul_le_mul b1 b2 (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
  rw [Real.exp_add, show (1 + K) * x^ρ = x^ρ + K * x^ρ by ring, Real.exp_add]; ring

/-- Step 1: with finitely many zeros the order is an integer. -/
lemma integerOrder (dg : Differentiable ℂ g) (g0 : g ≠ 0) (fin : {z | g z = 0}.Finite)
    (finite : (Rates g).Nonempty) : ∃ d : ℕ, order g = d := by
  obtain ⟨q, q0, sh⟩ := shape dg g0 fin
  obtain ⟨ρ₀, h₀⟩ := finite
  obtain ⟨S, _, eS⟩ := sh ρ₀ h₀
  refine ⟨S.natDegree, le_antisymm ?_ ?_⟩
  · refine le_of_forall_gt_imp_ge_of_dense fun ρ hρ => csInf_le (below g) ?_
    exact upper eS ((Nat.cast_nonneg _).trans_lt hρ) hρ.le
  · refine le_csInf ⟨ρ₀, h₀⟩ fun ρ hρ => ?_
    obtain ⟨T, dT, eT⟩ := sh ρ hρ
    rw [sameDegree q0 fun z => (eS z).symm.trans (eT z)]
    exact (Nat.cast_le.2 dT).trans (Nat.floor_le hρ.1.le)
end Finite

/-- Step 2: a constant does not change the order. -/
lemma shift {f : ℂ → ℂ} (w : ℂ) : Rates f ⊆ Rates fun z => f z - w := by
  rintro ρ ⟨hρ, C, c, hC, hc, h⟩
  refine ⟨hρ, C + ‖w‖, c, by positivity, hc, fun z => (norm_sub_le _ _).trans ?_⟩
  have : 1 ≤ Real.exp (c * ‖z‖^ρ) := Real.one_le_exp (by positivity)
  nlinarith [h z, norm_nonneg w]

/-- Step 2, part (a). -/
lemma everyValue {f : ℂ → ℂ} (df : Differentiable ℂ f) (finite : (Rates f).Nonempty)
    (nint : ¬ ∃ n : ℤ, order f = n) (w : ℂ) : {z | f z = w}.Infinite := by
  intro fin
  have same : Rates (fun z => f z - w) = Rates f := by
    refine Subset.antisymm ?_ (shift w)
    have := shift (f := fun z => f z - w) (-w)
    simpa using this
  by_cases h0 : (fun z => f z - w) = 0
  · -- constants have the order `0`
    refine nint ⟨0, ?_⟩
    have : Rates f = Ioi 0 := by
      rw [← same, h0]
      refine Subset.antisymm (fun ρ h => h.1) fun ρ hρ => ⟨hρ, 1, 1, one_pos, one_pos, fun z => ?_⟩
      simp; positivity
    rw [order, this, csInf_Ioi, Int.cast_zero]
  · obtain ⟨d, hd⟩ := integerOrder (df.sub_const w) h0 (by simpa [sub_eq_zero] using fin)
      (by rw [same]; exact finite)
    exact nint ⟨d, by rw [order, ← same]; exact_mod_cast hd⟩

/-- The series in (b). -/
def series (z : ℂ) : ℂ := ∑' k : ℕ, (-1)^k * z^k / (2*k)!

lemma termBound {r : ℝ} {z : ℂ} (hz : ‖z‖ ≤ r) (k : ℕ) :
    ‖(-1)^k * z^k / ((2*k)! : ℂ)‖ ≤ r^k / k ! := by
  rw [norm_div, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_natCast]
  have : ((k ! : ℕ) : ℝ) ≤ (2*k)! := by exact_mod_cast Nat.factorial_le (by omega)
  have := (norm_nonneg z).trans hz
  gcongr

lemma converge (z : ℂ) : HasSum (fun k : ℕ => (-1)^k * z^k / ((2*k)! : ℂ)) (series z) :=
  (Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖z‖) (termBound le_rfl)).hasSum

lemma entire : Differentiable ℂ series := fun z => by
  have : DifferentiableOn ℂ series (ball 0 (‖z‖+1)) :=
    differentiableOn_tsum_of_summable_norm (Real.summable_pow_div_factorial (‖z‖+1))
      (fun k => by fun_prop) isOpen_ball fun k w hw =>
        termBound (by simpa using (mem_ball.1 hw).le) k
  exact this.differentiableAt (isOpen_ball.mem_nhds (by simp))

/-- For `z = u²` the series is that of `cos u`. -/
lemma square (u : ℂ) : series (u^2) = cos u := by
  refine (converge (u^2)).unique ?_
  convert hasSum_cos u using 3 with k
  rw [← pow_mul]

lemma halfRate : (1/2 : ℝ) ∈ Rates series := by
  refine ⟨by norm_num, 1, 1, one_pos, one_pos, fun z => ?_⟩
  obtain ⟨u, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z two_pos
  rw [square, norm_pow, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg u), one_mul, one_mul,
    Complex.cos, norm_div, Complex.norm_ofNat, div_le_iff₀ two_pos]
  refine (norm_add_le _ _).trans ?_
  have h1 := norm_exp_le_exp_norm (u * I)
  have h2 := norm_exp_le_exp_norm (-u * I)
  rw [norm_mul, norm_I, mul_one] at h1 h2
  rw [norm_neg] at h2
  linarith

/-- For `z = -x²` the value is `(e^x + e^{-x})/2`, so no smaller `ρ` is possible. -/
lemma noLess {ρ : ℝ} (h : ρ ∈ Rates series) : 1/2 ≤ ρ := by
  obtain ⟨hρ, C, c, hC, hc, gr⟩ := h
  by_contra! lt
  have low : ∀ x : ℝ, 0 < x → Real.exp x / 2 ≤ C * Real.exp (c * x^(2*ρ)) := fun x hx => by
    have := gr ((x*I)^2)
    rw [square, cos_mul_I, ← ofReal_cosh, norm_real, Real.norm_of_nonneg (Real.cosh_pos x).le,
      Real.cosh_eq, norm_pow, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg hx.le,
      ← Real.rpow_natCast, ← Real.rpow_mul hx.le] at this
    push_cast at this
    linarith [Real.exp_pos (-x)]
  -- `c x^{2ρ} ≤ x/2` for large `x`
  have t : Tendsto (fun x : ℝ => c * x^(-(1-2*ρ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < 1-2*ρ)).const_mul c
  obtain ⟨x, h1, h2, h3⟩ := ((t.eventually (eventually_le_nhds (by norm_num : (0:ℝ) < 1/2))).and
    ((eventually_gt_atTop 0).and (eventually_gt_atTop (4*C)))).exists
  have small : c * x^(2*ρ) ≤ x/2 := by
    have : x^(2*ρ) = x^(-(1-2*ρ)) * x := by
      nth_rewrite 3 [← Real.rpow_one x]
      rw [← Real.rpow_add h2]; ring_nf
    rw [this]; nlinarith
  have := (low x h2).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 small) hC.le)
  have half : Real.exp x = Real.exp (x/2) * Real.exp (x/2) := by rw [← Real.exp_add]; ring_nf
  rw [half] at this
  have p := Real.exp_pos (x/2)
  have big : Real.exp (x/2) ≤ 2*C := by
    by_contra! hh; nlinarith
  linarith [Real.add_one_le_exp (x/2)]

lemma zerosOf (z : ℂ) : series z = 0 ↔ ∃ n : ℕ, 1 ≤ n ∧ z = ((n - 1/2) * π)^2 := by
  obtain ⟨u, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z two_pos
  constructor
  · intro h
    rw [square, cos_eq_zero_iff] at h
    obtain ⟨k, rfl⟩ := h
    rcases le_or_gt 0 k with hk | hk
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
      exact ⟨m+1, by omega, by push_cast; ring⟩
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -k)
      refine ⟨m, by omega, ?_⟩
      have : (k:ℂ) = -m := by rw [show k = -(m:ℤ) by omega]; push_cast; rfl
      rw [this]; ring
  · rintro ⟨n, hn, e⟩
    rw [e, square, cos_eq_zero_iff]
    exact ⟨n-1, by push_cast; ring⟩

/-- `x.ana.conformal.fractional-order.solution`. -/
theorem fractionalOrder :
    (∀ f : ℂ → ℂ, Differentiable ℂ f → (Rates f).Nonempty → (¬ ∃ n : ℤ, order f = n) →
      ∀ w, {z | f z = w}.Infinite) ∧
    ((∀ z, HasSum (fun k : ℕ => (-1)^k * z^k / ((2*k)! : ℂ)) (series z)) ∧
      Differentiable ℂ series ∧ (Rates series).Nonempty ∧ order series = 1/2 ∧
      ∀ z, series z = 0 ↔ ∃ n : ℕ, 1 ≤ n ∧ z = ((n - 1/2) * π)^2) :=
  ⟨fun _ df fin h w => everyValue df fin h w, converge, entire, ⟨_, halfRate⟩,
    le_antisymm (csInf_le (below _) halfRate) (le_csInf ⟨_, halfRate⟩ fun _ h => noLess h),
    zerosOf⟩

end Arche.Lessons.EntirePaths.FractionalOrder
