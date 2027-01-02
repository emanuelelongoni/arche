import Arche.Lessons.MissingAlgebra.Parameters.Loops
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # One coefficient moves, and the roots change places (`fld.parameter.star`)

`fam n t` is `f_t = xⁿ - nx + t`, and `B n` is the set of the `t` with `tⁿ⁻¹ ≠ (n-1)ⁿ⁻¹`.
Part (c), for import elsewhere, is `permutation`. -/

namespace Arche.Lessons.Next.N3Radicals.Star

open Polynomial Set Topology unitInterval Arche.Lessons.MissingAlgebra.Parameters

/-- The polynomial `f_t = xⁿ - nx + t`. -/
noncomputable def fam (n : ℕ) (t : ℂ) : ℂ[X] := X ^ n - C (n : ℂ) * X + C t

/-- The set `B`. -/
def B (n : ℕ) : Set ℂ := {t | t ^ (n - 1) ≠ ((n : ℂ) - 1) ^ (n - 1)}

/-- Along the path `γ` of the parameter the root `x` moves to `y`. -/
def Moves (n : ℕ) (γ : I → ℂ) (x y : ℂ) : Prop :=
  ∃ ξ : C(I, ℂ), ξ 0 = x ∧ ξ 1 = y ∧ ∀ s, (fam n (γ s)).IsRoot (ξ s)

variable {n : ℕ}

theorem root_iff {t x : ℂ} : (fam n t).IsRoot x ↔ x ^ n - n * x + t = 0 := by
  simp [fam, IsRoot.def]

/-! ### Step 1. Multiple roots -/

theorem fam_eq (t : ℂ) : fam n t = X ^ n + (C t - C (n : ℂ) * X) := by rw [fam]; ring

theorem low_degree (hn : 2 ≤ n) (t : ℂ) : (C t - C (n : ℂ) * X).degree < (n : WithBot ℕ) := by
  refine lt_of_le_of_lt (b := (1 : WithBot ℕ)) ?_ (by exact_mod_cast hn)
  refine (degree_sub_le _ _).trans (max_le (degree_C_le.trans (by norm_num)) ?_)
  simpa using degree_C_mul_X_pow_le 1 (n : ℂ)

theorem fam_monic (hn : 2 ≤ n) (t : ℂ) : (fam n t).Monic := by
  rw [fam_eq]; exact monic_X_pow_add (low_degree hn t)

theorem fam_natDegree (hn : 2 ≤ n) (t : ℂ) : (fam n t).natDegree = n := by
  refine natDegree_eq_of_degree_eq_some ?_
  rw [fam_eq, degree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact low_degree hn t),
    degree_X_pow]

theorem deriv_eval (t x : ℂ) : (derivative (fam n t)).eval x = n * (x ^ (n - 1) - 1) := by
  simp only [fam, derivative_add, derivative_sub, derivative_X_pow, derivative_C_mul, derivative_X,
    derivative_C, eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_one, eval_zero]
  ring

/-- The multiple roots of `f_t` are the `ω` with `ωⁿ⁻¹ = 1` and `t = (n - 1)ω`. -/
theorem multiple_iff (hn : 2 ≤ n) {t x : ℂ} :
    ((fam n t).IsRoot x ∧ (derivative (fam n t)).IsRoot x) ↔
      x ^ (n - 1) = 1 ∧ t = ((n : ℂ) - 1) * x := by
  have h0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have h1 : (derivative (fam n t)).IsRoot x ↔ x ^ (n - 1) = 1 := by
    rw [IsRoot.def, deriv_eval, mul_eq_zero, sub_eq_zero]; simp [h0]
  have h2 : x ^ n = x ^ (n - 1) * x := by rw [← pow_succ]; congr 1; omega
  rw [h1, root_iff, h2]
  constructor
  · rintro ⟨h, h'⟩; rw [h'] at h; exact ⟨h', by linear_combination h⟩
  · rintro ⟨h', h⟩; exact ⟨by rw [h', h]; ring, h'⟩

theorem nsub_ne (hn : 2 ≤ n) : (n : ℂ) - 1 ≠ 0 := by
  rw [sub_ne_zero]; exact_mod_cast (by omega : n ≠ 1)

/-- The excluded points are the `(n - 1)ω`. -/
theorem compl_B (hn : 2 ≤ n) {t : ℂ} :
    t ∉ B n ↔ ∃ ω : ℂ, ω ^ (n - 1) = 1 ∧ t = ((n : ℂ) - 1) * ω := by
  have h0 := nsub_ne hn
  simp only [B, mem_ofPred_eq, not_not]
  constructor
  · intro h
    exact ⟨t / ((n : ℂ) - 1), by rw [div_pow, h, div_self (pow_ne_zero _ h0)], by field_simp⟩
  · rintro ⟨ω, h, rfl⟩; rw [mul_pow, h, mul_one]

theorem separable_iff (hn : 2 ≤ n) {t : ℂ} : (fam n t).Separable ↔ t ∈ B n := by
  rw [Polynomial.Separable, isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ, ← not_iff_not (b := t ∈ B n), compl_B hn]
  simp only [← multiple_iff hn, IsRoot.def, coe_aeval_eq_eval]
  push Not
  rfl

/-! The family as a path in the space of all coefficients, where roots can be followed. -/

noncomputable def co (n : ℕ) (t : ℂ) (i : Fin n) : ℂ := (fam n t).coeff (n - 1 - i)

theorem gen_co (hn : 2 ≤ n) (t : ℂ) : gen (co n t) = fam n t :=
  gen_of_monic (fam_monic hn t) (fam_natDegree hn t)

theorem ncard_iff (hn : 2 ≤ n) {t : ℂ} : {x | (fam n t).IsRoot x}.ncard = n ↔ t ∈ B n := by
  rw [← separable_iff hn, ← gen_co hn, card_roots_iff]

theorem co_continuous : Continuous (co n) := continuous_pi fun i => by
  simp only [co, fam, coeff_add, coeff_C]
  split_ifs <;> fun_prop

theorem follow (hn : 2 ≤ n) (γ : C(I, B n)) {x : ℂ} (hx : (fam n (γ 0)).IsRoot x) :
    ∃! ξ : C(I, ℂ), ξ 0 = x ∧ ∀ s, (fam n (γ s)).IsRoot (ξ s) := by
  let β : C(I, Base (1 : MvPolynomial (Fin n) ℂ)) :=
    ⟨fun s => ⟨co n (γ s), by simp, by rw [gen_co hn]; exact (ncard_iff hn).2 (γ s).2⟩,
      (co_continuous.comp (continuous_subtypeVal.comp γ.continuous)).subtype_mk _⟩
  have := Loops.follow 1 β (x := x) (by change (gen (co n _)).IsRoot x; rwa [gen_co hn])
  have e (s : I) : gen (β s).1 = fam n (γ s) := gen_co hn _
  simpa only [e] using this

/-! ### Composition of moves -/

section
variable {Y : Type*} [TopologicalSpace Y] (p : Y → ℂ) {a b c : Y}

theorem moves_trans {α : Path a b} {β : Path b c} {x y z : ℂ}
    (h : Moves n (fun s => p (α s)) x y) (h' : Moves n (fun s => p (β s)) y z) :
    Moves n (fun s => p (α.trans β s)) x z := by
  obtain ⟨ξ, h0, h1, hξ⟩ := h
  obtain ⟨η, k0, k1, hη⟩ := h'
  let X : Path x y := ⟨ξ, h0, h1⟩
  let Z : Path y z := ⟨η, k0, k1⟩
  refine ⟨(X.trans Z).toContinuousMap, (X.trans Z).source, (X.trans Z).target, fun s => ?_⟩
  change (fam n (p (α.trans β s))).IsRoot ((X.trans Z) s)
  simp only [Path.trans_apply]
  split_ifs
  · exact hξ _
  · exact hη _

theorem moves_symm {α : Path a b} {x y : ℂ} (h : Moves n (fun s => p (α s)) x y) :
    Moves n (fun s => p (α.symm s)) y x := by
  obtain ⟨ξ, h0, h1, hξ⟩ := h
  let X : Path x y := ⟨ξ, h0, h1⟩
  exact ⟨X.symm.toContinuousMap, X.symm.source, X.symm.target, fun s => hξ _⟩

end

/-- Along a path in `B` a root moves to exactly one place. -/
theorem moves_unique (hn : 2 ≤ n) {a b : ℂ} {γ : Path a b} (hγ : ∀ s, γ s ∈ B n) {x y z : ℂ}
    (h : Moves n γ x y) (h' : Moves n γ x z) : y = z := by
  obtain ⟨ξ, h0, h1, hξ⟩ := h
  obtain ⟨η, k0, k1, hη⟩ := h'
  have := (follow hn ⟨fun s => ⟨γ s, hγ s⟩, by fun_prop⟩ (x := x) (h0 ▸ hξ 0)).unique
    ⟨h0, hξ⟩ ⟨k0, hη⟩
  rw [← h1, ← k1, this]

theorem moves_exists (hn : 2 ≤ n) {a b : ℂ} {γ : Path a b} (hγ : ∀ s, γ s ∈ B n) {x : ℂ}
    (hx : (fam n a).IsRoot x) : ∃ y, Moves n γ x y ∧ (fam n b).IsRoot y := by
  obtain ⟨ξ, ⟨h0, h1⟩, -⟩ := follow hn ⟨fun s => ⟨γ s, hγ s⟩, by fun_prop⟩ (x := x) (by simpa using hx)
  exact ⟨ξ 1, ⟨ξ, h0, rfl, h1⟩, by simpa using h1 1⟩

/-! ### Step 2. On the segment -/

/-- The real function `nx - xⁿ`. -/
def g (n : ℕ) (x : ℝ) : ℝ := n * x - x ^ n

/-- The number `ⁿ⁻¹√n`. -/
noncomputable def rad (n : ℕ) : ℝ := (n : ℝ) ^ (((n - 1 : ℕ) : ℝ)⁻¹)

theorem rad_pow (hn : 2 ≤ n) : rad n ^ (n - 1) = n :=
  Real.rpow_inv_natCast_pow (by positivity) (by omega)

theorem one_lt_rad (hn : 2 ≤ n) : 1 < rad n :=
  Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < n))
    (inv_pos.2 (by exact_mod_cast (by omega : 0 < n - 1)))

theorem g_continuous : Continuous (g n) := by unfold g; fun_prop

theorem g_deriv (x : ℝ) : deriv (g n) x = n * (1 - x ^ (n - 1)) := by
  have h : HasDerivAt (g n) (n * 1 - n * x ^ (n - 1)) x :=
    ((hasDerivAt_id x).const_mul (n : ℝ)).sub (hasDerivAt_pow n x)
  rw [h.deriv]; ring

theorem g_mono (hn : 2 ≤ n) : StrictMonoOn (g n) (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) g_continuous.continuousOn fun x hx => ?_
  rw [interior_Icc] at hx
  rw [g_deriv]
  have := pow_lt_one₀ hx.1.le hx.2 (by omega : n - 1 ≠ 0)
  have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  exact mul_pos this (by linarith)

theorem g_anti (hn : 2 ≤ n) : StrictAntiOn (g n) (Ici 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _) g_continuous.continuousOn fun x hx => ?_
  rw [interior_Ici] at hx
  rw [g_deriv]
  have := one_lt_pow₀ (mem_Ioi.1 hx) (by omega : n - 1 ≠ 0)
  have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  exact mul_neg_of_pos_of_neg this (by linarith)

theorem g_rad (hn : 2 ≤ n) : g n (rad n) = 0 := by
  have : rad n ^ n = rad n ^ (n - 1) * rad n := by rw [← pow_succ]; congr 1; omega
  rw [g, this, rad_pow hn, sub_self]

theorem g_root {t x : ℝ} (h : g n x = t) : (fam n (t : ℂ)).IsRoot (x : ℂ) := by
  rw [root_iff, ← h, g]; push_cast; ring

/-- The inverse of a continuous bijection between intervals is continuous. -/
theorem inverse {f : ℝ → ℝ} {a b c d : ℝ} (hf : Continuous f)
    (hb : BijOn f (Icc a b) (Icc c d)) :
    ∃ h : ℝ → ℝ, ContinuousOn h (Icc c d) ∧ ∀ t ∈ Icc c d, h t ∈ Icc a b ∧ f (h t) = t := by
  let E := hb.equiv f
  have hE : Continuous E := (hf.comp continuous_subtypeVal).subtype_mk _
  let H := hE.homeoOfEquivCompactToT2
  classical
  refine ⟨fun t => if ht : t ∈ Icc c d then (H.symm ⟨t, ht⟩ : ℝ) else 0, ?_, fun t ht => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert continuous_subtypeVal.comp H.symm.continuous using 1
    ext t; exact dite_eq_left t.2
  · simp only [ht, dite_true]
    exact ⟨(H.symm ⟨t, ht⟩).2, congrArg Subtype.val (H.apply_symm_apply ⟨t, ht⟩)⟩

/-- The roots `x₋(t)` and `x₊(t)` for `0 ≤ t ≤ n - 1`. -/
theorem branches (hn : 2 ≤ n) : ∃ xm xp : ℝ → ℝ,
    (ContinuousOn xm (Icc 0 ((n : ℝ) - 1)) ∧ xm 0 = 0 ∧
      ∀ t ∈ Icc 0 ((n : ℝ) - 1), xm t ∈ Icc 0 1 ∧ g n (xm t) = t) ∧
    (ContinuousOn xp (Icc 0 ((n : ℝ) - 1)) ∧ xp 0 = rad n ∧
      ∀ t ∈ Icc 0 ((n : ℝ) - 1), xp t ∈ Icc 1 (rad n) ∧ g n (xp t) = t) := by
  have h1 : (1 : ℝ) ≤ n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have g0 : g n 0 = 0 := by simp [g]; omega
  have g1 : g n 1 = n - 1 := by simp [g]
  have hr := (one_lt_rad hn).le
  have hanti : StrictAntiOn (g n) (Icc 1 (rad n)) := (g_anti hn).mono Icc_subset_Ici_self
  have bm : BijOn (g n) (Icc 0 1) (Icc 0 ((n : ℝ) - 1)) := by
    refine ⟨fun x hx => ⟨?_, ?_⟩, (g_mono hn).injOn, ?_⟩
    · rw [← g0]; exact (g_mono hn).monotoneOn (by simp) hx hx.1
    · rw [← g1]; exact (g_mono hn).monotoneOn hx (by simp) hx.2
    · have := intermediate_value_Icc zero_le_one (g_continuous (n := n)).continuousOn
      rwa [g0, g1] at this
  have bp : BijOn (g n) (Icc 1 (rad n)) (Icc 0 ((n : ℝ) - 1)) := by
    refine ⟨fun x hx => ⟨?_, ?_⟩, hanti.injOn, ?_⟩
    · rw [← g_rad hn]; exact hanti.antitoneOn hx (right_mem_Icc.2 hr) hx.2
    · rw [← g1]; exact hanti.antitoneOn (left_mem_Icc.2 hr) hx hx.1
    · have := intermediate_value_Icc' hr (g_continuous (n := n)).continuousOn
      rwa [g_rad hn, g1] at this
  obtain ⟨xm, cm, hm⟩ := inverse g_continuous bm
  obtain ⟨xp, cp, hp⟩ := inverse g_continuous bp
  have h0 : (0 : ℝ) ∈ Icc 0 ((n : ℝ) - 1) := ⟨le_rfl, by linarith⟩
  exact ⟨xm, xp, ⟨cm, bm.injOn (hm 0 h0).1 (by simp) (by rw [(hm 0 h0).2, g0]), hm⟩,
    ⟨cp, bp.injOn (hp 0 h0).1 (right_mem_Icc.2 hr) (by rw [(hp 0 h0).2, g_rad hn]), hp⟩⟩

/-! ### Step 3. The two roots near `1` -/

/-- A simple zero is a continuous function of the parameter. -/
theorem implicit {G : ℂ × ℂ → ℂ} (hG : ContDiff ℝ 1 G) {a b d : ℂ} (h0 : G (a, b) = 0)
    (hd : HasDerivAt (fun y => G (a, y)) d b) (hd0 : d ≠ 0) {W : Set ℂ} (hW : W ∈ 𝓝 b) :
    ∃ r > 0, ∃ ρ > 0, ∃ y : ℂ → ℂ, ContinuousOn y (Metric.ball a r) ∧
      ∀ x ∈ Metric.ball a r, y x ∈ W ∧ y x ∈ Metric.ball b ρ ∧
        ∀ z ∈ Metric.ball b ρ, G (x, z) = 0 ↔ z = y x := by
  have hinv : (Contractions.ImplicitFunction.dy G (a, b)).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.smulLeft (Units.mk0 _ hd0), ?_⟩
    have h1 : HasFDerivAt (fun y => G (a, y)) (Contractions.ImplicitFunction.dy G (a, b)) b :=
      ((hG.differentiable one_ne_zero (a, b)).hasFDerivAt).comp b (hasFDerivAt_prodMk_right a b)
    rw [h1.unique (hd.hasFDerivAt.restrictScalars ℝ)]
    ext; simp [Units.smul_def, mul_comm]
  obtain ⟨r, ρ, hr, hρ, -, y, ya, yc, hy⟩ :=
    Contractions.ImplicitFunction.graph isOpen_univ hG.contDiffOn (mem_univ (a, b)) h0 hinv
  have hc : y ⁻¹' W ∈ 𝓝 a :=
    (yc.continuousOn.continuousAt (Metric.ball_mem_nhds a hr)) (by rwa [ya])
  obtain ⟨r', hr', hsub⟩ := Metric.mem_nhds_iff.1 hc
  refine ⟨min r r', lt_min hr hr', ρ, hρ, y,
    yc.continuousOn.mono (Metric.ball_subset_ball (min_le_left _ _)), fun x hx => ?_⟩
  have hx1 := Metric.ball_subset_ball (min_le_left r r') hx
  exact ⟨hsub (Metric.ball_subset_ball (min_le_right r r') hx), (hy x hx1).1, (hy x hx1).2.1⟩

/-- The number `c = n(n-1)/2`. -/
noncomputable def cc (n : ℕ) : ℝ := (n : ℝ) * (n - 1) / 2

theorem cc_pos (hn : 2 ≤ n) : 0 < cc n := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact div_pos (mul_pos (by linarith) (by linarith)) two_pos

/-- `nx - xⁿ = n - 1 - c w² (1 + w e(w))` for `x = 1 + w`. -/
theorem expansion (hn : 2 ≤ n) : ∃ e : ℝ[X],
    (1 + X) ^ n - C (n : ℝ) * (1 + X) + C ((n : ℝ) - 1) = C (cc n) * X ^ 2 * (1 + X * e) := by
  let q : ℝ[X] := (1 + X) ^ n - C (n : ℝ) * (1 + X) + C ((n : ℝ) - 1) - C (cc n) * X ^ 2
  have hq : X ^ 3 ∣ q := by
    rw [X_pow_dvd_iff]
    intro d hd
    have h2 : ((n.choose 2 : ℕ) : ℝ) = cc n := by rw [Nat.cast_choose_two]; rfl
    interval_cases d <;>
      simp [q, coeff_one_add_X_pow, coeff_X_pow, mul_add, coeff_X, coeff_one, coeff_C, h2]
  obtain ⟨e, he⟩ := hq
  refine ⟨C (cc n)⁻¹ * e, ?_⟩
  have h1 : (C (cc n) * C (cc n)⁻¹ : ℝ[X]) = 1 := by
    rw [← C_mul, mul_inv_cancel₀ (cc_pos hn).ne', C_1]
  linear_combination he - X ^ 3 * e * h1

/-- The equation in the coordinate `w = x - 1`. -/
theorem shifted {e : ℝ[X]}
    (he : (1 + X) ^ n - C (n : ℝ) * (1 + X) + C ((n : ℝ) - 1) = C (cc n) * X ^ 2 * (1 + X * e))
    (t w : ℂ) :
    (fam n t).eval (1 + w) = t - ((n : ℂ) - 1) + cc n * w ^ 2 * (1 + w * aeval w e) := by
  have h := congrArg (aeval w) he
  simp only [map_add, map_sub, map_mul, map_pow, map_one, aeval_X, aeval_C] at h
  simp [fam] at h ⊢
  linear_combination h

/-- The point `t = n - 1 - c s²`. -/
noncomputable def pt (n : ℕ) (s : ℂ) : ℂ := (n : ℂ) - 1 - cc n * s ^ 2

/-- The two roots near `1` are `1 + s z₊(s)` and `1 + s z₋(s)` with `z₋(s) = -z₊(-s)`. -/
theorem two_roots (hn : 2 ≤ n) : ∃ d > 0, ∃ z : ℂ → ℂ, ContinuousOn z (Metric.ball 0 d) ∧
    ∀ s ∈ Metric.ball (0 : ℂ) d, z s ∈ Metric.ball 1 (1 / 2) ∧
      (fam n (pt n s)).IsRoot (1 + s * z s) ∧ (starRingEnd ℂ s = s → starRingEnd ℂ (z s) = z s) := by
  obtain ⟨e, he⟩ := expansion hn
  let G : ℂ × ℂ → ℂ := fun p => p.2 ^ 2 * (1 + p.1 * p.2 * aeval (p.1 * p.2) e) - 1
  have hE : ContDiff ℝ 1 fun w : ℂ => aeval w e := by
    have : ContDiff ℂ 1 fun w : ℂ => aeval w (e.map (algebraMap ℝ ℂ)) := contDiff_aeval _ _
    simpa using this.restrict_scalars ℝ
  have hG : ContDiff ℝ 1 G := by
    have : ContDiff ℝ 1 fun p : ℂ × ℂ => aeval (p.1 * p.2) e := hE.comp (by fun_prop)
    fun_prop
  have hd : HasDerivAt (fun y => G (0, y)) 2 1 := by
    have : (fun y => G (0, y)) = fun y => y ^ 2 - 1 := by ext y; simp [G]
    rw [this]; simpa using (hasDerivAt_pow 2 (1 : ℂ)).sub_const 1
  obtain ⟨r, hr, ρ, hρ, z, zc, hz⟩ := implicit hG (by simp [G]) hd two_ne_zero
    (Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))
  refine ⟨r, hr, z, zc, fun s hs => ⟨(hz s hs).1, ?_, fun hreal => ?_⟩⟩
  · have h : G (s, z s) = 0 := ((hz s hs).2.2 _ (hz s hs).2.1).2 rfl
    rw [IsRoot.def, shifted he, pt]
    linear_combination (cc n : ℂ) * s ^ 2 * h
  · have h : G (s, z s) = 0 := ((hz s hs).2.2 _ (hz s hs).2.1).2 rfl
    refine ((hz s hs).2.2 _ ?_).1 ?_
    · have := (hz s hs).2.1
      rw [Metric.mem_ball, Complex.dist_eq] at this ⊢
      rwa [← map_one (starRingEnd ℂ), ← map_sub, Complex.norm_conj]
    · have := congrArg (starRingEnd ℂ) h
      simp only [G, map_sub, map_mul, map_add, map_one, map_pow, map_zero, ← aeval_conj,
        hreal] at this
      exact this

/-! ### Step 4. The other roots -/

/-- `f_{n-1} = (x - 1)² h` where `h` has `n - 2` different roots, and `1` is not among them. -/
theorem others (hn : 2 ≤ n) : ∃ S : Finset ℂ, S.card = n - 2 ∧ 1 ∉ S ∧
    ∀ ρ ∈ S, (fam n ((n : ℂ) - 1)).IsRoot ρ ∧ ρ ^ (n - 1) ≠ 1 := by
  obtain ⟨e, he⟩ := expansion hn
  let h : ℂ[X] := C (cc n : ℂ) * (1 + (X - 1) * (e.map (algebraMap ℝ ℂ)).comp (X - 1))
  have hf : fam n ((n : ℂ) - 1) = (X - 1) ^ 2 * h := by
    refine Polynomial.funext fun x => ?_
    have := shifted he ((n : ℂ) - 1) (x - 1)
    rw [add_sub_cancel] at this
    rw [this]
    simp [h, eval_comp, aeval_def, eval_map]
    ring
  have h1 : h.eval 1 ≠ 0 := by
    simpa [h] using (cc_pos hn).ne'
  have h0 : h ≠ 0 := by rintro h'; simp [h'] at h1
  have hX : (X - 1 : ℂ[X]) ≠ 0 := X_sub_C_ne_zero 1
  have hdeg : h.natDegree = n - 2 := by
    have := fam_natDegree hn ((n : ℂ) - 1)
    rw [hf, natDegree_mul (pow_ne_zero _ hX) h0, natDegree_pow,
      show (X - 1 : ℂ[X]).natDegree = 1 from natDegree_X_sub_C 1] at this
    omega
  clear_value h
  have hone {ρ : ℂ} (hr : (fam n ((n : ℂ) - 1)).IsRoot ρ) (hp : ρ ^ (n - 1) = 1) : ρ = 1 := by
    have h2 : ρ ^ n = ρ ^ (n - 1) * ρ := by rw [← pow_succ]; congr 1; omega
    rw [root_iff, h2, hp] at hr
    have : ((n : ℂ) - 1) * (1 - ρ) = 0 := by linear_combination hr
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (nsub_ne hn)
    · exact (sub_eq_zero.1 h).symm
  have hroot {ρ : ℂ} (hr : h.IsRoot ρ) : (fam n ((n : ℂ) - 1)).IsRoot ρ := by
    rw [IsRoot.def, hf, eval_mul, hr.eq_zero, mul_zero]
  have hsep : h.Separable := by
    rw [Polynomial.Separable, isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
    intro x
    by_contra! hx
    simp only [coe_aeval_eq_eval] at hx
    have hp : (derivative (fam n ((n : ℂ) - 1))).IsRoot x := by
      rw [hf, IsRoot.def, derivative_mul, eval_add, eval_mul, eval_mul, hx.1, hx.2]; simp
    have := hone (hroot hx.1) ((multiple_iff hn).1 ⟨hroot hx.1, hp⟩).1
    rw [this] at hx
    exact h1 hx.1
  classical
  refine ⟨h.roots.toFinset, ?_, by simpa [h0] using h1, fun ρ hρ => ?_⟩
  · rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep),
      ← (IsAlgClosed.splits h).natDegree_eq_card_roots, hdeg]
  · have hr : h.IsRoot ρ := by simpa [h0] using hρ
    exact ⟨hroot hr, fun hp => h1 (hone (hroot hr) hp ▸ hr)⟩

theorem pt_continuous : Continuous (pt n) := by unfold pt; fun_prop

/-- For small `s ≠ 0` the `n` different roots of `f_t`, `t = n - 1 - c s²`, are the two near `1`
and one near each other root of `f_{n-1}`, and the latter are continuous functions of `t`. -/
theorem near (hn : 2 ≤ n) : ∃ d > 0, ∃ z : ℂ → ℂ, ∃ S : Finset ℂ, ∃ y : ℂ → ℂ → ℂ,
    ContinuousOn z (Metric.ball 0 d) ∧
    (∀ ρ ∈ S, ContinuousOn (fun s => y ρ (pt n s)) (Metric.ball 0 d)) ∧
    ∀ s ∈ Metric.ball (0 : ℂ) d, z s ∈ Metric.ball 1 (1 / 2) ∧
      (starRingEnd ℂ s = s → starRingEnd ℂ (z s) = z s) ∧
      (fam n (pt n s)).IsRoot (1 + s * z s) ∧ (fam n (pt n s)).IsRoot (1 - s * z (-s)) ∧
      (∀ ρ ∈ S, (fam n (pt n s)).IsRoot (y ρ (pt n s))) ∧
      (s ≠ 0 → pt n s ∈ B n ∧ ∀ x, (fam n (pt n s)).IsRoot x →
        x = 1 + s * z s ∨ x = 1 - s * z (-s) ∨ ∃ ρ ∈ S, x = y ρ (pt n s)) := by
  classical
  obtain ⟨d₁, hd₁, z, zc, hz⟩ := two_roots hn
  obtain ⟨S, hS, h1S, hroot⟩ := others hn
  -- disjoint neighbourhoods of the roots of `f_{n-1}`
  obtain ⟨U, hU, hdis⟩ := (insert 1 S : Finset ℂ).finite_toSet.t2_separation
  -- the simple roots as functions of `t`
  have key (ρ : ℂ) : ∃ r > 0, ∃ y : ℂ → ℂ, ρ ∈ S →
      ContinuousOn y (Metric.ball ((n : ℂ) - 1) r) ∧
      ∀ t ∈ Metric.ball ((n : ℂ) - 1) r, y t ∈ U ρ ∧ (fam n t).IsRoot (y t) := by
    by_cases hρ : ρ ∈ S
    · let G : ℂ × ℂ → ℂ := fun p => p.2 ^ n - n * p.2 + p.1
      have hG : ContDiff ℝ 1 G := by fun_prop
      have hd : HasDerivAt (fun y => G ((n : ℂ) - 1, y))
          ((derivative (fam n ((n : ℂ) - 1))).eval ρ) ρ := by
        have := (fam n ((n : ℂ) - 1)).hasDerivAt ρ
        convert this using 1
        ext y; simp [G, fam]
      have hd0 : (derivative (fam n ((n : ℂ) - 1))).eval ρ ≠ 0 := fun h =>
        (hroot ρ hρ).2 ((multiple_iff hn).1 ⟨(hroot ρ hρ).1, h⟩).1
      obtain ⟨r, hr, _, _, y, yc, hy⟩ := implicit hG (root_iff.1 (hroot ρ hρ).1) hd hd0
        ((hU ρ).2.mem_nhds (hU ρ).1)
      exact ⟨r, hr, y, fun _ => ⟨yc, fun t ht => ⟨(hy t ht).1,
        root_iff.2 (((hy t ht).2.2 _ (hy t ht).2.1).2 rfl)⟩⟩⟩
    · exact ⟨1, one_pos, 0, fun h => absurd h hρ⟩
  choose r hr y hy using key
  -- a small disc for `s`
  have hN : (Metric.ball (0 : ℂ) d₁ ∩ pt n ⁻¹' ⋂ ρ ∈ S, Metric.ball ((n : ℂ) - 1) (r ρ)) ∈ 𝓝 0 := by
    refine Filter.inter_mem (Metric.ball_mem_nhds _ hd₁) (pt_continuous.continuousAt ?_)
    rw [show pt n 0 = (n : ℂ) - 1 by simp [pt]]
    exact (Filter.biInter_finset_mem S).2 fun ρ _ => Metric.ball_mem_nhds _ (hr ρ)
  obtain ⟨d₂, hd₂, hsub⟩ := Metric.mem_nhds_iff.1 hN
  obtain ⟨η, hη, hηU⟩ := Metric.mem_nhds_iff.1 ((hU 1).2.mem_nhds (hU 1).1)
  have hd : ∀ s ∈ Metric.ball (0 : ℂ) (min d₂ (η / 2)), s ∈ Metric.ball (0 : ℂ) d₁ ∧
      (∀ ρ ∈ S, pt n s ∈ Metric.ball ((n : ℂ) - 1) (r ρ)) ∧ 1 + s * z s ∈ U 1 := by
    intro s hs
    have h1 := hsub (Metric.ball_subset_ball (min_le_left _ _) hs)
    refine ⟨h1.1, fun ρ hρ => mem_iInter₂.1 h1.2 ρ hρ, hηU ?_⟩
    have h2 : ‖s‖ < η / 2 := by simpa using Metric.ball_subset_ball (min_le_right _ _) hs
    have h3 := (hz s h1.1).1
    rw [Metric.mem_ball, Complex.dist_eq] at h3
    have h4 : ‖z s‖ ≤ 2 := by
      have := norm_add_le (z s - 1) 1
      rw [sub_add_cancel, norm_one] at this; linarith
    rw [Metric.mem_ball, Complex.dist_eq, add_sub_cancel_left, norm_mul]
    nlinarith [norm_nonneg s]
  have hneg {s : ℂ} {d : ℝ} (hs : s ∈ Metric.ball (0 : ℂ) d) : -s ∈ Metric.ball (0 : ℂ) d := by
    simpa using hs
  have hpt (s : ℂ) : pt n (-s) = pt n s := by simp [pt]
  refine ⟨min d₂ (η / 2), lt_min hd₂ (by linarith), z, S, y, zc.mono fun s hs => (hd s hs).1,
    fun ρ hρ => ((hy ρ hρ).1).comp pt_continuous.continuousOn fun s hs => (hd s hs).2.1 ρ hρ,
    fun s hs => ?_⟩
  have ha := (hz s (hd s hs).1).2.1
  have hb := (hz (-s) (hd _ (hneg hs)).1).2.1
  rw [hpt, neg_mul, ← sub_eq_add_neg] at hb
  have hyr : ∀ ρ ∈ S, (fam n (pt n s)).IsRoot (y ρ (pt n s)) := fun ρ hρ =>
    ((hy ρ hρ).2 _ ((hd s hs).2.1 ρ hρ)).2
  refine ⟨(hz s (hd s hs).1).1, (hz s (hd s hs).1).2.2, ha, hb, hyr, fun hs0 => ?_⟩
  -- these are `n` different roots
  have hUa := (hd s hs).2.2
  have hUb := (hd _ (hneg hs)).2.2
  rw [neg_mul, ← sub_eq_add_neg] at hUb
  have hUy : ∀ ρ ∈ S, y ρ (pt n s) ∈ U ρ := fun ρ hρ =>
    ((hy ρ hρ).2 _ ((hd s hs).2.1 ρ hρ)).1
  have hne {ρ ρ' x : ℂ} (h : ρ ∈ insert 1 S) (h' : ρ' ∈ insert 1 S) (hx : x ∈ U ρ)
      (hx' : x ∈ U ρ') : ρ = ρ' := by
    by_contra hcon
    exact Set.disjoint_left.1 (hdis (by exact_mod_cast h) (by exact_mod_cast h') hcon) hx hx'
  have hy1 : ∀ x ∈ U 1, x ∉ S.image fun ρ => y ρ (pt n s) := by
    intro x hx hx'
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.1 hx'
    exact h1S (hne (by simp) (by simp [hρ]) hx (hUy ρ hρ) ▸ hρ)
  have hab : 1 + s * z s ≠ 1 - s * z (-s) := by
    intro h
    have h0 : s * (z s + z (-s)) = 0 := by linear_combination h
    have h0 := (mul_eq_zero.1 h0).resolve_left hs0
    have h1 := (hz s (hd s hs).1).1
    have h2 := (hz (-s) (hd _ (hneg hs)).1).1
    rw [Metric.mem_ball, Complex.dist_eq] at h1 h2
    have h3 := norm_add_le (z s - 1) (z (-s) - 1)
    rw [show z s - 1 + (z (-s) - 1) = -2 by linear_combination h0] at h3
    norm_num at h3
    linarith
  let R : Finset ℂ := insert (1 + s * z s) (insert (1 - s * z (-s))
    (S.image fun ρ => y ρ (pt n s)))
  have hR : R.card = n := by
    rw [Finset.card_insert_of_notMem (by
      rw [Finset.mem_insert, not_or]; exact ⟨hab, hy1 _ hUa⟩),
      Finset.card_insert_of_notMem (hy1 _ hUb), Finset.card_image_of_injOn, hS]
    · omega
    · intro ρ hρ ρ' hρ' h
      have hρ : ρ ∈ S := hρ
      have hρ' : ρ' ∈ S := hρ'
      have h : y ρ (pt n s) = y ρ' (pt n s) := h
      exact hne (by simp [hρ]) (by simp [hρ']) (hUy ρ hρ) (h ▸ hUy ρ' hρ')
  have hm (x : ℂ) : x ∈ (fam n (pt n s)).roots.toFinset ↔ (fam n (pt n s)).IsRoot x := by
    simp [(fam_monic hn _).ne_zero]
  have hRr : R = (fam n (pt n s)).roots.toFinset := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => (hm x).2 ?_) ?_
    · simp only [R, Finset.mem_insert, Finset.mem_image] at hx
      rcases hx with rfl | rfl | ⟨ρ, hρ, rfl⟩
      exacts [ha, hb, hyr ρ hρ]
    · rw [hR]
      exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (fam_natDegree hn _).le)
  constructor
  · rw [← ncard_iff hn, show {x | (fam n (pt n s)).IsRoot x} = (R : Set ℂ) by
      ext x; rw [hRr]; exact (hm x).symm, Set.ncard_coe_finset, hR]
  · intro x hx
    have := (hm x).2 hx
    rw [← hRr] at this
    simp only [R, Finset.mem_insert, Finset.mem_image] at this
    rcases this with h | h | ⟨ρ, hρ, h⟩
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr ⟨ρ, hρ, h.symm⟩)]

/-! ### The loops -/

/-- The straight segment from `0` to the point `ω(n - 1 - ε)`. -/
noncomputable def seg (n : ℕ) (ω : ℂ) (ε : ℝ) : Path (0 : ℂ) (ω * ((n : ℂ) - 1 - ε)) where
  toFun s := ((s : ℝ) : ℂ) * (ω * ((n : ℂ) - 1 - ε))
  continuous_toFun :=
    (Complex.continuous_ofReal.comp continuous_subtypeVal).mul continuous_const
  source' := by change ((0 : ℝ) : ℂ) * _ = _; rw [Complex.ofReal_zero, zero_mul]
  target' := by change ((1 : ℝ) : ℂ) * _ = _; rw [Complex.ofReal_one, one_mul]

/-- The circle with the radius `ε` once round `ω(n - 1)`, from `ω(n - 1 - ε)`. -/
noncomputable def circ (n : ℕ) (ω : ℂ) (ε : ℝ) :
    Path (ω * ((n : ℂ) - 1 - ε)) (ω * ((n : ℂ) - 1 - ε)) where
  toFun s := ω * ((n : ℂ) - 1 - ε * Complex.exp (2 * Real.pi * (s : ℝ) * Complex.I))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp [Complex.exp_two_pi_mul_I]

/-- The segment, the circle, and the segment backwards. -/
noncomputable def loop (n : ℕ) (ω : ℂ) (ε : ℝ) : Path (0 : ℂ) 0 :=
  ((seg n ω ε).trans (circ n ω ε)).trans (seg n ω ε).symm

theorem trans_mem {X : Type*} [TopologicalSpace X] {a b c : X} {α : Path a b} {β : Path b c}
    {V : Set X} (h : ∀ s, α s ∈ V) (h' : ∀ s, β s ∈ V) (s : I) : α.trans β s ∈ V := by
  rw [Path.trans_apply]; split_ifs
  exacts [h _, h' _]

theorem real_root {t x : ℝ} (h : (fam n (t : ℂ)).IsRoot (x : ℂ)) : g n x = t := by
  rw [root_iff] at h
  have h : x ^ n - n * x + t = 0 := by exact_mod_cast h
  rw [g]; linear_combination -h

/-- The loop round `n - 1` exchanges `0` and `ⁿ⁻¹√n`, and the other roots return. -/
theorem loop_one (hn : 2 ≤ n) : ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    (∀ s, loop n 1 ε s ∈ B n) ∧ Moves n (loop n 1 ε) 0 (rad n) ∧
      Moves n (loop n 1 ε) (rad n) 0 ∧
      ∀ x, (fam n 0).IsRoot x → x ≠ 0 → x ≠ rad n → Moves n (loop n 1 ε) x x := by
  obtain ⟨d, hd, z, S, y, zc, yc, hall⟩ := near hn
  obtain ⟨xm, xp, ⟨cm, hm0, hm⟩, cp, hp0, hp⟩ := branches hn
  have hc := cc_pos hn
  have hn1 : (0 : ℝ) < n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  refine ⟨min (cc n * (min d (1 / 2)) ^ 2) (n - 1), lt_min (by positivity) hn1,
    fun ε hε hε' => ?_⟩
  -- `ε = c δ²`
  let δ : ℝ := √(ε / cc n)
  have hδ : 0 < δ := Real.sqrt_pos.2 (div_pos hε hc)
  have hδ2 : cc n * δ ^ 2 = ε := by
    rw [Real.sq_sqrt (div_pos hε hc).le]; field_simp
  have hδd : δ < min d (1 / 2) := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    refine lt_of_mul_lt_mul_left ?_ hc.le
    rw [hδ2]; exact hε'.trans_le (min_le_left _ _)
  have hδ1 : δ < d := hδd.trans_le (min_le_left _ _)
  have hδ3 : δ < 1 / 2 := hδd.trans_le (min_le_right _ _)
  clear_value δ
  let t₁ : ℝ := n - 1 - ε
  have ht₁ : 0 < t₁ := sub_pos.2 (hε'.trans_le (min_le_right _ _))
  have ht₁' : t₁ < n - 1 := by simp only [t₁]; linarith
  have hIcc (s : I) : (s : ℝ) * t₁ ∈ Icc 0 ((n : ℝ) - 1) :=
    ⟨mul_nonneg s.2.1 ht₁.le, (mul_le_of_le_one_left ht₁.le s.2.2).trans ht₁'.le⟩
  have hseg (s : I) : seg n 1 ε s = (((s : ℝ) * t₁ : ℝ) : ℂ) := by
    change ((s : ℝ) : ℂ) * (1 * ((n : ℂ) - 1 - ε)) = _
    simp only [t₁]; push_cast; ring
  -- half a turn of `s` is a turn of `t`
  let κ : I → ℂ := fun θ => δ * Complex.exp (Real.pi * (θ : ℝ) * Complex.I)
  have hκ : Continuous κ := by fun_prop
  have hκ0 : κ 0 = δ := by simp [κ]
  have hκ1 : κ 1 = -δ := by simp [κ, Complex.exp_pi_mul_I]
  have hκn (θ : I) : ‖κ θ‖ = δ := by
    have : ‖Complex.exp (Real.pi * (θ : ℝ) * Complex.I)‖ = 1 := by
      have := Complex.norm_exp_ofReal_mul_I (Real.pi * (θ : ℝ))
      rwa [Complex.ofReal_mul] at this
    simp only [κ]
    rw [norm_mul, this, mul_one, Complex.norm_real, Real.norm_of_nonneg hδ.le]
  have hκd (θ : I) : κ θ ∈ Metric.ball (0 : ℂ) d := by simpa [hκn] using hδ1
  have hκd' (θ : I) : -κ θ ∈ Metric.ball (0 : ℂ) d := by simpa [hκn] using hδ1
  have hκne (θ : I) : κ θ ≠ 0 := norm_ne_zero_iff.1 (by rw [hκn]; exact hδ.ne')
  have hcirc (θ : I) : circ n 1 ε θ = pt n (κ θ) := by
    change 1 * ((n : ℂ) - 1 - ε * Complex.exp (2 * Real.pi * (θ : ℝ) * Complex.I)) = _
    simp only [pt, κ]
    rw [mul_pow, ← Complex.exp_natCast_mul, ← hδ2]
    push_cast
    ring_nf
  have hcB (θ : I) : circ n 1 ε θ ∈ B n := by
    rw [hcirc]; exact ((hall _ (hκd θ)).2.2.2.2.2 (hκne θ)).1
  have hsB (s : I) : seg n 1 ε s ∈ B n := by
    rw [hseg]
    change _ ≠ _
    have h1 : ((s : ℝ) * t₁) ^ (n - 1) < ((n : ℝ) - 1) ^ (n - 1) :=
      pow_lt_pow_left₀ ((mul_le_of_le_one_left ht₁.le s.2.2).trans_lt ht₁')
        (mul_nonneg s.2.1 ht₁.le) (by omega)
    exact_mod_cast h1.ne
  -- the two roots at the beginning of the circle
  have hpt1 : pt n (δ : ℂ) = (t₁ : ℂ) := by
    simp only [pt, t₁, ← hδ2]; push_cast; ring
  have hdisc : ((δ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) d := hκ0 ▸ hκd 0
  have hdisc' : -((δ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) d := hκ0 ▸ hκd' 0
  have hreal {s : ℂ} (hs : s ∈ Metric.ball (0 : ℂ) d) (h : starRingEnd ℂ s = s) :
      ∃ u : ℝ, z s = u ∧ 1 / 2 < u ∧ u < 3 / 2 := by
    obtain ⟨u, hu⟩ := Complex.conj_eq_iff_real.1 ((hall s hs).2.1 h)
    have h1 := (hall s hs).1
    rw [hu, Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_lt] at h1
    exact ⟨u, hu, by linarith, by linarith⟩
  obtain ⟨u, hu, hu1, hu2⟩ := hreal hdisc (by simp)
  obtain ⟨v, hv, hv1, hv2⟩ := hreal hdisc' (by simp)
  have ht1I : t₁ ∈ Icc 0 ((n : ℝ) - 1) := ⟨ht₁.le, ht₁'.le⟩
  have hplus : 1 + (δ : ℂ) * z δ = (xp t₁ : ℂ) := by
    have h1 := (hall _ hdisc).2.2.1
    have h2 : 1 + (δ : ℂ) * z δ = ((1 + δ * u : ℝ) : ℂ) := by rw [hu]; push_cast; ring
    rw [hpt1, h2] at h1
    rw [h2, (g_anti hn).injOn (show (1 : ℝ) ≤ 1 + δ * u by nlinarith) (hp _ ht1I).1.1
      ((real_root h1).trans (hp _ ht1I).2.symm)]
  have hminus : 1 - (δ : ℂ) * z (-δ) = (xm t₁ : ℂ) := by
    have h1 := (hall _ hdisc).2.2.2.1
    have h2 : 1 - (δ : ℂ) * z (-δ) = ((1 - δ * v : ℝ) : ℂ) := by rw [hv]; push_cast; ring
    rw [hpt1, h2] at h1
    rw [h2, (g_mono hn).injOn (show 1 - δ * v ∈ Icc (0 : ℝ) 1 by constructor <;> nlinarith)
      (hm _ ht1I).1 ((real_root h1).trans (hm _ ht1I).2.symm)]
  -- the moves on the segment
  have sm : Moves n (seg n 1 ε) 0 (xm t₁) := by
    refine ⟨⟨fun s => (xm (s * t₁) : ℂ), Complex.continuous_ofReal.comp
      (cm.comp_continuous (by fun_prop) hIcc)⟩, by simp [hm0], by simp, fun s => ?_⟩
    rw [hseg]; exact g_root (hm _ (hIcc s)).2
  have sp : Moves n (seg n 1 ε) (rad n) (xp t₁) := by
    refine ⟨⟨fun s => (xp (s * t₁) : ℂ), Complex.continuous_ofReal.comp
      (cp.comp_continuous (by fun_prop) hIcc)⟩, by simp [hp0], by simp, fun s => ?_⟩
    rw [hseg]; exact g_root (hp _ (hIcc s)).2
  -- the moves on the circle
  have cpm : Moves n (circ n 1 ε) (xp t₁) (xm t₁) := by
    refine ⟨⟨fun θ => 1 + κ θ * z (κ θ), continuous_const.add
      (hκ.mul (zc.comp_continuous hκ hκd))⟩, ?_, ?_, fun θ => ?_⟩
    · simp only [ContinuousMap.coe_mk, hκ0, hplus]
    · simp only [ContinuousMap.coe_mk, hκ1, ← hminus]; ring
    · rw [hcirc]; exact (hall _ (hκd θ)).2.2.1
  have cmp : Moves n (circ n 1 ε) (xm t₁) (xp t₁) := by
    refine ⟨⟨fun θ => 1 - κ θ * z (-κ θ), continuous_const.sub
      (hκ.mul (zc.comp_continuous hκ.neg hκd'))⟩, ?_, ?_, fun θ => ?_⟩
    · simp only [ContinuousMap.coe_mk, hκ0, hminus]
    · simp only [ContinuousMap.coe_mk, hκ1, ← hplus, neg_neg]; ring
    · rw [hcirc]; exact (hall _ (hκd θ)).2.2.2.1
  refine ⟨trans_mem (trans_mem hsB hcB) fun s => hsB _,
    moves_trans id (moves_trans id sm cmp) (moves_symm id sp),
    moves_trans id (moves_trans id sp cpm) (moves_symm id sm), fun x hx hx0 hxr => ?_⟩
  -- another root arrives at another root, which returns
  obtain ⟨x', hx', hrt⟩ := moves_exists hn hsB hx
  have back {w : ℂ} (h : Moves n (seg n 1 ε) w x') : x = w :=
    moves_unique hn (γ := (seg n 1 ε).symm) (fun s => hsB _) (moves_symm id hx') (moves_symm id h)
  have e1 : (1 : ℂ) * ((n : ℂ) - 1 - ε) = pt n (κ 0) := by rw [← hcirc]; simp
  rw [e1] at hrt
  rcases ((hall _ (hκd 0)).2.2.2.2.2 (hκne 0)).2 x' hrt with h | h | ⟨ρ, hρ, h⟩
  · rw [hκ0, hplus] at h; subst h; exact absurd (back sp) hxr
  · rw [hκ0, hminus] at h; subst h; exact absurd (back sm) hx0
  · have hret : Moves n (circ n 1 ε) x' x' := by
      refine ⟨⟨fun θ => y ρ (pt n (κ θ)), (yc ρ hρ).comp_continuous hκ hκd⟩, h.symm, ?_,
        fun θ => ?_⟩
      · rw [h]; simp only [ContinuousMap.coe_mk]; rw [← hcirc, ← hcirc]; simp
      · rw [hcirc]; exact (hall _ (hκd θ)).2.2.2.2.1 ρ hρ
    exact moves_trans id (moves_trans id hx' hret) (moves_symm id hx')

/-! ### Step 5. The other points -/

theorem root_smul (hn : 2 ≤ n) {ω : ℂ} (hω : ω ^ (n - 1) = 1) {t x : ℂ}
    (h : (fam n t).IsRoot x) : (fam n (ω * t)).IsRoot (ω * x) := by
  have h2 : ω ^ n = ω := by
    rw [show n = n - 1 + 1 by omega, pow_succ, hω, one_mul]
  rw [root_iff] at h ⊢
  rw [mul_pow, h2]; linear_combination ω * h

theorem moves_smul (hn : 2 ≤ n) {ω : ℂ} (hω : ω ^ (n - 1) = 1) {γ : I → ℂ} {x y : ℂ}
    (h : Moves n γ x y) : Moves n (fun s => ω * γ s) (ω * x) (ω * y) := by
  obtain ⟨ξ, h0, h1, hξ⟩ := h
  exact ⟨⟨fun s => ω * ξ s, by fun_prop⟩, by simp [h0], by simp [h1], fun s =>
    root_smul hn hω (hξ s)⟩

theorem loop_smul (ω : ℂ) (ε : ℝ) : (loop n ω ε : I → ℂ) = fun s => ω * loop n 1 ε s := by
  ext s
  simp only [loop, Path.trans_apply, Path.symm_apply]
  split_ifs <;> simp [seg, circ] <;> ring

/-- The roots of `f_0`. -/
theorem roots_zero (hn : 2 ≤ n) {x : ℂ} :
    (fam n 0).IsRoot x ↔ x = 0 ∨ ∃ ω : ℂ, ω ^ (n - 1) = 1 ∧ x = ω * rad n := by
  have hr : (rad n : ℂ) ^ (n - 1) = n := by exact_mod_cast rad_pow hn
  have hr0 : (rad n : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans (one_lt_rad hn)).ne'
  have h0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have h2 : x ^ n = x ^ (n - 1) * x := by rw [← pow_succ]; congr 1; omega
  rw [root_iff, h2, add_zero, ← sub_mul, mul_eq_zero, or_comm, sub_eq_zero]
  refine or_congr_right ⟨fun h => ⟨x / rad n, ?_, by field_simp⟩, ?_⟩
  · rw [div_pow, h, hr, div_self h0]
  · rintro ⟨ω, h, rfl⟩; rw [mul_pow, h, hr, one_mul]

/-- Part (b): small loops round `(n - 1)ω` exchange `0` and `r_ω`. -/
theorem exchange (hn : 2 ≤ n) : ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    ∀ ω : ℂ, ω ^ (n - 1) = 1 →
    (∀ s, loop n ω ε s ∈ B n) ∧ Moves n (loop n ω ε) 0 (ω * rad n) ∧
      Moves n (loop n ω ε) (ω * rad n) 0 ∧
      ∀ x, (fam n 0).IsRoot x → x ≠ 0 → x ≠ ω * rad n → Moves n (loop n ω ε) x x := by
  obtain ⟨ε₀, h0, h⟩ := loop_one hn
  refine ⟨ε₀, h0, fun ε hε hε' ω hω => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := h ε hε hε'
  have hω0 : ω ≠ 0 := by
    rintro rfl; rw [zero_pow (by omega)] at hω; exact zero_ne_one hω
  rw [loop_smul]
  refine ⟨fun s => ?_, by simpa using moves_smul hn hω h2, by simpa using moves_smul hn hω h3,
    fun x hx hx0 hxr => ?_⟩
  · have := h1 s
    change (_ * _) ^ _ ≠ _
    rwa [mul_pow, hω, one_mul]
  · have hω' : ω⁻¹ ^ (n - 1) = 1 := by rw [inv_pow, hω, inv_one]
    have := moves_smul hn hω (h4 (ω⁻¹ * x) (by simpa using root_smul hn hω' hx) (by simp [hω0, hx0])
      fun h => hxr (by rw [← h]; field_simp))
    simpa [hω0] using this

/-! ### Step 6. All permutations -/

/-- The point `0` of `B`. -/
def origin (hn : 2 ≤ n) : B n := ⟨0, by
  change _ ≠ _
  rw [zero_pow (by omega)]; exact (pow_ne_zero _ (nsub_ne hn)).symm⟩

/-- The roots of `f_0`. -/
abbrev Rts (n : ℕ) := {x : ℂ // (fam n 0).IsRoot x}

theorem moves_const {a : B n} {x : ℂ} (h : (fam n a).IsRoot x) :
    Moves n (fun s => ((Path.refl a) s : ℂ)) x x :=
  ⟨ContinuousMap.const I x, rfl, rfl, fun _ => h⟩

/-- Part (c): every permutation of the roots of `f_0` comes from a loop in `B` at `0`. -/
theorem permutation (hn : 2 ≤ n) (π : Equiv.Perm (Rts n)) :
    ∃ γ : Path (origin hn) (origin hn), ∀ x : Rts n, Moves n (fun s => (γ s : ℂ)) x (π x) := by
  classical
  have : Finite (Rts n) := by
    refine Nat.finite_of_card_ne_zero ?_
    have : Nat.card (Rts n) = n := (ncard_iff hn).2 (origin hn).2
    omega
  let P : Equiv.Perm (Rts n) → Prop := fun π =>
    ∃ γ : Path (origin hn) (origin hn), ∀ x : Rts n, Moves n (fun s => (γ s : ℂ)) x (π x)
  -- one loop after another
  have hmul {κ μ} (h : P κ) (h' : P μ) : P (κ * μ) := by
    obtain ⟨α, hα⟩ := h
    obtain ⟨β, hβ⟩ := h'
    exact ⟨β.trans α, fun x => moves_trans Subtype.val (hβ x) (hα _)⟩
  -- the exchanges of `0` with another root
  let o : Rts n := ⟨0, (roots_zero hn).2 (Or.inl rfl)⟩
  have hsw (a : Rts n) (ha : a ≠ o) : P (Equiv.swap o a) := by
    obtain ⟨ε₀, h0, h⟩ := exchange hn
    obtain ⟨ω, hω, hx⟩ := ((roots_zero hn).1 a.2).resolve_left fun h => ha (Subtype.ext h)
    obtain ⟨h1, h2, h3, h4⟩ := h (ε₀ / 2) (by linarith) (by linarith) ω hω
    refine ⟨⟨⟨fun s => ⟨loop n ω (ε₀ / 2) s, h1 s⟩, by fun_prop⟩, Subtype.ext (by simp [origin]),
      Subtype.ext (by simp [origin])⟩, fun x => ?_⟩
    change Moves n (loop n ω (ε₀ / 2)) _ _
    by_cases hxo : x = o
    · rw [hxo, Equiv.swap_apply_left, hx]; exact h2
    by_cases hxa : x = a
    · rw [hxa, Equiv.swap_apply_right, hx]; exact h3
    · rw [Equiv.swap_apply_of_ne_of_ne hxo hxa]
      exact h4 x x.2 (fun h => hxo (Subtype.ext h)) fun h => hxa (Subtype.ext (h.trans hx.symm))
  -- they generate all permutations
  have hall (x y : Rts n) (hxy : x ≠ y) : P (Equiv.swap x y) := by
    by_cases hx : x = o
    · subst hx; exact hsw y hxy.symm
    by_cases hy : y = o
    · subst hy; rw [Equiv.swap_comm]; exact hsw x hxy
    · have := Equiv.swap_apply_apply (Equiv.swap o x) o y
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hy hxy.symm, Equiv.swap_inv] at this
      rw [this]
      exact hmul (hmul (hsw x hx) (hsw y hy)) (hsw x hx)
  change P π
  refine Equiv.Perm.swap_induction_on π ⟨Path.refl _, fun x => moves_const x.2⟩ ?_
  exact fun f x y hxy hf => hmul (hall x y hxy) hf

/-- The number of excluded points. -/
theorem card_compl (hn : 2 ≤ n) : (B n)ᶜ.ncard = n - 1 := by
  have h : (B n)ᶜ = (fun ω : ℂ => ((n : ℂ) - 1) * ω) '' (nthRootsFinset (n - 1) (1 : ℂ) : Set ℂ) := by
    ext t
    rw [mem_compl_iff, compl_B hn]
    simp only [mem_image, Finset.mem_coe, mem_nthRootsFinset (by omega : 0 < n - 1)]
    exact ⟨fun ⟨ω, h, h'⟩ => ⟨ω, h, h'.symm⟩, fun ⟨ω, h, h'⟩ => ⟨ω, h, h'.symm⟩⟩
  rw [h, Set.ncard_image_of_injective _ (mul_right_injective₀ (nsub_ne hn)), Set.ncard_coe_finset,
    (Complex.isPrimitiveRoot_exp (n - 1) (by omega)).card_nthRootsFinset]

/-- `fld.parameter.star.proof`. Let `n ≥ 2`, `f_t = xⁿ - nx + t` and `B = {t : tⁿ⁻¹ ≠ (n-1)ⁿ⁻¹}`,
the plane without the `n - 1` points `(n - 1)ω` with `ωⁿ⁻¹ = 1`.
(a) `f_t` has `n` different roots exactly if `t ∈ B`, and along a path in `B` each root is followed
in exactly one continuous way.
(b) The roots of `f_0` are `0` and `r_ω = ω ⁿ⁻¹√n`. For all small `ε` the loop on the segment to
`(n - 1 - ε)ω`, once round `(n - 1)ω` on the circle with the radius `ε` and back lies in `B`; it
exchanges `0` and `r_ω`, and each other root returns.
(c) Every permutation of the roots of `f_0` comes from a loop in `B` at `0`. -/
theorem star (hn : 2 ≤ n) :
    ((∀ t, t ∉ B n ↔ ∃ ω : ℂ, ω ^ (n - 1) = 1 ∧ t = ((n : ℂ) - 1) * ω) ∧ (B n)ᶜ.ncard = n - 1 ∧
      (∀ t, {x | (fam n t).IsRoot x}.ncard = n ↔ t ∈ B n) ∧
      ∀ (γ : C(I, B n)) (x : ℂ), (fam n (γ 0)).IsRoot x →
        ∃! ξ : C(I, ℂ), ξ 0 = x ∧ ∀ s, (fam n (γ s)).IsRoot (ξ s)) ∧
    ((0 < rad n ∧ rad n ^ (n - 1) = n ∧
        ∀ x, (fam n 0).IsRoot x ↔ x = 0 ∨ ∃ ω : ℂ, ω ^ (n - 1) = 1 ∧ x = ω * rad n) ∧
      ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ ω : ℂ, ω ^ (n - 1) = 1 →
        (∀ s, loop n ω ε s ∈ B n) ∧ Moves n (loop n ω ε) 0 (ω * rad n) ∧
          Moves n (loop n ω ε) (ω * rad n) 0 ∧
          ∀ x, (fam n 0).IsRoot x → x ≠ 0 → x ≠ ω * rad n → Moves n (loop n ω ε) x x) ∧
    ∀ π : Equiv.Perm (Rts n), ∃ γ : Path (origin hn) (origin hn),
      ∀ x : Rts n, Moves n (fun s => (γ s : ℂ)) x (π x) :=
  ⟨⟨fun _ => compl_B hn, card_compl hn, fun _ => ncard_iff hn, fun γ _ hx => follow hn γ hx⟩,
    ⟨⟨zero_lt_one.trans (one_lt_rad hn), rad_pow hn, fun _ => roots_zero hn⟩, exchange hn⟩,
    permutation hn⟩

end Arche.Lessons.Next.N3Radicals.Star
