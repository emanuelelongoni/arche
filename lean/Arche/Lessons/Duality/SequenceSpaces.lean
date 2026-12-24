import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Basic.Real.ConjExponents
import Mathlib.Tactic
import Arche.Lessons.Duality.Shared
import Arche.Lessons.Duality.Extension

/-! The dual spaces of `ℓ^p` for `1 ≤ p < ∞` and of `c₀`, and a continuous linear function on
`ℓ^∞` that is not given by a summable sequence. -/

namespace Arche.Lessons.Duality.SequenceSpaces

open Set Filter Topology Shared
open scoped ENNReal

/-! ### Step 1. Test with the best finite sequence -/

/-- The value of `φ` at a finite sequence. -/
theorem apply_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : E →L[ℝ] ℝ)
    (e : ℕ → E) (s : Finset ℕ) (a : ℕ → ℝ) :
    φ (∑ n ∈ s, a n • e n) = ∑ n ∈ s, a n * φ (e n) := by
  simp

/-- Step 1 for `p = 1`: `|y n| = |φ (e n)| ≤ ‖φ‖`. -/
theorem test_one (φ : ell 1 →L[ℝ] ℝ) :
    ∃ y : ell ∞, (∀ n, y n = φ (unitSeq 1 n)) ∧ ‖y‖ ≤ ‖φ‖ := by
  have h (n : ℕ) : ‖φ (unitSeq 1 n)‖ ≤ ‖φ‖ := by
    have := φ.le_opNorm (unitSeq 1 n)
    rwa [unitSeq, lp.norm_single one_pos, norm_one, mul_one] at this
  exact ⟨⟨fun n => φ (unitSeq 1 n), memℓp_infty ⟨‖φ‖, by rintro _ ⟨n, rfl⟩; exact h n⟩⟩,
    fun _ => rfl, lp.norm_le_of_forall_le (norm_nonneg _) h⟩

/-- Step 1 for `1 < p < ∞`: the finite sequence `|y n| ^ (q - 1) * sgn (y n)`. -/
theorem test_middle {p q : ℝ≥0∞} [Fact (1 ≤ p)] (h : p.toReal.HolderConjugate q.toReal)
    (φ : ell p →L[ℝ] ℝ) :
    ∃ y : ell q, (∀ n, y n = φ (unitSeq p n)) ∧ ‖y‖ ≤ ‖φ‖ := by
  set P := p.toReal
  set Q := q.toReal
  have hP : 0 < P := h.pos
  have hQ : 0 < Q := h.symm.pos
  have hQ1 : 0 < Q - 1 := h.symm.sub_one_pos
  let y : ℕ → ℝ := fun n => φ (unitSeq p n)
  have bound (s : Finset ℕ) : ∑ n ∈ s, ‖y n‖ ^ Q ≤ ‖φ‖ ^ Q := by
    let x : ℕ → ℝ := fun n => |y n| ^ (Q - 1) * SignType.sign (y n)
    set S := ∑ n ∈ s, ‖y n‖ ^ Q with hS
    have S0 : 0 ≤ S := Finset.sum_nonneg fun n _ => by positivity
    -- the value of `φ` is the sum of the `|y n| ^ q`
    have value : φ (∑ n ∈ s, x n • unitSeq p n) = S := by
      rw [apply_sum, hS]
      refine Finset.sum_congr rfl fun n _ => ?_
      change |y n| ^ (Q - 1) * SignType.sign (y n) * y n = _
      rw [mul_assoc, sign_mul_self, Real.norm_eq_abs]
      nth_rewrite 2 [← Real.rpow_one |y n|]
      rw [← Real.rpow_add' (abs_nonneg _) (by linarith), sub_add_cancel]
    -- the norm of the sequence is the root of the same sum, since `(q - 1) p = q`
    have normx : ‖∑ n ∈ s, x n • unitSeq p n‖ ^ P = S := by
      have e : ∑ n ∈ s, x n • unitSeq p n = ∑ n ∈ s, lp.single p n (x n) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [unitSeq, ← lp.single_smul, smul_eq_mul, mul_one]
      rw [e, lp.norm_sum_single hP, hS]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hx : ‖x n‖ = |y n| ^ (Q - 1) := by
        change |(|y n| ^ (Q - 1) * SignType.sign (y n))| = _
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ |y n| ^ (Q - 1))]
        by_cases h0 : y n = 0
        · simp [h0, Real.zero_rpow hQ1.ne']
        · rcases lt_or_gt_of_ne h0 with h1 | h1 <;> simp [h1]
      rw [hx, ← Real.rpow_mul (abs_nonneg _), h.symm.sub_one_mul_conj, Real.norm_eq_abs]
    have le := (le_abs_self _).trans (φ.le_opNorm (∑ n ∈ s, x n • unitSeq p n))
    rw [value] at le
    -- divide by the norm
    rcases S0.eq_or_lt with h0 | h0
    · rw [← h0]
      positivity
    have hx : ‖∑ n ∈ s, x n • unitSeq p n‖ = S ^ (1 / P) := by
      rw [← normx, one_div, Real.rpow_rpow_inv (norm_nonneg _) hP.ne']
    have split : S = S ^ (1 / Q) * S ^ (1 / P) := by
      rw [← Real.rpow_add h0, one_div, one_div, h.symm.inv_add_inv_eq_one, Real.rpow_one]
    have root : S ^ (1 / Q) ≤ ‖φ‖ := by
      rw [hx] at le
      nth_rewrite 1 [split] at le
      exact le_of_mul_le_mul_right le (by positivity)
    calc S = (S ^ (1 / Q)) ^ Q := by rw [one_div, Real.rpow_inv_rpow S0 hQ.ne']
      _ ≤ ‖φ‖ ^ Q := Real.rpow_le_rpow (by positivity) root hQ.le
  exact ⟨⟨y, memℓp_gen' bound⟩, fun _ => rfl,
    lp.norm_le_of_forall_sum_le hQ (norm_nonneg _) bound⟩

theorem abs_sign_le (t : ℝ) : |((SignType.sign t : SignType) : ℝ)| ≤ 1 := by
  rcases lt_trichotomy t 0 with h | h | h <;> simp [h]

/-- A finite sequence with entries of absolute value at most `1` has norm at most `1` in `c₀`. -/
theorem norm_finite_le (s : Finset ℕ) (x : ℕ → ℝ) (hx : ∀ n, |x n| ≤ 1) :
    ‖∑ n ∈ s, x n • unitSeq0 n‖ ≤ 1 := by
  have e : ((∑ n ∈ s, x n • unitSeq0 n : c0) : ell ∞) = ∑ n ∈ s, x n • unitSeq ∞ n := by
    rw [Submodule.coe_sum]
    rfl
  change ‖((∑ n ∈ s, x n • unitSeq0 n : c0) : ell ∞)‖ ≤ 1
  rw [e]
  refine lp.norm_le_of_forall_le zero_le_one fun m => ?_
  rw [sum_unit_apply]
  split_ifs
  · exact hx m
  · simp

/-- Step 1 for `c₀`: with the finite sequence of the signs. -/
theorem bound_zero (φ : c0 →L[ℝ] ℝ) (s : Finset ℕ) : ∑ n ∈ s, |φ (unitSeq0 n)| ≤ ‖φ‖ := by
  have value := apply_sum φ unitSeq0 s fun n => SignType.sign (φ (unitSeq0 n))
  simp only [sign_mul_self] at value
  rw [← value]
  refine (le_abs_self _).trans ((φ.le_opNorm _).trans ?_)
  exact mul_le_of_le_one_right (norm_nonneg φ) (norm_finite_le s _ fun n => abs_sign_le _)

/-- Step 1 for `c₀`: the values at the unit sequences are summable. -/
theorem test_zero (φ : c0 →L[ℝ] ℝ) :
    ∃ y : ell 1, (∀ n, y n = φ (unitSeq0 n)) ∧ ‖y‖ ≤ ‖φ‖ := by
  have bound (s : Finset ℕ) : ∑ n ∈ s, ‖φ (unitSeq0 n)‖ ^ (1 : ℝ≥0∞).toReal ≤
      ‖φ‖ ^ (1 : ℝ≥0∞).toReal := by
    simpa only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using bound_zero φ s
  exact ⟨⟨fun n => φ (unitSeq0 n), memℓp_gen' bound⟩, fun _ => rfl,
    lp.norm_le_of_forall_sum_le (by simp) (norm_nonneg φ) bound⟩

/-! ### Step 2. The dual spaces -/

/-- Hölder's inequality for a bounded and a summable sequence. -/
theorem holder_one (x : ell ∞) (y : ell 1) :
    (Summable fun n => x n * y n) ∧ |∑' n, x n * y n| ≤ ‖x‖ * ‖y‖ := by
  have sy : HasSum (fun n => ‖y n‖) ‖y‖ := by
    simpa using lp.hasSum_norm (p := 1) (by simp) y
  have le (n : ℕ) : ‖x n * y n‖ ≤ ‖x‖ * ‖y n‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero x n)
      (norm_nonneg _)
  have sm := sy.mul_left ‖x‖
  exact ⟨Summable.of_norm_bounded sm.summable le, tsum_of_norm_bounded sm le⟩

/-- Hölder's inequality for `1 < p < ∞`. -/
theorem holder_middle {p q : ℝ≥0∞} (h : p.toReal.HolderConjugate q.toReal)
    (x : ell p) (y : ell q) :
    (Summable fun n => x n * y n) ∧ |∑' n, x n * y n| ≤ ‖x‖ * ‖y‖ := by
  obtain ⟨s, le⟩ := lp.tsum_mul_le_mul_norm h x y
  simp only [← norm_mul] at s le
  exact ⟨s.of_norm, (norm_tsum_le_tsum_norm s).trans le⟩

/-- Step 2 for a normed space `E` of sequences, with the coordinates `c` and the unit sequences
`e`, in which every sequence is the limit of its finite parts. By Hölder's inequality `φ_y` is
defined, the first step gives `y` for every `φ`, and `φ` and `φ_y` agree on the finite sequences,
which are dense. -/
theorem dual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (c : E →ₗ[ℝ] ℕ → ℝ) (e : ℕ → E) (he : ∀ n m, c (e n) m = if m = n then 1 else 0)
    (dense : ∀ x, HasSum (fun n => c x n • e n) x)
    (holder : ∀ (x : E) (y : ell q),
      (Summable fun n => c x n * y n) ∧ |∑' n, c x n * y n| ≤ ‖x‖ * ‖y‖)
    (test : ∀ φ : E →L[ℝ] ℝ, ∃ y : ell q, (∀ n, y n = φ (e n)) ∧ ‖y‖ ≤ ‖φ‖) :
    ∃ Φ : ell q ≃ₗ[ℝ] (E →L[ℝ] ℝ),
      (∀ y x, HasSum (fun n => c x n * y n) (Φ y x)) ∧ ∀ y, ‖Φ y‖ = ‖y‖ := by
  -- the function `φ_y`, with `‖φ_y‖ ≤ ‖y‖`
  let L (y : ell q) : E →ₗ[ℝ] ℝ :=
    { toFun := fun x => ∑' n, c x n * y n
      map_add' := fun x x' => by
        rw [← (holder x y).1.tsum_add (holder x' y).1]
        exact tsum_congr fun n => by rw [map_add, Pi.add_apply, add_mul]
      map_smul' := fun t x => by
        rw [RingHom.id_apply, smul_eq_mul, ← tsum_mul_left]
        exact tsum_congr fun n => by rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc] }
  have hL (y : ell q) (x : E) : ‖L y x‖ ≤ ‖y‖ * ‖x‖ := by
    rw [mul_comm]
    exact (holder x y).2
  let F (y : ell q) : E →L[ℝ] ℝ := (L y).mkContinuous ‖y‖ (hL y)
  have Fsum (y : ell q) (x : E) : HasSum (fun n => c x n * y n) (F y x) := (holder x y).1.hasSum
  have Fle (y : ell q) : ‖F y‖ ≤ ‖y‖ := (L y).mkContinuous_norm_le (norm_nonneg _) _
  -- `y n = φ_y (e n)`
  have Funit (y : ell q) (n : ℕ) : F y (e n) = y n := by
    refine (Fsum y (e n)).unique ?_
    convert hasSum_ite_eq n (y n) using 2 with m
    rw [he]
    split_ifs with hm
    · rw [hm, one_mul]
    · rw [zero_mul]
  let G : ell q →ₗ[ℝ] (E →L[ℝ] ℝ) :=
    { toFun := F
      map_add' := fun y y' => by
        ext x
        refine (Fsum (y + y') x).unique ?_
        refine ((Fsum y x).add (Fsum y' x)).congr_fun fun n => ?_
        exact mul_add _ _ _
      map_smul' := fun t y => by
        ext x
        refine (Fsum (t • y) x).unique ?_
        refine ((Fsum y x).mul_left t).congr_fun fun n => ?_
        exact mul_left_comm _ _ _ }
  have inj : Function.Injective G := by
    intro y y' h
    ext n
    rw [← Funit y n, ← Funit y' n]
    exact congrArg (fun φ : E →L[ℝ] ℝ => φ (e n)) h
  -- `φ` and `φ_y` agree on the finite sequences, so they are equal
  have rep (φ : E →L[ℝ] ℝ) (y : ell q) (hy : ∀ n, y n = φ (e n)) : F y = φ := by
    have finite (s : Finset ℕ) (a : ℕ → ℝ) :
        F y (∑ n ∈ s, a n • e n) = φ (∑ n ∈ s, a n • e n) := by
      rw [apply_sum, apply_sum]
      exact Finset.sum_congr rfl fun n _ => by rw [Funit, hy]
    ext x
    have lim : Tendsto (fun s : Finset ℕ => ∑ n ∈ s, c x n • e n) atTop (𝓝 x) := dense x
    exact tendsto_nhds_unique (((F y).continuous.tendsto x).comp lim)
      (((φ.continuous.tendsto x).comp lim).congr fun s => (finite s _).symm)
  have surj : Function.Surjective G := fun φ => by
    obtain ⟨y, hy, -⟩ := test φ
    exact ⟨y, rep φ y hy⟩
  refine ⟨LinearEquiv.ofBijective G ⟨inj, surj⟩, Fsum, fun y => le_antisymm (Fle y) ?_⟩
  obtain ⟨y', hy', le⟩ := test (F y)
  have : y' = y := by
    ext n
    rw [hy', Funit]
  rwa [this] at le

/-- The finite parts of `x ∈ ℓ^p` converge to `x` for `p < ∞`. -/
theorem dense_lp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (x : ell p) :
    HasSum (fun n => x n • unitSeq p n) x := by
  refine (lp.hasSum_single hp x).congr_fun fun n => ?_
  rw [unitSeq, ← lp.single_smul, smul_eq_mul, mul_one]

/-- The finite parts of `x ∈ c₀` converge to `x`. -/
theorem dense_zero (x : c0) : HasSum (fun n => (x : ell ∞) n • unitSeq0 n) x := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (mem_c0.1 x.2) (ε / 2) (by positivity)
  refine ⟨Finset.range N, fun s hs => ?_⟩
  rw [dist_eq_norm]
  change ‖((∑ n ∈ s, (x : ell ∞) n • unitSeq0 n - x : c0) : ell ∞)‖ < ε
  refine lt_of_le_of_lt (lp.norm_le_of_forall_le (by positivity : 0 ≤ ε / 2) fun m => ?_)
    (half_lt_self hε)
  have e : ((∑ n ∈ s, (x : ell ∞) n • unitSeq0 n - x : c0) : ell ∞) m =
      (if m ∈ s then (x : ell ∞) m else 0) - (x : ell ∞) m := by
    rw [← sum_unit_apply ∞ s (fun n => (x : ell ∞) n) m, Submodule.coe_sub, Submodule.coe_sum]
    rfl
  rw [e]
  split_ifs with hm
  · simp only [sub_self, norm_zero]
    positivity
  · have := hN m (not_lt.1 fun h => hm (hs (Finset.mem_range.2 h)))
    rw [dist_zero_right] at this
    rw [zero_sub, norm_neg]
    exact this.le

/-! ### Step 3. Bounded sequences -/

/-- The space of the convergent sequences. -/
def convergent : Submodule ℝ (ell ∞) where
  carrier := {x | ∃ l, Tendsto (fun n => x n) atTop (𝓝 l)}
  add_mem' := by
    rintro x y ⟨l, hl⟩ ⟨m, hm⟩
    exact ⟨l + m, hl.add hm⟩
  zero_mem' := ⟨0, tendsto_const_nhds⟩
  smul_mem' := by
    rintro c x ⟨l, hl⟩
    exact ⟨c * l, hl.const_mul c⟩

/-- Step 3. The limit extends from the convergent sequences to a continuous linear function on
all bounded sequences. -/
theorem exists_limit : ∃ ψ : ell ∞ →L[ℝ] ℝ,
    ∀ (x : ell ∞) (l : ℝ), Tendsto (fun n => x n) atTop (𝓝 l) → ψ x = l := by
  choose lim hlim using fun x : convergent => x.2
  let f : convergent →ₗ[ℝ] ℝ :=
    { toFun := lim
      map_add' := fun x y => tendsto_nhds_unique (hlim (x + y)) ((hlim x).add (hlim y))
      map_smul' := fun c x => tendsto_nhds_unique (hlim (c • x)) ((hlim x).const_mul c) }
  obtain ⟨ψ, hψ, -⟩ := Extension.real_continuous convergent zero_le_one f fun x => by
    rw [one_mul]
    exact le_of_tendsto (hlim x).abs (Eventually.of_forall fun n =>
      lp.norm_apply_le_norm ENNReal.top_ne_zero (x : ell ∞) n)
  refine ⟨ψ, fun x l h => ?_⟩
  rw [hψ ⟨x, l, h⟩]
  exact tendsto_nhds_unique (hlim ⟨x, l, h⟩) h

/-- The constant sequence `1`. -/
noncomputable def ones : ell ∞ :=
  ⟨fun _ => 1, memℓp_infty ⟨1, by rintro _ ⟨n, rfl⟩; simp⟩⟩

/-- Step 3, part (c): the extended limit is `0` at all unit sequences and `1` at `(1,1,…)`. -/
theorem not_summable_form :
    ∃ φ : ell ∞ →L[ℝ] ℝ, ∀ y : ell 1, ∃ x : ell ∞, φ x ≠ ∑' n, x n * y n := by
  obtain ⟨ψ, hψ⟩ := exists_limit
  refine ⟨ψ, fun y => ?_⟩
  by_contra! h
  have y0 (n : ℕ) : y n = 0 := by
    have h1 : ψ (unitSeq ∞ n) = 0 := hψ _ _ (unitSeq0 n).2
    rw [h, tsum_eq_single n fun m hm => by rw [unit_apply, ite_eq_right hm, zero_mul]] at h1
    simpa [unit_apply] using h1
  have h1 : ψ ones = 1 := hψ _ _ tendsto_const_nhds
  rw [h] at h1
  simp [y0] at h1

/-- `ana.duality.sequence-spaces.proof`. (a) For `1 ≤ p < ∞` and `1/p + 1/q = 1` the map
`y ↦ φ_y`, `φ_y x = ∑ x n * y n`, is a linear bijection from `ℓ^q` to the dual of `ℓ^p` that
preserves the norm. (b) The same holds for `ℓ^1` and the dual of `c₀`. (c) Some continuous linear
function on `ℓ^∞` is not of this form with `y ∈ ℓ^1`. -/
theorem sequence_spaces :
    (∀ (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)], p ≠ ∞ → p⁻¹ + q⁻¹ = 1 →
      ∃ Φ : ell q ≃ₗ[ℝ] (ell p →L[ℝ] ℝ),
        (∀ (y : ell q) (x : ell p), HasSum (fun n => x n * y n) (Φ y x)) ∧ ∀ y, ‖Φ y‖ = ‖y‖) ∧
    (∃ Φ : ell 1 ≃ₗ[ℝ] (c0 →L[ℝ] ℝ),
      (∀ (y : ell 1) (x : c0), HasSum (fun n => (x : ell ∞) n * y n) (Φ y x)) ∧ ∀ y, ‖Φ y‖ = ‖y‖) ∧
    (∃ φ : ell ∞ →L[ℝ] ℝ, ∀ y : ell 1, ∃ x : ell ∞, φ x ≠ ∑' n, x n * y n) := by
  refine ⟨fun p q hp1 hq1 hp hpq => ?_, ?_, not_summable_form⟩
  · let c : ell p →ₗ[ℝ] ℕ → ℝ :=
      { toFun := fun x => x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    rcases hp1.out.eq_or_lt with rfl | hlt
    · -- `p = 1`, `q = ∞`
      have hq : q = ∞ := by
        rw [inv_one] at hpq
        have : (1 : ℝ≥0∞) + q⁻¹ = 1 + 0 := by rw [hpq, add_zero]
        exact ENNReal.inv_eq_zero.1 ((ENNReal.add_right_inj ENNReal.one_ne_top).1 this)
      subst hq
      exact dual c (unitSeq 1) (unit_apply 1) (dense_lp hp) (fun x y => by
        have := holder_one y x
        simp only [mul_comm (y _), mul_comm ‖y‖] at this
        exact this) test_one
    · -- `1 < p < ∞`
      have hP : 1 < p.toReal := by
        simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp).2 hlt
      have hq0 : q⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (one_pos.trans_le hq1.out).ne'
      have h : p.toReal.HolderConjugate q.toReal := by
        rw [Real.holderConjugate_iff]
        refine ⟨hP, ?_⟩
        rw [← ENNReal.toReal_inv, ← ENNReal.toReal_inv, ← ENNReal.toReal_add
          (ENNReal.inv_ne_top.2 (one_pos.trans hlt).ne') hq0, hpq, ENNReal.toReal_one]
      exact dual c (unitSeq p) (unit_apply p) (dense_lp hp) (holder_middle h) (test_middle h)
  · let c : c0 →ₗ[ℝ] ℕ → ℝ :=
      { toFun := fun x => (x : ell ∞), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    exact dual c unitSeq0 (unit_apply ∞) dense_zero (fun x y => holder_one x y) test_zero

end Arche.Lessons.Duality.SequenceSpaces
