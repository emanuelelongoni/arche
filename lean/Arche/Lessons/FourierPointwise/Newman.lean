import Mathlib
import Arche.Lessons.FourierPointwise.Absolutely

open MeasureTheory Filter Topology
noncomputable section
open scoped Real

namespace Arche.Lessons.FourierPointwise.Newman
open Arche.Lessons.FourierSeries

/-- The wave `e^{int}` with the period `2π`. -/
def E (n : ℤ) (t : ℝ) : ℂ := Complex.exp (Complex.I * n * t)

/-- `g(t) = ∑ c_n e^{int}` for all `t`, with `∑ |c_n| ≤ B`. This says `g ∈ A` and `‖g‖ ≤ B`. -/
def In (g : ℝ → ℂ) (B : ℝ) : Prop := ∃ c : ℤ → ℂ, Summable (fun n => ‖c n‖) ∧ ∑' n, ‖c n‖ ≤ B ∧
  ∀ t, HasSum (fun n => c n * E n t) (g t)

lemma E_norm (n : ℤ) (t : ℝ) : ‖E n t‖ = 1 := by simp [E, Complex.norm_exp]
lemma E_add (m n : ℤ) (t : ℝ) : E (m + n) t = E m t * E n t := by
  simp only [E, ← Complex.exp_add]; push_cast; ring_nf
@[simp] lemma E_zero (t : ℝ) : E 0 t = 1 := by simp [E]
@[fun_prop] lemma E_cont (n : ℤ) : Continuous (E n) := by unfold E; fun_prop

lemma E_per (n : ℤ) : Function.Periodic (E n) (2 * π) := by
  intro x
  rw [E, E, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨n, by push_cast; ring⟩

lemma E_deriv (n : ℤ) (t : ℝ) : HasDerivAt (E n) (Complex.I * n * E n t) t := by
  have h := (((hasDerivAt_id (t : ℂ)).const_mul (Complex.I * n : ℂ)).cexp).comp_ofReal
  simp only [id, mul_one] at h
  rw [mul_comm]
  exact h

/-! ### The space of absolutely convergent series -/

/-- Collect the terms with the same frequency in an absolutely convergent family. -/
lemma assemble {ι : Type*} (q : ι → ℂ) (ν : ι → ℤ) (hq : Summable fun i => ‖q i‖) {g : ℝ → ℂ}
    (hg : ∀ t, HasSum (fun i => q i * E (ν i) t) (g t)) : In g (∑' i, ‖q i‖) := by
  let σ := Equiv.sigmaFiberEquiv ν
  have hs : Summable fun p => ‖q (σ p)‖ := σ.summable_iff.mpr hq
  have fib (n : ℤ) : Summable fun i : {i // ν i = n} => ‖q i‖ := hs.sigma_factor n
  have fib' (n : ℤ) : Summable fun i : {i // ν i = n} => q i := (fib n).of_norm
  have tot : HasSum (fun n => ∑' i : {i // ν i = n}, ‖q i‖) (∑' i, ‖q i‖) :=
    HasSum.sigma (σ.hasSum_iff.mpr hq.hasSum) fun n => (fib n).hasSum
  have le (n : ℤ) : ‖∑' i : {i // ν i = n}, q i‖ ≤ ∑' i : {i // ν i = n}, ‖q i‖ :=
    norm_tsum_le_tsum_norm (fib n)
  have sm := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) le tot.summable
  refine ⟨fun n => ∑' i : {i // ν i = n}, q i, sm,
    (sm.tsum_le_tsum le tot.summable).trans_eq tot.tsum_eq, fun t => ?_⟩
  refine HasSum.sigma (σ.hasSum_iff.mpr (hg t)) fun n => ?_
  refine ((fib' n).hasSum.mul_right (E n t)).congr_fun ?_
  rintro ⟨i, rfl⟩; rfl

/-- `‖gh‖ ≤ ‖g‖ ‖h‖`. -/
lemma In.mul {g h : ℝ → ℂ} {B C : ℝ} (hg : In g B) (hh : In h C) :
    In (fun t => g t * h t) (B * C) := by
  obtain ⟨c, sc, bc, hc⟩ := hg
  obtain ⟨d, sd, bd, hd⟩ := hh
  have sq : Summable fun p : ℤ × ℤ => ‖c p.1 * d p.2‖ := sc.mul_norm sd
  obtain ⟨e, se, be, he⟩ := assemble (fun p : ℤ × ℤ => c p.1 * d p.2) (fun p => p.1 + p.2) sq
    (g := fun t => g t * h t) fun t => by
      have s : Summable fun p : ℤ × ℤ => (c p.1 * E p.1 t) * (d p.2 * E p.2 t) := by
        refine Summable.of_norm (sq.congr fun p => ?_)
        simp only [norm_mul, E_norm, mul_one]
      refine ((hc t).mul (hd t) s).congr_fun fun p => ?_
      rw [E_add]; ring
  refine ⟨e, se, be.trans ?_, he⟩
  simp only [norm_mul]
  rw [← sc.tsum_mul_tsum sd (by simpa only [norm_mul] using sq)]
  exact mul_le_mul bc bd (tsum_nonneg fun _ => norm_nonneg _)
    ((tsum_nonneg fun _ => norm_nonneg _).trans bc)

lemma In.one : In (fun _ => 1) 1 := by
  refine ⟨Pi.single 0 1, ?_, ?_, fun t => ?_⟩
  · exact (hasSum_single 0 fun n hn => by simp [hn]).summable
  · rw [tsum_eq_single 0 fun n hn => by simp [hn]]; simp
  · convert hasSum_single (f := fun n => (Pi.single 0 1 : ℤ → ℂ) n * E n t) 0 fun n hn => by simp [hn]
    simp

lemma In.pow {g : ℝ → ℂ} {B : ℝ} (hg : In g B) (k : ℕ) : In (fun t => g t ^ k) (B ^ k) := by
  induction k with
  | zero => simpa using In.one
  | succ k ih => simpa only [pow_succ] using ih.mul hg

/-- Completeness: a series whose norms have a finite sum converges in the space. -/
lemma In.series {g : ℕ → ℝ → ℂ} {B : ℕ → ℝ} (hg : ∀ k, In (g k) (B k)) (hB : Summable B)
    {G : ℝ → ℂ} (hG : ∀ t, HasSum (fun k => g k t) (G t)) : ∃ C, In G C := by
  choose c sc bc hc using hg
  have sq : Summable fun p : ℕ × ℤ => ‖c p.1 p.2‖ := by
    refine (summable_prod_of_nonneg fun _ => norm_nonneg _).mpr ⟨sc, ?_⟩
    exact Summable.of_nonneg_of_le (fun k => tsum_nonneg fun _ => norm_nonneg _) bc hB
  refine ⟨_, assemble (fun p : ℕ × ℤ => c p.1 p.2) (fun p => p.2) sq fun t => ?_⟩
  have s : Summable fun p : ℕ × ℤ => c p.1 p.2 * E p.2 t := by
    refine Summable.of_norm (sq.congr fun p => ?_)
    rw [norm_mul, E_norm, mul_one]
  have := s.hasSum.prod_fiberwise fun k => hc k t
  rw [(hG t).unique this]
  exact s.hasSum

/-! ### Step 1 -/

lemma inverseSquares : HasSum (fun n : ℤ => ((n : ℝ)⁻¹) ^ 2) (π ^ 2 / 3) := by
  have h : HasSum (fun n : ℕ => ((n : ℝ)⁻¹) ^ 2) (π ^ 2 / 6) := by
    simpa [one_div] using hasSum_zeta_two
  have := HasSum.of_nat_of_neg (f := fun n : ℤ => ((n : ℝ)⁻¹) ^ 2) (by simpa using h) (by simpa using h)
  convert this using 1
  simp; ring

/-- Step 1. A function with a continuous derivative lies in the space, and
`‖g‖ ≤ max|g| + 2 max|g'|`. -/
lemma smooth {g g' : ℝ → ℂ} (per : Function.Periodic g (2 * π)) (hd : ∀ x, HasDerivAt g (g' x) x)
    (hc : Continuous g') {M D : ℝ} (hM : ∀ x, ‖g x‖ ≤ M) (hD : ∀ x, ‖g' x‖ ≤ D) :
    In g (M + 2 * D) := by
  have hπ := Real.pi_pos
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have per' : Function.Periodic g' (2 * π) := fun x => by
    have h := (hd (x + 2 * π)).comp_add_const x (2 * π)
    rw [show (fun y => g (y + 2 * π)) = g from funext per] at h
    exact h.unique (hd x)
  have scale {k : ℝ → ℂ} (hk : Function.Periodic k (2 * π)) :
      Function.Periodic (fun x => k (2 * π * x)) 1 := fun x => by
    simp only; rw [mul_add, mul_one, hk]
  have per1 : Function.Periodic (fun x => (2 * π : ℂ) * g' (2 * π * x)) 1 := fun x => by
    simp only; rw [mul_add, mul_one, per']
  let u : Bessel.F := Absolutely.lift (scale per) (by fun_prop)
  let u' : Bessel.F := Absolutely.lift per1 (by fun_prop)
  have du : Smooth.D u u' := fun x => by
    have h1 : HasDerivAt (fun y : ℝ => 2 * π * y) (2 * π) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * π)
    have := (hd (2 * π * x)).scomp x h1
    rw [Complex.real_smul] at this
    push_cast at this
    exact this
  let c : ℤ → ℂ := Bessel.a u
  obtain ⟨sc, hu⟩ := Smooth.absolute du
  have uM (t : Bessel.T) : ‖u t‖ ≤ M := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
    exact hM _
  have uD (t : Bessel.T) : ‖u' t‖ ≤ 2 * π * D := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
    change ‖(2 * π : ℂ) * g' (2 * π * x)‖ ≤ _
    rw [norm_mul]
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hπ]
    exact mul_le_mul_of_nonneg_left (hD _) (by positivity)
  have c0 : ‖c 0‖ ≤ M := by
    refine (norm_integral_le_of_norm_le_const (C := M) (Eventually.of_forall fun t => ?_)).trans_eq ?_
    · rw [neg_zero, AddCircle.fourier_zero, one_smul]; exact uM t
    · simp
  have D0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  have par (s : Finset ℤ) : ∑ n ∈ s, (|(n:ℝ)| * ‖c n‖) ^ 2 ≤ D ^ 2 := by
    have h := (Parseval.byBest u' u').1
    have int : (∫ x, ‖u' x‖ ^ 2 ∂Bessel.μ) ≤ (2 * π * D) ^ 2 := by
      refine (integral_mono (Fejer.integ (by fun_prop)) (integrable_const _) fun t =>
        pow_le_pow_left₀ (norm_nonneg _) (uD t) 2).trans ?_
      simp
    have l := (sum_le_hasSum s (fun _ _ => sq_nonneg _) h).trans int
    have e (n : ℤ) : ‖Bessel.a u' n‖ ^ 2 = (2 * π) ^ 2 * (|(n:ℝ)| * ‖c n‖) ^ 2 := by
      have := Smooth.parts du n
      change Bessel.a u' n = _ at this
      rw [this]
      simp only [Smooth.w, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
        Complex.norm_intCast, Real.norm_eq_abs, abs_of_pos hπ, mul_one, c]
      ring
    simp only [e] at l
    rw [← Finset.mul_sum, mul_pow (2 * π) D] at l
    exact le_of_mul_le_mul_left l (by positivity)
  refine ⟨c, sc, Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) fun s => ?_, fun t => ?_⟩
  · have pt (n : ℤ) : ‖c n‖ ≤ (if n = 0 then M else 0) + |(n:ℝ)⁻¹| * (|(n:ℝ)| * ‖c n‖) := by
      by_cases h : n = 0
      · subst h; simpa using c0
      · have : |(n:ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast h)
        rw [ite_eq_right h, abs_inv, zero_add, inv_mul_cancel_left₀ this]
    refine (Finset.sum_le_sum fun n _ => pt n).trans ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · rw [Finset.sum_ite_eq']
      split_ifs
      exacts [le_rfl, (norm_nonneg _).trans (hM 0)]
    · refine le_of_sq_le_sq ?_ (by positivity)
      refine (Finset.sum_mul_sq_le_sq_mul_sq s _ _).trans ?_
      have h1 : ∑ n ∈ s, |(n:ℝ)⁻¹| ^ 2 ≤ π ^ 2 / 3 := by
        simp only [sq_abs]
        exact sum_le_hasSum s (fun _ _ => sq_nonneg _) inverseSquares
      have h2 : π ^ 2 / 3 ≤ 4 := by nlinarith [Real.pi_lt_d2]
      calc _ ≤ 4 * D ^ 2 := mul_le_mul (h1.trans h2) (par s)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
        _ = _ := by ring
  · have h := (ContinuousMap.evalCLM ℂ ((t / (2 * π) : ℝ) : Bessel.T)).hasSum hu
    have val : u ((t / (2 * π) : ℝ) : Bessel.T) = g t := by
      change g (2 * π * (t / (2 * π))) = _
      congr 1; field_simp
    rw [ContinuousMap.evalCLM_apply, val] at h
    refine h.congr_fun fun n => ?_
    simp only [ContinuousMap.evalCLM_apply, smul_apply, smul_eq_mul]
    congr 1
    rw [Smooth.e, Shared.wave_fourier, Shared.wave, E]
    congr 1
    have : (π : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
    push_cast; field_simp

/-! ### Steps 2 and 3 -/

/-- Steps 2 and 3 under the assumption `|f| ≥ 1`. -/
lemma large {a : ℤ → ℂ} (ha : Summable fun n => ‖a n‖) {f : ℝ → ℂ}
    (hf : ∀ t, HasSum (fun n => a n * E n t) (f t)) (h1 : ∀ t, 1 ≤ ‖f t‖) :
    ∃ C, In (fun t => 1 / f t) C := by
  -- Step 2: the polynomial
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∑' n, ‖a n‖ - ∑ n ∈ Finset.Icc (-(m:ℤ)) m, ‖a n‖ < 1 / 3 := by
    have t := (ha.hasSum.comp Finset.tendsto_Icc_neg).const_sub (∑' n, ‖a n‖)
    rw [sub_self] at t
    exact (t.eventually (gt_mem_nhds (by norm_num))).exists
  let s := Finset.Icc (-(m:ℤ)) m
  let P : ℝ → ℂ := fun t => ∑ n ∈ s, a n * E n t
  let P' : ℝ → ℂ := fun t => ∑ n ∈ s, a n * (Complex.I * n * E n t)
  have near : In (fun t => P t - f t) (1 / 3) := by
    have on {β : Type} [AddCommMonoid β] [TopologicalSpace β] (v : ℤ → β) :
        HasSum (fun n => if n ∈ s then v n else 0) (∑ n ∈ s, v n) := by
      have : HasSum (fun n => if n ∈ s then v n else 0) (∑ n ∈ s, if n ∈ s then v n else 0) :=
        hasSum_sum_of_ne_finset_zero fun n hn => ite_eq_right hn
      rwa [Finset.sum_congr rfl fun n hn => ite_eq_left hn] at this
    have nm : HasSum (fun n => ‖(if n ∈ s then a n else 0) - a n‖) (∑' n, ‖a n‖ - ∑ n ∈ s, ‖a n‖) := by
      refine (ha.hasSum.sub (on fun n => ‖a n‖)).congr_fun fun n => ?_
      split_ifs <;> simp
    refine ⟨_, nm.summable, nm.tsum_eq.trans_le hm.le, fun t => ?_⟩
    refine ((on fun n => a n * E n t).sub (hf t)).congr_fun fun n => ?_
    split_ifs <;> ring
  have close (t : ℝ) : ‖P t - f t‖ ≤ 1 / 3 := by
    obtain ⟨c, sc, bc, hc⟩ := near
    have hc' : HasSum (fun n => c n * E n t) (P t - f t) := hc t
    rw [← hc'.tsum_eq]
    refine (norm_tsum_le_tsum_norm (sc.congr fun n => by rw [norm_mul, E_norm, mul_one])).trans ?_
    simpa only [norm_mul, E_norm, mul_one] using bc
  have low (t : ℝ) : 2 / 3 ≤ ‖P t‖ := by
    have := norm_sub_norm_le (f t) (P t)
    rw [norm_sub_rev] at this
    linarith [close t, h1 t]
  have P0 (t : ℝ) : P t ≠ 0 := norm_pos_iff.mp (by linarith [low t])
  -- Step 3
  have dP (t : ℝ) : HasDerivAt P (P' t) t :=
    HasDerivAt.fun_sum fun n _ => (E_deriv n t).const_mul _
  have cP' : Continuous P' := by fun_prop
  have pP : Function.Periodic P (2 * π) := fun t => by simp only [P, E_per _ t]
  have pP' : Function.Periodic P' (2 * π) := fun t => by simp only [P', E_per _ t]
  obtain ⟨M, hM⟩ : ∃ M, ∀ t, ‖P' t‖ ≤ M := by
    obtain ⟨M, hM⟩ := (pP'.isBounded_of_continuous (by positivity) cP').exists_norm_le
    exact ⟨M, fun t => hM _ ⟨t, rfl⟩⟩
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have inv (t : ℝ) : ‖(P t)⁻¹‖ ≤ 3 / 2 := by
    rw [norm_inv, inv_le_comm₀ (by linarith [low t]) (by norm_num)]
    exact le_trans (by norm_num) (low t)
  have power (k : ℕ) : In (fun t => (P t)⁻¹ ^ (k+1)) ((3/2) ^ (k+1) * (1 + 3 * (k+1) * M)) := by
    have cP : Continuous P := continuous_iff_continuousAt.mpr fun x => (dP x).continuousAt
    have := smooth (g := fun t => (P t)⁻¹ ^ (k+1))
      (g' := fun t => -((k+1 : ℕ) * P' t * (P t)⁻¹ ^ (k+2))) (M := (3/2) ^ (k+1))
      (D := (k+1) * M * (3/2) ^ (k+2)) (fun t => by simp only [pP t]) (fun t => ?_) ?_ (fun t => ?_)
      (fun t => ?_)
    · convert this using 1; ring
    · refine (((dP t).inv (P0 t)).pow (k+1)).congr_deriv ?_
      simp only [Pi.inv_apply, Nat.add_sub_cancel]
      rw [pow_add _ k 2, inv_pow (P t) 2]
      ring
    · exact ((continuous_const.mul cP').mul ((cP.inv₀ P0).pow _)).neg
    · rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (inv t) _
    · rw [norm_neg, norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
      push_cast
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hM t) (by positivity))
        (pow_le_pow_left₀ (norm_nonneg _) (inv t) _) (by positivity) (by positivity)
  refine In.series (g := fun k t => (P t - f t) ^ k * (P t)⁻¹ ^ (k+1))
    (fun k => (near.pow k).mul (power k)) ?_ fun t => ?_
  · have s0 : Summable fun k : ℕ => (1/2 : ℝ) ^ k := summable_geometric_two
    have s1 : Summable fun k : ℕ => (k : ℝ) ^ 1 * (1/2 : ℝ) ^ k :=
      summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num)
    refine ((s0.mul_left (3/2 * (1 + 3 * M))).add (s1.mul_left (9/2 * M))).congr fun k => ?_
    have : (1/2 : ℝ) ^ k = (1/3) ^ k * (3/2) ^ k := by rw [← mul_pow]; norm_num
    rw [this]; ring
  · have ratio : ‖(P t - f t) * (P t)⁻¹‖ < 1 := by
      rw [norm_mul]
      have := mul_le_mul (close t) (inv t) (norm_nonneg _) (by norm_num)
      linarith
    have g := (hasSum_geometric_of_norm_lt_one ratio).mul_right (P t)⁻¹
    have f0 : f t ≠ 0 := norm_pos_iff.mp (by linarith [h1 t])
    have e : (1 - (P t - f t) * (P t)⁻¹)⁻¹ * (P t)⁻¹ = 1 / f t := by
      rw [← mul_inv, sub_mul, mul_assoc, inv_mul_cancel₀ (P0 t)]
      simp
    rw [e] at g
    refine g.congr_fun fun k => ?_
    rw [mul_pow, pow_succ]; ring

/-- ana.banach-algebras.wiener.proof-by-approximation. Wiener's lemma by Newman's proof: a function
without zeros and with an absolutely convergent Fourier series has a reciprocal of the same kind. -/
theorem wiener (a : ℤ → ℂ) (ha : Summable fun n => ‖a n‖) (f : ℝ → ℂ)
    (hf : ∀ t : ℝ, HasSum (fun n : ℤ => a n * Complex.exp (Complex.I * n * t)) (f t))
    (h0 : ∀ t, f t ≠ 0) :
    ∃ b : ℤ → ℂ, Summable (fun n => ‖b n‖) ∧
      ∀ t : ℝ, HasSum (fun n : ℤ => b n * Complex.exp (Complex.I * n * t)) (1 / f t) := by
  have cont : Continuous f := by
    have : f = fun t => ∑' n, a n * E n t := funext fun t => (hf t).tsum_eq.symm
    rw [this]
    exact continuous_tsum (fun n => by fun_prop) ha fun n t => by rw [norm_mul, E_norm, mul_one]
  have per : Function.Periodic f (2 * π) := fun t => by
    refine (hf (t + 2 * π)).unique ((hf t).congr_fun fun n => ?_)
    exact congrArg (a n * ·) (E_per n t)
  obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 2 * π)).exists_isMinOn
    (Set.nonempty_Icc.mpr (by positivity)) cont.norm.continuousOn
  have μ0 : 0 < ‖f x‖ := norm_pos_iff.mpr (h0 x)
  have low (t : ℝ) : ‖f x‖ ≤ ‖f t‖ := by
    obtain ⟨y, hy, e⟩ := per.exists_mem_Ico₀ (by positivity) t
    rw [e]; exact hx (Set.Ico_subset_Icc_self hy)
  let z : ℂ := (‖f x‖ : ℂ)⁻¹
  have z0 : z ≠ 0 := inv_ne_zero (by exact_mod_cast μ0.ne')
  obtain ⟨C, b, sb, -, hb⟩ := large (a := fun n => z * a n) (f := fun t => z * f t)
    (by simpa only [norm_mul] using ha.mul_left ‖z‖)
    (fun t => ((hf t).mul_left z).congr_fun fun n => mul_assoc _ _ _)
    (fun t => by
      rw [norm_mul, norm_inv, Complex.norm_real, norm_norm, inv_mul_eq_div, one_le_div μ0]
      exact low t)
  refine ⟨fun n => z * b n, by simpa only [norm_mul] using sb.mul_left ‖z‖, fun t => ?_⟩
  have := (hb t).mul_left z
  rw [show z * (1 / (z * f t)) = 1 / f t by have := h0 t; field_simp] at this
  exact this.congr_fun fun n => mul_assoc _ _ _

end Arche.Lessons.FourierPointwise.Newman
