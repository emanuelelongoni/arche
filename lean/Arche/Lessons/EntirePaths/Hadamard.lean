import Arche.Lessons.EntirePaths.Canonical
import Arche.Lessons.EntirePaths.RealPart

open Set Filter Metric Complex Polynomial
open scoped Topology Real
noncomputable section
namespace Arche.Lessons.EntirePaths.Hadamard
open Canonical

variable {ι : Type*} {a : ι → ℂ} {p : ℕ}

/-- The function `ℓ_p(w) = log (1-w) + w + ⋯ + w^p/p = -∑_{j>p} w^j/j`; `ℓ = ℓ_0`. -/
def ell (p : ℕ) (w : ℂ) : ℂ := log (1 - w) + ∑ k ∈ Finset.range p, w^(k+1) / (k+1)

/-- The coefficients of `ℓ_p`. -/
def lc (p j : ℕ) : ℂ := if p < j then -(j:ℂ)⁻¹ else 0

lemma exp_ell {w : ℂ} (h : ‖w‖ < 1) : exp (ell p w) = E p w := by
  have : 1 - w ≠ 0 := sub_ne_zero.2 fun e => by rw [← e, norm_one] at h; exact h.false
  rw [ell, exp_add, exp_log this, E]

lemma ell_series {w : ℂ} (h : ‖w‖ < 1) : HasSum (fun j => lc p j * w^j) (ell p w) := by
  have A := (hasSum_taylorSeries_neg_log h).neg
  rw [neg_neg] at A
  have B : HasSum (fun j : ℕ => if j ∈ Finset.range (p+1) then w^j/j else 0)
      (∑ j ∈ Finset.range (p+1), w^j/j) := by
    have : HasSum (fun j : ℕ => if j ∈ Finset.range (p+1) then w^j/j else 0)
        (∑ j ∈ Finset.range (p+1), if j ∈ Finset.range (p+1) then w^j/j else 0) :=
      hasSum_sum_of_ne_finset_zero fun j hj => ite_eq_right hj
    rwa [Finset.sum_congr rfl fun j hj => ite_eq_left hj] at this
  rw [Finset.sum_range_succ'] at B
  simp only [Nat.cast_zero, div_zero, add_zero, Nat.cast_add, Nat.cast_one] at B
  convert A.add B using 2 with j
  · unfold lc
    by_cases hj : p < j
    · rw [ite_eq_left hj, ite_eq_right (by simp; omega)]; ring
    · rw [ite_eq_right hj, ite_eq_left (by simp; omega)]; ring
  · rw [ell]

/-- For `0 ≤ x ≤ 1/2` the sum of the `x^j` with `j > p` is at most `2 x^{p+1}`. -/
lemma tail {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ 1/2) :
    Summable (fun j => if p < j then x^j else 0) ∧
      ∑' j, (if p < j then x^j else 0) ≤ 2 * x^(p+1) := by
  have G := (hasSum_geometric_of_lt_one h0 (by linarith)).mul_left (x^(p+1))
  have H : HasSum (fun j => if p < j then x^j else 0) (x^(p+1) * (1-x)⁻¹) := by
    have := (hasSum_nat_add_iff (f := fun j => if p < j then x^j else 0) (p+1)
      (g := x^(p+1) * (1-x)⁻¹)).1 (by
        convert G using 2 with n
        rw [ite_eq_left (by omega), pow_add, mul_comm])
    rwa [Finset.sum_eq_zero fun j hj => ite_eq_right (by
      have := Finset.mem_range.1 hj; omega), add_zero] at this
  refine ⟨H.summable, ?_⟩
  rw [H.tsum_eq, mul_comm]
  gcongr
  rw [inv_le_comm₀ (by linarith) two_pos]; linarith

lemma lc_norm (j : ℕ) (w : ℂ) : ‖lc p j * w^j‖ ≤ if p < j then ‖w‖^j else 0 := by
  unfold lc
  split_ifs with h
  · rw [norm_mul, norm_neg, norm_inv, norm_natCast, norm_pow]
    have : (1:ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
    exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ this)
  · simp

/-- Step 4: near `0` the sum of the `ℓ_p(z/a_n)` converges, and it may be ordered by powers. -/
lemma sumSeries (sum : Summable fun i => ‖a i‖⁻¹^(p+1)) {z : ℂ}
    (hz : ∀ i, ‖z / a i‖ ≤ 1/2) :
    Summable (fun i => ell p (z / a i)) ∧
      HasSum (fun j => lc p j * (∑' i, (a i)⁻¹^j) * z^j) (∑' i, ell p (z / a i)) := by
  let F : ι × ℕ → ℂ := fun x => lc p x.2 * (z / a x.1)^x.2
  have row i := ell_series (p := p) ((hz i).trans_lt (by norm_num : (1/2:ℝ) < 1))
  have sF : Summable F := by
    refine Summable.of_norm_bounded
      (g := fun x : ι × ℕ => if p < x.2 then ‖z / a x.1‖^x.2 else 0) ?_ fun x => lc_norm _ _
    refine (summable_prod_of_nonneg fun x => ?_).2
      ⟨fun i => (tail (norm_nonneg _) (hz i)).1, ?_⟩
    · dsimp only; split_ifs <;> positivity
    · refine Summable.of_nonneg_of_le (fun i => tsum_nonneg fun j => ?_)
        (fun i => (tail (norm_nonneg _) (hz i)).2) ?_
      · dsimp only; split_ifs <;> positivity
      · have := (sum.mul_left (‖z‖^(p+1))).mul_left 2
        convert this using 2 with i
        rw [norm_div, div_eq_mul_inv, mul_pow]
  have cols := sF.prod_symm.prod
  have eq (j : ℕ) : ∑' i, F (i, j) = lc p j * (∑' i, (a i)⁻¹^j) * z^j := by
    simp only [F, div_eq_mul_inv, mul_pow]
    rw [mul_right_comm, ← tsum_mul_left]
    exact tsum_congr fun i => by ring
  refine ⟨?_, ?_⟩
  · have := sF.prod
    simpa only [F, (row _).tsum_eq] using this
  · have h := cols.hasSum
    simp only [Prod.swap_prod_mk, eq] at h
    convert h using 1
    rw [← tsum_congr eq, Summable.tsum_comm (f := fun i j => F (i, j)) sF]
    exact tsum_congr fun i => (row i).tsum_eq.symm

/-- A power series is continuous at its centre. -/
lemma continuousZero {h : ℂ → ℂ} {c : ℕ → ℂ} {R : ℝ} (hR : 0 < R)
    (hh : ∀ z : ℂ, ‖z‖ < R → HasSum (fun k => c k * z^k) (h z)) : ContinuousAt h 0 := by
  have s := RealPart.summ hh (r := R/2) (by positivity) (by linarith)
  have : ContinuousOn (fun z => ∑' k, c k * z^k) (closedBall 0 (R/2)) := by
    refine continuousOn_tsum (fun k => by fun_prop) s fun k z hz => ?_
    rw [mem_closedBall_zero_iff] at hz
    simp only [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ R/2)]
    gcongr
  refine (this.continuousAt (closedBall_mem_nhds 0 (by positivity))).congr ?_
  filter_upwards [ball_mem_nhds 0 hR] with z hz
  exact (hh z (by simpa using hz)).tsum_eq

/-- A power series with values in the multiples of `2πi` is constant near `0`, so its
coefficients with positive index are zero. -/
lemma constantLog {h : ℂ → ℂ} {c : ℕ → ℂ} {R : ℝ} (hR : 0 < R)
    (hh : ∀ z : ℂ, ‖z‖ < R → HasSum (fun k => c k * z^k) (h z))
    (one : ∀ z : ℂ, ‖z‖ < R → exp (h z) = 1) {k : ℕ} (hk : 1 ≤ k) : c k = 0 := by
  have near := (continuousZero hR hh).eventually (ball_mem_nhds (h 0) Real.two_pi_pos)
  obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff_ball.1 (near.and (ball_mem_nhds 0 hR))
  have const : ∀ z : ℂ, ‖z‖ < r → h z = h 0 := fun z hz => by
    obtain ⟨h1, h2⟩ := H z (by simpa using hz)
    obtain ⟨n, hn⟩ := exp_eq_one_iff.1 (one z (by simpa using h2))
    obtain ⟨m, hm⟩ := exp_eq_one_iff.1 (one 0 (by simpa using hR))
    rw [dist_eq_norm, hn, hm, ← sub_mul, norm_mul, norm_mul, norm_mul, norm_I, mul_one,
      norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat, ← Int.cast_sub, norm_intCast] at h1
    have : |((n - m : ℤ) : ℝ)| < 1 := by
      by_contra hl; push Not at hl; nlinarith [Real.two_pi_pos]
    have : n - m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast this)
    rw [hn, hm, sub_eq_zero.1 this]
  have A := RealPart.ownFrequency (h := h) (c := c) (R := min r R)
    (fun z hz => hh z (hz.trans_le (min_le_right _ _))) (r := min r R / 2)
    (by positivity) (by have := lt_min hr hR; linarith) k
  have B := RealPart.ownFrequency (h := h) (c := fun k => if k = 0 then h 0 else 0) (R := min r R)
    (fun z hz => by
      rw [const z (hz.trans_le (min_le_left _ _))]
      convert hasSum_ite_eq (0:ℕ) (h 0) using 2 with j
      split_ifs with hj <;> simp [hj]) (r := min r R / 2)
    (by positivity) (by have := lt_min hr hR; linarith) k
  rw [A] at B
  have m0 : ((min r R / 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by have := lt_min hr hR; positivity : min r R / 2 ≠ 0)
  simpa [show k ≠ 0 by omega, m0, Real.pi_ne_zero, (lt_min hr hR).ne'] using B

/-- Step 4: comparison of the coefficients of `z^k` for `k ≥ p+1` in the two expressions. -/
lemma compare (sum : Summable fun i => ‖a i‖⁻¹^(p+1)) {δ : ℝ} (hδ : 0 < δ)
    (far : ∀ i, 2*δ ≤ ‖a i‖) {Q h : ℂ → ℂ} {q c : ℕ → ℂ}
    (hq : ∀ z : ℂ, ‖z‖ < δ → HasSum (fun k => q k * z^k) (Q z))
    (hc : ∀ z : ℂ, ‖z‖ < δ → HasSum (fun k => c k * z^k) (h z)) (S : Finset ι)
    (two : ∀ z : ℂ, ‖z‖ < δ →
      exp (Q z) * ∏' i, E p (z / a i) = exp (h z) * ∏ i ∈ S, (1 - z / a i))
    {k : ℕ} (hk : p < k) :
    q k = c k + (∑' i, (a i)⁻¹^k - ∑ i ∈ S, (a i)⁻¹^k) / k := by
  have small {z : ℂ} (hz : ‖z‖ < δ) i : ‖z / a i‖ ≤ 1/2 := by
    have := far i
    rw [norm_div, div_le_iff₀ (by linarith)]; linarith
  have lt1 {z : ℂ} (hz : ‖z‖ < δ) i : ‖z / a i‖ < 1 := (small hz i).trans_lt (by norm_num)
  let D : ℂ → ℂ := fun z => Q z + ∑' i, ell p (z / a i) - h z - ∑ i ∈ S, ell 0 (z / a i)
  let d : ℕ → ℂ := fun k => q k + lc p k * (∑' i, (a i)⁻¹^k) - c k - ∑ i ∈ S, lc 0 k * (a i)⁻¹^k
  have sD : ∀ z : ℂ, ‖z‖ < δ → HasSum (fun k => d k * z^k) (D z) := fun z hz => by
    have := (((hq z hz).add (sumSeries sum (small hz)).2).sub (hc z hz)).sub
      (hasSum_sum fun i (_ : i ∈ S) => ell_series (p := 0) (lt1 hz i))
    convert this using 2 with j
    simp only [d, sub_mul, add_mul, Finset.sum_mul, div_eq_mul_inv, mul_pow]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have one : ∀ z : ℂ, ‖z‖ < δ → exp (D z) = 1 := fun z hz => by
    have P : ∏' i, E p (z / a i) = exp (∑' i, ell p (z / a i)) := by
      have := (sumSeries sum (small hz)).1.hasSum.cexp
      rw [← this.tprod_eq]
      exact tprod_congr fun i => (exp_ell (lt1 hz i)).symm
    have F : ∏ i ∈ S, (1 - z / a i) = exp (∑ i ∈ S, ell 0 (z / a i)) := by
      rw [exp_sum]
      exact Finset.prod_congr rfl fun i _ => by rw [exp_ell (lt1 hz i)]; simp [E]
    have T := two z hz
    rw [P, F, ← exp_add, ← exp_add] at T
    simp only [D]
    rw [sub_sub, exp_sub, T, div_self (exp_ne_zero _)]
  have zero := constantLog hδ sD one (k := k) (by omega)
  have k0 : 0 < k := by omega
  simp only [d, lc, hk, k0, ite_true, ← Finset.mul_sum] at zero
  rw [div_eq_mul_inv]; linear_combination zero

/-- Step 3: divide by the zeros in a disc. -/
lemma inDisc (a0 : ∀ i, a i ≠ 0) (fin : ∀ r, {i | ‖a i‖ ≤ r}.Finite)
    (sum : Summable fun i => ‖a i‖⁻¹^(p+1)) {g Q : ℂ → ℂ} (dQ : Differentiable ℂ Q)
    (hg : ∀ z, g z = exp (Q z) * ∏' i, E p (z / a i)) {R M : ℝ} (hR : 1 ≤ R)
    (bound : ∀ z : ℂ, ‖z‖ = 2*R → ‖g z‖ ≤ Real.exp M) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball 0 R) ∧
      (∀ z ∈ ball (0:ℂ) R, g z = exp (h z) * ∏ i ∈ (fin R).toFinset, (1 - z / a i)) ∧
      (∀ z ∈ ball (0:ℂ) R, (h z).re ≤ M) ∧ (h 0).re = (Q 0).re := by
  classical
  have R0 : 0 < R := by linarith
  let S := (fin R).toFinset
  have inS {i} : i ∈ S ↔ ‖a i‖ ≤ R := by simp [S]
  let b : ((S : Set ι)ᶜ : Set ι) → ℂ := fun i => a i
  have finb : ∀ r, {i | ‖b i‖ ≤ r}.Finite := fun r =>
    (fin r).preimage Subtype.val_injective.injOn
  have sumb : Summable fun i => ‖b i‖⁻¹^(p+1) := sum.subtype _
  obtain ⟨dT, oT⟩ := zeros (p := p) (a := b) (fun i => a0 i) finb sumb
  -- the entire function `f_R`, written without division
  let P : ℂ → ℂ := fun z => ∏' i, E p (z / b i)
  let e : ℂ → ℂ := fun z => ∏ i ∈ S, exp (∑ k ∈ Finset.range p, (z / a i)^(k+1) / (k+1))
  let F : ℂ → ℂ := fun z => exp (Q z) * e z * P z
  have dF : Differentiable ℂ F := by
    refine (dQ.cexp.mul ?_).mul dT
    exact Differentiable.fun_finsetProd fun i _ => by fun_prop
  have fact z : g z = F z * ∏ i ∈ S, (1 - z / a i) := by
    have h1 := (S.hasProd fun i => E p (z / a i)).mul_compl (pointwise finb sumb z)
    rw [hg, h1.tprod_eq, show ∏ i ∈ S, E p (z / a i) =
      (∏ i ∈ S, (1 - z / a i)) * e z from Finset.prod_mul_distrib]
    ring
  have nz : ∀ z : ℂ, ‖z‖ ≤ R → F z ≠ 0 := fun z hz => by
    refine mul_ne_zero (mul_ne_zero (exp_ne_zero _)
      (Finset.prod_ne_zero_iff.2 fun i _ => exp_ne_zero _)) fun h => ?_
    have o : analyticOrderAt P z ≠ 0 := (dT.analyticAt z).analyticOrderAt_ne_zero.2 h
    rw [show analyticOrderAt P z = _ from oT z, Set.encard_ne_zero] at o
    obtain ⟨i, hi⟩ := o
    exact i.2 (Finset.mem_coe.2 (inS.2 (by rw [show a i = z from hi]; exact hz)))
  -- on the circle of radius `2R` the factors are at least `1`
  have circ : ∀ z : ℂ, ‖z‖ = 2*R → ‖F z‖ ≤ Real.exp M := fun z hz => by
    have big : 1 ≤ ‖∏ i ∈ S, (1 - z / a i)‖ := by
      rw [norm_prod]
      refine Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl
        fun i hi => ?_
      have p0 : 0 < ‖a i‖ := norm_pos_iff.2 (a0 i)
      have q : 2 ≤ ‖z / a i‖ := by
        rw [norm_div, le_div_iff₀ p0, hz]; linarith [inS.1 hi]
      have := norm_sub_norm_le (z / a i) 1
      rw [norm_one, norm_sub_rev] at this
      linarith
    have := bound z hz
    rw [fact, norm_mul] at this
    exact (le_mul_of_one_le_right (norm_nonneg _) big).trans this
  have all : ∀ z ∈ closedBall (0:ℂ) (2*R), ‖F z‖ ≤ Real.exp M := fun z hz => by
    have r2 : 2*R ≠ 0 := by positivity
    refine norm_le_of_forall_mem_frontier_norm_le (U := ball 0 (2*R)) isBounded_ball
      dF.diffContOnCl (fun w hw => ?_) (by rwa [closure_ball _ r2])
    rw [frontier_ball _ r2] at hw
    exact circ w (by simpa using hw)
  obtain ⟨h, dh, eh⟩ := Conformal.Star.logarithm isOpen_ball (mem_ball_self R0)
    ((convex_ball (0:ℂ) R).starConvex (mem_ball_self R0)) dF.differentiableOn
    fun z hz => nz z (by simpa using (mem_ball.1 hz).le)
  refine ⟨h, dh, fun z hz => by rw [fact, eh z hz], fun z hz => ?_, ?_⟩
  · have := all z (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hz))
    rw [eh z hz, norm_exp] at this
    exact Real.exp_le_exp.1 this
  · -- at `0` all factors are `1`
    have one : F 0 = exp (Q 0) := by simp [F, e, P, E]
    have := congrArg norm ((eh 0 (mem_ball_self R0)).symm.trans one)
    rw [norm_exp, norm_exp] at this
    exact Real.exp_injective this

/-- The coefficients of the Taylor series at `0`. -/
def tay (h : ℂ → ℂ) (k : ℕ) : ℂ := (k.factorial:ℂ)⁻¹ * iteratedDeriv k h 0

lemma tay_sum {h : ℂ → ℂ} {R : ℝ} (d : DifferentiableOn ℂ h (ball 0 R)) (z : ℂ) (hz : ‖z‖ < R) :
    HasSum (fun k => tay h k * z^k) (h z) := by
  have := hasSum_taylorSeries_on_ball d (by simpa using hz)
  simp only [sub_zero, smul_eq_mul] at this
  convert this using 2; rw [tay]; ring

/-- Step 4: the coefficients of `Q` with an index above `ρ` are zero. -/
lemma high (a0 : ∀ i, a i ≠ 0) (fin : ∀ r, {i | ‖a i‖ ≤ r}.Finite)
    (sum : Summable fun i => ‖a i‖⁻¹^(p+1)) {g Q : ℂ → ℂ} (dQ : Differentiable ℂ Q)
    (hg : ∀ z, g z = exp (Q z) * ∏' i, E p (z / a i)) {C c ρ : ℝ} (hC : 0 < C) (hρ : 0 < ρ)
    (gr : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖g z‖ ≤ C * Real.exp (c * ‖z‖^ρ)) {k : ℕ} (hp : p < k)
    (hk : ρ < k) : tay Q k = 0 := by
  classical
  -- all `a i` keep a distance from `0`
  obtain ⟨δ, hδ, far⟩ : ∃ δ > 0, ∀ i, 2*δ ≤ ‖a i‖ := by
    have : ∀ᶠ δ in 𝓝[>] (0:ℝ), 2*δ ≤ 1 ∧ ∀ i ∈ (fin 1).toFinset, 2*δ ≤ ‖a i‖ := by
      have T : Tendsto (fun δ : ℝ => 2*δ) (𝓝[>] 0) (𝓝 0) := by
        have : Continuous fun δ : ℝ => 2*δ := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      exact (T.eventually (eventually_le_nhds one_pos)).and ((Finset.eventually_all _).2
        fun i _ => T.eventually (eventually_le_nhds (norm_pos_iff.2 (a0 i))))
    obtain ⟨δ, ⟨h1, h2⟩, h3⟩ := (this.and self_mem_nhdsWithin).exists
    refine ⟨δ, h3, fun i => ?_⟩
    by_cases hi : ‖a i‖ ≤ 1
    · exact h2 i (by simpa using hi)
    · exact h1.trans (not_le.1 hi).le
  -- the sum of the `a_n^{-k}` converges
  have sk : Summable fun i => (a i)⁻¹^k := by
    refine Summable.of_norm_bounded_eventually sum ?_
    filter_upwards [(fin 1).compl_mem_cofinite] with i hi
    have hi : 1 < ‖a i‖ := not_le.1 hi
    rw [norm_pow, norm_inv]
    exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hi.le) (by omega)
  let S : ℕ → Finset ι := fun N => (fin (N+1)).toFinset
  have exhaust : Tendsto (fun N => ∑ i ∈ S N, (a i)⁻¹^k) atTop (𝓝 (∑' i, (a i)⁻¹^k)) := by
    have hs : Tendsto (fun s : Finset ι => ∑ i ∈ s, (a i)⁻¹^k) atTop (𝓝 (∑' i, (a i)⁻¹^k)) := by
      simpa [HasSum] using sk.hasSum
    refine hs.comp (tendsto_atTop_finset_of_monotone ?_ ?_)
    · intro M N h i hi
      simp only [S, Finite.mem_toFinset, mem_ofPred_eq] at hi ⊢
      have : (M:ℝ) ≤ N := by exact_mod_cast h
      linarith
    · intro i
      obtain ⟨N, hN⟩ := exists_nat_ge ‖a i‖
      exact ⟨N, by simp only [S, Finite.mem_toFinset, mem_ofPred_eq]; linarith⟩
  have T1 := (RealPart.vanish (A := Real.log C) (B := (Q 0).re) (C := c * 2^ρ) hρ.le hk).comp
    (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop (R := ℝ)))
  have T2 := ((exhaust.const_sub (∑' i, (a i)⁻¹^k)).div_const (k:ℂ)).norm
  have T := T1.add T2
  rw [sub_self, zero_div, norm_zero, add_zero] at T
  refine norm_le_zero_iff.1 (ge_of_tendsto' T fun N => ?_)
  have R1 : (1:ℝ) ≤ N+1 := by linarith [N.cast_nonneg (α := ℝ)]
  obtain ⟨h, dh, eh, re, h0⟩ := inDisc a0 fin sum dQ hg (R := N+1)
    (M := Real.log C + c * (2*(N+1:ℝ))^ρ) R1 fun z hz => by
      rw [Real.exp_add, Real.exp_log hC, ← hz]
      exact gr z (by rw [hz]; linarith)
  have hser := tay_sum dh
  have cb := RealPart.coefficientBound hser (by linarith : (0:ℝ) < N+1)
    (fun z hz => re z (by simpa using hz)) (k := k) (by omega)
  have t0 : tay h 0 = h 0 := by simp [tay]
  have cmp := compare (Q := Q) (h := h) (q := tay Q) (c := tay h) sum (lt_min hδ one_pos)
    (fun i => (by gcongr; exact min_le_left _ _ : 2 * min δ 1 ≤ 2*δ).trans (far i))
    (fun z _ => tay_sum (R := ‖z‖+1) dQ.differentiableOn z (by linarith))
    (fun z hz => hser z (hz.trans_le ((min_le_right _ _).trans R1))) (S N)
    (fun z hz => by
      rw [← hg]
      exact eh z (by simpa using hz.trans_le ((min_le_right _ _).trans R1))) hp
  rw [cmp]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  rw [t0, h0, Real.mul_rpow zero_le_two (by linarith)] at cb
  simp only [Function.comp_apply]
  convert cb using 3; ring

/-- `ana.conformal.hadamard.proof`. The family `a` lists the zeros of `f` other than `0`, each as
often as its order says; `ι` may be finite or infinite. The product converges uniformly on discs
for every order of the factors, and `m` is the order of the zero at `0`. -/
theorem hadamard {f : ℂ → ℂ} (df : Differentiable ℂ f) (f0 : f ≠ 0) {ρ C c : ℝ} (hρ : 0 < ρ)
    (hC : 0 < C) (hc : 0 < c) (gr : ∀ z, ‖f z‖ ≤ C * Real.exp (c * ‖z‖^ρ))
    (a : ι → ℂ) (a0 : ∀ i, a i ≠ 0)
    (la : ∀ w ≠ 0, {i | a i = w}.encard = analyticOrderAt f w) :
    Summable (fun i => ‖a i‖⁻¹^(⌊ρ⌋₊+1)) ∧
    (∀ r, HasProdUniformlyOn (fun i z => E ⌊ρ⌋₊ (z / a i)) (fun z => ∏' i, E ⌊ρ⌋₊ (z / a i))
      (closedBall 0 r)) ∧
    ∃ Q : ℂ[X], Q.natDegree ≤ ⌊ρ⌋₊ ∧
      ∀ z, f z = z^(analyticOrderNatAt f 0) * exp (Q.eval z) * ∏' i, E ⌊ρ⌋₊ (z / a i) := by
  -- the function `g = f / z^m`
  have an : AnalyticOnNhd ℂ f univ := fun z _ => df.analyticAt z
  have fin0 w : analyticOrderAt f w ≠ ⊤ := fun h => f0 (funext fun z =>
    an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ w)
      (analyticOrderAt_eq_top.1 h) (mem_univ z))
  obtain ⟨m, g, dg, g0, fg⟩ : ∃ (m : ℕ) (g : ℂ → ℂ), Differentiable ℂ g ∧ g 0 ≠ 0 ∧
      ∀ z, f z = z^m * g z := by
    rcases ComplexAnalysis.Zeros.localForm isOpen_univ (mem_univ 0) df.differentiableOn with h | h
    · exact absurd (analyticOrderAt_eq_top.2 h) (fin0 0)
    · obtain ⟨m, g, dg, g0, e, _⟩ := h
      exact ⟨m, g, differentiableOn_univ.1 dg, g0, fun z => by simpa using e z (mem_univ z)⟩
  have hm : analyticOrderNatAt f 0 = m := by
    have : analyticOrderAt f 0 = m := (df.analyticAt 0).analyticOrderAt_eq_natCast.2
      ⟨g, dg.analyticAt 0, g0, .of_forall fun z => by rw [fg, sub_zero, smul_eq_mul]⟩
    simp [analyticOrderNatAt, this]
  have lg : Lists a g := fun w => by
    by_cases hw : w = 0
    · rw [hw, (dg.analyticAt 0).analyticOrderAt_eq_zero.2 g0, Set.encard_eq_zero]
      exact eq_empty_iff_forall_notMem.2 fun i hi => a0 i hi
    · have pw : AnalyticAt ℂ (fun z : ℂ => z^m) w := by fun_prop
      rw [la w hw, show f = (fun z : ℂ => z^m) * g from funext fg,
        analyticOrderAt_mul pw (dg.analyticAt w),
        pw.analyticOrderAt_eq_zero.2 (pow_ne_zero m hw), zero_add]
  -- it satisfies the same bound for `|z| ≥ 1`, and it is bounded for `|z| ≤ 1`
  have far : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖g z‖ ≤ C * Real.exp (c * ‖z‖^ρ) := fun z hz => by
    refine le_trans ?_ (gr z)
    rw [fg, norm_mul, norm_pow]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hz)
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn
    dg.continuous.continuousOn
  have growth : Growth g (max C K) c ρ := fun z => by
    rcases le_total 1 ‖z‖ with hz | hz
    · exact (far z hz).trans (by gcongr; exact le_max_left _ _)
    · have : 1 ≤ Real.exp (c * ‖z‖^ρ) := Real.one_le_exp (by positivity)
      have pos : 0 ≤ max C K := hC.le.trans (le_max_left _ _)
      exact ((hK z (by simpa using hz)).trans (le_max_right C K)).trans
        (le_mul_of_one_le_right pos this)
  -- step 1
  obtain ⟨fin, sum'⟩ := sparse dg g0 (hC.trans_le (le_max_left C K)) hc hρ growth lg
    (s := ((⌊ρ⌋₊+1 : ℕ) : ℝ)) (by push_cast; exact Nat.lt_floor_add_one ρ)
  have sum : Summable fun i => ‖a i‖⁻¹^(⌊ρ⌋₊+1) := by
    convert sum' using 2 with i
    rw [Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, inv_pow]
  refine ⟨sum, converges fin sum, ?_⟩
  -- step 2
  obtain ⟨dP, oP⟩ := zeros a0 fin sum
  have finF w : {i | a i = w}.Finite := (fin ‖w‖).subset fun i h => by
    rw [mem_ofPred_eq] at h ⊢; rw [h]
  obtain ⟨u, du, nu, eu⟩ := quotient dg dP (fun w => (lg w).symm.trans (oP w).symm)
    fun w => by rw [oP]; exact (finF w).encard_lt_top.ne
  obtain ⟨Q, dQ, eQ⟩ := Conformal.Star.logarithm isOpen_univ (mem_univ 0)
    (convex_univ.starConvex (mem_univ (0:ℂ))) du.differentiableOn fun z _ => nu z
  have dQ := differentiableOn_univ.1 dQ
  have hg z : g z = exp (Q z) * ∏' i, E ⌊ρ⌋₊ (z / a i) := by rw [eu, eQ z (mem_univ z)]
  -- steps 3 and 4
  have zero : ∀ k, ⌊ρ⌋₊ < k → tay Q k = 0 := fun k hk =>
    high a0 fin sum dQ hg hC hρ far hk (Nat.lt_of_floor_lt hk)
  refine ⟨∑ k ∈ Finset.range (⌊ρ⌋₊+1), Polynomial.C (tay Q k) * X^k, ?_, fun z => ?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ fun k hk =>
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  · have : Q z = (∑ k ∈ Finset.range (⌊ρ⌋₊+1), Polynomial.C (tay Q k) * X^k).eval z := by
      rw [eval_finsetSum]
      simp only [eval_mul, eval_C, eval_pow, eval_X]
      refine (tay_sum (R := ‖z‖+1) dQ.differentiableOn z (by linarith)).unique
        (hasSum_sum_of_ne_finset_zero fun k hk => ?_)
      rw [zero k (by simpa using hk), zero_mul]
    rw [hm, ← this, fg, hg, mul_assoc]

end Arche.Lessons.EntirePaths.Hadamard
