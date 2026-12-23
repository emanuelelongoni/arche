import Arche.Lessons.BanachAlgebras.Algebra
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic

/-!
The spectrum is not empty: the proof by averages over roots of unity (Rickart).
The numbers `ω ^ k` with `0 ≤ k < n` are the members of `nthRootsFinset n 1`.
-/

namespace Arche.Lessons.BanachAlgebras.SpectrumRoots

open Filter Topology Polynomial
open Arche.Lessons.BanachAlgebras.Algebra

/-- The product of the factors `1 - w X` over all `n`-th roots of unity `w ≠ z`. -/
noncomputable def others (n : ℕ) (z : ℂ) : ℂ[X] :=
  ∏ w ∈ (nthRootsFinset n (1 : ℂ)).erase z, (1 - C w * X)

theorem card_roots {n : ℕ} (hn : n ≠ 0) : (nthRootsFinset n (1 : ℂ)).card = n :=
  (Complex.isPrimitiveRoot_exp n hn).card_nthRootsFinset

/-- `1 - X ^ n` is the product of the `1 - w X`. -/
theorem factor_all {n : ℕ} (hn : n ≠ 0) :
    ∏ w ∈ nthRootsFinset n (1 : ℂ), (1 - C w * X) = (1 : ℂ[X]) - X ^ n := by
  apply Polynomial.funext
  intro x
  have h := (Complex.isPrimitiveRoot_exp n hn).pow_sub_pow_eq_prod_sub_mul (1 : ℂ) x
    (Nat.pos_of_ne_zero hn)
  simp only [eval_prod, eval_sub, eval_one, eval_mul, eval_C, eval_X, eval_pow]
  rw [← h, one_pow]

theorem factor_one {n : ℕ} (hn : n ≠ 0) {z : ℂ} (hz : z ∈ nthRootsFinset n (1 : ℂ)) :
    (1 - C z * X) * others n z = 1 - X ^ n := by
  rw [others, Finset.mul_prod_erase _ (fun w => (1 : ℂ[X]) - C w * X) hz, factor_all hn]

/-- The value at `z⁻¹` of the product without the factor of `z` is `n`. -/
theorem others_value {n : ℕ} (hn : n ≠ 0) {z : ℂ} (hz : z ∈ nthRootsFinset n (1 : ℂ)) :
    (others n z).eval z⁻¹ = n := by
  have hz1 : z ^ n = 1 := (mem_nthRootsFinset (Nat.pos_of_ne_zero hn) 1).1 hz
  have hz0 : z ≠ 0 := by rintro rfl; simp [hn] at hz1
  have hne : (1 : ℂ[X]) - C z * X ≠ 0 := by
    intro h
    simpa using congrArg (eval 0) h
  have hgeom : others n z = ∑ i ∈ Finset.range n, (C z * X) ^ i := by
    apply mul_left_cancel₀ hne
    rw [factor_one hn hz, mul_neg_geom_sum, mul_pow, ← C_pow, hz1, C_1, one_mul]
  rw [hgeom, eval_finsetSum]
  simp [hz0]

/-- Step 1, the identity of polynomials. Both sides have degree less than `n` and
agree at the `n` numbers `z⁻¹`. -/
theorem polynomial_average {n : ℕ} (hn : n ≠ 0) :
    ∑ z ∈ nthRootsFinset n (1 : ℂ), others n z = C (n : ℂ) := by
  have hpos := Nat.pos_of_ne_zero hn
  have hroot : ∀ z ∈ nthRootsFinset n (1 : ℂ), z ^ n = 1 := fun z hz =>
    (mem_nthRootsFinset hpos 1).1 hz
  refine eq_of_natDegree_lt_card_of_eval_eq' _ _ (nthRootsFinset n (1 : ℂ)) ?_ ?_
  · intro y hy
    have hy' : y⁻¹ ∈ nthRootsFinset n (1 : ℂ) :=
      (mem_nthRootsFinset hpos 1).2 (by rw [inv_pow, hroot y hy, inv_one])
    have hy0 : y ≠ 0 := by rintro rfl; simpa [hn] using hroot 0 hy
    rw [eval_finsetSum, eval_C, Finset.sum_eq_single_of_mem _ hy']
    · simpa using others_value hn hy'
    · intro z hz hne
      rw [others, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hne.symm, hy'⟩) (by simp [hy0])
  · rw [natDegree_C, max_eq_left (Nat.zero_le _), card_roots hn]
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le (n := n - 1) _ _ fun z hz => ?_)
      (by omega)
    refine (natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun w _ => ?_).trans
      (by rw [Finset.card_erase_of_mem hz, card_roots hn]; simp))
    refine (natDegree_sub_le _ _).trans ?_
    simpa using (natDegree_C_mul_le w X).trans natDegree_X_le

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]

omit [CompleteSpace A] [NormOneClass A] in
/-- Step 1. If all `1 - z x` are invertible, so is `1 - x ^ n`, and its inverse is the average
of the inverses. -/
theorem average {n : ℕ} (hn : n ≠ 0) (x : A)
    (h : ∀ z ∈ nthRootsFinset n (1 : ℂ), IsUnit (1 - z • x)) :
    IsUnit (1 - x ^ n) ∧ Ring.inverse (1 - x ^ n) =
      (n : ℂ)⁻¹ • ∑ z ∈ nthRootsFinset n (1 : ℂ), Ring.inverse (1 - z • x) := by
  have hev : ∀ z : ℂ, aeval x ((1 : ℂ[X]) - C z * X) = 1 - z • x := fun z => by
    simp [Algebra.smul_def]
  have hall : aeval x ((1 : ℂ[X]) - X ^ n) = 1 - x ^ n := by simp
  have hunit : IsUnit (1 - x ^ n) := by
    rw [← hall, ← factor_all hn]
    have key : ∀ s : Finset ℂ, (∀ z ∈ s, IsUnit (1 - z • x)) →
        IsUnit (aeval x (∏ w ∈ s, ((1 : ℂ[X]) - C w * X))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert w s hw ih =>
        intro hs
        rw [Finset.prod_insert hw, map_mul, hev]
        exact (hs w (Finset.mem_insert_self _ _)).mul
          (ih fun z hz => hs z (Finset.mem_insert_of_mem hz))
    exact key _ h
  refine ⟨hunit, ?_⟩
  have hsum := congrArg (aeval x) (polynomial_average hn)
  rw [map_sum, aeval_C] at hsum
  have hterm : ∀ z ∈ nthRootsFinset n (1 : ℂ),
      aeval x (others n z) = Ring.inverse (1 - z • x) * (1 - x ^ n) := by
    intro z hz
    rw [← hall, ← factor_one hn hz, map_mul, hev, ← mul_assoc,
      Ring.inverse_mul_cancel _ (h z hz), one_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul] at hsum
  have hleft : ((n : ℂ)⁻¹ • ∑ z ∈ nthRootsFinset n (1 : ℂ), Ring.inverse (1 - z • x)) *
      (1 - x ^ n) = 1 := by
    rw [smul_mul_assoc, hsum, Algebra.algebraMap_eq_smul_one, smul_smul,
      inv_mul_cancel₀ (by exact_mod_cast hn), one_smul]
  calc Ring.inverse (1 - x ^ n)
      = ((n : ℂ)⁻¹ • ∑ z ∈ nthRootsFinset n (1 : ℂ), Ring.inverse (1 - z • x)) *
          (1 - x ^ n) * Ring.inverse (1 - x ^ n) := by rw [hleft, one_mul]
    _ = _ := by rw [mul_assoc, Ring.mul_inverse_cancel _ hunit, mul_one]

omit [CompleteSpace A] [NormOneClass A] in
theorem unit_scaled {a : A} {l : ℂ} (hl : l ≠ 0) (h : IsUnit (algebraMap ℂ A l - a)) :
    IsUnit (1 - l⁻¹ • a) := by
  have h1 : (1 : A) - l⁻¹ • a = algebraMap ℂ A l⁻¹ * (algebraMap ℂ A l - a) := by
    rw [mul_sub, ← map_mul, inv_mul_cancel₀ hl, map_one, ← Algebra.smul_def]
  rw [h1]
  exact ((IsUnit.mk0 _ (inv_ne_zero hl)).map (algebraMap ℂ A)).mul h

/-- For `|l| > r(a)` the powers of `l⁻¹ a` tend to `0`. -/
theorem powers_to_zero (a : A) {l : ℂ} (hl : radius a < ‖l‖) :
    Tendsto (fun n : ℕ => (l⁻¹ • a) ^ n) atTop (𝓝 0) := by
  have hl0 : l ≠ 0 := norm_pos_iff.1 ((radius_nonneg a).trans_lt hl)
  have h := (large_numbers a hl).1.tendsto_atTop_zero.const_smul l
  rw [smul_zero] at h
  refine h.congr fun n => ?_
  rw [smul_smul, pow_succ', ← mul_assoc, mul_inv_cancel₀ hl0, one_mul, smul_pow]

/-- Step 2. If `r(a) > 0`, some spectral value has the absolute value `r(a)`. -/
theorem two_circles (a : A) (hr : 0 < radius a) : ∃ l ∈ spectrum ℂ a, ‖l‖ = radius a := by
  by_contra! hno
  set r := radius a with hrdef
  have hunit : ∀ l : ℂ, r ≤ ‖l‖ → IsUnit (1 - l⁻¹ • a) := by
    intro l hl
    refine unit_scaled (norm_pos_iff.1 (hr.trans_le hl)) ?_
    rcases hl.eq_or_lt with h | h
    · by_contra hs
      exact hno l hs h.symm
    · exact unit_of_radius_lt a h
  let R : ℂ → A := fun l => Ring.inverse (1 - l⁻¹ • a)
  let K : Set ℂ := {l | r ≤ ‖l‖ ∧ ‖l‖ ≤ 2 * r}
  have hK : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      (Metric.isBounded_closedBall.subset (fun l hl => mem_closedBall_zero_iff.2 hl.2))
  have hR : ContinuousOn R K := by
    refine units_open_continuous.2.comp (t := {b : A | IsUnit b}) ?_ fun l hl => hunit l hl.1
    refine continuousOn_const.sub (ContinuousOn.smul ?_ continuousOn_const)
    exact continuousOn_inv₀.mono fun l hl => norm_pos_iff.1 (hr.trans_le hl.1)
  have huc := hK.uniformContinuousOn_of_continuous hR
  have hrC : ((r : ℂ)) ≠ 0 := by exact_mod_cast hr.ne'
  have hnr : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
  -- The averages over the two circles.
  have havg : ∀ ε > 0, ∃ s : ℝ, 1 < s ∧ ∀ n : ℕ, n ≠ 0 →
      ‖Ring.inverse (1 - ((r : ℂ)⁻¹ • a) ^ n) -
        Ring.inverse (1 - (((s * r : ℝ) : ℂ)⁻¹ • a) ^ n)‖ ≤ ε := by
    intro ε hε
    obtain ⟨d, hd, huc⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
    refine ⟨1 + min 1 (d / (2 * r)), by simp; positivity, fun n hn => ?_⟩
    set e := min 1 (d / (2 * r)) with he
    have he0 : 0 < e := by positivity
    have he1 : e ≤ 1 := min_le_left _ _
    have hed : e * r < d := by
      calc e * r ≤ d / (2 * r) * r := by gcongr; exact min_le_right _ _
        _ = d / 2 := by field_simp
        _ < d := half_lt_self hd
    have hsr : 0 < (1 + e) * r := by positivity
    have hroots : ∀ z ∈ nthRootsFinset n (1 : ℂ), ‖z‖ = 1 ∧ z ≠ 0 := by
      intro z hz
      have hz1 := (mem_nthRootsFinset (Nat.pos_of_ne_zero hn) (1 : ℂ)).1 hz
      have hz2 := Complex.norm_eq_one_of_pow_eq_one hz1 hn
      exact ⟨hz2, norm_pos_iff.1 (by rw [hz2]; exact one_pos)⟩
    have hnorm : ∀ t : ℝ, 0 < t → ∀ z ∈ nthRootsFinset n (1 : ℂ), ‖z⁻¹ * (t : ℂ)‖ = t := by
      intro t ht z hz
      rw [norm_mul, norm_inv, (hroots z hz).1, inv_one, one_mul, Complex.norm_real,
        Real.norm_of_nonneg ht.le]
    have hswap : ∀ t : ℝ, ∀ z : ℂ, z • ((t : ℂ)⁻¹ • a) = (z⁻¹ * (t : ℂ))⁻¹ • a := by
      intro t z
      rw [smul_smul, mul_inv, inv_inv]
    have hA : ∀ t : ℝ, r ≤ t → 0 < t → Ring.inverse (1 - ((t : ℂ)⁻¹ • a) ^ n) =
        (n : ℂ)⁻¹ • ∑ z ∈ nthRootsFinset n (1 : ℂ), R (z⁻¹ * (t : ℂ)) := by
      intro t hrt ht
      rw [(average hn ((t : ℂ)⁻¹ • a) fun z hz => ?_).2]
      · simp only [hswap, R]
      · rw [hswap]
        exact hunit _ (by rw [hnorm t ht z hz]; exact hrt)
    rw [hA r le_rfl hr, hA ((1 + e) * r) (by nlinarith) hsr, ← smul_sub,
      ← Finset.sum_sub_distrib, norm_smul, norm_inv, Complex.norm_natCast]
    have hle : ‖∑ z ∈ nthRootsFinset n (1 : ℂ),
        (R (z⁻¹ * (r : ℂ)) - R (z⁻¹ * (((1 + e) * r : ℝ) : ℂ)))‖ ≤ n * ε := by
      refine (norm_sum_le_of_le _ (f := fun z => R (z⁻¹ * (r : ℂ)) -
        R (z⁻¹ * (((1 + e) * r : ℝ) : ℂ))) (n := fun _ => ε) fun z hz => ?_).trans
        (by rw [Finset.sum_const, card_roots hn, nsmul_eq_mul])
      rw [← dist_eq_norm]
      refine (huc _ ⟨?_, ?_⟩ _ ⟨?_, ?_⟩ ?_).le
      · rw [hnorm r hr z hz]
      · rw [hnorm r hr z hz]; linarith
      · rw [hnorm _ hsr z hz]; nlinarith
      · rw [hnorm _ hsr z hz]; nlinarith
      · rw [dist_eq_norm, ← mul_sub, norm_mul, norm_inv, (hroots z hz).1, inv_one, one_mul,
          ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
          abs_of_nonneg (by nlinarith)]
        linarith
    have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    calc (n : ℝ)⁻¹ * _ ≤ (n : ℝ)⁻¹ * (n * ε) := by gcongr
      _ = ε := by field_simp
  have hcont1 : ContinuousAt (Ring.inverse : A → A) 1 :=
    units_open_continuous.2.continuousAt (units_open_continuous.1.mem_nhds isUnit_one)
  -- The inverses of `1 - r⁻ⁿ aⁿ` tend to `1`.
  have hinv : Tendsto (fun n : ℕ => Ring.inverse (1 - ((r : ℂ)⁻¹ • a) ^ n)) atTop (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨s, hs, hle⟩ := havg (ε / 2) (by positivity)
    have hsr : radius a < ‖((s * r : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      change r < s * r
      nlinarith
    have h1 : Tendsto (fun n : ℕ => 1 - (((s * r : ℝ) : ℂ)⁻¹ • a) ^ n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (powers_to_zero a hsr)
    have h2 := hcont1.tendsto.comp h1
    rw [Ring.inverse_one] at h2
    filter_upwards [Metric.tendsto_nhds.1 h2 (ε / 2) (by positivity), eventually_ge_atTop 1]
      with n hn hn1
    have h3 := hle n (by omega)
    rw [← dist_eq_norm] at h3
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt h3 hn).trans_eq (add_halves ε))
  -- So `r⁻ⁿ aⁿ` tends to `0`.
  have hback : Tendsto (fun n : ℕ => ((r : ℂ)⁻¹ • a) ^ n) atTop (𝓝 0) := by
    have h1 := hcont1.tendsto.comp hinv
    rw [Ring.inverse_one] at h1
    have h2 : Tendsto (fun n : ℕ => 1 - Ring.inverse (Ring.inverse
        (1 - ((r : ℂ)⁻¹ • a) ^ n))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : A))).sub h1
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hu : IsUnit (1 - ((r : ℂ)⁻¹ • a) ^ n) := by
      refine (average (by omega) _ fun z hz => ?_).1
      have hz1 := (mem_nthRootsFinset hn (1 : ℂ)).1 hz
      have hz2 := Complex.norm_eq_one_of_pow_eq_one hz1 (by omega)
      have := hunit (z⁻¹ * r) (by rw [norm_mul, norm_inv, hz2, hnr]; simp)
      rwa [mul_inv, inv_inv, ← smul_smul] at this
    obtain ⟨u, hu⟩ := hu
    rw [← hu, Ring.inverse_unit, Ring.inverse_unit, inv_inv, hu, sub_sub_cancel]
  -- But `‖aⁿ‖ ≥ rⁿ`.
  have hsmall := (tendsto_iff_norm_sub_tendsto_zero.1 hback).eventually_lt_const one_pos
  obtain ⟨n, hn, hn1⟩ := (hsmall.and (eventually_ge_atTop 1)).exists
  rw [sub_zero, smul_pow, norm_smul, norm_pow, norm_inv, hnr, inv_pow,
    inv_mul_lt_iff₀ (by positivity), mul_one] at hn
  exact absurd (radius_pow_le a hn1) (not_le.2 hn)

/-- ana.banach-algebras.spectrum.proof-by-roots-of-unity. Some spectral value has the
absolute value `r(a)`; so the spectrum is not empty, and its largest absolute value is
the limit of `‖a ^ n‖ ^ (1 / n)`. -/
theorem byRoots (a : A) :
    (∃ l ∈ spectrum ℂ a, ‖l‖ = radius a) ∧ (spectrum ℂ a).Nonempty ∧
      ∃ r : ℝ, IsGreatest ((fun l : ℂ => ‖l‖) '' spectrum ℂ a) r ∧
        Tendsto (fun n : ℕ => ‖a ^ n‖ ^ (1 / (n : ℝ))) atTop (𝓝 r) := by
  have h : ∃ l ∈ spectrum ℂ a, ‖l‖ = radius a := by
    rcases (radius_nonneg a).eq_or_lt with h0 | h0
    · -- Step 3, which both proofs share.
      exact ⟨0, radius_zero a h0.symm, by rw [norm_zero, h0]⟩
    · exact two_circles a h0
  exact ⟨h, largest_of_exists a h⟩

end Arche.Lessons.BanachAlgebras.SpectrumRoots
