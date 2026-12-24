import Arche.Lessons.CStarAlgebras.Wold
import Arche.Lessons.CStarAlgebras.IsometryPolynomials
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Tactic

/-! Coburn's theorem: isometries that are not unitary generate the same C*-algebra. -/

namespace Arche.Lessons.CStarAlgebras.Coburn

open Wold IsometryPolynomials StarAlgebra Filter Topology ContinuousLinearMap

/-- The square summable sequences. -/
abbrev Seq := lp (fun _ : ℕ => ℂ) 2

/-- `(a₀, a₁, …) ↦ (0, a₀, a₁, …)`, an isometry. -/
noncomputable def shiftIsometry : Seq →ₗᵢ[ℂ] Seq where
  toFun a := ⟨push a, by
    rw [memℓp_iff, ← summable_nat_add_iff 1]
    exact (memℓp_iff _).mp a.2⟩
  map_add' a b := by ext n; cases n <;> simp [push]
  map_smul' c a := by ext n; cases n <;> simp [push]
  norm_map' a := by
    have h (b : Seq) : ‖b‖ ^ 2 = ∑' n, ‖b n‖ ^ 2 := by
      simpa using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) b
    have s (b : Seq) : Summable fun n => ‖b n‖ ^ 2 := (memℓp_iff _).mp b.2
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [h, h, (s _).tsum_eq_zero_add]
    simp [push]

/-- The shift `S`. -/
noncomputable def shift : Seq →L[ℂ] Seq := shiftIsometry.toContinuousLinearMap

theorem shift_zero (a : Seq) : shift a 0 = 0 := rfl

theorem shift_succ (a : Seq) (n : ℕ) : shift a (n + 1) = a n := rfl

theorem shift_norm (a : Seq) : ‖shift a‖ = ‖a‖ := shiftIsometry.norm_map a

/-- The standard basis. -/
noncomputable def e (n : ℕ) : Seq := lp.single 2 n (1 : ℂ)

theorem inner_e (n : ℕ) (a : Seq) : inner ℂ (e n) a = a n := by
  rw [e, lp.inner_single_left]; simp

theorem e_apply (n k : ℕ) : e n k = if k = n then 1 else 0 := by
  rw [e, lp.single_apply, Pi.single_apply]

theorem shift_e (n : ℕ) : shift (e n) = e (n + 1) := by
  ext k
  cases k with
  | zero => rw [shift_zero, e_apply]; simp
  | succ k => rw [shift_succ, e_apply, e_apply]; simp

theorem star_shift_apply (a : Seq) (n : ℕ) : star shift a n = a (n + 1) := by
  rw [← inner_e, ← inner_e, ← shift_e]
  exact adjoint_inner_right shift (e n) a

theorem star_shift_e (n : ℕ) : star shift (e (n + 1)) = e n := by
  rw [← shift_e]; exact star_apply shift_norm _

theorem star_shift_e_zero : star shift (e 0) = 0 := by
  ext n; rw [star_shift_apply, e_apply]; simp

theorem shift_pow_e (m n : ℕ) : (shift ^ m) (e n) = e (n + m) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ']; exact (congrArg shift ih).trans (shift_e _)

theorem star_shift_pow_e (m n : ℕ) : (star shift ^ m) (e (n + m)) = e n := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ]
    exact (congrArg (star shift ^ m) (star_shift_e (n + m))).trans ih

/-- `S^m S*^n e_k = e_{k+m-n}` for `k ≥ n`. -/
theorem mono_shift_e {k n : ℕ} (h : n ≤ k) (m : ℕ) : mono shift (m, n) (e k) = e (k - n + m) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' h
  change (shift ^ m) ((star shift ^ n) (e (d + n))) = _
  rw [star_shift_pow_e, shift_pow_e, Nat.add_sub_cancel]

/-- `S^m S*^n e_k = 0` for `k < n`. -/
theorem mono_shift_e_lt {k n : ℕ} (h : k < n) (m : ℕ) : mono shift (m, n) (e k) = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
  change (shift ^ m) ((star shift ^ (k + d + 1)) (e k)) = 0
  have : (star shift ^ (k + 1)) (e k) = 0 := by
    have h := star_shift_pow_e k 0
    rw [zero_add] at h
    rw [pow_succ']
    exact (congrArg (⇑(star shift)) h).trans star_shift_e_zero
  rw [show k + d + 1 = d + (k + 1) by ring, pow_add]
  change (shift ^ m) ((star shift ^ d) ((star shift ^ (k + 1)) (e k))) = 0
  rw [this, map_zero, map_zero]

/-! ### Step 2: the bound by the shift -/

/-- `q(z) = ∑ c_{mn} z^{m-n}`. -/
noncomputable def symbolValue (c : ℕ × ℕ →₀ ℂ) (z : ℂ) : ℂ :=
  ∑ k ∈ c.support, c k * z ^ ((k.1 : ℤ) - k.2)

/-- The test vector `∑ z^{-k} e_k`, `N ≤ k < N + r`, before it is divided by `√r`. -/
noncomputable def test (N r : ℕ) (z : ℂ) : Seq := ∑ k ∈ Finset.Ico N (N + r), z ^ (-(k : ℤ)) • e k

theorem inner_test (N r : ℕ) (z : ℂ) (k : ℕ) :
    inner ℂ (test N r z) (e k) =
      if k ∈ Finset.Ico N (N + r) then (starRingEnd ℂ) (z ^ (-(k : ℤ))) else 0 := by
  rw [test, sum_inner]
  simp_rw [inner_smul_left, inner_e, e_apply]
  simp

theorem conj_zpow {z : ℂ} (hz : ‖z‖ = 1) (k : ℤ) : (starRingEnd ℂ) (z ^ (-k)) = z ^ k := by
  have : (starRingEnd ℂ) z = z⁻¹ := (Complex.inv_eq_conj hz).symm
  rw [map_zpow₀, this, inv_zpow, zpow_neg, inv_inv]

/-- The coefficient of `S^m S*^n` at the test vector. -/
theorem test_coefficient {z : ℂ} (hz : ‖z‖ = 1) {N m n : ℕ} (hn : n ≤ N) (r : ℕ) :
    inner ℂ (test N r z) (mono shift (m, n) (test N r z)) =
      z ^ ((m : ℤ) - n) * ((r - ((m : ℤ) - n).natAbs : ℕ) : ℂ) := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have term : ∀ k ∈ Finset.Ico N (N + r),
      inner ℂ (test N r z) (z ^ (-(k : ℤ)) • mono shift (m, n) (e k)) =
        if k - n + m ∈ Finset.Ico N (N + r) then z ^ ((m : ℤ) - n) else 0 := by
    intro k hk
    have hk' := Finset.mem_Ico.mp hk
    rw [mono_shift_e (hn.trans hk'.1), inner_smul_right, inner_test]
    split_ifs with h
    · rw [conj_zpow hz, ← zpow_add₀ hz0]
      congr 1; omega
    · rw [mul_zero]
  conv_lhs => rw [show mono shift (m, n) (test N r z) =
    ∑ k ∈ Finset.Ico N (N + r), z ^ (-(k : ℤ)) • mono shift (m, n) (e k) by simp [test]]
  rw [inner_sum, Finset.sum_congr rfl term, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    mul_comm]
  congr 2
  have : (Finset.Ico N (N + r)).filter (fun k => k - n + m ∈ Finset.Ico N (N + r)) =
      Finset.Ico (max N (N + n - m)) (min (N + r) (N + r + n - m)) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
  rw [this, Nat.card_Ico]
  omega

theorem test_norm {z : ℂ} (hz : ‖z‖ = 1) (N r : ℕ) : ‖test N r z‖ ^ 2 = r := by
  have h := test_coefficient hz (Nat.zero_le N) (m := 0) r
  have : mono shift (0, 0) = 1 := by simp [mono]
  rw [this] at h
  have h' : ((‖test N r z‖ ^ 2 : ℝ) : ℂ) = r := by
    have := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (test N r z)
    push_cast
    exact this.symm.trans (h.trans (by simp))
  exact_mod_cast h'

/-- Step 2. `|q(z)| ≤ ‖p(S)‖` on the circle. -/
theorem symbol_le (c : ℕ × ℕ →₀ ℂ) {z : ℂ} (hz : ‖z‖ = 1) : ‖symbolValue c z‖ ≤ ‖poly shift c‖ := by
  let N := c.support.sup Prod.snd
  -- the values at the test vectors of length one
  let v : ℕ → ℂ := fun r =>
    ∑ k ∈ c.support, c k * (z ^ ((k.1 : ℤ) - k.2) *
      (((r - ((k.1 : ℤ) - k.2).natAbs : ℕ) : ℂ) / r))
  have value (r : ℕ) (hr : 0 < r) :
      v r = inner ℂ (test N r z) (poly shift c (test N r z)) / r := by
    rw [poly_apply, sum_apply, inner_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    change _ = inner ℂ (test N r z) (c k • mono shift k (test N r z)) / r
    rw [inner_smul_right, test_coefficient hz (Finset.le_sup (f := Prod.snd) hk)]
    ring
  have bound : ∀ᶠ r in atTop, ‖v r‖ ≤ ‖poly shift c‖ := by
    filter_upwards [eventually_gt_atTop 0] with r hr
    have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    rw [value r hr, norm_div, Complex.norm_natCast, div_le_iff₀ hr']
    calc _ ≤ ‖test N r z‖ * ‖poly shift c (test N r z)‖ := norm_inner_le_norm _ _
      _ ≤ ‖test N r z‖ * (‖poly shift c‖ * ‖test N r z‖) := by
          gcongr; exact le_opNorm _ _
      _ = ‖poly shift c‖ * ‖test N r z‖ ^ 2 := by ring
      _ = _ := by rw [test_norm hz]
  have one (d : ℕ) : Tendsto (fun r : ℕ => (((r - d : ℕ) : ℂ) / r)) atTop (𝓝 1) := by
    have h : Tendsto (fun r : ℕ => 1 - (d : ℂ) / r) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat _)
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (d + 1)] with r hr
    have : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub (by omega), sub_div, div_self this]
  have lim : Tendsto v atTop (𝓝 (symbolValue c z)) := by
    refine tendsto_finsetSum _ fun k _ => ?_
    have := ((one ((k.1 : ℤ) - k.2).natAbs).const_mul (z ^ ((k.1 : ℤ) - k.2))).const_mul (c k)
    rwa [mul_one] at this
  exact le_of_tendsto lim.norm bound

/-! ### Step 3: isometries are bounded by the shift -/

/-- For a unitary element the functional calculus bounds `p(U)` by the maximum of `q`. -/
theorem unitary_bound {A : Type*} [CStarAlgebra A] {U : A} (hU : U ∈ unitary A) (c : ℕ × ℕ →₀ ℂ) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ z : ℂ, ‖z‖ = 1 → ‖symbolValue c z‖ ≤ C) : ‖poly U c‖ ≤ C := by
  have normal : IsStarNormal U := ⟨hU.1.trans hU.2.symm⟩
  have circle : ∀ z ∈ spectrum ℂ U, ‖z‖ = 1 := fun z hz => by
    simpa using spectrum.subset_circle_of_unitary hU hz
  have c1 (n : ℕ) : Continuous fun z : ℂ => z ^ n := continuous_pow n
  have c2 (n : ℕ) : Continuous fun z : ℂ => star z ^ n := continuous_star.pow n
  have c3 (k : ℕ × ℕ) : Continuous fun z : ℂ => z ^ k.1 * star z ^ k.2 := (c1 _).mul (c2 _)
  have m2 (n : ℕ) : cfc (fun z : ℂ => star z ^ n) U = star U ^ n := by
    rw [cfc_pow (fun z : ℂ => star z) n U continuous_star.continuousOn, cfc_star_id U]
  have m3 (k : ℕ × ℕ) : cfc (fun z : ℂ => z ^ k.1 * star z ^ k.2) U = mono U k := by
    rw [cfc_mul _ _ U (c1 _).continuousOn (c2 _).continuousOn, cfc_pow_id U k.1, m2]; rfl
  have m4 (k : ℕ × ℕ) (a : ℂ) :
      cfc (fun z : ℂ => a • (z ^ k.1 * star z ^ k.2)) U = a • mono U k := by
    rw [cfc_smul a _ U (c3 k).continuousOn, m3]
  have e : poly U c = cfc (fun z : ℂ => ∑ k ∈ c.support, c k • (z ^ k.1 * star z ^ k.2)) U := by
    rw [show (fun z : ℂ => ∑ k ∈ c.support, c k • (z ^ k.1 * star z ^ k.2)) =
      ∑ k ∈ c.support, fun z : ℂ => c k • (z ^ k.1 * star z ^ k.2) by ext; simp,
      cfc_sum (fun k (z : ℂ) => c k • (z ^ k.1 * star z ^ k.2)) U _ fun k _ => ((c3 k).const_smul (c k)).continuousOn, poly_apply]
    exact Finset.sum_congr rfl fun k _ => (m4 k (c k)).symm
  rw [e]
  refine norm_cfc_le hC fun z hz => ?_
  have h1 := circle z hz
  have hz0 : z ≠ 0 := by rintro rfl; simp at h1
  convert h z h1 using 2
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_eq_mul, zpow_sub₀ hz0, zpow_natCast, zpow_natCast, div_eq_mul_inv, ← inv_pow,
    Complex.inv_eq_conj h1]
  rfl

section Bound

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- If `W` carries `T` to `V` and `T*` to `V*`, it carries `p(T)` to `p(V)`. -/
theorem intertwine {V : H →L[ℂ] H} {T : K →L[ℂ] K} (W : K →L[ℂ] H)
    (h : ∀ x, V (W x) = W (T x)) (h' : ∀ x, star V (W x) = W (star T x)) (c x) :
    poly V c (W x) = W (poly T c x) := by
  have pw {A : H →L[ℂ] H} {B : K →L[ℂ] K} (h : ∀ x, A (W x) = W (B x)) (n : ℕ) (x : K) :
      (A ^ n) (W x) = W ((B ^ n) x) := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, pow_succ]
      exact (congrArg (A ^ n) (h x)).trans (ih _)
  rw [poly_apply, poly_apply, sum_apply, sum_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  change c k • (V ^ k.1) ((star V ^ k.2) (W x)) = W (c k • (T ^ k.1) ((star T ^ k.2) x))
  rw [pw h', pw h, map_smul]

/-- A sum in `V` maps a subspace that is mapped to itself by `V` and `V*` to itself. -/
theorem poly_invariant {V : H →L[ℂ] H} (E : Submodule ℂ H) (h : ∀ x ∈ E, V x ∈ E)
    (h' : ∀ x ∈ E, star V x ∈ E) (c) {x : H} (hx : x ∈ E) : poly V c x ∈ E := by
  have pw {A : H →L[ℂ] H} (h : ∀ x ∈ E, A x ∈ E) (n : ℕ) : ∀ x ∈ E, (A ^ n) x ∈ E := by
    induction n with
    | zero => exact fun x hx => hx
    | succ n ih => intro x hx; rw [pow_succ]; exact ih _ (h x hx)
  rw [poly_apply, sum_apply]
  exact E.sum_mem fun k _ => E.smul_mem _ (pw h _ _ (pw h' _ _ hx))

variable {V : H →L[ℂ] H} (hV : ∀ x, ‖V x‖ = ‖x‖)

include hV

/-- Step 3 on the unitary part. -/
theorem bound_unitaryPart (c) {x : H} (hx : x ∈ unitaryPart V) :
    ‖poly V c x‖ ≤ ‖poly shift c‖ * ‖x‖ := by
  have : CompleteSpace (unitaryPart V) := by
    rw [← shiftPart_perp hV]
    exact (Submodule.isClosed_orthogonal _).completeSpace_coe
  let U : unitaryPart V →L[ℂ] unitaryPart V :=
    (V ∘L (unitaryPart V).subtypeL).codRestrict _ fun x => unitary_map x.2
  let U' : unitaryPart V →L[ℂ] unitaryPart V :=
    (star V ∘L (unitaryPart V).subtypeL).codRestrict _ fun x => (unitary_star hV x.2).1
  have hU' : star U = U' :=
    ((eq_adjoint_iff U' U).mpr fun x y => adjoint_inner_left V (y : H) (x : H)).symm
  have hU : U ∈ unitary (unitaryPart V →L[ℂ] unitaryPart V) := by
    refine ⟨?_, ?_⟩
    · rw [hU']; ext x; exact star_apply hV _
    · rw [hU']; ext x; exact (unitary_star hV x.2).2
  have key := intertwine (V := V) (T := U) (unitaryPart V).subtypeL (fun _ => rfl)
    (fun x => by rw [hU']; rfl) c ⟨x, hx⟩
  change poly V c x = _ at key
  rw [key]
  exact (le_opNorm (poly U c) ⟨x, hx⟩).trans (mul_le_mul_of_nonneg_right
    (unitary_bound hU c (norm_nonneg _) fun z hz => symbol_le c hz) (norm_nonneg _))

omit hV in
/-- `a ↦ ∑ aₙ V^n b` for a unit vector `b ∈ L`: a copy of the sequence space. -/
noncomputable def copy (hV : ∀ x, ‖V x‖ = ‖x‖) {b : H} (hb : b ∈ lost V) (h1 : ‖b‖ = 1) :
    Seq →ₗᵢ[ℂ] H := (orbit hV hb h1).orthogonalFamily.linearIsometry

theorem copy_hasSum {b : H} (hb : b ∈ lost V) (h1 : ‖b‖ = 1) (a : Seq) :
    HasSum (fun n => a n • (V ^ n) b) (copy hV hb h1 a) :=
  (orbit hV hb h1).orthogonalFamily.hasSum_linearIsometry a

/-- On a copy `V` acts as `S`. -/
theorem copy_shift {b : H} (hb : b ∈ lost V) (h1 : ‖b‖ = 1) (a : Seq) :
    V (copy hV hb h1 a) = copy hV hb h1 (shift a) := by
  have h := (copy_hasSum hV hb h1 a).mapL V
  have h' := (hasSum_nat_add_iff' 1).mpr (copy_hasSum hV hb h1 (shift a))
  simp only [Finset.range_one, Finset.sum_singleton, shift_zero, zero_smul, sub_zero,
    shift_succ] at h'
  refine h.unique (h'.congr_fun fun n => ?_)
  rw [map_smul, pow_succ']; rfl

/-- On a copy `V*` acts as `S*`. -/
theorem copy_star {b : H} (hb : b ∈ lost V) (h1 : ‖b‖ = 1) (a : Seq) :
    star V (copy hV hb h1 a) = copy hV hb h1 (star shift a) := by
  have split : a = a 0 • e 0 + shift (star shift a) := by
    ext n
    cases n with
    | zero =>
      change a 0 = a 0 • e 0 0 + shift (star shift a) 0
      rw [shift_zero, e_apply]; simp
    | succ n =>
      change a (n + 1) = a 0 • e 0 (n + 1) + shift (star shift a) (n + 1)
      rw [shift_succ, star_shift_apply, e_apply]; simp
  have e0 : copy hV hb h1 (e 0) = b := by
    refine (copy_hasSum hV hb h1 (e 0)).unique ?_
    convert hasSum_single 0 fun n hn => ?_ using 1
    · rw [e_apply]; simp
    · rw [e_apply, ite_eq_right (Ne.symm hn ∘ Eq.symm), zero_smul]
  conv_lhs => rw [split, map_add, map_smul, e0, ← copy_shift hV hb h1, map_add, map_smul,
    star_apply hV, mem_lost.mp hb, smul_zero, zero_add]

theorem copy_poly {b : H} (hb : b ∈ lost V) (h1 : ‖b‖ = 1) (c) (a : Seq) :
    poly V c (copy hV hb h1 a) = copy hV hb h1 (poly shift c a) :=
  intertwine (copy hV hb h1).toContinuousLinearMap (copy_shift hV hb h1) (copy_star hV hb h1) c a

/-- Step 3 on the shift part: it is an orthogonal sum of copies of the sequence space. -/
theorem bound_shiftPart (c) {x : H} (hx : x ∈ shiftPart V) :
    ‖poly V c x‖ ≤ ‖poly shift c‖ * ‖x‖ := by
  have := lost_complete (V := V)
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ (lost V)
  have b1 (i : w) : ‖(b i : H)‖ = 1 := b.orthonormal.1 i
  let W (i : w) : Seq →ₗᵢ[ℂ] H := copy hV (b i).2 (b1 i)
  -- different copies are orthogonal
  have perp {i : w} {y : H} (h : ∀ n, inner ℂ ((V ^ n) (b i : H)) y = 0) (a) :
      inner ℂ (W i a) y = 0 := by
    have := (copy_hasSum hV (b i).2 (b1 i) a).mapL (innerSL ℂ y)
    have z : (fun n => innerSL ℂ y (a n • (V ^ n) (b i : H))) = fun _ => 0 := by
      ext n
      change inner ℂ y (a n • (V ^ n) (b i : H)) = 0
      rw [inner_smul_right, ← inner_conj_symm, h, map_zero, mul_zero]
    rw [z] at this
    rw [← inner_conj_symm]
    exact (congrArg _ (this.unique hasSum_zero)).trans (map_zero _)
  have orth : OrthogonalFamily ℂ (fun _ : w => Seq) W := by
    intro i j hij a a'
    refine perp (fun n => ?_) a
    rw [← inner_conj_symm, perp (fun m => ?_) a', map_zero]
    by_cases h : m = n
    · subst h
      rw [inner_pow hV]
      exact b.orthonormal.2 hij.symm
    · exact layer_perp hV h ⟨_, (b j).2, rfl⟩ ⟨_, (b i).2, rfl⟩
  -- and their sum is the shift part
  have mem : x ∈ LinearMap.range orth.linearIsometry.toLinearMap := by
    rw [orth.range_linearIsometry]
    refine Submodule.topologicalClosure_minimal _ (iSup_le fun n => ?_)
      (Submodule.isClosed_topologicalClosure _) hx
    rintro _ ⟨l, hl, rfl⟩
    have hs := (b.hasSum_repr ⟨l, hl⟩).mapL ((V ^ n) ∘L (lost V).subtypeL)
    refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hs
      (Eventually.of_forall fun s => Submodule.sum_mem _ fun i _ => ?_)
    refine Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem i ?_)
    refine ⟨b.repr ⟨l, hl⟩ i • e n, ?_⟩
    have en : W i (e n) = (V ^ n) (b i : H) := by
      refine (copy_hasSum hV (b i).2 (b1 i) (e n)).unique ?_
      convert hasSum_single n fun k hk => ?_ using 1
      · rw [e_apply]; simp
      · rw [e_apply, ite_eq_right hk, zero_smul]
    change W i (b.repr ⟨l, hl⟩ i • e n) = (V ^ n) (b.repr ⟨l, hl⟩ i • (b i : H))
    rw [map_smul, map_smul, en]
  obtain ⟨a, rfl⟩ := mem
  have ha : HasSum (fun i => W i (a i)) (orth.linearIsometry a) := orth.hasSum_linearIsometry a
  have hp := ha.mapL (poly V c)
  change ‖poly V c (orth.linearIsometry a)‖ ≤ ‖poly shift c‖ * ‖orth.linearIsometry a‖
  refine le_of_tendsto_of_tendsto hp.norm (ha.norm.const_mul _)
    (Eventually.of_forall fun s => ?_)
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  have e' : ∑ i ∈ s, poly V c (W i (a i)) = ∑ i ∈ s, W i (poly shift c (a i)) :=
    Finset.sum_congr rfl fun i _ => copy_poly hV (b i).2 (b1 i) c (a i)
  change ‖∑ i ∈ s, poly V c (W i (a i))‖ ^ 2 ≤ (‖poly shift c‖ * ‖∑ i ∈ s, W i (a i)‖) ^ 2
  rw [e', orth.norm_sum (fun i => poly shift c (a i)), mul_pow, orth.norm_sum (fun i => a i),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  gcongr
  exact le_opNorm _ _

/-- Step 3. `‖p(V)‖ ≤ ‖p(S)‖`. -/
theorem poly_le (c) : ‖poly V c‖ ≤ ‖poly shift c‖ := by
  refine opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  obtain ⟨u, hu, s, hs, rfl⟩ := (wold V hV).2.2.2.2.1.2.2 x
  have o {u s : H} (hu : u ∈ unitaryPart V) (hs : s ∈ shiftPart V) :
      ‖u + s‖ ^ 2 = ‖u‖ ^ 2 + ‖s‖ ^ 2 := by
    rw [← shiftPart_perp hV] at hu
    have := norm_add_sq (𝕜 := ℂ) u s
    rw [Submodule.inner_left_of_mem_orthogonal hs hu] at this
    simpa using this
  have hu' := poly_invariant _ (fun x hx => unitary_map hx)
    (fun x hx => (unitary_star hV hx).1) c hu
  have hs' := poly_invariant _ (fun x hx => shift_map hV hx) (fun x hx => shift_star hV hx) c hs
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [map_add, o hu' hs', mul_pow, o hu hs, mul_add, ← mul_pow, ← mul_pow]
  gcongr
  · exact bound_unitaryPart hV c hu
  · exact bound_shiftPart hV c hs

/-- Step 3. Equality holds if `V` is not unitary. -/
theorem poly_eq (hn : V ∉ unitary (H →L[ℂ] H)) (c) : ‖poly V c‖ = ‖poly shift c‖ := by
  refine le_antisymm (poly_le hV c) (opNorm_le_bound _ (norm_nonneg _) fun a => ?_)
  rw [unitary_iff hV] at hn
  obtain ⟨l, hl, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have h1 : ‖((‖l‖ : ℂ)⁻¹ • l)‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
  have hb := (lost V).smul_mem (‖l‖ : ℂ)⁻¹ hl
  calc ‖poly shift c a‖ = ‖poly V c (copy hV hb h1 a)‖ := by
        rw [copy_poly, LinearIsometry.norm_map]
    _ ≤ ‖poly V c‖ * ‖copy hV hb h1 a‖ := le_opNorm _ _
    _ = ‖poly V c‖ * ‖a‖ := by rw [LinearIsometry.norm_map]

end Bound

/-- ana.cstar.coburn.proof. (a) existence and uniqueness of the homomorphism; (b) it is bijective
and preserves the norm if `V` is not unitary; the last sentence, for unitary `V`. By
`IsometryPolynomials.generated_eq` the algebra `Generated V` is the set `C*(V)` of the statement. -/
theorem coburn {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (V : H →L[ℂ] H) (hV : ∀ x, ‖V x‖ = ‖x‖) :
    (∃! Φ : Generated shift →⋆ₐ[ℂ] Generated V, Φ (gen shift) = gen V) ∧
    (V ∉ unitary (H →L[ℂ] H) → ∀ Φ : Generated shift →⋆ₐ[ℂ] Generated V, Φ (gen shift) = gen V →
      Function.Bijective Φ ∧ ∀ x, ‖Φ x‖ = ‖x‖) ∧
    (V ∈ unitary (H →L[ℂ] H) → (∀ x y : Generated V, x * y = y * x) ∧
      ∀ Φ : Generated shift →⋆ₐ[ℂ] Generated V, Φ (gen shift) = gen V → ¬ Function.Injective Φ) := by
  have hS := star_mul shift_norm
  have hV' := star_mul hV
  have cont (Φ : Generated shift →⋆ₐ[ℂ] Generated V) : Continuous Φ :=
    (hom_continuous ((Generated V).subtype.comp Φ)).subtype_mk _
  refine ⟨?_, fun hn Φ hΦ => ?_, fun hu => ?_⟩
  · obtain ⟨Φ, h⟩ := exists_hom hS hV' (poly_le hV)
    refine ⟨Φ, ?_, fun Ψ hΨ => ?_⟩
    · have a := h (Finsupp.single (1, 0) 1)
      have b : polyIn shift (Finsupp.single (1, 0) 1) = gen shift := Subtype.ext (poly_gen _)
      have d : polyIn V (Finsupp.single (1, 0) 1) = gen V := Subtype.ext (poly_gen _)
      rwa [b, d] at a
    · refine DFunLike.coe_injective ((polyIn_dense hS).equalizer (cont Ψ) (cont Φ) ?_)
      ext1 c
      exact (hom_poly Ψ hΨ c).trans (h c).symm
  · exact hom_iso hS hV' (poly_eq hV hn) Φ (cont Φ) (hom_poly Φ hΦ)
  · have comm : ∀ x y : Generated V, x * y = y * x := by
      have normal : IsStarNormal V := ⟨hu.1.trans hu.2.symm⟩
      exact fun x y => mul_comm x y
    refine ⟨comm, fun Φ hΦ inj => ?_⟩
    have h : star (gen shift) * gen shift = gen shift * star (gen shift) := inj (by
      rw [map_mul, map_mul]; exact comm _ _)
    have h' : star shift * shift = shift * star shift := congrArg Subtype.val h
    rw [hS] at h'
    have := DFunLike.congr_fun h' (e 0)
    change e 0 = shift (star shift (e 0)) at this
    rw [star_shift_e_zero, map_zero] at this
    have z := congrArg (fun a : Seq => a 0) this
    simp [e_apply] at z

end Arche.Lessons.CStarAlgebras.Coburn
