import Arche.Lessons.Next.N10Circles.SharedD
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Polynomial.RationalRoot

/-! geo.circles.period.proof: the period of a fractional linear map, read off from its trace. -/

noncomputable section
namespace Arche.Lessons.Next.N10Circles.Period

open Complex OnePoint Matrix.ProjGenLinGroup SharedD
open Arche.Lessons.CircleInversion.Shared (Plane)
open Arche.Lessons.CircleInversion.Moebius (tau scaling scalingMap shift shiftMap tauScaling
  tauConj tauShift pairDet parabolic twoFixed matrixOfFixed mkOne)
open scoped MatrixGroups

/-- The map of a matrix. -/
def map (M : GL (Fin 2) ℂ) (z : Plane) : Plane := M • z

/-- `n` is the period of `f`: the smallest `n ≥ 1` with `f^n = id`. -/
def IsPeriod (f : Plane → Plane) (n : ℕ) : Prop := IsLeast {m | 1 ≤ m ∧ f^[m] = id} n

/-! ### Step 1: the two simple forms -/

/-- The iterates of conjugate maps are conjugate. -/
lemma iterate_conj {M N H : GL (Fin 2) ℂ} (h : ∀ z : Plane, H • M • z = N • H • z) (n : ℕ)
    (z : Plane) : H • (map M)^[n] z = (map N)^[n] (H • z) :=
  Function.Semiconj.iterate_right (f := fun z : Plane => H • z) h n z

lemma iterate_id {M N : GL (Fin 2) ℂ} (h : IsConj (mk M) (mk N)) (n : ℕ) :
    (map M)^[n] = id ↔ (map N)^[n] = id := by
  obtain ⟨H, hH⟩ := conj_maps h
  constructor <;> intro k <;> funext z
  · have := iterate_conj hH n (H⁻¹ • z)
    rw [k, id, smul_inv_smul] at this
    exact this.symm
  · have := iterate_conj hH n z
    rw [k, id] at this
    exact MulAction.injective H this

lemma shift_iterate (n : ℕ) : (map shift)^[n] ∞ = ∞ ∧
    ∀ z : ℂ, (map shift)^[n] (z : Plane) = ((z + n : ℂ) : Plane) := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine ⟨?_, fun z => ?_⟩
    · rw [Function.iterate_succ_apply', ih.1]; exact shiftMap.2
    · rw [Function.iterate_succ_apply', ih.2, map, shiftMap.1]; push_cast; rw [add_assoc]

lemma scaling_iterate {k : ℂ} (hk : k ≠ 0) (n : ℕ) : (map (scaling k hk))^[n] ∞ = ∞ ∧
    ∀ z : ℂ, (map (scaling k hk))^[n] (z : Plane) = ((k ^ n * z : ℂ) : Plane) := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine ⟨?_, fun z => ?_⟩
    · rw [Function.iterate_succ_apply', ih.1]; exact (scalingMap k hk).2
    · rw [Function.iterate_succ_apply', ih.2, map, (scalingMap k hk).1, pow_succ']; rw [mul_assoc]

/-- The iterate of `z ↦ k z` is the identity as soon as `k ^ n = 1`, and only then. -/
lemma scaling_id {k : ℂ} (hk : k ≠ 0) (n : ℕ) : (map (scaling k hk))^[n] = id ↔ k ^ n = 1 := by
  constructor
  · intro h
    have := (scaling_iterate hk n).2 1
    rw [h, id, OnePoint.coe_eq_coe, mul_one] at this
    exact this.symm
  · intro h; funext z
    induction z using OnePoint.rec with
    | infty => exact (scaling_iterate hk n).1
    | coe z => rw [(scaling_iterate hk n).2, h, one_mul]; rfl

lemma shift_id {n : ℕ} (hn : 1 ≤ n) : (map shift)^[n] ≠ id := by
  intro h
  have := (shift_iterate n).2 0
  rw [h, id, OnePoint.coe_eq_coe, zero_add] at this
  exact Nat.cast_ne_zero.mpr (by omega) this.symm

/-- Part (a). -/
theorem part_a {M : GL (Fin 2) ℂ} (hM : mk M ≠ 1) {n : ℕ} (hn : 1 ≤ n) {z : Plane}
    (hz : map M z ≠ z) (h : (map M)^[n] z = z) : (map M)^[n] = id := by
  -- the claim for `f` follows from the claim for a conjugate map
  have move {N : GL (Fin 2) ℂ} (c : IsConj (mk M) (mk N))
      (k : ∀ y, map N y ≠ y → (map N)^[n] y = y → (map N)^[n] = id) : (map M)^[n] = id := by
    obtain ⟨H, hH⟩ := conj_maps c
    refine (iterate_id c n).mpr (k (H • z) ?_ ?_)
    · intro e; exact hz (MulAction.injective H ((hH z).trans e))
    · rw [← iterate_conj hH, h]
  by_cases t : tau M = 4
  · refine move (parabolic hM t).2 fun y hy e => ?_
    induction y using OnePoint.rec with
    | infty => exact (hy shiftMap.2).elim
    | coe y =>
      rw [(shift_iterate n).2, OnePoint.coe_eq_coe, add_eq_left] at e
      exact (Nat.cast_ne_zero.mpr (by omega) e).elim
  · obtain ⟨-, k, k0, -, c⟩ := twoFixed t
    refine move c fun y hy e => ?_
    induction y using OnePoint.rec with
    | infty => exact (hy (scalingMap k k0).2).elim
    | coe y =>
      have y0 : y ≠ 0 := by
        rintro rfl
        exact hy (by rw [map, (scalingMap k k0).1, mul_zero])
      rw [(scaling_iterate k0 n).2, OnePoint.coe_eq_coe] at e
      exact (scaling_id k0 n).mpr (mul_right_cancel₀ y0 (e.trans (one_mul y).symm))

/-! ### Step 2: the period and the trace -/

/-- `n` is the smallest exponent with `k ^ n = 1`. -/
lemma period_scaling {M : GL (Fin 2) ℂ} {k : ℂ} (hk : k ≠ 0)
    (c : IsConj (mk M) (mk (scaling k hk))) {n : ℕ} (hn : 1 ≤ n) :
    IsPeriod (map M) n ↔ IsPrimitiveRoot k n := by
  have e : {m | 1 ≤ m ∧ (map M)^[m] = id} = {m | 1 ≤ m ∧ k ^ m = 1} := by
    ext m; exact and_congr_right fun _ => (iterate_id c m).trans (scaling_id hk m)
  rw [IsPeriod, e]
  constructor
  · rintro ⟨⟨-, h⟩, l⟩
    exact IsPrimitiveRoot.mk_of_lt k hn h fun m m0 mn e => absurd (l ⟨m0, e⟩) (by omega)
  · intro h
    exact ⟨⟨hn, h.pow_eq_one⟩, fun m hm => Nat.le_of_dvd hm.1 (h.dvd_of_pow_eq_one m hm.2)⟩

/-- A map with a period is conjugate to `z ↦ k z`. -/
lemma of_period {M : GL (Fin 2) ℂ} (hM : mk M ≠ 1) {n : ℕ} (h : IsPeriod (map M) n) :
    tau M ≠ 4 := by
  intro t
  exact shift_id h.1.1 ((iterate_id (parabolic hM t).2 n).mp h.1.2)

/-- `k + 1 / k + 2 = 4 cos² (π q / n)` for `k = exp (2 π i q / n)`. -/
lemma trace_value (q : ℤ) (n : ℕ) :
    exp (2 * Real.pi * I * (q / n)) + 1 / exp (2 * Real.pi * I * (q / n)) + 2 =
      ((4 * Real.cos (Real.pi * q / n) ^ 2 : ℝ) : ℂ) := by
  have a : 2 * (Real.pi : ℂ) * I * (q / n) = (2 * (Real.pi * q / n) : ℂ) * I := by ring
  rw [a, one_div, ← exp_neg, ← neg_mul]
  have c := two_cos (2 * (Real.pi * q / n) : ℂ)
  rw [← c, cos_two_mul]
  push_cast; ring

theorem part_b {M : GL (Fin 2) ℂ} (hM : mk M ≠ 1) {n : ℕ} (hn : 2 ≤ n) :
    IsPeriod (map M) n ↔
      ∃ q : ℤ, IsCoprime q n ∧ tau M = ((4 * Real.cos (Real.pi * q / n) ^ 2 : ℝ) : ℂ) := by
  constructor
  · intro h
    obtain ⟨-, k, k0, -, c⟩ := twoFixed (of_period hM h)
    obtain ⟨i, -, hi, e⟩ :=
      (isPrimitiveRoot_iff k n (by omega)).mp ((period_scaling k0 c (by omega)).mp h)
    refine ⟨i, Nat.isCoprime_iff_coprime.mpr hi, ?_⟩
    rw [tauConj c, tauScaling, ← trace_value]
    push_cast; rw [e]
  · rintro ⟨q, hq, e⟩
    have r := isPrimitiveRoot_exp_of_isCoprime q n (by omega) hq
    rw [← trace_value] at e
    set ζ := exp (2 * Real.pi * I * (q / n)) with hζ
    have z0 : ζ ≠ 0 := exp_ne_zero _
    -- `tau M` is not 4, because `q / n` is not an integer
    have t : tau M ≠ 4 := by
      intro t
      rw [t] at e
      have : (ζ - 1) ^ 2 = 0 := by field_simp at e; linear_combination -e
      exact r.ne_one (by omega) (sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this))
    obtain ⟨-, k, k0, -, c⟩ := twoFixed t
    rw [period_scaling k0 c (by omega)]
    rw [tauConj c, tauScaling] at e
    have s := pairDet z0 k0 (by linear_combination -e)
    have : k ∈ ({ζ, ζ⁻¹} : Set ℂ) := by rw [← s]; exact Set.mem_insert _ _
    rcases this with rfl | h
    · exact r
    · rw [Set.mem_singleton_iff.mp h]; exact r.inv

/-! ### Step 3: rational coefficients -/

open Polynomial in
/-- The polynomials `T_0 = 2`, `T_1 = X`, `T_{m+1} = X T_m - T_{m-1}`. -/
def T : ℕ → ℤ[X]
  | 0 => 2
  | 1 => X
  | m + 2 => X * T (m + 1) - T m

/-- `T_m (k + 1 / k) = k ^ m + k ^ (-m)`. -/
lemma T_value {k : ℂ} (hk : k ≠ 0) (m : ℕ) :
    Polynomial.aeval (k + 1 / k) (T m) = k ^ m + 1 / k ^ m := by
  induction m using Nat.twoStepInduction with
  | zero => rw [T, map_ofNat]; norm_num
  | one => simp [T]
  | more m h1 h2 =>
    rw [T, map_sub, map_mul, h1, h2, Polynomial.aeval_X]
    field_simp; ring

open Polynomial in
/-- For `m ≥ 1` the leading term of `T_m` is `X ^ m`. -/
lemma T_monic (m : ℕ) : (T (m + 1)).Monic ∧ (T (m + 1)).natDegree = m + 1 ∧
    (T m).natDegree ≤ m := by
  induction m with
  | zero => exact ⟨monic_X, natDegree_X, (natDegree_ofNat 2).le⟩
  | succ m ih =>
    obtain ⟨a, b, c⟩ := ih
    have e : (X * T (m + 1)).natDegree = m + 2 := by
      rw [monic_X.natDegree_mul a, natDegree_X, b]; omega
    have mon : (X * T (m + 1)).Monic := monic_X.mul a
    have lt : (T m).natDegree < (X * T (m + 1)).natDegree := by omega
    have lt' : (T m).degree < (X * T (m + 1)).degree := degree_lt_degree lt
    exact ⟨mon.sub_of_left lt', (natDegree_sub_eq_left_of_natDegree_lt lt).trans e, b.le⟩

/-- The rational number `k + 1 / k` is an integer if `k ^ n = 1`. -/
lemma integral {k : ℂ} (hk : k ≠ 0) {n : ℕ} (hn : 1 ≤ n) (h : k ^ n = 1) {x : ℚ}
    (hx : k + 1 / k = x) : ∃ y : ℤ, x = y := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨mon, deg, -⟩ := T_monic m
  have mon' : (T (m + 1) - Polynomial.C 2).Monic := by
    apply mon.sub_of_left
    refine lt_of_le_of_lt Polynomial.degree_C_le ?_
    rw [Polynomial.degree_eq_natDegree mon.ne_zero, deg]; exact_mod_cast Nat.succ_pos m
  have root : Polynomial.aeval x (T (m + 1) - Polynomial.C 2) = 0 := by
    have v := T_value hk (m + 1)
    rw [h, hx, show (x : ℂ) = algebraMap ℚ ℂ x from rfl, Polynomial.aeval_algebraMap_apply] at v
    have v' : algebraMap ℚ ℂ (Polynomial.aeval x (T (m + 1))) = algebraMap ℚ ℂ 2 := by
      rw [v]; norm_num
    rw [map_sub, (algebraMap ℚ ℂ).injective v', Polynomial.aeval_C]; norm_num
  obtain ⟨y, hy⟩ := isInteger_of_is_root_of_monic mon' root
  exact ⟨y, by rw [← hy]; rfl⟩

/-- The smallest exponent for the four values of `k + 1 / k`. -/
lemma small {k : ℂ} (hk : k ≠ 0) (h1 : k ≠ 1) {n : ℕ} (hr : IsPrimitiveRoot k n) (hn : 1 ≤ n)
    {y : ℤ} (hy : k + 1 / k = y) (hy2 : -2 ≤ y) (hy1 : y ≤ 1) :
    n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 := by
  have q : k ^ 2 = y * k - 1 := by field_simp at hy; linear_combination hy
  have n1 : n ≠ 1 := by rintro rfl; exact h1 (by simpa using hr.pow_eq_one)
  have dv {m : ℕ} (h : k ^ m = 1) : n ∣ m := hr.dvd_of_pow_eq_one m h
  have p1 : n ≠ 2 ∨ k = -1 := by
    by_cases e : n = 2
    · right
      have := hr.pow_eq_one
      rw [e] at this
      exact (mul_eq_zero.mp (show (k - 1) * (k + 1) = 0 by linear_combination this)).elim
        (fun e => (h1 (sub_eq_zero.mp e)).elim) eq_neg_of_add_eq_zero_left
    · exact .inl e
  interval_cases y
  · -- `k = -1`
    have : (k + 1) ^ 2 = 0 := by push_cast at q; linear_combination q
    have k1 : k = -1 := by linear_combination pow_eq_zero_iff two_ne_zero |>.mp this
    have := Nat.le_of_dvd two_pos (dv (m := 2) (by rw [k1]; norm_num))
    omega
  · -- a zero of `X² + X + 1`
    have := dv (m := 3) (by push_cast at q; linear_combination (k - 1) * q)
    have := (Nat.dvd_prime Nat.prime_three).mp this
    omega
  · -- a zero of `X² + 1`
    have d := dv (m := 4) (by push_cast at q; linear_combination (k ^ 2 - 1) * q)
    have := Nat.le_of_dvd (by norm_num) d
    interval_cases n <;> omega
  · -- a zero of `X² - X + 1`
    have d := dv (m := 6) (by
      push_cast at q; linear_combination (k ^ 4 + k ^ 3 - k - 1) * q)
    have := Nat.le_of_dvd (by norm_num) d
    interval_cases n <;> omega

theorem part_c {M : GL (Fin 2) ℂ} (hM : mk M ≠ 1) (hQ : ∀ i j, ∃ r : ℚ, M.val i j = r) {n : ℕ}
    (h : IsPeriod (map M) n) : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 := by
  obtain ⟨-, k, k0, k1, c⟩ := twoFixed (of_period hM h)
  have r := (period_scaling k0 c h.1.1).mp h
  have t := (tauConj c).trans (tauScaling k k0)
  obtain ⟨a, ha⟩ := hQ 0 0
  obtain ⟨b, hb⟩ := hQ 0 1
  obtain ⟨c', hc⟩ := hQ 1 0
  obtain ⟨d, hd⟩ := hQ 1 1
  have x : k + 1 / k = (((a + d) ^ 2 / (a * d - b * c') - 2 : ℚ) : ℂ) := by
    rw [tau, Matrix.trace_fin_two, Matrix.det_fin_two, ha, hb, hc, hd] at t
    push_cast; linear_combination -t
  obtain ⟨y, hy⟩ := integral k0 h.1.1 r.pow_eq_one x
  rw [hy, Rat.cast_intCast] at x
  -- the number is between `-2` and `2`, and not `2`
  have nk : ‖k‖ = 1 := r.norm'_eq_one (by have := h.1.1; omega)
  have bound : |(y : ℝ)| ≤ 2 := by
    have : ‖(y : ℂ)‖ ≤ 2 := by
      rw [← x]
      refine (norm_add_le _ _).trans ?_
      rw [norm_div, nk]; norm_num
    rwa [Complex.norm_intCast] at this
  obtain ⟨l, u⟩ := abs_le.mp bound
  have l' : -2 ≤ y := by exact_mod_cast l
  have u' : y ≤ 2 := by exact_mod_cast u
  have ne : y ≠ 2 := by
    rintro rfl
    have : (k - 1) ^ 2 = 0 := by push_cast at x; field_simp at x; linear_combination x
    exact k1 (sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this))
  exact small k0 k1 r h.1.1 x l' (by omega)

/-! ### Step 4: the four maps -/

/-- `z ↦ -z`. -/
def M₂ : GL (Fin 2) ℂ := gl (-1) 0 0 1 (by norm_num)
/-- `z ↦ 1 / (1 - z)`. -/
def M₃ : GL (Fin 2) ℂ := gl 0 1 (-1) 1 (by norm_num)
/-- `z ↦ (1 + z) / (1 - z)`. -/
def M₄ : GL (Fin 2) ℂ := gl 1 1 (-1) 1 (by norm_num)
/-- `z ↦ (2 z + 1) / (1 - z)`. -/
def M₆ : GL (Fin 2) ℂ := gl 2 1 (-1) 1 (by norm_num)

lemma tau_gl (a b c d : ℂ) (h) : tau (gl a b c d h) = (a + d) ^ 2 / (a * d - b * c) := by
  rw [tau, gl_val, Matrix.trace_fin_two_of, Matrix.det_fin_two_of]

/-- A map with `tau = 4 cos² (π / n)` that is not the identity has the period `n`. -/
lemma period_of {M : GL (Fin 2) ℂ} {n : ℕ} (hn : 2 ≤ n) (h : tau M ≠ 4)
    (e : tau M = ((4 * Real.cos (Real.pi / n) ^ 2 : ℝ) : ℂ)) : IsPeriod (map M) n := by
  have hM : mk M ≠ 1 := by
    intro k
    obtain ⟨c, hc⟩ := (mkOne M).mp k
    have d := M.det_ne_zero
    apply h
    rw [tau, Matrix.trace_fin_two, Matrix.det_fin_two, hc]
    rw [hc, Matrix.det_fin_two] at d
    simp at d ⊢
    field_simp; ring
  exact (part_b hM hn).mpr ⟨1, isCoprime_one_left, by rw [e]; simp⟩

theorem four_maps : IsPeriod (map M₂) 2 ∧ IsPeriod (map M₃) 3 ∧ IsPeriod (map M₄) 4 ∧
    IsPeriod (map M₆) 6 := by
  have t2 : tau M₂ = 0 := by rw [M₂, tau_gl]; norm_num
  have t3 : tau M₃ = 1 := by rw [M₃, tau_gl]; norm_num
  have t4 : tau M₄ = 2 := by rw [M₄, tau_gl]; norm_num
  have t6 : tau M₆ = 3 := by rw [M₆, tau_gl]; norm_num
  refine ⟨period_of le_rfl (by rw [t2]; norm_num) ?_,
    period_of (by norm_num) (by rw [t3]; norm_num) ?_,
    period_of (by norm_num) (by rw [t4]; norm_num) ?_,
    period_of (by norm_num) (by rw [t6]; norm_num) ?_⟩
  · rw [t2]; rw [Nat.cast_ofNat, Real.cos_pi_div_two]; norm_num
  · rw [t3, Nat.cast_ofNat, Real.cos_pi_div_three]; norm_num
  · rw [t4, Nat.cast_ofNat, Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  · rw [t6, Nat.cast_ofNat, Real.cos_pi_div_six, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- geo.circles.period.proof, all three parts. `map M` is the fractional linear map of `M`, the
condition `map M ≠ id` says that it is not the identity, and `tau M` is `(tr M)² / det M`. -/
theorem period {M : GL (Fin 2) ℂ} (hM : map M ≠ id) :
    -- (a)
    (∀ (n : ℕ) (z : Plane), 1 ≤ n → map M z ≠ z → (map M)^[n] z = z → (map M)^[n] = id) ∧
    -- (b)
    (∀ n : ℕ, 2 ≤ n → (IsPeriod (map M) n ↔ ∃ q : ℤ, IsCoprime q n ∧
      M.val.trace ^ 2 / M.val.det = ((4 * Real.cos (Real.pi * q / n) ^ 2 : ℝ) : ℂ))) ∧
    -- (c)
    ((∀ i j, ∃ r : ℚ, M.val i j = r) → ∀ n, IsPeriod (map M) n →
      n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6) ∧
    ((∀ z : ℂ, map M₂ z = ((-z : ℂ) : Plane)) ∧
      (∀ z : ℂ, map M₃ z = if z = 1 then ∞ else ((1 / (1 - z) : ℂ) : Plane)) ∧
      (∀ z : ℂ, map M₄ z = if z = 1 then ∞ else (((1 + z) / (1 - z) : ℂ) : Plane)) ∧
      (∀ z : ℂ, map M₆ z = if z = 1 then ∞ else (((2 * z + 1) / (1 - z) : ℂ) : Plane)) ∧
      IsPeriod (map M₂) 2 ∧ IsPeriod (map M₃) 3 ∧ IsPeriod (map M₄) 4 ∧
      IsPeriod (map M₆) 6) := by
  have hM' : mk M ≠ 1 := fun e => hM (funext fun z => (matrixOfFixed M).mp e z)
  have den1 (z : ℂ) : 1 - z = 0 ↔ z = 1 := by rw [sub_eq_zero, eq_comm]
  have den' (z : ℂ) : -1 * z + 1 = 1 - z := by ring
  refine ⟨fun n z hn hz h => part_a hM' hn hz h, fun n hn => part_b hM' hn,
    fun hQ n h => part_c hM' hQ h, fun z => ?_, fun z => ?_, fun z => ?_, fun z => ?_, four_maps⟩
  · rw [map, M₂, gl_coe]; simp
  · rw [map, M₃, gl_coe]; simp only [den', den1, zero_mul, zero_add]
  · rw [map, M₄, gl_coe]; simp only [den', den1, one_mul, add_comm z 1]
  · rw [map, M₆, gl_coe]; simp only [den', den1]

end Arche.Lessons.Next.N10Circles.Period
end
