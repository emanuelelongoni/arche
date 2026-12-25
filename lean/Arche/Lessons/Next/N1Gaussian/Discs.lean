import Arche.Lessons.Next.N1Gaussian.Shared
import Arche.Lessons.Rings.QuadraticNorm

/-!
# The quadratic rings with half integers: how far from the grid can a point be?
-/

namespace Arche.Lessons.Next.N1Gaussian.Discs

/-! ## Step 1: the height of the worst point -/

/-- The distance of neighbouring rows. -/
noncomputable def h (m : ℕ) : ℝ := √m / 2
/-- The height of the worst point. -/
noncomputable def v₀ (m : ℕ) : ℝ := (m - 1) / (4 * √m)
/-- The largest distance. -/
noncomputable def ρ (m : ℕ) : ℝ := (m + 1) / (4 * √m)

section
variable {m : ℕ} (hm : 1 ≤ m)
include hm

theorem root_pos : 0 < √(m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm)

theorem v₀_nonneg : 0 ≤ v₀ m := by
  have := root_pos hm
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  exact div_nonneg (by linarith) (by positivity)

theorem ρ_pos : 0 < ρ m := by
  have := root_pos hm
  unfold ρ; positivity

theorem rows : v₀ m + ρ m = h m := by
  have := root_pos hm
  have e : √(m : ℝ) ^ 2 = m := Real.sq_sqrt (Nat.cast_nonneg m)
  unfold v₀ ρ h
  field_simp
  linarith

omit hm in
theorem ρ_sq : ρ m ^ 2 = ((m : ℝ) + 1) ^ 2 / (16 * m) := by
  unfold ρ
  rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
  norm_num

theorem quarter : ρ m ^ 2 - v₀ m ^ 2 = 1 / 4 := by
  have h1 : (0 : ℝ) < m := by exact_mod_cast hm
  unfold v₀
  rw [ρ_sq, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
  field_simp
  ring

theorem half_le : 1 / 2 ≤ ρ m := by
  nlinarith [quarter hm, ρ_pos hm, sq_nonneg (v₀ m)]

/-! ## Step 2: two rows -/

omit hm in
/-- One root is concave, since the root is increasing and concave and `r² - (x - c)²` is concave. -/
theorem concave_root {r c : ℝ} (hc : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), (x - c) ^ 2 ≤ r ^ 2) :
    ConcaveOn ℝ (Set.Icc 0 (1 / 2)) fun x => √(r ^ 2 - (x - c) ^ 2) := by
  refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab => ?_⟩
  refine (Real.strictConcaveOn_sqrt.concaveOn.2 (x := r ^ 2 - (x - c) ^ 2)
    (y := r ^ 2 - (y - c) ^ 2) (sub_nonneg.mpr (hc x hx)) (sub_nonneg.mpr (hc y hy))
    ha hb hab).trans (Real.sqrt_le_sqrt ?_)
  obtain rfl : b = 1 - a := by linarith
  simp only [smul_eq_mul]
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]

/-- The sum of the two roots is at least `h`. -/
theorem two_roots {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    h m ≤ √(ρ m ^ 2 - (x - 0) ^ 2) + √(ρ m ^ 2 - (x - 1 / 2) ^ 2) := by
  have hr := half_le hm
  have conc := (concave_root (r := ρ m) (c := 0) fun x hx => by nlinarith [hx.1, hx.2]).add
    (concave_root (r := ρ m) (c := 1 / 2) fun x hx => by nlinarith [hx.1, hx.2])
  have e1 : √(ρ m ^ 2) = ρ m := Real.sqrt_sq (ρ_pos hm).le
  have e2 : √(ρ m ^ 2 - 1 / 4) = v₀ m := by
    rw [show ρ m ^ 2 - 1 / 4 = v₀ m ^ 2 by linarith [quarter hm]]
    exact Real.sqrt_sq (v₀_nonneg hm)
  have low := conc.min_le_of_mem_Icc (Set.left_mem_Icc.mpr (by norm_num))
    (Set.right_mem_Icc.mpr (by norm_num)) hx
  have at0 : √(ρ m ^ 2 - ((0 : ℝ) - 0) ^ 2) + √(ρ m ^ 2 - ((0 : ℝ) - 1 / 2) ^ 2) = h m := by
    rw [← rows hm, show ρ m ^ 2 - ((0 : ℝ) - 0) ^ 2 = ρ m ^ 2 by ring,
      show ρ m ^ 2 - ((0 : ℝ) - 1 / 2) ^ 2 = ρ m ^ 2 - 1 / 4 by ring, e1, e2, add_comm]
  have at1 : √(ρ m ^ 2 - ((1 / 2 : ℝ) - 0) ^ 2) + √(ρ m ^ 2 - ((1 / 2 : ℝ) - 1 / 2) ^ 2) = h m := by
    rw [← rows hm, show ρ m ^ 2 - ((1 / 2 : ℝ) - 0) ^ 2 = ρ m ^ 2 - 1 / 4 by ring,
      show ρ m ^ 2 - ((1 / 2 : ℝ) - 1 / 2) ^ 2 = ρ m ^ 2 by ring, e1, e2]
  simp only [Pi.add_apply] at low
  rwa [at0, at1, min_self] at low

/-- One of the two discs contains the point. -/
theorem one_disc {x v : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)) (h0 : 0 ≤ v) (h1 : v ≤ h m) :
    x ^ 2 + v ^ 2 ≤ ρ m ^ 2 ∨ (1 / 2 - x) ^ 2 + (h m - v) ^ 2 ≤ ρ m ^ 2 := by
  by_contra! far
  have s1 : √(ρ m ^ 2 - (x - 0) ^ 2) < v ∨ v = 0 := by
    rcases h0.eq_or_lt with e | e
    · exact Or.inr e.symm
    · exact Or.inl ((Real.sqrt_lt' e).mpr (by linarith [far.1]))
  have hr := half_le hm
  have s1 : √(ρ m ^ 2 - (x - 0) ^ 2) < v := by
    refine s1.resolve_right fun e => ?_
    have := far.1
    rw [e] at this
    nlinarith [hx.1, hx.2]
  have s2 : √(ρ m ^ 2 - (x - 1 / 2) ^ 2) < h m - v := by
    refine (Real.sqrt_lt' (lt_of_le_of_ne (by linarith) fun e => ?_)).mpr
      (by linarith [far.2])
    have := far.2
    rw [← e] at this
    nlinarith [hx.1, hx.2]
  linarith [two_roots hm hx]

/-! ## The grid -/

omit hm in
/-- The squared distance from `z` to the grid point `x + y w`, `w = (1 + i √m)/2`. -/
theorem dist_sq (z : ℂ) (x y : ℤ) :
    ‖z - (x + y * ((1 + √(m : ℝ) * Complex.I) / 2))‖ ^ 2 =
      (z.re - y / 2 - x) ^ 2 + (z.im - y * h m) ^ 2 := by
  have e : (x + y * ((1 + √(m : ℝ) * Complex.I) / 2) : ℂ) = ⟨x + y / 2, y * h m⟩ := by
    apply Complex.ext
    · simp; ring
    · simp [h]
  rw [e, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im]
  ring

/-- (a) for the grid of the points `x + y w`. -/
theorem near (z : ℂ) :
    ∃ x y : ℤ, ‖z - (x + y * ((1 + √(m : ℝ) * Complex.I) / 2))‖ ^ 2 ≤ ρ m ^ 2 := by
  have hh : 0 < h m := by have := root_pos hm; unfold h; positivity
  -- translate to a point between the rows `0` and `1`
  set j := ⌊z.im / h m⌋
  set v := z.im - j * h m
  have h0 : 0 ≤ v := by
    have := mul_le_mul_of_nonneg_right (Int.floor_le (z.im / h m)) hh.le
    rw [div_mul_cancel₀ _ hh.ne'] at this
    linarith
  have h1 : v ≤ h m := by
    have := mul_le_mul_of_nonneg_right (Int.lt_floor_add_one (z.im / h m)).le hh.le
    rw [div_mul_cancel₀ _ hh.ne'] at this
    linarith
  set n := round (z.re - j / 2)
  set d := z.re - j / 2 - n
  have hd : |d| ≤ 1 / 2 := abs_sub_round _
  rcases one_disc hm ⟨abs_nonneg d, hd⟩ h0 h1 with k | k
  · refine ⟨n, j, ?_⟩
    rw [dist_sq]
    rwa [sq_abs] at k
  · rcases le_total 0 d with s | s
    · refine ⟨n, j + 1, ?_⟩
      rw [dist_sq]
      rw [abs_of_nonneg s] at k
      push_cast
      convert k using 1
      ring
    · refine ⟨n - 1, j + 1, ?_⟩
      rw [dist_sq]
      rw [abs_of_nonpos s] at k
      push_cast
      convert k using 1
      ring

/-! ## Step 3: the bound is reached -/

/-- (b) for the grid of the points `x + y w`. -/
theorem worst (x y : ℤ) :
    ρ m ^ 2 ≤ ‖(⟨1 / 2, v₀ m⟩ : ℂ) - (x + y * ((1 + √(m : ℝ) * Complex.I) / 2))‖ ^ 2 := by
  rw [dist_sq]
  have r := rows hm
  have hv := v₀_nonneg hm
  have hr := ρ_pos hm
  have hh : 0 ≤ h m := by linarith
  rcases lt_trichotomy y 0 with s | s | s
  · -- a row below
    have : (y : ℝ) ≤ -1 := by exact_mod_cast (by omega : y ≤ -1)
    have : ρ m ≤ v₀ m - y * h m := by nlinarith
    exact (pow_le_pow_left₀ hr.le this 2).trans (le_add_of_nonneg_left (sq_nonneg _))
  · -- the row `j = 0`
    subst s
    have : (1 : ℝ) / 4 ≤ (1 / 2 - x) ^ 2 := by
      have : (1 : ℤ) ≤ (1 - 2 * x) ^ 2 := by
        rcases le_or_gt x 0 with q | q <;> nlinarith
      have : (1 : ℝ) ≤ (1 - 2 * x) ^ 2 := by exact_mod_cast this
      linarith
    simp only [Int.cast_zero, zero_div, zero_mul, sub_zero]
    linarith [quarter hm]
  · obtain rfl | s : y = 1 ∨ 2 ≤ y := by omega
    · -- the row `j = 1`
      have : (v₀ m - (1 : ℤ) * h m) ^ 2 = ρ m ^ 2 := by
        rw [← r]; push_cast; ring
      exact this.ge.trans (le_add_of_nonneg_left (sq_nonneg _))
    · have : (2 : ℝ) ≤ y := by exact_mod_cast s
      have : ρ m ≤ y * h m - v₀ m := by nlinarith
      have := pow_le_pow_left₀ hr.le this 2
      nlinarith [sq_nonneg ((1 : ℝ) / 2 - y / 2 - x)]

/-- The point of (b) is a quotient: `z = (2m + (m - 1) i√m) / 4m`. -/
theorem worst_quotient :
    (⟨1 / 2, v₀ m⟩ : ℂ) = (2 * m + (m - 1) * (√(m : ℝ) * Complex.I)) / (4 * m) := by
  have h1 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have h2 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have e : √(m : ℝ) * √(m : ℝ) = m := Real.mul_self_sqrt (Nat.cast_nonneg m)
  have hs := root_pos hm
  have ev : v₀ m * (4 * m) = (m - 1) * √(m : ℝ) := by
    unfold v₀
    rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
    linear_combination -4 * ((m : ℝ) - 1) * e
  rw [eq_div_iff (by simpa using h1)]
  apply Complex.ext
  · simp
    ring
  · simp
    linarith

end

/-! ## Step 4: division for the squared absolute value -/

open QuadraticAlgebra Shared Arche.Lessons.Rings.Euclid

/-- The squared absolute value on the nonzero elements, as a natural number. -/
def size (t k : ℤ) (a : Nonzero (R t k)) : ℕ := (norm a.1).toNat

section
variable {t k : ℤ} (hd : t ^ 2 < 4 * k)
include hd

theorem size_cast (a : Nonzero (R t k)) : (size t k a : ℤ) = norm a.1 :=
  Int.toNat_of_nonneg (norm_nonneg hd _)

/-- `N(ab) = N(a) N(b) ≥ N(a)`, because `N` has positive integers as values. -/
theorem size_norm : haveI := isDomain hd; IsNorm (size t k) := by
  have := isDomain hd
  intro a b
  apply Int.ofNat_le.mp
  rw [size_cast hd, size_cast hd, map_mul]
  exact le_mul_of_one_le_right (norm_nonneg hd _) (norm_pos hd b.2)

/-- Division for `size` means that some remainder `b - q a` has a smaller norm than `a`. -/
theorem size_division : HasDivision (size t k) ↔
    ∀ a b : R t k, a ≠ 0 → ∃ q : R t k, norm (b - q * a) < norm a := by
  constructor
  · intro H a b ha
    obtain ⟨q, r, e, hr⟩ := H ⟨a, ha⟩ b
    refine ⟨q, ?_⟩
    rw [e, add_sub_cancel_left]
    rcases hr with rfl | ⟨h, lt⟩
    · rw [QuadraticAlgebra.norm_zero]; exact norm_pos hd ha
    · have := Int.ofNat_lt.mpr lt
      rwa [size_cast hd, size_cast hd] at this
  · intro H a b
    obtain ⟨q, hq⟩ := H a.1 b a.2
    refine ⟨q, b - q * a.1, by ring, ?_⟩
    by_cases h : b - q * a.1 = 0
    · exact Or.inl h
    refine Or.inr ⟨h, Int.ofNat_lt.mp ?_⟩
    rwa [size_cast hd, size_cast hd]

end

/-- `ring.quadratic.division` in the ring `R 0 n = ℤ + ℤ i√n`: for `n = 1, 2` the squared absolute
value is a Euclidean norm with division. -/
theorem without_halves {n : ℕ} (hn : n = 1 ∨ n = 2) (hd : (0 : ℤ) ^ 2 < 4 * n) :
    haveI := isDomain hd; IsPair (size 0 n) := by
  refine ⟨size_norm hd, (size_division hd).mpr fun a b ha => ?_⟩
  obtain ⟨q, r, e, hr⟩ := Arche.QuadraticNorm.divideSmall (n := n) (by omega) (by omega)
    ⟨a.re, a.im⟩ ⟨b.re, b.im⟩ fun h => ha (QuadraticAlgebra.ext (congrArg Zsqrtd.re h)
      (congrArg Zsqrtd.im h))
  have e1 := congrArg Zsqrtd.re e
  have e2 := congrArg Zsqrtd.im e
  simp only [Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_mul, Zsqrtd.im_mul] at e1 e2
  refine ⟨⟨q.re, q.im⟩, ?_⟩
  have e3 : b - ⟨q.re, q.im⟩ * a = ⟨r.re, r.im⟩ := by
    ext
    · simp; linarith
    · simp; linarith
  rw [e3, norm_eq, norm_eq]
  simpa [Arche.QuadraticNorm.N] using hr

section
variable {m : ℕ} (hm : m % 4 = 3)
include hm

theorem four_k : (4 : ℤ) * ((m + 1) / 4 : ℕ) = m + 1 := by omega

theorem disc : (1 : ℤ) ^ 2 < 4 * ((m + 1) / 4 : ℕ) := by omega

/-- `w = (1 + i √m)/2` is a root of `X² - X + (m + 1)/4`. -/
theorem root : ((1 + √(m : ℝ) * Complex.I) / 2) ^ 2 -
    ((1 : ℤ) : ℂ) * ((1 + √(m : ℝ) * Complex.I) / 2) + (((m + 1) / 4 : ℕ) : ℤ) = 0 := by
  have e : ((√(m : ℝ) : ℝ) : ℂ) ^ 2 = m := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg m)]; simp
  have k4 : (4 : ℂ) * (((m + 1) / 4 : ℕ) : ℤ) = m + 1 := by exact_mod_cast four_k hm
  linear_combination (1 / 4 : ℂ) * Complex.I ^ 2 * e + (1 / 4 : ℂ) * k4 +
    (m / 4 : ℂ) * Complex.I_sq

/-- If `ρ < 1`, then division is possible. -/
theorem division_of_lt (lt : ρ m ^ 2 < 1) :
    HasDivision (size 1 ((m + 1) / 4 : ℕ)) := by
  rw [size_division (disc hm)]
  intro a b ha
  have inj := emb_injective (disc hm) (root hm)
  have h0 : emb (root hm) a ≠ 0 := fun h => ha (inj (h.trans (map_zero _).symm))
  obtain ⟨x, y, near⟩ := near (m := m) (by omega) (emb (root hm) b / emb (root hm) a)
  refine ⟨⟨x, y⟩, ?_⟩
  have e : emb (root hm) (b - ⟨x, y⟩ * a) =
      (emb (root hm) b / emb (root hm) a -
        (x + y * ((1 + √(m : ℝ) * Complex.I) / 2))) * emb (root hm) a := by
    rw [sub_mul, div_mul_cancel₀ _ h0, map_sub, map_mul, emb_apply _ (⟨x, y⟩ : R _ _)]
  apply (Int.cast_lt (R := ℝ)).mp
  rw [← norm_emb (disc hm) (root hm), ← norm_emb (disc hm) (root hm), e, norm_mul, mul_pow]
  exact mul_lt_of_lt_one_left (by positivity) (near.trans_lt lt)

/-- The point of (b) as a quotient of two elements of the ring, `i√m = 2w - 1`. -/
theorem quotient : ∃ a b : R 1 ((m + 1) / 4 : ℕ), a ≠ 0 ∧
    (⟨1 / 2, v₀ m⟩ : ℂ) = emb (root hm) b / emb (root hm) a := by
  refine ⟨⟨4 * m, 0⟩, ⟨2 * m - (m - 1), 2 * (m - 1)⟩, fun h => ?_, ?_⟩
  · have := congrArg QuadraticAlgebra.re h
    simp at this
    omega
  · rw [worst_quotient (by omega), emb_apply, emb_apply]
    push_cast
    congr 1
    · ring
    · ring

/-- If `ρ ≥ 1`, then the point of (b) makes division fail. -/
theorem no_division (le : 1 ≤ ρ m ^ 2) : ¬ HasDivision (size 1 ((m + 1) / 4 : ℕ)) := by
  rw [size_division (disc hm)]
  intro H
  obtain ⟨a, b, ha, e⟩ := quotient hm
  obtain ⟨q, hq⟩ := H a b ha
  have inj := emb_injective (disc hm) (root hm)
  have h0 : emb (root hm) a ≠ 0 := fun h => ha (inj (h.trans (map_zero _).symm))
  have far := worst (m := m) (by omega) q.re q.im
  have e' : emb (root hm) (b - q * a) = ((⟨1 / 2, v₀ m⟩ : ℂ) -
      (q.re + q.im * ((1 + √(m : ℝ) * Complex.I) / 2))) * emb (root hm) a := by
    rw [e, sub_mul, div_mul_cancel₀ _ h0, map_sub, map_mul, emb_apply _ q]
  apply hq.not_ge
  apply (Int.cast_le (R := ℝ)).mp
  rw [← norm_emb (disc hm) (root hm), ← norm_emb (disc hm) (root hm), e', norm_mul, mul_pow]
  exact le_mul_of_one_le_left (by positivity) (le.trans far)

/-- `ρ < 1` means `m² - 14m + 1 < 0`, and this holds for `3, 7, 11` only. -/
theorem small_iff : ρ m ^ 2 < 1 ↔ m = 3 ∨ m = 7 ∨ m = 11 := by
  have h0 : (0 : ℝ) < 16 * m := by
    have : 0 < m := by omega
    positivity
  have step : ρ m ^ 2 < 1 ↔ (m : ℤ) ^ 2 - 14 * m + 1 < 0 := by
    rw [ρ_sq, div_lt_one h0, ← Int.cast_lt (R := ℝ)]
    push_cast
    constructor <;> intro h <;> linarith
  rw [step]
  constructor
  · intro h
    by_contra n
    have : (15 : ℤ) ≤ m := by omega
    nlinarith
  · rintro (rfl | rfl | rfl) <;> norm_num

/-- `ring.quadratic.discs.proof`. Let `m ≡ 3` modulo `4`, `w = (1 + i√m)/2`. The ring
`ℤ + ℤw` is `R 1 ((m + 1)/4)`, embedded into `ℂ` by `x + yw`, and its norm is `|z|²`.
(a) Every complex number has a squared distance at most `(m + 1)²/(16m)` to some element.
(b) For the quotient `1/2 + (m - 1)/(4√m) i` of two elements no element is nearer than this.
(c) `N` is a Euclidean norm with division if and only if `m` is `3`, `7` or `11`. -/
theorem discs :
    haveI := isDomain (disc hm)
    let ι := emb (root hm)
    -- the ring and its norm
    (Function.Injective ι ∧
      Set.range ι = {z | ∃ x y : ℤ, z = x + y * ((1 + √(m : ℝ) * Complex.I) / 2)} ∧
      ∀ a, (size 1 ((m + 1) / 4 : ℕ) a : ℝ) = ‖ι a.1‖ ^ 2) ∧
    (∀ z : ℂ, ∃ q, ‖z - ι q‖ ^ 2 ≤ ((m : ℝ) + 1) ^ 2 / (16 * m)) ∧
    ((∃ a b, a ≠ 0 ∧ (⟨1 / 2, (m - 1) / (4 * √m)⟩ : ℂ) = ι b / ι a) ∧
      ∀ q, ((m : ℝ) + 1) ^ 2 / (16 * m) ≤ ‖(⟨1 / 2, (m - 1) / (4 * √m)⟩ : ℂ) - ι q‖ ^ 2) ∧
    (IsPair (size 1 ((m + 1) / 4 : ℕ)) ↔ m = 3 ∨ m = 7 ∨ m = 11) := by
  have := isDomain (disc hm)
  intro ι
  refine ⟨⟨emb_injective (disc hm) (root hm), ?_, fun a => ?_⟩, fun z => ?_,
    ⟨quotient hm, fun q => ?_⟩, ?_⟩
  · ext z
    exact ⟨fun ⟨q, e⟩ => ⟨q.re, q.im, e.symm⟩, fun ⟨x, y, e⟩ => ⟨⟨x, y⟩, e.symm⟩⟩
  · rw [norm_emb (disc hm) (root hm), ← size_cast (disc hm)]
    simp
  · obtain ⟨x, y, h⟩ := near (m := m) (by omega) z
    exact ⟨⟨x, y⟩, by rw [← ρ_sq]; exact h⟩
  · rw [← ρ_sq]
    exact worst (by omega) q.re q.im
  · rw [← small_iff hm]
    constructor
    · intro H
      by_contra n
      exact no_division hm (not_lt.mp n) H.2
    · exact fun lt => ⟨size_norm (disc hm), division_of_lt hm lt⟩

end

end Arche.Lessons.Next.N1Gaussian.Discs
