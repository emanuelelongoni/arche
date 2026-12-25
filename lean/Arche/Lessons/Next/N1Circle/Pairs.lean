import Arche.Lessons.Next.N1Circle.Gcd

/-!
# Pairs of functions on the circle and their common divisors
-/

namespace Arche.Lessons.Next.N1Circle.Pairs

open scoped LaurentPolynomial ComplexConjugate
open LaurentPolynomial Gcd
open Degree (line deg_line)

noncomputable section

theorem val_combination {f g : Trig} {t : ℝ} (hf : val t f = 0) (hg : val t g = 0) (x y : Trig) :
    val t (x * f + y * g : Trig) = 0 := by
  rw [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_mul, map_add, map_mul, map_mul, hf, hg]
  simp

theorem deg_cos : deg (cos 1) = 1 := by rw [Degree.cos_eq_line]; exact deg_line (by simp)

theorem deg_sin : deg (sin 1) = 1 := by rw [Degree.sin_eq_line]; exact deg_line (by simp)

theorem val_chord (t : ℝ) :
    val t (cos 1 + sin 1 - 1 : Trig) = ((Real.cos t + Real.sin t - 1 : ℝ) : ℂ) := by
  rw [Subalgebra.coe_sub, Subalgebra.coe_add, map_sub, map_add, val_cos, val_sin]
  simp

theorem val_cos_half : val (Real.pi / 2) (cos 1) = 0 := by simp

theorem val_chord_half : val (Real.pi / 2) (cos 1 + sin 1 - 1 : Trig) = 0 := by
  rw [val_chord]; simp

theorem val_one (t : ℝ) : val t ((1 : Trig) : A) = 1 := by simp

/-! ## Two functions that share only constants -/

/-- The functions `cos t` and `cos t + sin t - 1` are not proportional. -/
theorem not_proportional : ¬ ∃ r : ℝ, (cos 1 + sin 1 - 1 : Trig) = r • cos 1 ∨
    cos 1 = r • (cos 1 + sin 1 - 1 : Trig) := by
  rintro ⟨r, h | h⟩
  · -- at `0` the left side is `0`, so `r = 0`, and the left side is not the zero function
    have h0 := congrArg (fun f : Trig => val 0 f) h
    simp only [val_chord, Degree.val_smul, val_cos] at h0
    have hr : r = 0 := by simpa using h0.symm
    have h1 := congrArg (fun f : Trig => val Real.pi f) h
    simp only [val_chord, Degree.val_smul, hr] at h1
    norm_num at h1
  · have h0 := congrArg (fun f : Trig => val 0 f) h
    simp only [val_chord, Degree.val_smul, val_cos] at h0
    simp at h0

/-- A common divisor of `cos t` and `cos t + sin t - 1` is a unit. -/
theorem common_unit {e : Trig} (hf : e ∣ cos 1) (hg : e ∣ cos 1 + sin 1 - 1) : IsUnit e := by
  have irf := Degree.irreducible deg_cos
  have irg := Degree.irreducible deg_chord
  by_contra hu
  have h1 : Associated e (cos 1) := (irf.dvd_iff.mp hf).resolve_left hu |>.symm
  have h2 : Associated e (cos 1 + sin 1 - 1) := (irg.dvd_iff.mp hg).resolve_left hu |>.symm
  obtain ⟨r, -, hr⟩ := Degree.proportional (h1.symm.trans h2)
  exact not_proportional ⟨r, Or.inl hr⟩

/-- **`ring.gcd.false-bezout.witness-circle`**. The functions `f = cos t` and `g = cos t + sin t - 1`
have degree `1`, are irreducible and not proportional; their common divisors are exactly the
constants other than `0`; every `x f + y g` vanishes at `π/2` and is not `1`. So the claim
`ring.gcd.false-bezout` is false. -/
theorem witness :
    (deg (cos 1) = 1 ∧ deg (cos 1 + sin 1 - 1 : Trig) = 1 ∧ Irreducible (cos 1) ∧
      Irreducible (cos 1 + sin 1 - 1 : Trig)) ∧
    (val 0 (cos 1 + sin 1 - 1 : Trig) = 0 ∧ val 0 (cos 1) ≠ 0 ∧
      ¬ ∃ r : ℝ, (cos 1 + sin 1 - 1 : Trig) = r • cos 1 ∨ cos 1 = r • (cos 1 + sin 1 - 1 : Trig)) ∧
    (∀ e : Trig, e ∣ cos 1 ∧ e ∣ cos 1 + sin 1 - 1 ↔ ∃ r : ℝ, r ≠ 0 ∧ e = algebraMap ℝ Trig r) ∧
    IsGcd 1 (cos 1) (cos 1 + sin 1 - 1) ∧
    (val (Real.pi / 2) (cos 1) = 0 ∧ val (Real.pi / 2) (cos 1 + sin 1 - 1 : Trig) = 0 ∧
      ∀ x y : Trig, val (Real.pi / 2) (x * cos 1 + y * (cos 1 + sin 1 - 1) : Trig) = 0 ∧
        x * cos 1 + y * (cos 1 + sin 1 - 1) ≠ 1) ∧
    ¬ ∀ (R : Type) [CommRing R] [IsDomain R] (a b : R),
      (∀ e, e ∣ a → e ∣ b → IsUnit e) → ∃ u v, u * a + v * b = 1 := by
  have hne (x y : Trig) : x * cos 1 + y * (cos 1 + sin 1 - 1) ≠ 1 := fun h => by
    have h1 := val_combination val_cos_half val_chord_half x y
    rw [h, val_one] at h1
    exact one_ne_zero h1
  refine ⟨⟨deg_cos, deg_chord, Degree.irreducible deg_cos, Degree.irreducible deg_chord⟩,
    ⟨by rw [val_chord]; simp, by simp, not_proportional⟩, fun e => ?_,
    ⟨one_dvd _, one_dvd _, fun e h1 h2 => isUnit_iff_dvd_one.mp (common_unit h1 h2)⟩,
    ⟨val_cos_half, val_chord_half, fun x y => ⟨val_combination val_cos_half val_chord_half x y,
      hne x y⟩⟩, fun h => ?_⟩
  · rw [← Degree.unit_iff]
    exact ⟨fun h => common_unit h.1 h.2, fun h => ⟨h.dvd, h.dvd⟩⟩
  · have : IsDomain Trig := Degree.degree.2.1.2
    obtain ⟨u, v, e⟩ := h Trig (cos 1) (cos 1 + sin 1 - 1) fun _ => common_unit
    exact hne u v e

/-! ## Three pairs of functions -/

/-- The function `1 - cos t` has the zero `t = 0` twice. -/
theorem zeros_one_sub : deg (1 - cos 1 : Trig) = 1 ∧ zeros (1 - cos 1) = {1, 1} := by
  have hd : deg (1 - cos 1 : Trig) = 1 := by
    have : (1 - cos 1 : Trig) = line 1 (-1) 0 := by simp [line]; ring
    rw [this]; exact deg_line (by simp)
  have h0 := Primes.ne_zero_of_deg (q := 1 - cos 1) (by omega)
  refine ⟨hd, ?_⟩
  change _ = Multiset.replicate 2 (1 : ℂ)
  refine Multiset.eq_replicate.mpr ⟨by rw [card_zeros h0, hd], fun a h => ?_⟩
  have ha : a ≠ 0 := fun e => (zeros_symm h0).zero (e ▸ h)
  have h1 := (mem_zeros h0 ha).mp h
  rw [Subalgebra.coe_sub, map_sub, ev_cos, Subalgebra.coe_one, map_one] at h1
  have h2 : (a - 1) ^ 2 = 0 := by
    field_simp at h1
    linear_combination -h1
  exact sub_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp h2)

/-- The function `1 + cos t - sin t` has the zeros `π/2` and `π`. -/
theorem zeros_third : deg (1 + cos 1 - sin 1 : Trig) = 1 ∧
    zeros (1 + cos 1 - sin 1) = {Complex.I, -1} := by
  have hd : deg (1 + cos 1 - sin 1 : Trig) = 1 := by
    have : (1 + cos 1 - sin 1 : Trig) = line 1 1 (-1) := by simp [line]; ring
    rw [this]; exact deg_line (by simp)
  refine ⟨hd, zeros_of hd (fun h => ?_) Complex.I_ne_zero (by norm_num) ?_ ?_⟩
  · have := congrArg Complex.re h
    norm_num at this
  all_goals
    rw [Subalgebra.coe_sub, Subalgebra.coe_add, map_sub, map_add, ev_cos, ev_sin,
      Subalgebra.coe_one, map_one]
  · have := Complex.I_ne_zero
    rw [Complex.inv_I]
    field_simp
    ring
  · norm_num

/-- Step 1. -/
theorem part_a : sin 1 = (1 / 2 : ℝ) • sin 2 + sin 1 * (1 - cos 1) ∧
    IsGcd (sin 1) (sin 2) (sin 1 * (1 - cos 1)) := by
  have half : (1 / 2 : ℝ) • sin 2 = sin 1 * cos 1 := by
    have h : algebraMap ℝ Trig (1 / 2) * 2 = 1 := by
      rw [← map_ofNat (algebraMap ℝ Trig) 2, ← map_mul]; norm_num
    rw [Degree.sin_two, Algebra.smul_def, mul_assoc 2, ← mul_assoc, h, one_mul]
  have h : sin 1 = (1 / 2 : ℝ) • sin 2 + sin 1 * (1 - cos 1) := by rw [half]; ring
  refine ⟨h, ⟨2 * cos 1, by rw [Degree.sin_two]; ring⟩, dvd_mul_right _ _, fun e h1 h2 => ?_⟩
  rw [h]
  exact dvd_add (h1.trans ⟨algebraMap ℝ Trig (1 / 2), by rw [Algebra.smul_def, mul_comm]⟩) h2

/-- Step 2. The only common zero is `π/2`, once. -/
theorem common_b : zeros (cos 1) ∩ zeros (cos 1 + sin 1 - 1) = {Complex.I} := by
  rw [zeros_cos, zeros_chord]
  have h1 := one_ne_I
  have h2 : (-Complex.I) ∉ ({1} : Multiset ℂ) := by
    rw [Multiset.mem_singleton]
    intro h
    have := congrArg Complex.re h
    norm_num at this
  rw [show ({1, Complex.I} : Multiset ℂ) = {Complex.I} + {1} from Multiset.pair_comm _ _,
    show ({Complex.I, -Complex.I} : Multiset ℂ) = {Complex.I} + {-Complex.I} from rfl,
    ← Multiset.add_inter_distrib,
    Multiset.inter_eq_zero_iff_disjoint.mpr (by simpa [eq_comm] using h2), add_zero]

/-- Step 2. There is a greatest common divisor. It has an even number of zeros and only common ones,
so it has none and is a constant. -/
theorem part_b : IsGcd 1 (cos 1) (cos 1 + sin 1 - 1) ∧
    ∀ d, IsGcd d (cos 1) (cos 1 + sin 1 - 1) → IsUnit d ∧
      ¬ ∃ x y, d = x * cos 1 + y * (cos 1 + sin 1 - 1) := by
  have hf := Primes.ne_zero_of_deg (q := cos 1) (by rw [deg_cos]; simp)
  have hg := Primes.ne_zero_of_deg (q := cos 1 + sin 1 - 1) (by rw [deg_chord]; simp)
  have hS : ({Complex.I} : Multiset ℂ) =
      (zeros (cos 1) ∩ zeros (cos 1 + sin 1 - 1)).filter (‖·‖ = 1) := by
    rw [common_b, Multiset.filter_singleton]; simp
  obtain ⟨d, hd⟩ := ((gcd.1 _ _ hf hg _ _ _ (isZeros hf) (isZeros hg) hS).2.1 (by simp)
    ⟨Complex.I, by simp⟩).1
  have unit {d : Trig} (hd : IsGcd d (cos 1) (cos 1 + sin 1 - 1)) : IsUnit d := by
    have hd0 := gcd_ne_zero hf hd
    have hle := (common_iff hf hg hd0).mp ⟨hd.1, hd.2.1⟩
    rw [common_b] at hle
    rw [isUnit_iff hd0]
    rcases Multiset.le_singleton.mp hle with h | h
    · exact h
    · have := even_zeros hd0
      rw [h] at this
      simp at this
  refine ⟨⟨one_dvd _, one_dvd _, fun e h1 h2 => (hd.2.2 e h1 h2).trans (unit hd).dvd⟩,
    fun d hd => ⟨unit hd, ?_⟩⟩
  rintro ⟨x, y, h⟩
  -- all `x f + y g` vanish at `π/2`
  have h1 := val_combination val_cos_half val_chord_half x y
  rw [← h] at h1
  exact ((((unit hd).map Trig.val).map (val (Real.pi / 2))).ne_zero) h1

/-- Step 3. The zeros of the two functions, and the common ones: `0` twice and `π` once. -/
theorem common_c :
    zeros (sin 1 * (1 - cos 1)) = {1, -1, 1, 1} ∧
    zeros ((1 - cos 1) * (1 + cos 1 - sin 1)) = {1, 1, Complex.I, -1} ∧
    zeros (sin 1 * (1 - cos 1)) ∩ zeros ((1 - cos 1) * (1 + cos 1 - sin 1)) = {1, 1, -1} := by
  have hs := Primes.ne_zero_of_deg (q := sin 1) (by rw [deg_sin]; simp)
  have hc := Primes.ne_zero_of_deg (q := 1 - cos 1) (by rw [zeros_one_sub.1]; simp)
  have hd := Primes.ne_zero_of_deg (q := 1 + cos 1 - sin 1) (by rw [zeros_third.1]; simp)
  have h1 : zeros (sin 1 * (1 - cos 1)) = {1, -1, 1, 1} := by
    rw [zeros_mul hs hc, zeros_sin, zeros_one_sub.2]; rfl
  have h2 : zeros ((1 - cos 1) * (1 + cos 1 - sin 1)) = {1, 1, Complex.I, -1} := by
    rw [zeros_mul hc hd, zeros_third.2, zeros_one_sub.2]; rfl
  refine ⟨h1, h2, ?_⟩
  have e1 : ({1, -1, 1, 1} : Multiset ℂ) = {1, 1, -1} + {1} := by
    ext x
    simp only [Multiset.insert_eq_cons, Multiset.count_add, Multiset.count_cons,
      Multiset.count_singleton]
    ring
  have e2 : ({1, 1, Complex.I, -1} : Multiset ℂ) = {1, 1, -1} + {Complex.I} := by
    ext x
    simp only [Multiset.insert_eq_cons, Multiset.count_add, Multiset.count_cons,
      Multiset.count_singleton]
    ring
  rw [h1, h2, e1, e2, ← Multiset.add_inter_distrib,
    Multiset.inter_eq_zero_iff_disjoint.mpr (by simpa using one_ne_I.symm), add_zero]

/-- Step 3. There is no greatest common divisor. -/
theorem part_c : ¬ ∃ d, IsGcd d (sin 1 * (1 - cos 1)) ((1 - cos 1) * (1 + cos 1 - sin 1)) := by
  have hs := Primes.ne_zero_of_deg (q := sin 1) (by rw [deg_sin]; simp)
  have hc := Primes.ne_zero_of_deg (q := 1 - cos 1) (by rw [zeros_one_sub.1]; simp)
  have hd := Primes.ne_zero_of_deg (q := 1 + cos 1 - sin 1) (by rw [zeros_third.1]; simp)
  have hf := mul_ne_zero hs hc
  have hg := mul_ne_zero hc hd
  have hS : ({1, 1, -1} : Multiset ℂ) = (zeros (sin 1 * (1 - cos 1)) ∩
      zeros ((1 - cos 1) * (1 + cos 1 - sin 1))).filter (‖·‖ = 1) := by
    rw [common_c.2.2]
    exact (Multiset.filter_eq_self.mpr (by simp)).symm
  exact (gcd.1 _ _ hf hg _ _ _ (isZeros hf) (isZeros hg) hS).2.2 ⟨1, by simp⟩
    ⟨1, by simp, -1, by simp, one_ne_neg⟩

/-- **`x.ring.circle.common-divisors.solution`**. (a) `sin t` is a greatest common divisor of
`sin 2t` and `sin t (1 - cos t)`, and it is `f/2 + g`. (b) `1` is one of `cos t` and
`cos t + sin t - 1`, and no greatest common divisor is of the form `x f + y g`. (c) The functions
`sin t (1 - cos t)` and `(1 - cos t)(1 + cos t - sin t)` have none. -/
theorem common_divisors :
    (IsGcd (sin 1) (sin 2) (sin 1 * (1 - cos 1)) ∧
      sin 1 = (1 / 2 : ℝ) • sin 2 + sin 1 * (1 - cos 1)) ∧
    (IsGcd 1 (cos 1) (cos 1 + sin 1 - 1) ∧
      ∀ d, IsGcd d (cos 1) (cos 1 + sin 1 - 1) →
        ¬ ∃ x y, d = x * cos 1 + y * (cos 1 + sin 1 - 1)) ∧
    ¬ ∃ d, IsGcd d (sin 1 * (1 - cos 1)) ((1 - cos 1) * (1 + cos 1 - sin 1)) :=
  ⟨⟨part_a.2, part_a.1⟩, ⟨part_b.1, fun d hd => (part_b.2 d hd).2⟩, part_c⟩

end

end Arche.Lessons.Next.N1Circle.Pairs
