import Arche.Lessons.CStarAlgebras.Identity

/-!
# Positive elements

`ana.cstar.positive`. Positivity is defined by the spectrum. No order instance on the algebra is
used, and nothing about `star x * x` is taken from Mathlib.
-/

namespace Arche.Lessons.CStarAlgebras.Positive

open Polynomial Filter Topology
open Arche.Lessons.CStarAlgebras.Identity

variable {A : Type*} [CStarAlgebra A]

/-- `a ≥ 0`: the element is self-adjoint and its spectrum lies in `[0, ∞)`. -/
def Pos (a : A) : Prop :=
  IsSelfAdjoint a ∧ ∀ z ∈ spectrum ℂ a, ∃ t : ℝ, 0 ≤ t ∧ z = t

/-- `a ≤ b` for self-adjoint elements. -/
def Le (a b : A) : Prop := IsSelfAdjoint a ∧ IsSelfAdjoint b ∧ Pos (b - a)

theorem pos_iff {a : A} (ha : IsSelfAdjoint a) : Pos a ↔ ∀ t ∈ spectrum ℝ a, 0 ≤ t := by
  have h := ha.spectrumRestricts.algebraMap_image
  constructor
  · rintro ⟨-, hp⟩ t ht
    obtain ⟨s, hs, e⟩ := hp (t : ℂ) (by rw [← h]; exact ⟨t, ht, rfl⟩)
    rwa [Complex.ofReal_injective e]
  · refine fun hp => ⟨ha, fun z hz => ?_⟩
    rw [← h] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    exact ⟨t, hp t ht, rfl⟩

theorem Pos.real {a : A} (ha : Pos a) : ∀ t ∈ spectrum ℝ a, 0 ≤ t := (pos_iff ha.1).mp ha

/-- The functional calculus with a function that is nonnegative on the spectrum. -/
theorem pos_function {a : A} (ha : IsSelfAdjoint a) {f : ℝ → ℝ}
    (hf : ContinuousOn f (spectrum ℝ a)) (h : ∀ t ∈ spectrum ℝ a, 0 ≤ f t) : Pos (cfc f a) := by
  rw [pos_iff (cfc_predicate f a), cfc_map_spectrum f a]
  rintro _ ⟨t, ht, rfl⟩
  exact h t ht

theorem isSelfAdjoint_real (t : ℝ) : IsSelfAdjoint (algebraMap ℝ A t) :=
  cfc_predicate_algebraMap t

/-- Step 1. The distance condition. -/
theorem pos_iff_norm {a : A} (ha : IsSelfAdjoint a) {t : ℝ} (ht : ‖a‖ ≤ t) :
    Pos a ↔ ‖algebraMap ℝ A t - a‖ ≤ t := by
  have h0 : 0 ≤ t := (norm_nonneg a).trans ht
  have e : algebraMap ℝ A t - a = cfc (fun x : ℝ => t - x) a := by
    rw [cfc_sub (fun _ => t) (fun x => x) a, cfc_const t a, cfc_id' ℝ a]
  rw [pos_iff ha, e, norm_cfc_le_iff _ _ h0]
  refine forall₂_congr fun x hx => ?_
  have := (spectrum.norm_le_norm_of_mem hx).trans ht
  rw [Real.norm_eq_abs, abs_le] at this
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · intro h
    constructor <;> linarith
  · intro h
    linarith [h.2]

/-- Step 2. Sums. -/
theorem Pos.add {a b : A} (ha : Pos a) (hb : Pos b) : Pos (a + b) := by
  refine (pos_iff_norm (ha.1.add hb.1) (norm_add_le a b)).mpr ?_
  have h1 := (pos_iff_norm ha.1 le_rfl).mp ha
  have h2 := (pos_iff_norm hb.1 le_rfl).mp hb
  calc ‖algebraMap ℝ A (‖a‖ + ‖b‖) - (a + b)‖
      = ‖(algebraMap ℝ A ‖a‖ - a) + (algebraMap ℝ A ‖b‖ - b)‖ := by rw [map_add]; congr 1; abel
    _ ≤ ‖a‖ + ‖b‖ := (norm_add_le _ _).trans (add_le_add h1 h2)

/-- Step 2. Multiples. -/
theorem Pos.smul {a : A} (ha : Pos a) {s : ℝ} (hs : 0 ≤ s) : Pos (s • a) := by
  have := ha.1
  rw [← cfc_const_mul_id s a]
  exact pos_function ha.1 (by fun_prop) fun t ht => mul_nonneg hs (ha.real t ht)

/-- Step 2. Opposite signs. -/
theorem Pos.eq_zero {a : A} (ha : Pos a) (hn : Pos (-a)) : a = 0 := by
  have := ha.1
  have h0 : ∀ t ∈ spectrum ℝ a, t = 0 := fun t ht => by
    have := hn.real (-t) (by rw [← spectrum.neg_eq]; simpa using ht)
    linarith [ha.real t ht]
  rw [← cfc_id' ℝ a, ← cfc_const_zero ℝ a]
  exact cfc_congr h0

/-- Step 2. Limits. -/
theorem isClosed_pos : IsClosed {a : A | Pos a} := by
  refine IsSeqClosed.isClosed fun u a hu ha => ?_
  have hsa : IsSelfAdjoint a :=
    tendsto_nhds_unique (ha.star.congr fun n => (hu n).1) ha
  obtain ⟨t, ht⟩ := ha.norm.bddAbove_range
  have ht' : ∀ n, ‖u n‖ ≤ t := fun n => ht ⟨n, rfl⟩
  refine (pos_iff_norm hsa (le_of_tendsto' ha.norm ht')).mpr ?_
  exact le_of_tendsto' (tendsto_const_nhds.sub ha).norm
    fun n => (pos_iff_norm (hu n).1 (ht' n)).mp (hu n)

theorem pos_zero : Pos (0 : A) := by
  have h : IsSelfAdjoint (0 : A) := .zero A
  rw [← cfc_const_zero ℝ (0 : A)]
  exact pos_function h continuousOn_const fun _ _ => le_rfl

/-- The square root, from the functional calculus. -/
noncomputable def root (a : A) : A := cfc Real.sqrt a

theorem root_pos {a : A} (ha : Pos a) : Pos (root a) :=
  pos_function ha.1 Real.continuous_sqrt.continuousOn fun _ _ => Real.sqrt_nonneg _

theorem root_mul_self {a : A} (ha : Pos a) : root a * root a = a := by
  have := ha.1
  rw [root, ← cfc_mul Real.sqrt Real.sqrt a Real.continuous_sqrt.continuousOn
    Real.continuous_sqrt.continuousOn]
  conv_rhs => rw [← cfc_id' ℝ a]
  exact cfc_congr fun t ht => Real.mul_self_sqrt (ha.real t ht)

/-- Step 3. A positive square root of `a` is the limit of the same polynomials in `a`. -/
theorem root_unique {a b : A} (hb : Pos b) (h : b * b = a) : b = root a := by
  have hbs := hb.1
  have ha : IsSelfAdjoint a := by rw [← h, isSelfAdjoint_iff, star_mul, hbs.star_eq]
  have hsq : cfc (fun x : ℝ => x ^ 2) b = a := by rw [cfc_pow_id b 2, sq, h]
  have hspec : spectrum ℝ a = (fun x : ℝ => x ^ 2) '' spectrum ℝ b := by
    rw [← hsq, cfc_map_spectrum (fun x : ℝ => x ^ 2) b]
  have key : ∀ ε > 0, ‖b - root a‖ ≤ 2 * ε := by
    intro ε hε
    obtain ⟨p, hp⟩ := exists_polynomial
      (ContinuousFunctionalCalculus.isCompact_spectrum (R := ℝ) a)
      Real.continuous_sqrt.continuousOn hε
    have h1 : ‖aeval a p - root a‖ ≤ ε := by
      rw [root, ← cfc_polynomial p a, ← cfc_sub p.eval Real.sqrt a (by fun_prop)
        Real.continuous_sqrt.continuousOn]
      exact norm_cfc_le hε.le hp
    have h2 : ‖aeval a p - b‖ ≤ ε := by
      have e : aeval a p - b = cfc (fun x : ℝ => p.eval (x ^ 2) - x) b := by
        rw [cfc_sub (fun x : ℝ => p.eval (x ^ 2)) (fun x => x) b,
          cfc_map_polynomial p (fun x : ℝ => x ^ 2) b, hsq, cfc_id' ℝ b]
      rw [e]
      refine norm_cfc_le hε.le fun x hx => ?_
      have := hp (x ^ 2) (by rw [hspec]; exact ⟨x, hx, rfl⟩)
      rwa [Real.sqrt_sq (hb.real x hx)] at this
    calc ‖b - root a‖ ≤ ‖b - aeval a p‖ + ‖aeval a p - root a‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * ε := by rw [norm_sub_rev b]; linarith
  refine sub_eq_zero.mp (norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε => ?_))
  linarith [key (ε / 2) (by positivity)]

/-- The positive and the negative part, from the functional calculus. -/
noncomputable def plus (a : A) : A := cfc (fun x : ℝ => max x 0) a

@[inherit_doc plus]
noncomputable def minus (a : A) : A := cfc (fun x : ℝ => max (-x) 0) a

theorem plus_pos {a : A} (ha : IsSelfAdjoint a) : Pos (plus a) :=
  pos_function ha (by fun_prop) fun _ _ => le_max_right _ _

theorem minus_pos {a : A} (ha : IsSelfAdjoint a) : Pos (minus a) :=
  pos_function ha (by fun_prop) fun _ _ => le_max_right _ _

theorem plus_sub_minus {a : A} (ha : IsSelfAdjoint a) : a = plus a - minus a := by
  rw [plus, minus, ← cfc_sub (fun x : ℝ => max x 0) (fun x : ℝ => max (-x) 0) a]
  conv_lhs => rw [← cfc_id' ℝ a]
  refine cfc_congr fun x _ => ?_
  rcases le_total 0 x with h | h <;> simp [h]

theorem plus_mul_minus (a : A) : plus a * minus a = 0 := by
  rw [plus, minus, ← cfc_mul (fun x : ℝ => max x 0) (fun x : ℝ => max (-x) 0) a,
    ← cfc_const_zero ℝ a]
  refine cfc_congr fun x _ => ?_
  rcases le_total 0 x with h | h <;> simp [h]

/-- Step 4. If `z - x * y` is invertible and `z ≠ 0`, then `z - y * x` is invertible. -/
theorem isUnit_swap {R : Type*} [Ring R] [Algebra ℂ R] {x y : R} {z : ℂ} (hz : z ≠ 0)
    (h : IsUnit (algebraMap ℂ R z - x * y)) : IsUnit (algebraMap ℂ R z - y * x) := by
  obtain ⟨u, hu⟩ := h
  set c : R := ↑u⁻¹ with hc
  have h1 : (algebraMap ℂ R z - x * y) * c = 1 := by rw [← hu, hc]; simp
  have h2 : c * (algebraMap ℂ R z - x * y) = 1 := by rw [← hu, hc]; simp
  have e1 : x * y * c = z • c - 1 := by
    rw [sub_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at h1
    rw [← h1]; abel
  have e2 : c * (x * y) = z • c - 1 := by
    rw [mul_sub, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one] at h2
    rw [← h2]; abel
  have k1 : (algebraMap ℂ R z - y * x) * (1 + y * c * x) = algebraMap ℂ R z := by
    calc _ = algebraMap ℂ R z - y * x + z • (y * c * x) - y * (x * y * c) * x := by
          rw [Algebra.algebraMap_eq_smul_one]; simp only [sub_mul, mul_add, smul_mul_assoc,
            one_mul, mul_one, mul_assoc]; abel
      _ = _ := by rw [e1]; simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one]
                  abel
  have k2 : (1 + y * c * x) * (algebraMap ℂ R z - y * x) = algebraMap ℂ R z := by
    calc _ = algebraMap ℂ R z - y * x + z • (y * c * x) - y * (c * (x * y)) * x := by
          rw [Algebra.algebraMap_eq_smul_one]; simp only [mul_sub, add_mul, mul_smul_comm,
            one_mul, mul_one, mul_assoc, smul_add]; abel
      _ = _ := by rw [e2]; simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one]
                  abel
  refine ⟨⟨_, z⁻¹ • (1 + y * c * x), ?_, ?_⟩, rfl⟩
  · rw [mul_smul_comm, k1, Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ hz, one_smul]
  · rw [smul_mul_assoc, k2, Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ hz,
      one_smul]

/-- Step 4. The spectra of `x * y` and `y * x` agree outside `0`. -/
theorem spectrum_swap (x y : A) : spectrum ℂ (x * y) \ {0} = spectrum ℂ (y * x) \ {0} := by
  ext z
  simp only [Set.mem_sdiff, Set.mem_singleton_iff, spectrum.mem_iff]
  exact and_congr_left fun hz => not_congr ⟨isUnit_swap hz, isUnit_swap hz⟩

theorem pos_mul_self {b : A} (hb : IsSelfAdjoint b) : Pos (b * b) := by
  rw [← sq, ← cfc_pow_id (R := ℝ) b 2]
  exact pos_function hb (by fun_prop) fun t _ => sq_nonneg t

/-- If `-(y* y)` is positive, then so is `-(y y*)`. -/
theorem neg_swap {y : A} (h : Pos (-(star y * y))) : Pos (-(y * star y)) := by
  refine ⟨(IsSelfAdjoint.mul_star_self y).neg, fun z hz => ?_⟩
  by_cases h0 : z = 0
  · exact ⟨0, le_rfl, by simp [h0]⟩
  have h1 : z ∈ spectrum ℂ ((-y) * star y) \ {0} := ⟨by rwa [neg_mul], h0⟩
  rw [spectrum_swap, mul_neg] at h1
  exact h.2 z h1.1

/-- An element is `h + i k` with self-adjoint `h` and `k`. -/
theorem exists_parts (y : A) : ∃ h k : A, IsSelfAdjoint h ∧ IsSelfAdjoint k ∧
    y = h + Complex.I • k ∧ star y = h - Complex.I • k := by
  refine ⟨(1 / 2 : ℂ) • (y + star y), (-Complex.I / 2 : ℂ) • (y - star y), ?_, ?_, ?_, ?_⟩
  · simp [isSelfAdjoint_iff, star_smul, add_comm]
  · rw [isSelfAdjoint_iff, star_smul, star_sub, star_star, ← neg_sub y, smul_neg, ← neg_smul]
    congr 1
    simp [neg_div]
  · rw [smul_smul, show Complex.I * (-Complex.I / 2) = 1 / 2 by
      linear_combination (-1 / 2 : ℂ) * Complex.I_mul_I]
    module
  · rw [smul_smul, show Complex.I * (-Complex.I / 2) = 1 / 2 by
      linear_combination (-1 / 2 : ℂ) * Complex.I_mul_I]
    module

/-- Step 5. If `-(y* y)` is positive, then `y* y = 0`. -/
theorem star_mul_self_eq_zero {y : A} (hy : Pos (-(star y * y))) : star y * y = 0 := by
  obtain ⟨h, k, hh, hk, e, e'⟩ := exists_parts y
  have sum : star y * y + y * star y = (2 : ℝ) • (h * h) + (2 : ℝ) • (k * k) := by
    rw [e', e]
    simp only [sub_mul, mul_add, add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_add,
      smul_sub, smul_smul, Complex.I_mul_I]
    module
  have hp : Pos (star y * y) := by
    have : star y * y = ((2 : ℝ) • (h * h) + (2 : ℝ) • (k * k)) + -(y * star y) := by
      rw [← sum]; abel
    rw [this]
    exact (((pos_mul_self hh).smul zero_le_two).add ((pos_mul_self hk).smul zero_le_two)).add
      (neg_swap hy)
  exact hp.eq_zero hy

/-- Step 5. Every `x* x` is positive. -/
theorem star_mul_self_pos (x : A) : Pos (star x * x) := by
  have hc : IsSelfAdjoint (star x * x) := .star_mul_self x
  set c := star x * x with hcdef
  have hm := (minus_pos hc).1
  have comm : minus c * plus c = 0 := by
    rw [minus, plus, (cfc_commute_cfc _ _ c).eq]; exact plus_mul_minus c
  have cube : star (x * minus c) * (x * minus c) = -(minus c * minus c * minus c) := by
    calc _ = minus c * c * minus c := by rw [star_mul, hm.star_eq, hcdef]; simp only [mul_assoc]
      _ = minus c * (plus c - minus c) * minus c := by rw [← plus_sub_minus hc]
      _ = _ := by rw [mul_sub, comm, zero_sub, neg_mul]
  have cube_eq : minus c * minus c * minus c = cfc (fun x : ℝ => x ^ 3) (minus c) := by
    rw [cfc_pow_id (minus c) 3]; noncomm_ring
  have hneg : Pos (-(star (x * minus c) * (x * minus c))) := by
    rw [cube, neg_neg, cube_eq]
    exact pos_function hm (by fun_prop) fun t ht => pow_nonneg ((minus_pos hc).real t ht) 3
  have h0 : cfc (fun x : ℝ => x ^ 3) (minus c) = 0 := by
    rw [← cube_eq, ← neg_eq_zero, ← cube]; exact star_mul_self_eq_zero hneg
  have hmz : minus c = 0 := by
    have h1 : ∀ t ∈ spectrum ℝ (minus c), t = 0 := fun t ht => by
      have := norm_apply_le_norm_cfc (fun x : ℝ => x ^ 3) (minus c) ht
      rw [h0, norm_zero] at this
      exact pow_eq_zero_iff (n := 3) (by norm_num) |>.mp (norm_le_zero_iff.mp this)
    conv_lhs => rw [← cfc_id' ℝ (minus c)]
    rw [← cfc_const_zero ℝ (minus c)]
    exact cfc_congr h1
  rw [plus_sub_minus hc, hmz, sub_zero]
  exact plus_pos hc

theorem Le.refl {a : A} (ha : IsSelfAdjoint a) : Le a a := ⟨ha, ha, by rw [sub_self]; exact pos_zero⟩

theorem Le.trans {a b c : A} (h : Le a b) (h' : Le b c) : Le a c :=
  ⟨h.1, h'.2.1, by simpa using h'.2.2.add h.2.2⟩

theorem Le.antisymm {a b : A} (h : Le a b) (h' : Le b a) : a = b :=
  (sub_eq_zero.mp (h.2.2.eq_zero (by simpa using h'.2.2))).symm

/-- `ana.cstar.positive.proof`, parts (a) to (e) and the order. -/
theorem positive (A : Type*) [CStarAlgebra A] :
    (∀ a : A, IsSelfAdjoint a → ∀ t : ℝ, ‖a‖ ≤ t → (Pos a ↔ ‖algebraMap ℝ A t - a‖ ≤ t)) ∧
    ((∀ a b : A, Pos a → Pos b → Pos (a + b)) ∧
      (∀ a : A, Pos a → ∀ s : ℝ, 0 ≤ s → Pos (s • a)) ∧
      (∀ a : A, Pos a → Pos (-a) → a = 0) ∧ IsClosed {a : A | Pos a}) ∧
    (∀ a : A, List.TFAE [Pos a, ∃ b, IsSelfAdjoint b ∧ a = b ^ 2, ∃ x, a = star x * x]) ∧
    (∀ a : A, Pos a → ∃! b, Pos b ∧ b ^ 2 = a) ∧
    (∀ a : A, IsSelfAdjoint a → ∃ p m, Pos p ∧ Pos m ∧ a = p - m ∧ p * m = 0) ∧
    ((∀ a : A, IsSelfAdjoint a → Le a a) ∧ (∀ a b c : A, Le a b → Le b c → Le a c) ∧
      (∀ a b : A, Le a b → Le b a → a = b)) := by
  refine ⟨fun a ha t ht => pos_iff_norm ha ht, ⟨fun a b ha hb => ha.add hb,
    fun a ha s hs => ha.smul hs, fun a ha hn => ha.eq_zero hn, isClosed_pos⟩, fun a => ?_,
    fun a ha => ?_, fun a ha => ⟨plus a, minus a, plus_pos ha, minus_pos ha, plus_sub_minus ha,
      plus_mul_minus a⟩, fun a ha => .refl ha, fun a b c => .trans, fun a b => Le.antisymm⟩
  · tfae_have 1 → 2 := fun h => ⟨root a, (root_pos h).1, by rw [sq, root_mul_self h]⟩
    tfae_have 2 → 3 := by
      rintro ⟨b, hb, rfl⟩
      exact ⟨b, by rw [hb.star_eq, sq]⟩
    tfae_have 3 → 1 := by
      rintro ⟨x, rfl⟩
      exact star_mul_self_pos x
    tfae_finish
  · exact ⟨root a, ⟨root_pos ha, by rw [sq, root_mul_self ha]⟩,
      fun b hb => root_unique hb.1 (by rw [← sq, hb.2])⟩

end Arche.Lessons.CStarAlgebras.Positive
