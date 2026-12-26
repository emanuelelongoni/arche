import Arche.Lessons.FourierPointwise.FejerLebesgue
import Arche.Lessons.FourierSeries.Fejer

/-!
Certificates for the treatise "Waves". The marks {string}, {parseval}, {uniform}, {pluck} and {fejer}
are here, {gibbs} and the rates of the shares in `Waves2`, {isoperimetric} and {uncertainty} in `Waves3`.
The rule is the owner's of 25 December 2026: Lean certifies that the statement is true, so theorems of
the library may be used directly.
-/

open MeasureTheory Filter Topology Set
open scoped Real
noncomputable section
namespace Arche.Developments.Treatises.Waves

/-! ### The law of the string -/

/-- The shape `φ` on `[0,1]` has the first derivative `φ'` and the second derivative `φ''`. -/
def Shape (φ φ' φ'' : ℝ → ℝ) : Prop :=
  (∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt φ (φ' x) (Icc 0 1) x) ∧
  ∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt φ' (φ'' x) (Icc 0 1) x

lemma const_of {f : ℝ → ℝ} (h : ∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt f 0 (Icc 0 1) x) :
    ∀ x ∈ Icc (0:ℝ) 1, f x = f 0 := by
  have d : DifferentiableOn ℝ f (Icc 0 1) := fun x hx => (h x hx).differentiableWithinAt
  refine constant_of_derivWithin_zero d fun x hx => ?_
  exact (h x (Ico_subset_Icc_self hx)).derivWithin (uniqueDiffOn_Icc one_pos x (Ico_subset_Icc_self hx))

/-- "A shape that is only pushed back in proportion to itself": the curvature is a multiple of the
shape, whatever the factor. Between two fixed ends only the waves are left. -/
theorem shapes {φ φ' φ'' : ℝ → ℝ} (h : Shape φ φ' φ'') {m : ℝ}
    (law : ∀ x ∈ Icc (0:ℝ) 1, φ'' x = m * φ x) (h0 : φ 0 = 0) (h1 : φ 1 = 0)
    (ne : ∃ x ∈ Icc (0:ℝ) 1, φ x ≠ 0) :
    ∃ n : ℕ, 1 ≤ n ∧ m = -(n * π) ^ 2 ∧ ∃ C ≠ 0, ∀ x ∈ Icc (0:ℝ) 1, φ x = C * Real.sin (n * π * x) := by
  obtain ⟨d1, d2⟩ := h
  rcases le_or_gt 0 m with hm | hm
  · exfalso
    have mono : MonotoneOn (fun x => φ x * φ' x) (Icc 0 1) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
        (f' := fun x => φ' x * φ' x + φ x * φ'' x)
        (fun x hx => ((d1 x hx).mul (d2 x hx)).continuousWithinAt)
        (fun x hx => ((d1 x (interior_subset hx)).mul (d2 x (interior_subset hx))).mono interior_subset)
        (fun x hx => ?_)
      rw [law x (interior_subset hx)]
      nlinarith [mul_self_nonneg (φ' x), mul_nonneg hm (mul_self_nonneg (φ x))]
    have z : ∀ x ∈ Icc (0:ℝ) 1, φ x * φ' x = 0 := by
      intro x hx
      have a := mono (left_mem_Icc.mpr zero_le_one) hx hx.1
      have b := mono hx (right_mem_Icc.mpr zero_le_one) hx.2
      simp only [h0, h1, zero_mul] at a b
      exact le_antisymm b a
    have c := const_of (f := fun x => φ x * φ x) (fun x hx => by
      refine ((d1 x hx).mul (d1 x hx)).congr_deriv ?_
      linarith [z x hx, mul_comm (φ x) (φ' x)])
    obtain ⟨x, hx, hn⟩ := ne
    have := c x hx
    simp only [h0, mul_zero] at this
    exact hn (mul_self_eq_zero.mp this)
  · set k := √(-m) with hk
    have k0 : 0 < k := Real.sqrt_pos.mpr (by linarith)
    have k2 : k ^ 2 = -m := Real.sq_sqrt (by linarith)
    have ds (x : ℝ) : HasDerivWithinAt (fun x => Real.sin (k * x)) (k * Real.cos (k * x)) (Icc 0 1) x := by
      have := ((hasDerivAt_id x).const_mul k).sin
      simp only [id, mul_one] at this
      exact (this.congr_deriv (mul_comm _ _)).hasDerivWithinAt
    have dc (x : ℝ) : HasDerivWithinAt (fun x => Real.cos (k * x)) (-(k * Real.sin (k * x))) (Icc 0 1) x := by
      have := ((hasDerivAt_id x).const_mul k).cos
      simp only [id, mul_one] at this
      exact (this.congr_deriv (by ring)).hasDerivWithinAt
    have A := const_of (f := fun x => k * φ x * Real.cos (k * x) - φ' x * Real.sin (k * x)) (fun x hx => by
      refine ((((d1 x hx).const_mul k).mul (dc x)).sub ((d2 x hx).mul (ds x))).congr_deriv ?_
      rw [law x hx]; linear_combination (-(φ x * Real.sin (k * x))) * k2)
    have B := const_of (f := fun x => k * φ x * Real.sin (k * x) + φ' x * Real.cos (k * x)) (fun x hx => by
      refine ((((d1 x hx).const_mul k).mul (ds x)).add ((d2 x hx).mul (dc x))).congr_deriv ?_
      rw [law x hx]; linear_combination (φ x * Real.cos (k * x)) * k2)
    simp only [h0, mul_zero, Real.sin_zero, Real.cos_zero, sub_zero, zero_add, mul_one] at A B
    have sol : ∀ x ∈ Icc (0:ℝ) 1, φ x = φ' 0 / k * Real.sin (k * x) := by
      intro x hx
      rw [div_mul_eq_mul_div, eq_div_iff k0.ne']
      have e := Real.sin_sq_add_cos_sq (k * x)
      linear_combination (Real.cos (k*x)) * A x hx + (Real.sin (k*x)) * B x hx - k * φ x * e
    have C0 : φ' 0 / k ≠ 0 := by
      intro h
      obtain ⟨x, hx, hn⟩ := ne
      exact hn (by rw [sol x hx, h, zero_mul])
    have s1 : Real.sin k = 0 := by
      have := sol 1 (right_mem_Icc.mpr zero_le_one)
      rw [h1, mul_one] at this
      exact (mul_eq_zero.mp this.symm).resolve_left C0
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp s1
    have n0 : 0 < n := by
      have : (0:ℝ) < n := pos_of_mul_pos_left (hn ▸ k0) Real.pi_pos.le
      exact_mod_cast this
    lift n to ℕ using n0.le
    refine ⟨n, by exact_mod_cast n0, ?_, _, C0, fun x hx => ?_⟩
    · have : (n:ℝ) * π = k := by exact_mod_cast hn
      rw [this, k2, neg_neg]
    · have : (n:ℝ) * π = k := by exact_mod_cast hn
      rw [this, sol x hx]

/-- "with `n` arches": on the string the wave rests exactly at the points `k/n`. -/
theorem arches {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    Real.sin (n * π * x) = 0 ↔ ∃ k ≤ n, x = (k:ℝ) / n := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  rw [Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    have e : (k:ℝ) = n * x := by
      apply mul_right_cancel₀ Real.pi_ne_zero; rw [hk]; ring
    have k0 : 0 ≤ k := by
      have : (0:ℝ) ≤ k := by rw [e]; exact mul_nonneg n0.le hx.1
      exact_mod_cast this
    lift k to ℕ using k0
    have e : (k:ℝ) = n * x := by exact_mod_cast e
    refine ⟨k, ?_, by rw [e]; field_simp⟩
    have : (k:ℝ) ≤ n := by rw [e]; nlinarith [hx.2]
    exact_mod_cast this
  · rintro ⟨k, -, rfl⟩
    exact ⟨k, by push_cast; field_simp⟩

/-- The law of the string with the speed `c`: at each moment and each place the acceleration is `c²`
times the curvature, and the two ends are fixed. The numbers `v`, `s`, `a`, `b` are the speed, the
slope, the acceleration and the curvature. -/
def Moves (c : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∃ v s a b : ℝ → ℝ → ℝ,
    (∀ x t, HasDerivAt (fun t => u x t) (v x t) t) ∧ (∀ x t, HasDerivAt (fun t => v x t) (a x t) t) ∧
    (∀ x t, HasDerivAt (fun x => u x t) (s x t) x) ∧ (∀ x t, HasDerivAt (fun x => s x t) (b x t) x) ∧
    ∀ x t, a x t = c ^ 2 * b x t) ∧
  ∀ t, u 0 t = 0 ∧ u 1 t = 0

/-- The wave `sin nπx` swinging up and down. At the time `0` it is let go from rest. -/
theorem swings (c : ℝ) (n : ℕ) : Moves c (fun x t => Real.sin (n * π * x) * Real.cos (n * π * c * t)) ∧
    (∀ x, Real.sin (n * π * x) * Real.cos (n * π * c * 0) = Real.sin (n * π * x)) ∧
    ∀ x, HasDerivAt (fun t => Real.sin (n * π * x) * Real.cos (n * π * c * t)) 0 0 := by
  have ds (k x : ℝ) : HasDerivAt (fun x => Real.sin (k * x)) (k * Real.cos (k * x)) x := by
    have := ((hasDerivAt_id x).const_mul k).sin
    simp only [id, mul_one] at this
    exact this.congr_deriv (mul_comm _ _)
  have dc (k x : ℝ) : HasDerivAt (fun x => Real.cos (k * x)) (-(k * Real.sin (k * x))) x := by
    have := ((hasDerivAt_id x).const_mul k).cos
    simp only [id, mul_one] at this
    exact this.congr_deriv (by ring)
  refine ⟨⟨⟨fun x t => Real.sin (n*π*x) * (-(n*π*c * Real.sin (n*π*c*t))),
    fun x t => n*π * Real.cos (n*π*x) * Real.cos (n*π*c*t),
    fun x t => Real.sin (n*π*x) * (-(n*π*c * (n*π*c * Real.cos (n*π*c*t)))),
    fun x t => n*π * (-(n*π * Real.sin (n*π*x))) * Real.cos (n*π*c*t),
    fun x t => (dc _ t).const_mul _, fun x t => (((ds _ t).const_mul _).neg).const_mul _,
    fun x t => (ds _ x).mul_const _, fun x t => ((dc _ x).const_mul _).mul_const _,
    fun x t => by ring⟩, fun t => ⟨by simp, ?_⟩⟩, fun x => by simp, fun x => ?_⟩
  · have := Real.sin_nat_mul_pi n
    simp [this]
  · simpa using (dc (n*π*c) 0).const_mul (Real.sin (n*π*x))

/-- "The law is linear": a sum of two motions, each with a factor, is a motion. -/
theorem linear {c : ℝ} {u w : ℝ → ℝ → ℝ} (hu : Moves c u) (hw : Moves c w) (p q : ℝ) :
    Moves c (fun x t => p * u x t + q * w x t) := by
  obtain ⟨⟨v, s, a, b, h1, h2, h3, h4, h5⟩, e⟩ := hu
  obtain ⟨⟨v', s', a', b', h1', h2', h3', h4', h5'⟩, e'⟩ := hw
  refine ⟨⟨fun x t => p * v x t + q * v' x t, fun x t => p * s x t + q * s' x t,
    fun x t => p * a x t + q * a' x t, fun x t => p * b x t + q * b' x t,
    fun x t => ((h1 x t).const_mul p).add ((h1' x t).const_mul q),
    fun x t => ((h2 x t).const_mul p).add ((h2' x t).const_mul q),
    fun x t => ((h3 x t).const_mul p).add ((h3' x t).const_mul q),
    fun x t => ((h4 x t).const_mul p).add ((h4' x t).const_mul q),
    fun x t => by simp only [h5, h5']; ring⟩, fun t => ?_⟩
  simp [e t, e' t]

/-- {string} "Between two fixed ends these are the waves `sin nπx`, with `n` arches. The law is linear,
so a sum of such waves moves as each would move alone." A shape whose curvature is a multiple of
itself, and that rests at both ends, is a multiple of one of the waves; the wave with the number `n`
rests exactly at `0, 1/n, …, 1`; let go from rest it keeps its form and swings; and a finite sum of
waves moves as the sum of the single motions. -/
theorem string (c : ℝ) :
    (∀ (φ φ' φ'' : ℝ → ℝ) (m : ℝ), Shape φ φ' φ'' → (∀ x ∈ Icc (0:ℝ) 1, φ'' x = m * φ x) →
      φ 0 = 0 → φ 1 = 0 → (∃ x ∈ Icc (0:ℝ) 1, φ x ≠ 0) →
      ∃ n : ℕ, 1 ≤ n ∧ m = -(n * π) ^ 2 ∧
        ∃ C ≠ 0, ∀ x ∈ Icc (0:ℝ) 1, φ x = C * Real.sin (n * π * x)) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ x ∈ Icc (0:ℝ) 1,
      (Real.sin (n * π * x) = 0 ↔ ∃ k ≤ n, x = (k:ℝ) / n)) ∧
    ∀ (s : Finset ℕ) (C : ℕ → ℝ),
      Moves c (fun x t => ∑ n ∈ s, C n * (Real.sin (n * π * x) * Real.cos (n * π * c * t))) ∧
      (∀ x, ∑ n ∈ s, C n * (Real.sin (n * π * x) * Real.cos (n * π * c * 0)) =
        ∑ n ∈ s, C n * Real.sin (n * π * x)) ∧
      ∀ x, HasDerivAt (fun t => ∑ n ∈ s, C n * (Real.sin (n * π * x) * Real.cos (n * π * c * t))) 0 0 := by
  refine ⟨fun φ φ' φ'' m h l h0 h1 ne => shapes h l h0 h1 ne, fun n hn x hx => arches hn hx,
    fun s C => ⟨?_, fun x => by simp, fun x => ?_⟩⟩
  · induction s using Finset.induction_on with
    | empty => exact ⟨⟨0, 0, 0, 0, fun x t => by simpa using hasDerivAt_const t (0:ℝ),
        fun x t => by simpa using hasDerivAt_const t (0:ℝ),
        fun x t => by simpa using hasDerivAt_const x (0:ℝ),
        fun x t => by simpa using hasDerivAt_const x (0:ℝ), fun x t => by simp⟩, fun t => by simp⟩
    | insert i s hi ih =>
      have := linear (swings c i).1 ih (C i) 1
      simpa only [Finset.sum_insert hi, one_mul] using this
  · simpa using HasDerivAt.fun_sum fun n (_ : n ∈ s) => ((swings c n).2.2 x).const_mul (C n)

open Arche.Lessons.FourierPointwise
open Arche.Lessons.FourierPointwise.Shared (wave Per)

/-- How much of the wave `n` is in `f`: the number `c_n = 2 ∫₀¹ f(x) sin nπx dx`. -/
def share (f : ℝ → ℝ) (n : ℕ) : ℝ := 2 * ∫ x in (0:ℝ)..1, f x * Real.sin (n * π * x)

/-- The sum of the first `N` waves of `f`. -/
def partialSum (f : ℝ → ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, share f n * Real.sin (n * π * x)

/-! ### The string continued to the whole line -/

/-- On the first half of the period stands `f`, drawn twice as fast, on the second half its mirror image with the factor `s`. -/
def ext (s : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  if Int.fract y ≤ 1/2 then f (2 * Int.fract y) else s * f (2 - 2 * Int.fract y)

lemma ext_per (s : ℝ) (f : ℝ → ℝ) : Function.Periodic (ext s f) 1 := fun x => by simp [ext]

lemma ext_left {s : ℝ} {f : ℝ → ℝ} {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1/2) : ext s f y = f (2 * y) := by
  have e : Int.fract y = y := Int.fract_eq_self.mpr ⟨h0, by linarith⟩
  simp only [ext, e, h1, ite_true]

lemma ext_right {s : ℝ} {f : ℝ → ℝ} {y : ℝ} (h0 : 1/2 < y) (h1 : y < 1) :
    ext s f y = s * f (2 - 2 * y) := by
  have e : Int.fract y = y := Int.fract_eq_self.mpr ⟨by linarith, h1⟩
  simp only [ext, e, not_le.mpr h0, ite_false]

lemma ii_left {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) :
    IntervalIntegrable (fun y => f (2 * y)) volume 0 (1/2) := by
  simpa using hf.comp_mul_left (c := 2)

lemma ii_right {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) :
    IntervalIntegrable (fun y => f (2 - 2 * y)) volume (1/2) 1 := by
  have h : IntervalIntegrable (fun y => f (2 - y)) volume 1 2 := by
    have := (hf.comp_sub_left 2).symm
    norm_num at this
    exact this
  have := h.comp_mul_left (c := 2)
  norm_num at this
  exact this

lemma cong_left {g : ℝ → ℝ} {s : ℝ} {f : ℝ → ℝ} (h : ∀ y, 0 ≤ y → y ≤ 1/2 → ext s f y = g y) :
    EqOn g (ext s f) (uIoc 0 (1/2)) := fun y hy => by
  rw [uIoc_of_le (by norm_num)] at hy; exact (h y hy.1.le hy.2).symm

lemma ext_int {s : ℝ} {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) :
    IntervalIntegrable (ext s f) volume 0 (1/2) ∧ IntervalIntegrable (ext s f) volume (1/2) 1 := by
  constructor
  · refine (ii_left hf).congr ?_
    exact cong_left fun y h0 h1 => ext_left h0 h1
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
    have := ((ii_right hf).const_mul s)
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)] at this
    exact this.congr_fun (fun y hy => (ext_right hy.1 hy.2).symm) measurableSet_Ioo

lemma split {s : ℝ} {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) {k : ℝ → ℂ} (hk : Continuous k) :
    (∫ y in (0:ℝ)..1, (ext s f y : ℂ) * k y) =
      1/2 * ∫ x in (0:ℝ)..1, (f x : ℂ) * (k (x/2) + s * k (1 - x/2)) := by
  have i (a b : ℝ) (h : IntervalIntegrable (ext s f) volume a b) :
      IntervalIntegrable (fun y => (ext s f y : ℂ) * k y) volume a b :=
    (show IntervalIntegrable (fun y => (ext s f y : ℂ)) volume a b from ⟨h.1.ofReal, h.2.ofReal⟩).mul_continuousOn hk.continuousOn
  have f1 : IntervalIntegrable (fun y => (f y : ℂ)) volume 0 1 := ⟨hf.1.ofReal, hf.2.ofReal⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (i _ _ (ext_int hf).1) (i _ _ (ext_int hf).2)]
  have l : (∫ y in (0:ℝ)..(1/2), (ext s f y : ℂ) * k y) = 1/2 * ∫ x in (0:ℝ)..1, (f x : ℂ) * k (x/2) := by
    have := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1/2) (c := 2)
      (fun x => (f x : ℂ) * k (x/2)) (by norm_num)
    rw [mul_zero, show (2:ℝ) * (1/2) = 1 by norm_num, Complex.real_smul] at this
    push_cast at this
    rw [show (1/2:ℂ) = 2⁻¹ by norm_num, ← this]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le (by norm_num)] at hy
    simp only [ext_left hy.1 hy.2]
    congr 2; ring
  have r : (∫ y in (1/2:ℝ)..1, (ext s f y : ℂ) * k y) = 1/2 * ∫ x in (0:ℝ)..1, (f x : ℂ) * (s * k (1 - x/2)) := by
    have := intervalIntegral.integral_comp_sub_mul (a := 1/2) (b := 1) (c := 2)
      (fun x => (f x : ℂ) * (s * k (1 - x/2))) (by norm_num) 2
    rw [mul_one, sub_self, show (2:ℝ) - 2 * (1/2) = 1 by norm_num, Complex.real_smul] at this
    push_cast at this
    rw [show (1/2:ℂ) = 2⁻¹ by norm_num, ← this]
    refine intervalIntegral.integral_congr_Ioo_of_le (by norm_num) fun y hy => ?_
    simp only [ext_right hy.1 hy.2]
    rw [show 1 - (2 - 2*y)/2 = y by ring]; push_cast; ring
  rw [l, r, ← mul_add, ← intervalIntegral.integral_add
    (f1.mul_continuousOn (by fun_prop)) (f1.mul_continuousOn (by fun_prop))]
  simp only [mul_add]

/-- The function on the circle that belongs to the string. -/
def G (f : ℝ → ℝ) (y : ℝ) : ℂ := ext (-1) f y

lemma G_per {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) : Per (G f) := by
  refine ⟨fun x => by simp only [G, ext_per (-1) f x], ?_⟩
  have := (ext_int (s := -1) hf).1.trans (ext_int hf).2
  exact ⟨this.1.ofReal, this.2.ofReal⟩

lemma G_coeff {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) (n : ℤ) :
    Shared.coeff (G f) n = -Complex.I * ((∫ x in (0:ℝ)..1, f x * Real.sin (n * π * x) : ℝ) : ℂ) := by
  unfold Shared.coeff G
  rw [split hf (Shared.wave_cont _), ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  have e : wave (-n) (1 - x/2) = wave n (x/2) := by
    have := Shared.wave_per (-n) (-(x/2))
    rw [show -(x/2) + 1 = 1 - x/2 by ring, Shared.wave_neg, neg_neg] at this
    exact this
  simp only [e, Shared.wave_trig]
  push_cast
  rw [show (2 * π * -(n:ℂ) * (x/2) : ℂ) = -(n*π*x) by ring, show (2 * π * (n:ℂ) * (x/2) : ℂ) = n*π*x by ring,
    Complex.cos_neg, Complex.sin_neg]
  ring

lemma G_nat {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) (n : ℕ) :
    Shared.coeff (G f) n = -Complex.I / 2 * share f n ∧
    Shared.coeff (G f) (-n) = Complex.I / 2 * share f n := by
  constructor
  · rw [G_coeff hf, share]; push_cast; ring
  · rw [G_coeff hf, share]
    have : (∫ x in (0:ℝ)..1, f x * Real.sin (((-(n:ℤ) : ℤ) : ℝ) * π * x)) =
        -∫ x in (0:ℝ)..1, f x * Real.sin (n * π * x) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [Int.cast_neg, Int.cast_natCast]
      rw [show -(n:ℝ) * π * x = -(n*π*x) by ring, Real.sin_neg]; ring
    rw [this]; push_cast; ring

lemma share_zero (f : ℝ → ℝ) : share f 0 = 0 := by simp [share]

lemma G_sum {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) (N : ℕ) (x : ℝ) :
    Shared.S (G f) N (x/2) = partialSum f N x := by
  unfold Shared.S
  rw [Shared.pair, partialSum, Shared.sum_shift]
  have z := (G_nat hf 0).1
  rw [share_zero] at z
  simp only [Nat.cast_zero, Complex.ofReal_zero, mul_zero] at z
  rw [z, zero_mul, zero_add]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := G_nat hf (k+1)
  push_cast at h
  rw [h.1, h.2, Shared.wave_trig, Shared.wave_trig]
  push_cast
  rw [show (2 * π * -((k:ℂ)+1) * (x/2) : ℂ) = -((k+1)*π*x) by ring,
    show (2 * π * ((k:ℂ)+1) * (x/2) : ℂ) = (k+1)*π*x by ring, Complex.cos_neg, Complex.sin_neg]
  linear_combination (-(share f (k+1) : ℂ) * Complex.sin ((k+1)*π*x)) * Complex.I_sq

lemma G_half (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : G f (x/2) = f x := by
  rw [G, ext_left (by linarith [hx.1]) (by linarith [hx.2])]; congr 2; ring

/-! ### Pythagoras -/

theorem pythagoras {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Ioc 0 1))) :
    HasSum (fun n : ℕ => share f (n+1) ^ 2) (2 * ∫ x in (0:ℝ)..1, f x ^ 2) := by
  have hi : IntervalIntegrable f volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact hf.integrable one_le_two
  have hs : IntervalIntegrable (fun x => f x ^ 2) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact hf.integrable_sq
  have sq (y : ℝ) : ‖G f y‖ ^ 2 = ext 1 (fun x => f x ^ 2) y := by
    rw [G, Complex.norm_real, Real.norm_eq_abs, sq_abs]; unfold ext; split_ifs <;> ring
  have m : MemLp (G f) 2 (volume.restrict (Ioc 0 1)) := by
    rw [memLp_two_iff_integrable_sq_norm]
    · simp only [sq]
      exact ((ext_int hs).1.trans (ext_int hs).2).1
    · exact (G_per hi).integrable.1.aestronglyMeasurable
  have h := AddCircle.hasSum_sq_fourierCoeffOn (zero_lt_one' ℝ) m
  have c (n : ℤ) : AddCircle.fourierCoeffOn (zero_lt_one' ℝ) (G f) n = Shared.coeff (G f) n := by
    rw [AddCircle.fourierCoeffOn_eq_integral, Shared.coeff]
    simp only [sub_zero, div_one, one_smul, smul_eq_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [AddCircle.fourier_coe_apply, Shared.wave]
    rw [mul_comm]; congr 2; push_cast; ring
  have v : (∫ x in (0:ℝ)..1, ‖G f x‖ ^ 2) = ∫ x in (0:ℝ)..1, f x ^ 2 := by
    simp only [sq]
    have := split (s := 1) hs (k := fun _ => 1) continuous_const
    simp only [mul_one, Complex.ofReal_one] at this
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal] at this
    apply Complex.ofReal_injective
    rw [this]; ring
  simp only [c, v, sub_zero, inv_one, one_smul] at h
  have h2 := h.nat_add_neg
  have n1 (n : ℕ) : ‖Shared.coeff (G f) n‖^2 + ‖Shared.coeff (G f) (-n)‖^2 = share f n ^ 2 / 2 := by
    rw [(G_nat hi n).1, (G_nat hi n).2]
    simp only [norm_mul, norm_div, norm_neg, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have z : ‖Shared.coeff (G f) 0‖^2 = 0 := by
    have := (G_nat hi 0).1
    rw [share_zero] at this
    simp only [Nat.cast_zero, Complex.ofReal_zero, mul_zero] at this
    simp [this]
  simp only [n1, z, add_zero] at h2
  have h3 := h2.mul_left 2
  rw [← hasSum_nat_add_iff' 1] at h3
  convert h3 using 1
  · funext n; ring
  · simp [share_zero]

/-! ### Right angles -/

lemma sin_int (k : ℤ) : (∫ x in (0:ℝ)..1, Real.cos (k * π * x)) = if k = 0 then 1 else 0 := by
  split_ifs with h
  · simp [h]
  · have : (k:ℝ) * π ≠ 0 := mul_ne_zero (by exact_mod_cast h) Real.pi_ne_zero
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) this, integral_cos]
    simp [Real.sin_int_mul_pi]

/-- "Two different waves, multiplied, have area 0 from end to end, and a wave multiplied by itself
has area 1/2." -/
theorem right_angles {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (∫ x in (0:ℝ)..1, Real.sin (m * π * x) * Real.sin (n * π * x)) = if m = n then 1/2 else 0 := by
  have e (x : ℝ) : Real.sin (m * π * x) * Real.sin (n * π * x) =
      1/2 * (Real.cos (((m - n : ℤ) : ℝ) * π * x) - Real.cos (((m + n : ℤ) : ℝ) * π * x)) := by
    push_cast
    rw [show ((m:ℝ)-n)*π*x = m*π*x - n*π*x by ring, show ((m:ℝ)+n)*π*x = m*π*x + n*π*x by ring,
      Real.cos_sub, Real.cos_add]; ring
  simp only [e]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    sin_int, sin_int]
  have : ¬ ((m:ℤ) + n = 0) := by omega
  by_cases h : m = n
  · simp [h, show ¬ ((n:ℤ) + n = 0) by omega]
  · simp [h, this, show ¬ ((m:ℤ) - n = 0) by omega]

/-- The sum of the waves with summable shares. -/
def total (c : ℕ → ℝ) (x : ℝ) : ℝ := ∑' n : ℕ, c n * Real.sin ((n+1 : ℕ) * π * x)

lemma total_bound (c : ℕ → ℝ) (n : ℕ) (x : ℝ) : ‖c n * Real.sin ((n+1 : ℕ) * π * x)‖ ≤ |c n| := by
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

lemma total_cont {c : ℕ → ℝ} (hc : Summable fun n => |c n|) : Continuous (total c) :=
  continuous_tsum (fun n => by fun_prop) hc (total_bound c)

lemma total_share {c : ℕ → ℝ} (hc : Summable fun n => |c n|) (m : ℕ) : share (total c) (m+1) = c m := by
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence (a := 0) (b := 1) (μ := volume)
    (F := fun (n : ℕ) x => c n * Real.sin ((n+1 : ℕ) * π * x) * Real.sin ((m+1 : ℕ) * π * x))
    (f := fun x => total c x * Real.sin ((m+1 : ℕ) * π * x)) (fun n _ => |c n|)
    (fun n => (by fun_prop : Continuous _).aestronglyMeasurable)
    (fun n => Eventually.of_forall fun x _ => by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one _)).trans (total_bound c n x))
    (Eventually.of_forall fun x _ => hc) intervalIntegrable_const
    (Eventually.of_forall fun x _ =>
      (Summable.of_norm_bounded hc fun n => total_bound c n x).hasSum.mul_right _)
  have e (n : ℕ) : (∫ x in (0:ℝ)..1, c n * Real.sin ((n+1 : ℕ) * π * x) * Real.sin ((m+1 : ℕ) * π * x)) =
      if n = m then c m / 2 else 0 := by
    simp only [mul_assoc (c n)]
    rw [intervalIntegral.integral_const_mul, right_angles (by omega) (by omega)]
    by_cases h : n = m
    · simp [h, div_eq_mul_inv]
    · simp [h]
  simp only [e] at h
  have := h.unique (hasSum_ite_eq m (c m / 2))
  rw [share, this]; ring

/-- Continuous functions on the string with the same shares are equal. -/
lemma same {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (h : ∀ n : ℕ, share f (n+1) = share g (n+1)) : ∀ x ∈ Icc (0:ℝ) 1, f x = g x := by
  have hd := hf.sub hg
  have ii {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 1)) : IntervalIntegrable u volume 0 1 :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le zero_le_one])
  have m : MemLp (f - g) 2 (volume.restrict (Ioc 0 1)) := by
    rw [memLp_two_iff_integrable_sq ((ii hd).1.aestronglyMeasurable)]
    exact (ii (hd.pow 2)).1
  have p := pythagoras m
  have z (n : ℕ) : share (f - g) (n+1) = 0 := by
    have := h n
    unfold share at this ⊢
    simp only [Pi.sub_apply, sub_mul]
    rw [intervalIntegral.integral_sub ((ii hf).mul_continuousOn (by fun_prop))
      ((ii hg).mul_continuousOn (by fun_prop))]
    linarith
  simp only [z, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at p
  have v := p.unique hasSum_zero
  intro x hx
  by_contra hn
  have : 0 < ∫ x in (0:ℝ)..1, (f - g) x ^ 2 :=
    intervalIntegral.integral_pos zero_lt_one (hd.pow 2) (fun _ _ => sq_nonneg _)
      ⟨x, hx, by have : (f - g) x ≠ 0 := sub_ne_zero.mpr hn
                 positivity⟩
  linarith

/-- {parseval} The waves stand at right angles; if `f` is a sum of waves whose shares have a finite
sum, the shares are the areas `2 ∫ f(x) sin nπx dx`; and "Pythagoras then holds with infinitely many
sides: `∑ c_n² = 2 ∫ f²`", for every `f` whose square has an area. -/
theorem parseval :
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      (∫ x in (0:ℝ)..1, Real.sin (m * π * x) * Real.sin (n * π * x)) = if m = n then 1/2 else 0) ∧
    (∀ (f : ℝ → ℝ) (c : ℕ → ℝ), Summable (fun n => |c n|) →
      (∀ x ∈ Icc (0:ℝ) 1, HasSum (fun n : ℕ => c (n+1) * Real.sin ((n+1 : ℕ) * π * x)) (f x)) →
      ∀ n : ℕ, 1 ≤ n → c n = 2 * ∫ x in (0:ℝ)..1, f x * Real.sin (n * π * x)) ∧
    ∀ f : ℝ → ℝ, MemLp f 2 (volume.restrict (Ioc 0 1)) →
      HasSum (fun n : ℕ => (2 * ∫ x in (0:ℝ)..1, f x * Real.sin ((n+1 : ℕ) * π * x)) ^ 2)
        (2 * ∫ x in (0:ℝ)..1, f x ^ 2) := by
  refine ⟨fun m n => right_angles, fun f c hc hf n hn => ?_, fun f hf => pythagoras hf⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hc' := (summable_nat_add_iff 1).mpr hc
  rw [← total_share hc' m, share]
  congr 1
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le zero_le_one] at hx
  simp only [total, (hf x hx).tsum_eq]

/-- {uniform} "If `f` is continuous and the shares `|c_n|` have a finite sum, the sums come close to
`f` everywhere at once." -/
theorem uniform {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (hs : Summable fun n => |share f n|) :
    TendstoUniformlyOn (partialSum f) f atTop (Icc 0 1) := by
  have hc := (summable_nat_add_iff 1).mpr hs
  have t := tendstoUniformlyOn_tsum_nat hc (s := Icc (0:ℝ) 1) (fun n x _ => total_bound (fun n => share f (n+1)) n x)
  have eq : ∀ x ∈ Icc (0:ℝ) 1, f x = total (fun n => share f (n+1)) x :=
    same hf (total_cont hc).continuousOn fun n => (total_share hc n).symm
  refine (t.congr (Eventually.of_forall fun N x _ => ?_)).congr_right fun x hx => (eq x hx).symm
  simp only [partialSum, Shared.sum_shift]


/-! ### The plucked string -/

/-- The string pulled to the height `h` at the place `a`: two straight pieces. -/
def plucked (h a x : ℝ) : ℝ := if x ≤ a then h * x / a else h * (1 - x) / (1 - a)

lemma plucked_cont {h a : ℝ} (h0 : 0 < a) (h1 : a < 1) : Continuous (plucked h a) := by
  unfold plucked
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun x hx => ?_
  have : (1:ℝ) - a ≠ 0 := by linarith
  rw [hx]; field_simp

lemma line (p q k u v : ℝ) (hk : k ≠ 0) : (∫ x in u..v, (p + q * x) * Real.sin (k * x)) =
    (-(p + q * v) * Real.cos (k * v) / k + q * Real.sin (k * v) / k^2) -
    (-(p + q * u) * Real.cos (k * u) / k + q * Real.sin (k * u) / k^2) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => -(p + q * x) * Real.cos (k * x) / k + q * Real.sin (k * x) / k^2) (fun x _ => ?_)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have l : HasDerivAt (fun x => k * x) k x := by simpa using (hasDerivAt_id x).const_mul k
  have m : HasDerivAt (fun x => -(p + q * x)) (-q) x := 
    ((((hasDerivAt_id x).const_mul q).const_add p).neg).congr_deriv (by simp)
  refine (((m.mul l.cos).div_const k).add ((l.sin.const_mul q).div_const (k^2))).congr_deriv ?_
  field_simp
  ring

theorem plucked_share {h a : ℝ} (h0 : 0 < a) (h1 : a < 1) {n : ℕ} (hn : 1 ≤ n) :
    share (plucked h a) n = 2 * h / (π^2 * a * (1 - a)) * (Real.sin (n * π * a) / n^2) := by
  have k0 : (n:ℝ) * π ≠ 0 := mul_ne_zero (by exact_mod_cast (by omega : n ≠ 0)) Real.pi_ne_zero
  have b0 : (1:ℝ) - a ≠ 0 := by linarith
  have c : Continuous fun x => plucked h a x * Real.sin (n * π * x) := (plucked_cont h0 h1).mul (by fun_prop)
  rw [share, ← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable 0 a) (c.intervalIntegrable a 1)]
  have e1 : (∫ x in (0:ℝ)..a, plucked h a x * Real.sin (n * π * x)) =
      ∫ x in (0:ℝ)..a, (0 + h / a * x) * Real.sin (n * π * x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le h0.le] at hx
    simp only [plucked, hx.2, ite_true]; ring
  have e2 : (∫ x in a..1, plucked h a x * Real.sin (n * π * x)) =
      ∫ x in a..1, (h / (1-a) + -(h / (1-a)) * x) * Real.sin (n * π * x) := by
    refine intervalIntegral.integral_congr_Ioo_of_le h1.le fun x hx => ?_
    simp only [plucked, not_le.mpr hx.1, ite_false]; ring
  have s1 : Real.sin (n * π * 1) = 0 := by rw [mul_one]; exact Real.sin_nat_mul_pi n
  rw [e1, e2, line _ _ _ _ _ k0, line _ _ _ _ _ k0, s1]
  have : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have := Real.pi_ne_zero
  have := h0.ne'
  simp only [mul_zero, Real.sin_zero]
  field_simp
  ring

/-- {pluck} "For a string pulled to the height `h` at the place `a` the integral gives
`c_n = 2h/(π²a(1-a)) · sin nπa / n²`." With it: "Pull at a fifth of the length, and `c₅ = 0`"; and
"as for the plucked string", the shares have a finite sum and the sums come close to the shape
everywhere at once. -/
theorem pluck (h : ℝ) {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    (plucked h a 0 = 0 ∧ plucked h a a = h ∧ plucked h a 1 = 0) ∧
    (∀ n : ℕ, 1 ≤ n → 2 * (∫ x in (0:ℝ)..1, plucked h a x * Real.sin (n * π * x)) =
      2 * h / (π^2 * a * (1 - a)) * (Real.sin (n * π * a) / n^2)) ∧
    share (plucked h (1/5)) 5 = 0 ∧
    Summable (fun n => |share (plucked h a) n|) ∧
    TendstoUniformlyOn (partialSum (plucked h a)) (plucked h a) atTop (Icc 0 1) := by
  have s : Summable (fun n => |share (plucked h a) n|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_)
      ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left |2 * h / (π^2 * a * (1 - a))|)
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [share_zero]
    · rw [plucked_share h0 h1 hn, abs_mul, abs_div (Real.sin _), abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)^2)]
      gcongr
      exact Real.abs_sin_le_one _
  refine ⟨⟨by simp [plucked, h0.le], by simp [plucked, h0.ne'], by simp [plucked, h1]⟩,
    fun n hn => plucked_share h0 h1 hn, ?_, s, uniform (plucked_cont h0 h1).continuousOn s⟩
  rw [plucked_share (by norm_num) (by norm_num) (by norm_num)]
  rw [show ((5:ℕ):ℝ) * π * (1/5) = π by push_cast; ring, Real.sin_pi]; simp

/-! ### The average of the sums -/

/-- The average of the first `N` sums. The first of them is the empty sum. -/
def average (f : ℝ → ℝ) (N : ℕ) (x : ℝ) : ℝ := (∑ k ∈ Finset.range N, partialSum f k x) / N

lemma G_average {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) (N : ℕ) (x : ℝ) :
    Shared.sigma (G f) N (x/2) = average f N x := by
  unfold Shared.sigma average
  simp only [G_sum hf]
  push_cast; rfl

/-- The shape continued to the whole line: `-f(-x)` on the other side of an end, and then with the period 2. -/
def odd (f : ℝ → ℝ) (x : ℝ) : ℝ := ext (-1) f (x/2)

/-- The weight at the distance `t`. -/
def weight (N : ℕ) (t : ℝ) : ℝ := FejerLebesgue.F N (t/2)

lemma F_mass {N : ℕ} (hN : 0 < N) : (∫ t in (0:ℝ)..(1/2), FejerLebesgue.F N t) = 1/2 := by
  have i (k : ℕ) (_ : k ∈ Finset.range N) : IntervalIntegrable (Shared.D k) volume 0 (1/2) :=
    (Shared.D_cont k).intervalIntegrable _ _
  have n0 : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [FejerLebesgue.F, ← FejerLebesgue.square]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_finsetSum i]
  simp only [Kernel.D_half, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

lemma weight_mass {N : ℕ} (hN : 0 < N) : (∫ t in (0:ℝ)..1, weight N t) = 1 := by
  unfold weight
  rw [intervalIntegral.integral_comp_div _ two_ne_zero, zero_div, F_mass hN]; simp

lemma weight_cont (N : ℕ) : Continuous (weight N) := by unfold weight; fun_prop

lemma averaged {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) {N : ℕ} (hN : 0 < N) (x : ℝ) :
    average f N x = ∫ t in (0:ℝ)..1, (odd f (x+t) + odd f (x-t)) / 2 * weight N t := by
  have h := FejerLebesgue.difference (G_per hf) (x/2) 0 hN
  rw [sub_zero, G_average hf] at h
  have e : (∫ t in (0:ℝ)..(1/2), Shared.phi (G f) (x/2) 0 t * FejerLebesgue.F N t) =
      ((∫ t in (0:ℝ)..1, (odd f (x+t) + odd f (x-t)) / 2 * weight N t : ℝ) : ℂ) := by
    have c := intervalIntegral.integral_comp_div (a := 0) (b := 1) (c := 2)
      (fun t => (Shared.phi (G f) (x/2) 0 t * FejerLebesgue.F N t : ℂ)) two_ne_zero
    rw [zero_div, Complex.real_smul] at c
    rw [← intervalIntegral.integral_ofReal]
    have : (∫ t in (0:ℝ)..(1/2), Shared.phi (G f) (x/2) 0 t * FejerLebesgue.F N t) =
        1/2 * ((2:ℝ):ℂ) * ∫ t in (0:ℝ)..(1/2), Shared.phi (G f) (x/2) 0 t * FejerLebesgue.F N t := by
      push_cast; ring
    rw [this, mul_assoc, ← c, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [Shared.phi, G, odd, weight]
    rw [show x/2 + t/2 = (x+t)/2 by ring, show x/2 - t/2 = (x-t)/2 by ring]
    push_cast; ring
  rw [e] at h
  exact_mod_cast h

lemma odd_le {f : ℝ → ℝ} {C : ℝ} (h : ∀ x ∈ Icc (0:ℝ) 1, |f x| ≤ C) (x : ℝ) : |odd f x| ≤ C := by
  have h0 := Int.fract_nonneg (x/2)
  have h1 := (Int.fract_lt_one (x/2)).le
  unfold odd ext
  split_ifs with hh
  · exact h _ ⟨by linarith, by linarith⟩
  · rw [neg_one_mul, abs_neg]
    push Not at hh
    exact h _ ⟨by linarith, by linarith⟩

lemma no_overshoot {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) {C : ℝ}
    (h : ∀ x ∈ Icc (0:ℝ) 1, |f x| ≤ C) (N : ℕ) (x : ℝ) : |average f N x| ≤ C := by
  have C0 : 0 ≤ C := (abs_nonneg _).trans (h 0 (left_mem_Icc.mpr zero_le_one))
  rcases N.eq_zero_or_pos with rfl | hN
  · simpa [average] using C0
  rw [averaged hf hN, ← Real.norm_eq_abs]
  have b := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (zero_le_one' ℝ)
    (f := fun t => (odd f (x+t) + odd f (x-t)) / 2 * weight N t) (g := fun t => C * weight N t)
    (Eventually.of_forall fun t _ => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ weight N t from FejerLebesgue.F_nonneg _ _)]
      refine mul_le_mul_of_nonneg_right ?_ (FejerLebesgue.F_nonneg _ _)
      have a := abs_le.mp (odd_le h (x+t))
      have b := abs_le.mp (odd_le h (x-t))
      exact abs_le.mpr ⟨by linarith, by linarith⟩)
    (((weight_cont N).const_smul C).intervalIntegrable _ _)
  rwa [intervalIntegral.integral_const_mul, weight_mass hN, mul_one] at b

lemma twice (c : ℤ → ℂ) (N : ℕ) : ∑ k ∈ Finset.range N, ∑ n ∈ Finset.Icc (-(k:ℤ)) k, c n =
    ∑ n ∈ Finset.Icc (-(N:ℤ)) N, ((N - n.natAbs : ℕ) : ℂ) * c n := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, ← Finset.sum_add_distrib]
    have sub : Finset.Icc (-(N:ℤ)) N ⊆ Finset.Icc (-((N+1 : ℕ):ℤ)) (N+1 : ℕ) := by
      intro n; simp only [Finset.mem_Icc]; push_cast; omega
    rw [← Finset.sum_subset sub]
    · refine Finset.sum_congr rfl fun n hn => ?_
      have := Finset.mem_Icc.mp hn
      rw [show N + 1 - n.natAbs = (N - n.natAbs) + 1 by omega]; push_cast; ring
    · intro n h1 h2
      simp only [Finset.mem_Icc] at h1 h2
      rw [show N + 1 - n.natAbs = 0 by omega]; simp

lemma G_cont {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (h0 : f 0 = 0) (h1 : f 1 = 0) :
    Continuous (G f) := by
  set f' : ℝ → ℝ := fun x => f (projIcc 0 1 zero_le_one x)
  have c' : Continuous f' := hf.comp_continuous (by fun_prop) fun x => (projIcc 0 1 zero_le_one x).2
  have e : ∀ x ∈ Icc (0:ℝ) 1, f' x = f x := fun x hx => by simp only [f', projIcc_of_mem zero_le_one hx]
  have low (x : ℝ) (hx : x ≤ 0) : f' x = 0 := by simp only [f', projIcc_of_le_left zero_le_one hx, h0]
  have high (x : ℝ) (hx : 1 ≤ x) : f' x = 0 := by simp only [f', projIcc_of_right_le zero_le_one hx, h1]
  let k : ℝ → ℂ := fun y => ((f' (2*y) - f' (2-2*y) : ℝ) : ℂ)
  have kc : Continuous k := by fun_prop
  have ek : G f = fun x => k (Int.fract x) := by
    funext x
    have a := Int.fract_nonneg x
    have b := (Int.fract_lt_one x).le
    simp only [G, ext, k]
    split_ifs with h
    · rw [high (2 - 2 * Int.fract x) (by linarith), sub_zero, e _ ⟨by linarith, by linarith⟩]
    · push Not at h
      rw [high (2 * Int.fract x) (by linarith), zero_sub, e _ ⟨by linarith, by linarith⟩, neg_one_mul]
  rw [ek]
  exact ContinuousOn.comp_fract'' kc.continuousOn (by simp [k, low 0 le_rfl, high 2 (by norm_num)])

lemma average_uniform {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (h0 : f 0 = 0) (h1 : f 1 = 0) :
    TendstoUniformlyOn (average f) f atTop (Icc 0 1) := by
  have hi : IntervalIntegrable f volume 0 1 :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le zero_le_one])
  have per : Function.Periodic (G f) 1 := (G_per hi).periodic
  let F : C(AddCircle (1:ℝ), ℂ) := ⟨per.lift, continuous_quot_lift _ (G_cont hf h0 h1)⟩
  have hF (x : ℝ) : F (x : AddCircle (1:ℝ)) = G f x := rfl
  have t := Arche.Lessons.FourierSeries.Fejer.fejer F
  rw [ContinuousMap.tendsto_iff_tendstoUniformly, Metric.tendstoUniformly_iff] at t
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε he
  filter_upwards [t ε he] with N hN x hx
  have a := hN ((x/2 : ℝ) : AddCircle (1:ℝ))
  have s : Arche.Lessons.FourierSeries.Fejer.sigma F N ((x/2 : ℝ) : AddCircle (1:ℝ)) = average f N x := by
    rw [← G_average hi, Shared.sigma]
    unfold Shared.S
    rw [twice, Finset.sum_div]
    simp only [Arche.Lessons.FourierSeries.Fejer.sigma, Arche.Lessons.FourierSeries.Bessel.poly,
      sum_apply, smul_apply, smul_eq_mul,
      Arche.Lessons.FourierSeries.Fejer.band, Arche.Lessons.FourierSeries.Fejer.w]
    refine Finset.sum_congr rfl fun n _ => ?_
    have c : Arche.Lessons.FourierSeries.Bessel.a F n = Shared.coeff (G f) n := (Shared.bridge F n).symm
    rw [Shared.wave_fourier, c]; ring
  rw [hF, s, G_half f hx, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] at a
  rwa [dist_eq_norm]

/-- If the count begins with the first wave and not with the empty sum. -/
lemma average_shift (f : ℝ → ℝ) {N : ℕ} (hN : 0 < N) (x : ℝ) :
    (∑ k ∈ Finset.Icc 1 N, partialSum f k x) / N = average f (N+1) x + 1 / N * average f (N+1) x := by
  have n0 : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have n1 : (N:ℝ) + 1 ≠ 0 := by positivity
  rw [average, Finset.sum_range_succ', Shared.sum_shift]
  rw [show partialSum f 0 x = 0 by simp [partialSum], add_zero]
  push_cast
  field_simp

/-- {fejer} "Do not take the last sum, but the average of the first `N` sums." The empty sum counts as
the first here. (1) "This replaces each value of `f` by an average of its neighbours, with weights that
are never negative and gather at the point": the weights have the total 1, and beyond any distance `d`
they are at most `1/(N d²)`. (2) "Such an average cannot shoot over." (3) "For every continuous `f` that
is 0 at both ends it comes close to `f` everywhere at once." (4) The same limit holds if one counts from
the first wave on. -/
theorem fejer :
    (∀ (N : ℕ) (t : ℝ), 0 ≤ weight N t) ∧
    (∀ N : ℕ, 0 < N → (∫ t in (0:ℝ)..1, weight N t) = 1 ∧
      ∀ d t : ℝ, 0 < d → d ≤ t → t ≤ 1 → weight N t ≤ 1 / (N * d^2)) ∧
    (∀ f : ℝ → ℝ, IntervalIntegrable f volume 0 1 → ∀ N : ℕ, 0 < N → ∀ x : ℝ,
      average f N x = ∫ t in (0:ℝ)..1, (odd f (x+t) + odd f (x-t)) / 2 * weight N t) ∧
    (∀ f : ℝ → ℝ, IntervalIntegrable f volume 0 1 → ∀ C : ℝ, (∀ x ∈ Icc (0:ℝ) 1, |f x| ≤ C) →
      ∀ (N : ℕ) (x : ℝ), |average f N x| ≤ C) ∧
    (∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) → f 0 = 0 → f 1 = 0 →
      TendstoUniformlyOn (average f) f atTop (Icc 0 1) ∧
      TendstoUniformlyOn (fun (N : ℕ) x => (∑ k ∈ Finset.Icc 1 N, partialSum f k x) / N) f atTop (Icc 0 1)) := by
  refine ⟨fun N t => FejerLebesgue.F_nonneg _ _, fun N hN => ⟨weight_mass hN, fun d t hd ht h1 => ?_⟩,
    fun f hf N hN x => averaged hf hN x, fun f hf C h N x => no_overshoot hf h N x, fun f hf h0 h1 => ?_⟩
  · have n0 : (0:ℝ) < N := by exact_mod_cast hN
    refine (FejerLebesgue.F_far N (t := t/2) (by linarith) (by linarith)).trans ?_
    rw [show 4 * (N:ℝ) * (t/2)^2 = N * t^2 by ring]
    gcongr
  · have u := average_uniform hf h0 h1
    refine ⟨u, ?_⟩
    have hi : IntervalIntegrable f volume 0 1 :=
      ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le zero_le_one])
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
    simp only [Real.norm_eq_abs] at hC
    rw [Metric.tendstoUniformlyOn_iff] at u ⊢
    intro ε he
    have small : Tendsto (fun N : ℕ => C / (N:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [(tendsto_add_atTop_nat 1).eventually (u (ε/2) (half_pos he)),
      small.eventually (gt_mem_nhds (half_pos he)), eventually_gt_atTop 0] with N h1 h2 h3 x hx
    have a := h1 x hx
    have b := no_overshoot hi hC (N+1) x
    have n0 : (0:ℝ) < N := by exact_mod_cast h3
    have c : |1 / (N:ℝ) * average f (N+1) x| ≤ C / N := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1/(N:ℝ)), div_mul_eq_mul_div, one_mul]
      gcongr
    rw [Real.dist_eq] at a
    rw [average_shift f h3, Real.dist_eq]
    calc _ = |(f x - average f (N+1) x) - 1 / (N:ℝ) * average f (N+1) x| := by ring_nf
      _ ≤ _ := abs_sub _ _
      _ < ε := by linarith

/-- If the count begins with the first wave, the sentence "Such an average cannot shoot over" is false:
for the shape that is 1 everywhere, the first average is the first wave itself, and in the middle it has
the height `4/π > 1`. -/
theorem overshoot_without_empty_sum :
    (∑ k ∈ Finset.Icc 1 1, partialSum (fun _ => 1) k (1/2)) / (1:ℕ) = 4 / π ∧ 1 < 4 / π := by
  constructor
  · have : share (fun _ => 1) 1 = 4 / π := by
      have := line 1 0 π 0 1 Real.pi_ne_zero
      simp only [zero_mul, add_zero, mul_one, mul_zero, Real.cos_pi, Real.cos_zero, Real.sin_pi, zero_div] at this
      simp only [share, Nat.cast_one, one_mul] at this ⊢
      rw [this]; ring
    simp only [Finset.Icc_self, Finset.sum_singleton, partialSum, this, Nat.cast_one, one_mul, div_one]
    rw [show π * (1/2) = π/2 by ring, Real.sin_pi_div_two, mul_one]
  · rw [lt_div_iff₀ Real.pi_pos]; linarith [Real.pi_lt_four]

end Arche.Developments.Treatises.Waves
