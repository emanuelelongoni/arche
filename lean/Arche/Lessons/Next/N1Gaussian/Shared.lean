import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic

/-!
# The ring `ℤ[θ]` with `θ² = tθ - k` and `t² < 4k`

The ring is Mathlib's `QuadraticAlgebra ℤ (-k) t`: pairs `x + yθ` of integers with `θ² = tθ - k`.
For a root `θ` of `X² - tX + k` in `ℂ` the map `emb` identifies it with the subring `ℤ[θ]` of `ℂ`.
The conjugation is `star`, the norm is `QuadraticAlgebra.norm`, and `|x + yθ|² = x² + txy + ky²`.
The Gaussian integers are the case `t = 0`, `k = 1`.
-/

namespace Arche.Lessons.Next.N1Gaussian.Shared

open QuadraticAlgebra

/-- The ring `ℤ[θ]` with `θ² = tθ - k`. Its elements are the pairs `⟨x, y⟩ = x + yθ`. -/
abbrev R (t k : ℤ) : Type := QuadraticAlgebra ℤ (-k) t

/-- The element `θ`. -/
abbrev theta (t k : ℤ) : R t k := ⟨0, 1⟩

variable {t k : ℤ}

/-- `θ² = tθ - k`. -/
theorem theta_sq : theta t k ^ 2 = (t : R t k) * theta t k - (k : R t k) := by
  rw [sq]; ext <;> simp

/-- Every element is `x + yθ`. -/
theorem eq_add (z : R t k) : z = (z.re : R t k) + (z.im : R t k) * theta t k := by
  ext <;> simp

/-! ### The norm -/

/-- `N(x + yθ) = x² + txy + ky²`. -/
theorem norm_eq (z : R t k) : norm z = z.re ^ 2 + t * z.re * z.im + k * z.im ^ 2 := by
  rw [norm_def]; ring

/-- `N(x + yθ) = x² + txy + ky²`. -/
theorem norm_mk (x y : ℤ) : norm (⟨x, y⟩ : R t k) = x ^ 2 + t * x * y + k * y ^ 2 := norm_eq _

/-- `z z̄ = N(z)`. -/
theorem mul_conj (z : R t k) : z * star z = ((norm z : ℤ) : R t k) := by
  rw [← algebraMap_norm_eq_mul_star]; simp

/-- The norm is positive away from `0`. -/
theorem norm_pos (h : t ^ 2 < 4 * k) {z : R t k} (hz : z ≠ 0) : 0 < norm z := by
  rw [norm_eq]
  by_cases hy : z.im = 0
  · have hx : z.re ≠ 0 := fun hx => hz (QuadraticAlgebra.ext hx hy)
    have := pow_pos (abs_pos.2 hx) 2
    rw [sq_abs] at this
    simpa [hy] using this
  · have h1 := pow_pos (abs_pos.2 hy) 2
    rw [sq_abs] at h1
    nlinarith [sq_nonneg (2 * z.re + t * z.im), mul_pos (sub_pos.2 h) h1]

theorem norm_nonneg (h : t ^ 2 < 4 * k) (z : R t k) : 0 ≤ norm z := by
  by_cases hz : z = 0
  · simp [hz]
  · exact (norm_pos h hz).le

theorem norm_eq_zero (h : t ^ 2 < 4 * k) {z : R t k} : norm z = 0 ↔ z = 0 :=
  ⟨fun hz => by_contra fun h0 => (norm_pos h h0).ne' hz, fun hz => by simp [hz]⟩

/-- There are no zero divisors. -/
theorem isDomain (h : t ^ 2 < 4 * k) : IsDomain (R t k) := by
  have : NoZeroDivisors (R t k) := ⟨fun {a b} hab => by
    have h1 : norm a * norm b = 0 := by rw [← map_mul, hab, QuadraticAlgebra.norm_zero]
    exact (mul_eq_zero.1 h1).imp (norm_eq_zero h).1 (norm_eq_zero h).1⟩
  exact NoZeroDivisors.to_isDomain _

/-- An element of norm `1` is a unit, with inverse `z̄`. -/
theorem isUnit_of_norm {z : R t k} (hz : norm z = 1) : IsUnit z :=
  IsUnit.of_mul_eq_one (star z) (by rw [mul_conj, hz, Int.cast_one])

/-- The units are the elements of norm `1`. -/
theorem isUnit_iff (h : t ^ 2 < 4 * k) {z : R t k} : IsUnit z ↔ norm z = 1 := by
  refine ⟨fun hz => ?_, isUnit_of_norm⟩
  rcases Int.isUnit_iff.1 (hz.map (norm : R t k →* ℤ)) with h1 | h1
  · exact h1
  · have := norm_nonneg h z
    omega

/-- The multiples of an integer `n` are the numbers whose two coordinates are divisible by `n`. -/
theorem int_dvd_iff {n : ℤ} {z : R t k} : (n : R t k) ∣ z ↔ n ∣ z.re ∧ n ∣ z.im := by
  constructor
  · rintro ⟨w, rfl⟩
    simp
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨⟨a, b⟩, by ext <;> simp [ha, hb]⟩

/-! ### The ring inside `ℂ` -/

/-- A complex root of `X² - tX + k` exists. -/
theorem exists_root (t k : ℤ) : ∃ θ : ℂ, θ ^ 2 - t * θ + k = 0 := by
  obtain ⟨s, hs⟩ := IsSquare.exists_sq ((t : ℂ) ^ 2 - 4 * k) (IsAlgClosed.isSquare _)
  exact ⟨(t + s) / 2, by linear_combination (-1 / 4 : ℂ) * hs⟩

section Root

variable {θ : ℂ}

/-- The root is not real, and its real part is `t / 2`. -/
theorem root_not_real (h : t ^ 2 < 4 * k) (hθ : θ ^ 2 - t * θ + k = 0) :
    θ.im ≠ 0 ∧ 2 * θ.re = t := by
  have h1 := congrArg Complex.re hθ
  have h2 := congrArg Complex.im hθ
  simp [sq] at h1 h2
  have h' : (t : ℝ) ^ 2 < 4 * k := by exact_mod_cast h
  have h3 : θ.im ≠ 0 := by
    intro h0
    rw [h0] at h1
    nlinarith [sq_nonneg (2 * θ.re - t)]
  exact ⟨h3, mul_right_cancel₀ h3 (by linarith)⟩

/-- The second root is `θ̄`: `θ + θ̄ = t` and `θ θ̄ = k`. -/
theorem root_conj (h : t ^ 2 < 4 * k) (hθ : θ ^ 2 - t * θ + k = 0) :
    θ + (starRingEnd ℂ) θ = t ∧ θ * (starRingEnd ℂ) θ = k := by
  have h1 : θ + (starRingEnd ℂ) θ = t := by
    rw [Complex.add_conj, (root_not_real h hθ).2]; simp
  exact ⟨h1, by linear_combination θ * h1 - hθ⟩

/-- The map `x + yθ ↦ x + yθ` into `ℂ`, for a complex root `θ` of `X² - tX + k`. -/
noncomputable def emb (hθ : θ ^ 2 - t * θ + k = 0) : R t k →+* ℂ where
  toFun z := z.re + z.im * θ
  map_one' := by simp
  map_zero' := by simp
  map_add' z w := by simp; ring
  map_mul' z w := by simp; linear_combination (-(z.im : ℂ) * w.im) * hθ

@[simp] theorem emb_apply (hθ : θ ^ 2 - t * θ + k = 0) (z : R t k) :
    emb hθ z = z.re + z.im * θ := rfl

/-- The integers `x, y` are determined by the complex number `x + yθ`. -/
theorem emb_injective (h : t ^ 2 < 4 * k) (hθ : θ ^ 2 - t * θ + k = 0) :
    Function.Injective (emb hθ) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  have h1 := congrArg Complex.im hz
  have h2 := congrArg Complex.re hz
  simp [(root_not_real h hθ).1] at h1 h2
  exact QuadraticAlgebra.ext (by simpa [h1] using h2) h1

/-- The image is the subring `ℤ[θ]` of `ℂ` generated by `θ`. -/
theorem emb_range (hθ : θ ^ 2 - t * θ + k = 0) :
    (emb hθ).range = Subring.closure {θ} := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    exact add_mem (intCast_mem _ _)
      (mul_mem (intCast_mem _ _) (Subring.subset_closure rfl))
  · rw [Subring.closure_le, Set.singleton_subset_iff]
    exact ⟨theta t k, by simp⟩

/-- Conjugation of the ring is complex conjugation. -/
theorem emb_star (h : t ^ 2 < 4 * k) (hθ : θ ^ 2 - t * θ + k = 0) (z : R t k) :
    emb hθ (star z) = (starRingEnd ℂ) (emb hθ z) := by
  simp
  linear_combination (-(z.im : ℂ)) * (root_conj h hθ).1

/-- `N(z) = |z|²`. -/
theorem norm_emb (h : t ^ 2 < 4 * k) (hθ : θ ^ 2 - t * θ + k = 0) (z : R t k) :
    ‖emb hθ z‖ ^ 2 = ((norm z : ℤ) : ℝ) := by
  have h1 : ((‖emb hθ z‖ ^ 2 : ℝ) : ℂ) = ((norm z : ℤ) : ℂ) := by
    rw [← map_intCast (emb hθ), ← mul_conj, map_mul, emb_star h hθ, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  exact_mod_cast h1

end Root

/-! ### Putting an integer for `θ` -/

/-- Let `a` be a root of `X² - tX + k` modulo `n`. The map `x + yθ ↦ x + ya` modulo `n` is a
homomorphism of rings. -/
def evalMod (n : ℕ) (a : ℤ) (ha : (n : ℤ) ∣ a ^ 2 - t * a + k) : R t k →+* ZMod n where
  toFun z := z.re + z.im * a
  map_one' := by simp
  map_zero' := by simp
  map_add' z w := by simp; ring
  map_mul' z w := by
    have h1 : (a : ZMod n) ^ 2 - t * a + k = 0 := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).2 ha
      push_cast at this
      exact this
    simp
    linear_combination (-(z.im : ZMod n) * w.im) * h1

@[simp] theorem evalMod_apply {n : ℕ} {a : ℤ} (ha : (n : ℤ) ∣ a ^ 2 - t * a + k) (z : R t k) :
    evalMod n a ha z = z.re + z.im * a := rfl

/-- It is onto, since every integer lies in the ring. -/
theorem evalMod_surjective {n : ℕ} {a : ℤ} (ha : (n : ℤ) ∣ a ^ 2 - t * a + k) :
    Function.Surjective (evalMod n a ha) := fun c => by
  obtain ⟨x, rfl⟩ := ZMod.intCast_surjective c
  exact ⟨(x : R t k), by simp⟩

/-! ### The Gaussian integers -/

/-- The ring `ℤ[i]`: the case `t = 0`, `k = 1`. -/
abbrev Gauss : Type := R 0 1

theorem gauss_disc : (0 : ℤ) ^ 2 < 4 * 1 := by norm_num

/-- `i² = -1`. -/
theorem i_sq : theta 0 1 ^ 2 = -1 := by rw [theta_sq]; simp

/-- `i` is a root of `X² + 1`, so `emb i_root` identifies `Gauss` with `ℤ[i]` in `ℂ`. -/
theorem i_root : Complex.I ^ 2 - ((0 : ℤ) : ℂ) * Complex.I + ((1 : ℤ) : ℂ) = 0 := by simp

theorem gauss_norm (x y : ℤ) : norm (⟨x, y⟩ : Gauss) = x ^ 2 + y ^ 2 := by
  rw [norm_mk]; ring

end Arche.Lessons.Next.N1Gaussian.Shared
