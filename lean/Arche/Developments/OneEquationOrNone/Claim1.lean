import Arche.Lessons.First.W7Extensions.CubeRoots
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Basic.Complex.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.OneEquationOrNone.Claim1

/-!
Certificate for the claim `m1` of `dev.fld.extensions.one-element.one-equation-or-none`, stated in
the opening and in the section "All equations at once". `aeval a f` is the value `f(a)`.
-/

open Polynomial

/-- No rational number has the cube 2. -/
theorem no_rational_cube_root (q : ℚ) : q ^ 3 ≠ 2 := by
  intro h
  refine irrational_nrt_of_notint_nrt (x := (q : ℝ)) 3 2 (by exact_mod_cast h) ?_ (by norm_num)
    ⟨q, rfl⟩
  rintro ⟨y, hy⟩
  have h' : y ^ 3 = 2 := by
    have : (y : ℝ) ^ 3 = 2 := by rw [← hy]; exact_mod_cast h
    exact_mod_cast this
  have h1 : 0 < y := by
    by_contra hn
    nlinarith [sq_nonneg y]
  have h2 : y < 2 := by
    by_contra hn
    nlinarith [sq_nonneg y]
  have : y = 1 := by omega
  rw [this] at h'
  norm_num at h'

/-- `X³ - 2` is monic. -/
theorem monic : (X ^ 3 - 2 : ℚ[X]).Monic := by monicity!

/-- `X³ - 2` is irreducible over `ℚ`: a factor of degree 1 would give a rational cube root of 2. -/
theorem irreducible : Irreducible (X ^ 3 - 2 : ℚ[X]) := by
  have deg : (X ^ 3 - 2 : ℚ[X]).natDegree = 3 := by compute_degree!
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [deg]; decide) fun q hq => ?_
  refine no_rational_cube_root q ?_
  simpa [IsRoot, sub_eq_zero] using hq

/-- A rational polynomial vanishes at a cube root of 2 exactly if it is a multiple of `X³ - 2`. -/
theorem vanishes_iff {a : ℂ} (ha : a ^ 3 = 2) (f : ℚ[X]) : aeval a f = 0 ↔ X ^ 3 - 2 ∣ f :=
by
  have root : aeval a (X ^ 3 - 2 : ℚ[X]) = 0 := by simp [ha, map_ofNat (aeval (R := ℚ) a) 2]
  exact irreducible.dvd_iff_aeval_eq_zero root

/-- The complex number with the real part `-1/2` and the imaginary part `t`. -/
noncomputable def third (t : ℝ) : ℂ := ⟨-1 / 2, t⟩

/-- The claim `m1`. -/
theorem certificate :
    -- the four equations of the opening
    (∀ a : ℂ, a ^ 3 = 2 →
      a ^ 4 = 2 * a ∧ a ^ 5 = 2 * a ^ 2 ∧ (a - 1) * (a ^ 2 + a + 1) = 1 ∧ a ^ 2 + a ≠ 3) ∧
    -- there are exactly three such numbers
    {a : ℂ | a ^ 3 = 2}.ncard = 3 ∧
    -- and exactly one of them is real
    (∃! a : ℂ, a ^ 3 = 2 ∧ ∃ r : ℝ, a = r) ∧
    -- a rational polynomial vanishes at `a` exactly if it is a multiple of `X³ - 2`
    (∀ a : ℂ, a ^ 3 = 2 → ∀ f : ℚ[X], aeval a f = 0 ↔ X ^ 3 - 2 ∣ f) ∧
    -- so it vanishes at all three numbers or at none
    (∀ f : ℚ[X], (∀ a : ℂ, a ^ 3 = 2 → aeval a f = 0) ∨ ∀ a : ℂ, a ^ 3 = 2 → aeval a f ≠ 0) := by
  refine ⟨fun a ha => ⟨by linear_combination a * ha, by linear_combination a ^ 2 * ha,
    by linear_combination ha, fun h => ?_⟩, ?_, ?_, fun a => vanishes_iff, fun f => ?_⟩
  · -- `X² + X - 3` is not a multiple of `X³ - 2`
    have h0 : aeval a (X ^ 2 + X - 3 : ℚ[X]) = 0 := by
      simp [h, map_ofNat (aeval (R := ℚ) a) 3]
    have hd := (vanishes_iff ha _).mp h0
    have d2 : (X ^ 2 + X - 3 : ℚ[X]).natDegree = 2 := by compute_degree!
    have d3 : (X ^ 3 - 2 : ℚ[X]).natDegree = 3 := by compute_degree!
    have hne : (X ^ 2 + X - 3 : ℚ[X]) ≠ 0 := by
      intro e
      rw [e, natDegree_zero] at d2
      omega
    have := natDegree_le_of_dvd hd hne
    omega
  · obtain ⟨c, hc⟩ : ∃ c : ℝ, c ^ 3 = 2 := ⟨_, Arche.Lessons.First.W7Extensions.CubeRoots.root_cube⟩
    have c0 : c ≠ 0 := by rintro rfl; norm_num at hc
    have hc' : (c : ℂ) ^ 3 = 2 := by exact_mod_cast hc
    have s3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have s0 : √(3 : ℝ) ≠ 0 := by positivity
    have sum : third (√3 / 2) + third (-(√3 / 2)) = -1 := by
      apply Complex.ext <;> norm_num [third]
    have prod : third (√3 / 2) * third (-(√3 / 2)) = 1 := by
      apply Complex.ext
      · simp only [third, Complex.mul_re, Complex.one_re]
        linear_combination s3 / 4
      · simp only [third, Complex.mul_im, Complex.one_im]
        ring
    have im (t : ℝ) : (third t * c).im = t * c := by simp [third]
    rw [Set.ncard_eq_three]
    refine ⟨c, third (√3 / 2) * c, third (-(√3 / 2)) * c, ?_, ?_, ?_, ?_⟩
    · intro h
      have := congrArg Complex.im h
      rw [im, Complex.ofReal_im] at this
      exact mul_ne_zero (div_ne_zero s0 two_ne_zero) c0 this.symm
    · intro h
      have := congrArg Complex.im h
      rw [im, Complex.ofReal_im] at this
      exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero s0 two_ne_zero)) c0 this.symm
    · intro h
      have := congrArg Complex.im h
      rw [im, im] at this
      exact mul_ne_zero s0 c0 (by linear_combination this)
    · ext a
      have factor : a ^ 3 - 2 =
          (a - c) * ((a - third (√3 / 2) * c) * (a - third (-(√3 / 2)) * c)) := by
        linear_combination (a - c) * a * c * sum - (a - c) * (c : ℂ) ^ 2 * prod + hc'
      rw [Set.mem_ofPred_eq, ← sub_eq_zero, factor]
      simp only [mul_eq_zero, sub_eq_zero, Set.mem_insert_iff, Set.mem_singleton_iff]
  · obtain ⟨c, hc⟩ : ∃ c : ℝ, c ^ 3 = 2 := ⟨_, Arche.Lessons.First.W7Extensions.CubeRoots.root_cube⟩
    refine ⟨c, ⟨by exact_mod_cast hc, c, rfl⟩, ?_⟩
    rintro _ ⟨h, r, rfl⟩
    have h' : r ^ 3 = 2 := by exact_mod_cast h
    have odd : Odd 3 := by decide
    rw [odd.strictMono_pow.injective (h'.trans hc.symm)]
  · by_cases h : X ^ 3 - 2 ∣ f
    · exact Or.inl fun a ha => (vanishes_iff ha f).mpr h
    · exact Or.inr fun a ha h0 => h ((vanishes_iff ha f).mp h0)

end Arche.Developments.OneEquationOrNone.Claim1
