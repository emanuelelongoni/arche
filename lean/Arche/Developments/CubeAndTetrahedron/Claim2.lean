import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option autoImplicit false

namespace Arche.Developments.CubeAndTetrahedron.Claim2

/-!
Certificate for the claim `m2` of `dev.lin.tensors.rings.cube-and-tetrahedron`,
stated in the problem "The angle of the tetrahedron".

Lengths are real numbers. Angles are the elements of `ℝ ⧸ AddSubgroup.zmultiples Real.pi`, and
`⊗[ℤ]` is the tensor product of abelian groups. Not a rational multiple of `π` means
`∀ q : ℚ, t ≠ q * π`.
-/

open scoped TensorProduct

/-- The group of angles: the real numbers, where the multiples of `π` by integers count as `0`. -/
abbrev Angle : Type := ℝ ⧸ AddSubgroup.zmultiples Real.pi

/-- The angle given by the real number `t`. -/
noncomputable def angle (t : ℝ) : Angle := QuotientAddGroup.mk t

theorem angle_sub (s t : ℝ) : angle (s - t) = angle s - angle t := rfl

theorem angle_nsmul (n : ℕ) (t : ℝ) : n • angle t = angle (n • t) := rfl

/-- A flat angle counts as `0`. -/
theorem angle_pi : angle Real.pi = 0 :=
  (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_zmultiples _)

/-- If `t` is not a rational multiple of `π`, some homomorphism on the tensor product of lengths
and angles sends every `l ⊗ t` to `l * r`, with one real number `r` that is not `0`. -/
theorem exists_hom {t : ℝ} (ht : ∀ q : ℚ, t ≠ q * Real.pi) :
    ∃ (σ : ℝ ⊗[ℤ] Angle →ₗ[ℤ] ℝ) (r : ℝ), r ≠ 0 ∧ ∀ l : ℝ, σ (l ⊗ₜ angle t) = l * r := by
  have hmem : t ∉ Submodule.span ℚ {Real.pi} := by
    intro h
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.1 h
    exact ht q (by rw [← hq, Rat.smul_def])
  obtain ⟨g, hg, hker⟩ := Submodule.exists_le_ker_of_notMem hmem
  have hpi : g Real.pi = 0 := hker (Submodule.mem_span_singleton_self _)
  let g' : ℝ →+ ℝ := (Rat.castHom ℝ).toAddMonoidHom.comp g.toAddMonoidHom
  have hle : AddSubgroup.zmultiples Real.pi ≤ g'.ker := by
    rw [AddSubgroup.zmultiples_le]
    change ((g Real.pi : ℚ) : ℝ) = 0
    rw [hpi, Rat.cast_zero]
  let h : Angle →+ ℝ := QuotientAddGroup.lift _ g' hle
  refine ⟨(LinearMap.mul' ℤ ℝ) ∘ₗ TensorProduct.map LinearMap.id h.toIntLinearMap,
    ((g t : ℚ) : ℝ), Rat.cast_ne_zero.2 hg, fun l => ?_⟩
  rfl

/-- A positive multiple of `l ⊗ t` is not `0` if `l` is not `0` and `t` is not a rational multiple
of `π`. -/
theorem nsmul_tmul_ne_zero {t : ℝ} (ht : ∀ q : ℚ, t ≠ q * Real.pi) {l : ℝ} (hl : l ≠ 0) {k : ℕ}
    (hk : k ≠ 0) : k • (l ⊗ₜ[ℤ] angle t) ≠ 0 := by
  obtain ⟨σ, r, hr, hσ⟩ := exists_hom ht
  intro h
  have h1 := congrArg σ h
  rw [map_nsmul, hσ, map_zero, nsmul_eq_mul] at h1
  exact mul_ne_zero (Nat.cast_ne_zero.2 hk) (mul_ne_zero hl hr) h1

/-- The numerators: `a 0 = a 1 = 1` and `a (n + 2) = 2 * a (n + 1) - 9 * a n`. -/
def a : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | n + 2 => 2 * a (n + 1) - 9 * a n

/-- `cos (n t) = a n / 3 ^ n`. -/
theorem cos_mul {t : ℝ} (ht : Real.cos t = 1 / 3) :
    ∀ n : ℕ, Real.cos (n * t) = (a n : ℝ) / 3 ^ n
  | 0 => by simp [a]
  | 1 => by simp [a, ht]
  | n + 2 => by
    have h0 := cos_mul ht n
    have h1 := cos_mul ht (n + 1)
    have hp : (3 : ℝ) ^ n ≠ 0 := by positivity
    have e : Real.cos ((n + 2 : ℕ) * t) + Real.cos (n * t)
        = 2 * Real.cos ((n + 1 : ℕ) * t) * Real.cos t := by
      rw [show ((n + 2 : ℕ) : ℝ) * t = (n + 1 : ℕ) * t + t by push_cast; ring,
        show (n : ℝ) * t = (n + 1 : ℕ) * t - t by push_cast; ring, Real.cos_add, Real.cos_sub]
      ring
    rw [h0, h1, ht] at e
    rw [eq_sub_of_add_eq e, a]
    push_cast
    field_simp
    ring

/-- `3` divides no `a n` with `n ≥ 1`. -/
theorem not_dvd : ∀ n : ℕ, 1 ≤ n → ¬ (3 : ℤ) ∣ a n
  | 0, h => absurd h (by norm_num)
  | 1, _ => by norm_num [a]
  | n + 2, _ => by
    have h := not_dvd (n + 1) (by omega)
    rw [a]
    omega

/-- An angle with the cosine `1/3` is not a rational multiple of `π`. -/
theorem not_rational {t : ℝ} (ht : Real.cos t = 1 / 3) (q : ℚ) : t ≠ q * Real.pi := by
  intro h
  have hd : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
  have e : (q.den : ℝ) * t = q.num * Real.pi := by
    rw [h, ← mul_assoc, mul_comm (q.den : ℝ)]
    congr 1
    exact_mod_cast Rat.mul_den_eq_num q
  have h1 := Real.abs_cos_int_mul_pi q.num
  rw [← e, cos_mul ht, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 3 ^ q.den),
    div_eq_one_iff_eq (by positivity)] at h1
  have h2 : |a q.den| = 3 ^ q.den := by exact_mod_cast h1
  exact not_dvd q.den q.den_pos ((dvd_abs _ _).1 (h2 ▸ dvd_pow_self 3 q.den_ne_zero))

/-- `l ⊗ (π - t) = -(l ⊗ t)`. -/
theorem tmul_pi_sub (l t : ℝ) : l ⊗ₜ[ℤ] angle (Real.pi - t) = -(l ⊗ₜ[ℤ] angle t) := by
  rw [angle_sub, angle_pi, zero_sub, TensorProduct.tmul_neg]

/-- The claim `m2`, for every real number `t` with `cos t = 1/3`. -/
theorem certificate (t : ℝ) (ht : Real.cos t = 1 / 3) :
    -- the numerators
    (a 0 = 1 ∧ a 1 = 1 ∧ ∀ n, 1 ≤ n → a (n + 1) = 2 * a n - 9 * a (n - 1)) ∧
    (∀ n : ℕ, Real.cos (n * t) = (a n : ℝ) / 3 ^ n) ∧
    (Real.cos (2 * t) = -7 / 9 ∧ Real.cos (3 * t) = -23 / 27 ∧ Real.cos (4 * t) = 17 / 81) ∧
    (∀ n : ℕ, 1 ≤ n → ¬ (3 : ℤ) ∣ a n) ∧
    (∀ q : ℚ, t ≠ q * Real.pi) ∧
    -- the large tetrahedron, the four small ones and the octahedron
    6 • ((2 : ℝ) ⊗ₜ[ℤ] angle t) =
      4 • 6 • ((1 : ℝ) ⊗ₜ[ℤ] angle t) + 12 • ((1 : ℝ) ⊗ₜ[ℤ] angle (Real.pi - t)) ∧
    -- the octahedron with the edge `c`
    (∀ c : ℝ, c ≠ 0 → 12 • (c ⊗ₜ[ℤ] angle (Real.pi - t)) ≠ 0) := by
  refine ⟨⟨rfl, rfl, fun n hn => ?_⟩, cos_mul ht, ⟨?_, ?_, ?_⟩, not_dvd, not_rational ht, ?_,
    fun c hc => ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rfl
  · have h := cos_mul ht 2
    norm_num [a] at h ⊢
    exact h
  · have h := cos_mul ht 3
    norm_num [a] at h ⊢
    exact h
  · have h := cos_mul ht 4
    norm_num [a] at h ⊢
    exact h
  · rw [tmul_pi_sub, show (2 : ℝ) = 1 + 1 by norm_num, TensorProduct.add_tmul]
    module
  · rw [tmul_pi_sub, smul_neg, neg_ne_zero]
    exact nsmul_tmul_ne_zero (not_rational ht) hc (by norm_num)

end Arche.Developments.CubeAndTetrahedron.Claim2
