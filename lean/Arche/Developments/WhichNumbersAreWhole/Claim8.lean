import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.RootsOfUnity.Complex

set_option autoImplicit false

namespace Arche.Developments.WhichNumbersAreWhole.Claim8

/-!
Certificate for the claim `m8` of `dev.nt.whole.powers.which-numbers-are-whole`, stated in the
problem "Why no crystal has five corners".

The plane is the plane `ℂ` of complex numbers, seen as a real vector space, and `z.re`, `z.im` are
the coordinates of the point `z`. Angles are in radians: 60 degrees are `π/3`, 90 degrees are `π/2`,
and 72 degrees are `2π/5`. Two points `a`, `b` are a basis of the plane exactly if they are linearly
independent over the real numbers.
-/

open Real

/-- The rotation of the plane about 0 through the angle `t`, by its matrix
`(cos t, -sin t; sin t, cos t)`. -/
noncomputable def rot (t : ℝ) (z : ℂ) : ℂ :=
  ⟨cos t * z.re - sin t * z.im, sin t * z.re + cos t * z.im⟩

/-- The integer combinations of `a` and `b`. -/
def grid (a b : ℂ) : Set ℂ := {z | ∃ k l : ℤ, z = k * a + l * b}

/-- `ζ = cos 72° + i sin 72°`. -/
noncomputable def ζ : ℂ := cos (2 * π / 5) + sin (2 * π / 5) * Complex.I

/-- The integer combinations of `1, ζ, ζ², ζ³`. -/
def A : Set ℂ := {z | ∃ c₀ c₁ c₂ c₃ : ℤ, z = c₀ + c₁ * ζ + c₂ * ζ ^ 2 + c₃ * ζ ^ 3}

theorem rot_eq (t : ℝ) (z : ℂ) : rot t z = (cos t + sin t * Complex.I) * z := by
  apply Complex.ext <;> simp [rot, -Complex.ofReal_cos, -Complex.ofReal_sin, add_comm]

/-- Two independent arrows have a determinant that is not 0. -/
theorem det_ne {a b : ℂ} (h : LinearIndependent ℝ ![a, b]) : a.re * b.im - a.im * b.re ≠ 0 := by
  intro hD
  rw [LinearIndependent.pair_iff] at h
  have h1 := h b.im (-a.im) (by
    apply Complex.ext <;> simp <;> linarith)
  have h2 := h b.re (-a.re) (by
    apply Complex.ext <;> simp <;> linarith)
  have h3 := h 0 1 (by
    rw [zero_smul, zero_add, one_smul]
    exact Complex.ext h2.1 h1.1)
  exact one_ne_zero h3.2

/-- A rotation that keeps a grid has an integer trace. -/
theorem trace_int {a b : ℂ} (h : LinearIndependent ℝ ![a, b]) {t : ℝ}
    (ht : Set.MapsTo (rot t) (grid a b) (grid a b)) : ∃ n : ℤ, 2 * cos t = n := by
  obtain ⟨p, q, h1⟩ := ht (show a ∈ grid a b from ⟨1, 0, by simp⟩)
  obtain ⟨r, s, h2⟩ := ht (show b ∈ grid a b from ⟨0, 1, by simp⟩)
  have h1r := congrArg Complex.re h1
  have h1i := congrArg Complex.im h1
  have h2r := congrArg Complex.re h2
  have h2i := congrArg Complex.im h2
  simp [rot] at h1r h1i h2r h2i
  refine ⟨p + s, mul_right_cancel₀ (det_ne h) ?_⟩
  push_cast
  linear_combination b.im * h1r - b.re * h1i - a.im * h2r + a.re * h2i

theorem values {t : ℝ} {n : ℤ} (h : 2 * cos t = n) :
    n = -2 ∨ n = -1 ∨ n = 0 ∨ n = 1 ∨ n = 2 := by
  have h1 : (n : ℝ) ≤ 2 := by linarith [cos_le_one t]
  have h2 : (-2 : ℝ) ≤ n := by linarith [neg_one_le_cos t]
  have h3 : n ≤ 2 := by exact_mod_cast h1
  have h4 : -2 ≤ n := by exact_mod_cast h2
  omega

/-- The angles whose double cosine is an integer. -/
theorem angle {t : ℝ} {n : ℤ} (h : 2 * cos t = n) :
    ∃ m : ℤ, t = m * (π / 3) ∨ t = m * (π / 2) := by
  have key (x : ℝ) (hx : cos x = cos t) (j : ℤ) (hj : x = j * (π / 3)) :
      ∃ m : ℤ, t = m * (π / 3) ∨ t = m * (π / 2) := by
    obtain ⟨k, hk | hk⟩ := cos_eq_cos_iff.1 hx
    · exact ⟨6 * k + j, Or.inl (by rw [hk, hj]; push_cast; ring)⟩
    · exact ⟨6 * k - j, Or.inl (by rw [hk, hj]; push_cast; ring)⟩
  rcases values h with rfl | rfl | rfl | rfl | rfl <;> push_cast at h
  · exact key π (by rw [cos_pi]; linarith) 3 (by push_cast; ring)
  · refine key (π - π / 3) (by rw [cos_pi_sub, cos_pi_div_three]; linarith) 2 (by push_cast; ring)
  · obtain ⟨k, hk⟩ := cos_eq_zero_iff.1 (by linarith : cos t = 0)
    exact ⟨2 * k + 1, Or.inr (by rw [hk]; push_cast; ring)⟩
  · exact key (π / 3) (by rw [cos_pi_div_three]; linarith) 1 (by push_cast; ring)
  · exact key 0 (by rw [cos_zero]; linarith) 0 (by simp)

/-- If multiplication by `u` and by `u⁻¹` keeps a set, so does multiplication by each power. -/
theorem zpow_keeps {S : Set ℂ} {u : ℂ} (hu : u ≠ 0) (h1 : ∀ z ∈ S, u * z ∈ S)
    (h2 : ∀ z ∈ S, u⁻¹ * z ∈ S) (m : ℤ) : ∀ z ∈ S, u ^ m * z ∈ S := by
  induction m using Int.induction_on with
  | zero => simp
  | succ n ih =>
    intro z hz
    rw [zpow_add_one₀ hu, mul_assoc]
    exact ih _ (h1 z hz)
  | pred n ih =>
    intro z hz
    rw [zpow_sub_one₀ hu, mul_assoc]
    exact ih _ (h2 z hz)

/-- The rotation through an integer multiple of `t` is multiplication by a power. -/
theorem rot_mul (m : ℤ) (t : ℝ) (z : ℂ) :
    rot (m * t) z = (cos t + sin t * Complex.I) ^ m * z := by
  rw [rot_eq]
  congr 1
  push_cast
  rw [← Complex.exp_mul_I, ← Complex.exp_mul_I, ← Complex.exp_intCast_mul]
  ring_nf

/-- For the multiples of 60 and of 90 degrees there is a basis. -/
theorem exists_basis {t : ℝ} (h : ∃ m : ℤ, t = m * (π / 3) ∨ t = m * (π / 2)) :
    ∃ a b : ℂ, LinearIndependent ℝ ![a, b] ∧ Set.MapsTo (rot t) (grid a b) (grid a b) := by
  have indep (u : ℂ) (hu : u.im ≠ 0) : LinearIndependent ℝ ![(1 : ℂ), u] := by
    rw [LinearIndependent.pair_iff]
    intro x y h
    have h2 := congrArg Complex.im h
    have h1 := congrArg Complex.re h
    simp [hu] at h2
    simp [h2] at h1
    exact ⟨h1, h2⟩
  obtain ⟨m, rfl | rfl⟩ := h
  · -- the grid of the equilateral triangles
    set u : ℂ := cos (π / 3) + sin (π / 3) * Complex.I with hu
    have him : u.im = √3 / 2 := by
      simp [hu, -Complex.ofReal_cos, -Complex.ofReal_sin]
    have h3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
      rw [← Complex.ofReal_pow, sq_sqrt (by norm_num)]; norm_num
    have hsq : u * u = u - 1 := by
      rw [hu, cos_pi_div_three, sin_pi_div_three]
      push_cast
      linear_combination (((√3 : ℝ) : ℂ) ^ 2 / 4) * Complex.I_sq - h3 / 4
    have hinv : u⁻¹ = 1 - u := inv_eq_of_mul_eq_one_right (by linear_combination -hsq)
    have h0 : u ≠ 0 := by rintro h; simp [h] at hsq
    refine ⟨1, u, indep u (by rw [him]; positivity), fun z hz => ?_⟩
    rw [rot_mul]
    refine zpow_keeps h0 ?_ ?_ m z hz
    · rintro _ ⟨k, l, rfl⟩
      exact ⟨-l, k + l, by push_cast; linear_combination (l : ℂ) * hsq⟩
    · rintro _ ⟨k, l, rfl⟩
      rw [hinv]
      exact ⟨k + l, -k, by push_cast; linear_combination -(l : ℂ) * hsq⟩
  · -- the grid of the squares
    have hu : ((cos (π / 2) : ℝ) : ℂ) + (sin (π / 2) : ℝ) * Complex.I = Complex.I := by simp
    refine ⟨1, Complex.I, indep _ (by simp), fun z hz => ?_⟩
    rw [rot_mul, hu]
    refine zpow_keeps Complex.I_ne_zero ?_ ?_ m z hz
    · rintro _ ⟨k, l, rfl⟩
      exact ⟨-l, k, by push_cast; linear_combination (l : ℂ) * Complex.I_mul_I⟩
    · rintro _ ⟨k, l, rfl⟩
      rw [Complex.inv_I]
      exact ⟨l, -k, by push_cast; linear_combination -(l : ℂ) * Complex.I_mul_I⟩

/-- 72 degrees is not a multiple of 60 or of 90 degrees. -/
theorem not_72 : ¬ ∃ m : ℤ, 2 * π / 5 = m * (π / 3) ∨ 2 * π / 5 = m * (π / 2) := by
  rintro ⟨m, h | h⟩
  · have h1 : (6 : ℝ) = 5 * m := mul_right_cancel₀ pi_ne_zero (by linarith)
    have h2 : (6 : ℤ) = 5 * m := by exact_mod_cast h1
    omega
  · have h1 : (4 : ℝ) = 5 * m := mul_right_cancel₀ pi_ne_zero (by linarith)
    have h2 : (4 : ℤ) = 5 * m := by exact_mod_cast h1
    omega

theorem prim : IsPrimitiveRoot ζ 5 := by
  convert Complex.isPrimitiveRoot_exp 5 (by norm_num) using 1
  rw [ζ]
  push_cast
  rw [← Complex.exp_mul_I]
  ring_nf

theorem sum_zero : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0 := by
  have h := prim.geom_sum_eq_zero (by norm_num)
  simpa [Finset.sum_range_succ] using h

theorem zeta_mul {z : ℂ} (hz : z ∈ A) : ζ * z ∈ A := by
  obtain ⟨p, q, r, s, rfl⟩ := hz
  exact ⟨-s, p - s, q - s, r - s, by push_cast; linear_combination (s : ℂ) * sum_zero⟩

theorem add_mem {z w : ℂ} (hz : z ∈ A) (hw : w ∈ A) : z + w ∈ A := by
  obtain ⟨p, q, r, s, rfl⟩ := hz
  obtain ⟨p', q', r', s', rfl⟩ := hw
  exact ⟨p + p', q + q', r + r', s + s', by push_cast; ring⟩

theorem int_mul {z : ℂ} (n : ℤ) (hz : z ∈ A) : n * z ∈ A := by
  obtain ⟨p, q, r, s, rfl⟩ := hz
  exact ⟨n * p, n * q, n * r, n * s, by push_cast; ring⟩

theorem mul_mem {z w : ℂ} (hz : z ∈ A) (hw : w ∈ A) : z * w ∈ A := by
  obtain ⟨p, q, r, s, rfl⟩ := hz
  have h1 := zeta_mul hw
  have h2 := zeta_mul h1
  have h3 := zeta_mul h2
  convert add_mem (add_mem (add_mem (int_mul p hw) (int_mul q h1)) (int_mul r h2))
    (int_mul s h3) using 1
  ring

theorem cos_72 : 2 * cos (2 * π / 5) = (√5 - 1) / 2 := by
  have h5 : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
  rw [show 2 * π / 5 = 2 * (π / 5) by ring, cos_two_mul, cos_pi_div_five]
  linear_combination h5 / 4

/-- `2 cos 72° = ζ + ζ⁴`. -/
theorem cos_mem : ((2 * cos (2 * π / 5) : ℝ) : ℂ) ∈ A := by
  have hinv : ζ ^ 4 = cos (2 * π / 5) - sin (2 * π / 5) * Complex.I := by
    have h0 : ζ ≠ 0 := prim.ne_zero (by norm_num)
    apply mul_left_cancel₀ h0
    have h5 : ζ * ζ ^ 4 = 1 := by rw [← pow_succ']; exact prim.pow_eq_one
    have h6 : ((sin (2 * π / 5) : ℝ) : ℂ) ^ 2 + ((cos (2 * π / 5) : ℝ) : ℂ) ^ 2 = 1 := by
      exact_mod_cast sin_sq_add_cos_sq (2 * π / 5)
    rw [h5, ζ]
    linear_combination ((sin (2 * π / 5) : ℝ) : ℂ) ^ 2 * Complex.I_sq - h6
  refine ⟨-1, 0, -1, -1, ?_⟩
  have h : ((2 * cos (2 * π / 5) : ℝ) : ℂ) = ζ + ζ ^ 4 := by
    rw [hinv, ζ]; push_cast; ring
  rw [h]
  push_cast
  linear_combination sum_zero

theorem small {ε : ℝ} (hε : 0 < ε) : ∃ z ∈ A, z ≠ 0 ∧ ‖z‖ < ε := by
  have h1 : 2 < √5 := by rw [lt_sqrt] <;> norm_num
  have h2 : √5 < 3 := by rw [sqrt_lt'] <;> norm_num
  have hw := cos_mem
  rw [cos_72] at hw
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by linarith : (√5 - 1) / 2 < 1)
  have hpos : 0 < (√5 - 1) / 2 := by linarith
  refine ⟨(((√5 - 1) / 2 : ℝ) : ℂ) ^ n, ?_, ?_, ?_⟩
  · clear hn
    induction n with
    | zero => exact ⟨1, 0, 0, 0, by simp⟩
    | succ n ih => rw [pow_succ]; exact mul_mem ih hw
  · exact pow_ne_zero _ (by exact_mod_cast hpos.ne')
  · rwa [norm_pow, Complex.norm_real, norm_of_nonneg hpos.le]

theorem not_grid : ¬ ∃ a b : ℂ, LinearIndependent ℝ ![a, b] ∧ A = grid a b := by
  rintro ⟨a, b, h, hA⟩
  have ht : Set.MapsTo (rot (2 * π / 5)) (grid a b) (grid a b) := by
    rw [← hA]
    intro z hz
    rw [rot_eq]
    exact zeta_mul hz
  obtain ⟨n, hn⟩ := trace_int h ht
  exact not_72 (angle hn)

/-- `1, ζ, ζ², ζ³` are linearly independent over the rational numbers. -/
theorem indep : LinearIndependent ℚ fun j : Fin 4 => ζ ^ (j : ℕ) := by
  have hd : (minpoly ℚ ζ).natDegree = 4 := by
    rw [← Polynomial.cyclotomic_eq_minpoly_rat prim (by norm_num), Polynomial.natDegree_cyclotomic]
    decide
  have h := linearIndependent_pow (K := ℚ) ζ
  rw [hd] at h
  exact h

/-- The matrix of multiplication by `ζ`. Column `j` holds the coordinates of `ζ · ζ^j`. -/
def M : Matrix (Fin 4) (Fin 4) ℚ := !![0, 0, 0, -1; 1, 0, 0, -1; 0, 1, 0, -1; 0, 0, 1, -1]

theorem matrix_iff (N : Matrix (Fin 4) (Fin 4) ℚ) :
    (∀ j : Fin 4, ζ * ζ ^ (j : ℕ) = ∑ i : Fin 4, (N i j : ℂ) * ζ ^ (i : ℕ)) ↔ N = M := by
  have hM (j : Fin 4) : ζ * ζ ^ (j : ℕ) = ∑ i : Fin 4, (M i j : ℂ) * ζ ^ (i : ℕ) := by
    fin_cases j <;> simp [M, Fin.sum_univ_four] <;> first | ring1 | linear_combination sum_zero
  constructor
  · intro h
    ext i j
    have h1 : ∑ i : Fin 4, (N i j - M i j) • ζ ^ (i : ℕ) = 0 := by
      have h2 := (h j).symm.trans (hM j)
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h2
      rw [← h2]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, eq_ratCast, Rat.cast_sub, sub_mul]
    exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 indep _ h1 i)
  · rintro rfl
    exact hM

/-- The claim `m8`. -/
theorem certificate :
    -- the rotation through `t` is multiplication by `cos t + i sin t`
    (∀ (t : ℝ) (z : ℂ), rot t z = (cos t + sin t * Complex.I) * z) ∧
    -- (a) if the rotation through `t` keeps the integer combinations of a basis, then `2 cos t` is
    -- one of five integers, and `t` is an integer multiple of 60 or of 90 degrees
    (∀ a b : ℂ, LinearIndependent ℝ ![a, b] → ∀ t : ℝ,
      Set.MapsTo (rot t) (grid a b) (grid a b) →
        2 * cos t ∈ ({-2, -1, 0, 1, 2} : Set ℝ) ∧
        ∃ m : ℤ, t = m * (π / 3) ∨ t = m * (π / 2)) ∧
    -- for each such multiple there is such a basis
    (∀ t : ℝ, (∃ m : ℤ, t = m * (π / 3) ∨ t = m * (π / 2)) →
      ∃ a b : ℂ, LinearIndependent ℝ ![a, b] ∧ Set.MapsTo (rot t) (grid a b) (grid a b)) ∧
    -- 72 degrees is not such a multiple, and no basis belongs to it
    (¬ ∃ m : ℤ, 2 * π / 5 = m * (π / 3) ∨ 2 * π / 5 = m * (π / 2)) ∧
    (¬ ∃ a b : ℂ, LinearIndependent ℝ ![a, b] ∧
      Set.MapsTo (rot (2 * π / 5)) (grid a b) (grid a b)) ∧
    -- (b) `ζ A` is contained in `A`
    (∀ z ∈ A, ζ * z ∈ A) ∧
    -- (c) `2 cos 72° = (√5 - 1)/2` lies in `A`
    2 * cos (2 * π / 5) = (√5 - 1) / 2 ∧ (((√5 - 1) / 2 : ℝ) : ℂ) ∈ A ∧
    -- products of elements of `A` lie in `A`
    (∀ z ∈ A, ∀ w ∈ A, z * w ∈ A) ∧
    -- `A` has elements other than 0 that are as small as one likes
    (∀ ε : ℝ, 0 < ε → ∃ z ∈ A, z ≠ 0 ∧ ‖z‖ < ε) ∧
    -- `A` is not the set of integer combinations of two independent complex numbers
    (¬ ∃ a b : ℂ, LinearIndependent ℝ ![a, b] ∧ A = grid a b) ∧
    -- exactly one rational matrix describes multiplication by `ζ` on `1, ζ, ζ², ζ³` (column `j`
    -- holds the coefficients of `ζ · ζ^j`), and its trace is -1
    (∃! N : Matrix (Fin 4) (Fin 4) ℚ,
      ∀ j : Fin 4, ζ * ζ ^ (j : ℕ) = ∑ i : Fin 4, (N i j : ℂ) * ζ ^ (i : ℕ)) ∧
    (∀ N : Matrix (Fin 4) (Fin 4) ℚ,
      (∀ j : Fin 4, ζ * ζ ^ (j : ℕ) = ∑ i : Fin 4, (N i j : ℂ) * ζ ^ (i : ℕ)) → N.trace = -1) := by
  refine ⟨rot_eq, fun a b h t ht => ?_, fun t => exists_basis, not_72, ?_, fun z => zeta_mul,
    cos_72, cos_72 ▸ cos_mem, fun z hz w hw => mul_mem hz hw, fun ε => small, not_grid,
    ⟨M, (matrix_iff M).2 rfl, fun N => (matrix_iff N).1⟩, fun N hN => ?_⟩
  · obtain ⟨n, hn⟩ := trace_int h ht
    refine ⟨?_, angle hn⟩
    rw [hn]
    rcases values hn with rfl | rfl | rfl | rfl | rfl <;> simp
  · rintro ⟨a, b, h, ht⟩
    obtain ⟨n, hn⟩ := trace_int h ht
    exact not_72 (angle hn)
  · rw [(matrix_iff N).1 hN]
    simp [M, Matrix.trace, Fin.sum_univ_four]

end Arche.Developments.WhichNumbersAreWhole.Claim8
