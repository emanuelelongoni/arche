import Arche.Lessons.Next.N10Shapes.Parts
import Arche.Lessons.PlaneGeometry.Fermat
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-!
# The shortest roads

Certificates for `geo.shapes.well.proof` and `x.geo.shapes.around.solution`. The theorem on the
point with the smallest sum of distances is imported from `PlaneGeometry.Fermat`, where the plane is
`EuclideanSpace ℝ (Fin 2)`; an isometry carries it to `ℂ`.
-/

noncomputable section
namespace Arche.Lessons.Next.N10Shapes.Well
open Complex ComplexConjugate Parts
open scoped RealInnerProductSpace

/-- The sum of the distances from `p` to the three points. -/
def S (a b c p : ℂ) : ℝ := ‖p - a‖ + ‖p - b‖ + ‖p - c‖

/-- The unit vector from `p` towards `a`. -/
def dir (a p : ℂ) : ℂ := (‖a - p‖⁻¹ : ℝ) • (a - p)

/-! ### The theorem on the smallest sum, in `ℂ` -/

/-- An isometry between `ℂ` and the plane of the imported theorem. -/
def L : ℂ ≃ₗᵢ[ℝ] PlaneGeometry.Fermat.V := orthonormalBasisOneI.repr

lemma S_L (a b c p : ℂ) : PlaneGeometry.Fermat.S (L a) (L b) (L c) (L p) = S a b c p := by
  simp only [PlaneGeometry.Fermat.S, S, ← map_sub, LinearIsometryEquiv.norm_map,
    norm_sub_rev p]

lemma cosine_L (p a b : ℂ) :
    PlaneGeometry.Fermat.cosine (L p) (L a) (L b) = ⟪dir a p, dir b p⟫ := by
  simp only [PlaneGeometry.Fermat.cosine, PlaneGeometry.Fermat.U, ← map_sub,
    LinearIsometryEquiv.norm_map, ← map_smul, LinearIsometryEquiv.inner_map_map, dir]

lemma cos_angle (p a b : ℂ) :
    ⟪dir a p, dir b p⟫ = Real.cos (EuclideanGeometry.angle a p b) := by
  rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle, dir, dir, real_inner_smul_left,
    real_inner_smul_right, vsub_eq_sub, vsub_eq_sub, div_eq_mul_inv, mul_inv]
  ring

lemma cos_third : Real.cos (2 * Real.pi / 3) = -1/2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]; norm_num

lemma third_mem : 2 * Real.pi / 3 ∈ Set.Icc 0 Real.pi :=
  ⟨by positivity, by linarith [Real.pi_pos]⟩
lemma angle_mem (p a b : ℂ) : EuclideanGeometry.angle a p b ∈ Set.Icc 0 Real.pi :=
  ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩

lemma small_iff (p a b : ℂ) :
    EuclideanGeometry.angle a p b < 2 * Real.pi / 3 ↔ -1/2 < ⟪dir a p, dir b p⟫ := by
  rw [cos_angle, ← cos_third]
  exact (Real.strictAntiOn_cos.lt_iff_gt third_mem (angle_mem p a b)).symm

lemma third_iff (p a b : ℂ) :
    EuclideanGeometry.angle a p b = 2 * Real.pi / 3 ↔ ⟪dir a p, dir b p⟫ = -1/2 := by
  rw [cos_angle, ← cos_third]
  exact (Real.injOn_cos.eq_iff (angle_mem p a b) third_mem).symm

variable {a b c : ℂ}

/-- Three points that do not lie on one line. -/
lemma triangle_L (H : F a b c ≠ 0) :
    PlaneGeometry.Fermat.triangle (L a) (L b) (L c) := by
  rintro f d ⟨r, hr⟩ ⟨s, hs⟩ ⟨t, ht⟩
  refine H ?_
  have pull {x : ℂ} {q : ℝ} (h : L x - f = q • d) : x = L.symm f + q * L.symm d := by
    have := congrArg L.symm h
    rw [map_sub, map_smul, L.symm_apply_apply, real_smul] at this
    linear_combination this
  rw [pull hr, pull hs, pull ht, F_shift, F]
  simp; ring

lemma ne_of_F (H : F a b c ≠ 0) : a ≠ b ∧ b ≠ c ∧ c ≠ a := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> refine H ?_ <;>
    simp only [F, add_im, mul_im, conj_re, conj_im] <;> ring

/-- `geo.plane.fermat` in `ℂ`. -/
lemma fermat (H : F a b c ≠ 0) :
    (EuclideanGeometry.angle b a c < 2 * Real.pi / 3 →
      EuclideanGeometry.angle c b a < 2 * Real.pi / 3 →
      EuclideanGeometry.angle a c b < 2 * Real.pi / 3 →
      ∃ f, (∀ p, p ≠ f → S a b c f < S a b c p) ∧ a ≠ f ∧ b ≠ f ∧ c ≠ f ∧
        ⟪dir a f, dir b f⟫ = -1/2 ∧ ⟪dir b f, dir c f⟫ = -1/2 ∧ ⟪dir c f, dir a f⟫ = -1/2) ∧
    (2 * Real.pi / 3 ≤ EuclideanGeometry.angle b a c → ∀ p, p ≠ a → S a b c a < S a b c p) := by
  obtain ⟨h1, h2⟩ := PlaneGeometry.Fermat.fermat (L a) (L b) (L c) (triangle_L H)
  rw [cosine_L, cosine_L, cosine_L] at h1
  rw [cosine_L] at h2
  constructor
  · intro ha hb hc
    obtain ⟨f, m, af, bf, cf, e⟩ := h1 ((small_iff _ _ _).1 ha) ((small_iff _ _ _).1 hb)
      ((small_iff _ _ _).1 hc)
    obtain ⟨f, rfl⟩ := L.surjective f
    rw [cosine_L, cosine_L, cosine_L] at e
    refine ⟨f, fun p hp => ?_, L.injective.ne_iff.1 af, L.injective.ne_iff.1 bf,
      L.injective.ne_iff.1 cf, e⟩
    have := m (L p) (L.injective.ne hp)
    rwa [S_L, S_L] at this
  · intro ha p hp
    have := h2 (not_lt.1 fun k => absurd ((small_iff _ _ _).2 k) (not_lt.2 ha)) (L p)
      (L.injective.ne hp)
    rwa [S_L, S_L] at this

/-! ### Step 1 -/

lemma three_Q (p : ℂ) : (a - p) + ω ^ 2 * (b - p) + ω * (c - p) = 3 * Q a b c := by
  unfold Q; linear_combination -p * sum_ω

/-- Turning two of the arrows does not change the lengths. -/
lemma S_turn (p : ℂ) : S a b c p = ‖a - p‖ + ‖ω ^ 2 * (b - p)‖ + ‖ω * (c - p)‖ := by
  rw [S, norm_mul, norm_mul, norm_pow, norm_ω, norm_sub_rev p, norm_sub_rev p, norm_sub_rev p]
  ring

lemma norm_three_Q : ‖3 * Q a b c‖ = 3 * ‖Q a b c‖ := by rw [norm_mul]; norm_num

/-- Part (a). -/
lemma bound (p : ℂ) : 3 * ‖Q a b c‖ ≤ S a b c p := by
  rw [S_turn, ← norm_three_Q, ← three_Q p]
  exact norm_add₃_le

/-- The length of a sum is the sum of the lengths exactly for multiples of one number with
factors at least `0`. -/
lemma equality (x y z : ℂ) : ‖x‖ + ‖y‖ + ‖z‖ = ‖x + y + z‖ ↔
    ∃ v : ℂ, ∃ r s t : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ 0 ≤ t ∧ x = r * v ∧ y = s * v ∧ z = t * v := by
  constructor
  · intro e
    set w := x + y + z with hw
    by_cases w0 : w = 0
    · rw [w0, norm_zero] at e
      have hx : x = 0 := norm_eq_zero.1 (by linarith [norm_nonneg x, norm_nonneg y, norm_nonneg z])
      have hy : y = 0 := norm_eq_zero.1 (by linarith [norm_nonneg x, norm_nonneg y, norm_nonneg z])
      have hz : z = 0 := norm_eq_zero.1 (by linarith [norm_nonneg x, norm_nonneg y, norm_nonneg z])
      exact ⟨0, 0, 0, 0, le_rfl, le_rfl, le_rfl, by simp [hx], by simp [hy], by simp [hz]⟩
    · have n : 0 < ‖w‖ := norm_pos_iff.2 w0
      have s : ⟪x, w⟫ + ⟪y, w⟫ + ⟪z, w⟫ = ‖w‖ * ‖w‖ := by
        rw [← inner_add_left, ← inner_add_left, ← hw, real_inner_self_eq_norm_mul_norm]
      have s' : ‖x‖ * ‖w‖ + ‖y‖ * ‖w‖ + ‖z‖ * ‖w‖ = ‖w‖ * ‖w‖ := by rw [← e]; ring
      have ix := real_inner_le_norm x w
      have iy := real_inner_le_norm y w
      have iz := real_inner_le_norm z w
      have mult {u : ℂ} (h : ⟪u, w⟫ = ‖u‖ * ‖w‖) : u = (‖u‖ / ‖w‖ : ℝ) * w := by
        have := inner_eq_norm_mul_iff_real.1 h
        rw [real_smul, real_smul] at this
        have nc : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast n.ne'
        push_cast; field_simp; rw [mul_comm]; exact this
      exact ⟨w, ‖x‖ / ‖w‖, ‖y‖ / ‖w‖, ‖z‖ / ‖w‖, by positivity, by positivity, by positivity,
        mult (by linarith), mult (by linarith), mult (by linarith)⟩
  · rintro ⟨v, r, s, t, hr, hs, ht, rfl, rfl, rfl⟩
    rw [← add_mul, ← add_mul, ← ofReal_add, ← ofReal_add, norm_mul, norm_mul, norm_mul, norm_mul,
      norm_real, norm_real, norm_real, norm_real, Real.norm_of_nonneg hr, Real.norm_of_nonneg hs,
      Real.norm_of_nonneg ht, Real.norm_of_nonneg (by positivity)]
    ring

/-- The case of equality in part (a). -/
lemma bound_eq (p : ℂ) : S a b c p = 3 * ‖Q a b c‖ ↔
    ∃ v : ℂ, ∃ r s t : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ 0 ≤ t ∧
      a - p = r * v ∧ ω ^ 2 * (b - p) = s * v ∧ ω * (c - p) = t * v := by
  rw [S_turn, ← norm_three_Q, ← three_Q p, equality]

/-! ### Step 2 -/

lemma norm_dir {x p : ℂ} (h : x ≠ p) : ‖dir x p‖ = 1 := by
  have : ‖x - p‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 h)
  rw [dir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ this]

lemma dir_mul (x p : ℂ) : x - p = ‖x - p‖ * dir x p := by
  by_cases h : x = p
  · simp [h]
  have : ‖x - p‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 h)
  rw [dir, ← real_smul, smul_inv_smul₀ this]

/-- Unit vectors with the angle `120°` arise by the turn `ω` or by the turn `ω²`. -/
lemma turn_or {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : ⟪u, v⟫ = -1/2) :
    v = ω * u ∨ v = ω ^ 2 * u := by
  have uu : u * conj u = 1 := by rw [mul_conj, normSq_eq_norm_sq, hu]; simp
  set z := conj u * v with hz
  have v_eq : v = z * u := by rw [hz]; linear_combination -v * uu
  have re : z.re = -1/2 := by rw [hz, mul_comm, ← Complex.inner, h]
  have n : z.re ^ 2 + z.im ^ 2 = 1 := by
    have : ‖z‖ ^ 2 = 1 := by rw [hz, norm_mul, RCLike.norm_conj, hu, hv]; norm_num
    rw [Complex.sq_norm, normSq_apply] at this; linarith
  have im : (z.im - √3/2) * (z.im + √3/2) = 0 := by
    rw [re] at n; linear_combination n - sq3 / 4
  rcases mul_eq_zero.1 im with k | k
  · left
    rw [v_eq, show z = ω from Complex.ext (by rw [re, ω_re]) (by rw [ω_im]; linarith)]
  · right
    rw [v_eq, show z = ω ^ 2 from by
      rw [← conj_ω]
      exact Complex.ext (by rw [re, conj_re, ω_re]) (by rw [conj_im, ω_im]; linarith)]

/-- The point `f` of the theorem of Fermat, seen in counterclockwise order: the unit vectors are
`u`, `ωu`, `ω²u`. -/
lemma star (H : 0 < F a b c) (ha : EuclideanGeometry.angle b a c < 2 * Real.pi / 3)
    (hb : EuclideanGeometry.angle c b a < 2 * Real.pi / 3)
    (hc : EuclideanGeometry.angle a c b < 2 * Real.pi / 3) :
    ∃ f u : ℂ, ∃ r s t : ℝ, (∀ p, p ≠ f → S a b c f < S a b c p) ∧ ‖u‖ = 1 ∧
      0 < r ∧ 0 < s ∧ 0 < t ∧ a - f = r * u ∧ b - f = s * (ω * u) ∧ c - f = t * (ω ^ 2 * u) := by
  obtain ⟨f, m, af, bf, cf, e1, e2, e3⟩ := (fermat H.ne').1 ha hb hc
  have ra : 0 < ‖a - f‖ := norm_pos_iff.2 (sub_ne_zero.2 af)
  have rb : 0 < ‖b - f‖ := norm_pos_iff.2 (sub_ne_zero.2 bf)
  have rc : 0 < ‖c - f‖ := norm_pos_iff.2 (sub_ne_zero.2 cf)
  have na := norm_dir af
  have nb := norm_dir bf
  have nc := norm_dir cf
  have da := dir_mul a f
  have db := dir_mul b f
  have dc := dir_mul c f
  have differ : dir b f ≠ dir c f := by
    intro k
    rw [k, real_inner_self_eq_norm_sq, nc] at e2; norm_num at e2
  have t1 := turn_or na nb e1
  have t2 := turn_or na nc (by rw [real_inner_comm]; exact e3)
  refine ⟨f, dir a f, ‖a - f‖, ‖b - f‖, ‖c - f‖, m, na, ra, rb, rc, da, ?_⟩
  rcases t1 with k1 | k1 <;> rcases t2 with k2 | k2
  · exact absurd (k1.trans k2.symm) differ
  · rw [← k1, ← k2]; exact ⟨db, dc⟩
  · -- the clockwise order is excluded
    exfalso
    set u := dir a f with hu
    set r := ‖a - f‖
    set s := ‖b - f‖
    set t := ‖c - f‖
    rw [k1] at db
    rw [k2] at dc
    have e := F_shift (a - f) (b - f) (c - f) f
    rw [add_sub_cancel, add_sub_cancel, add_sub_cancel, da, db, dc] at e
    have uu : conj u * u = 1 := by rw [mul_comm, mul_conj, normSq_eq_norm_sq, na]; simp
    have val : conj ((r:ℂ) * u) * (s * (ω ^ 2 * u)) + conj ((s:ℂ) * (ω ^ 2 * u)) * (t * (ω * u))
        + conj ((t:ℂ) * (ω * u)) * (r * u) = ((r * s + s * t + t * r : ℝ) : ℂ) * ω ^ 2 := by
      simp only [map_mul, map_pow, conj_ofReal, conj_ω]
      push_cast
      linear_combination ((r * s + s * t + t * r : ℂ) * ω ^ 2) * uu
        + (s * t * ω ^ 2 : ℂ) * conj u * u * cube_ω
    have i2 : (ω ^ 2).im = -(√3 / 2) := by rw [← conj_ω, conj_im, ω_im]
    unfold F at H e
    rw [val, im_ofReal_mul, i2] at e
    have : 0 < (r * s + s * t + t * r) * √3 := by positivity
    linarith
  · exact absurd (k1.trans k2.symm) differ

/-- Equality holds at `f`. -/
lemma at_star {f u : ℂ} {r s t : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (ea : a - f = r * u) (eb : b - f = s * (ω * u)) (ec : c - f = t * (ω ^ 2 * u)) :
    S a b c f = 3 * ‖Q a b c‖ := by
  rw [bound_eq]
  refine ⟨u, r, s, t, hr.le, hs.le, ht.le, ea, ?_, ?_⟩
  · rw [eb]; linear_combination s * u * cube_ω
  · rw [ec]; linear_combination t * u * cube_ω

/-! ### Step 3 -/

lemma value : 9 * ‖Q a b c‖ ^ 2 =
    (‖b - c‖ ^ 2 + ‖c - a‖ ^ 2 + ‖a - b‖ ^ 2) / 2 + 2 * √3 * F a b c := by
  rw [sum_sq, F_eq]
  linear_combination -3 / 2 * (‖Q a b c‖ ^ 2 - ‖P a b c‖ ^ 2) * sq3

/-! ### Step 4 -/

lemma S_corner : S a b c a = ‖a - b‖ + ‖a - c‖ := by simp [S]

/-- At `a` the bound is reached exactly if the angle is `120°`. -/
lemma corner_iff (H : 0 < F a b c) :
    S a b c a = 3 * ‖Q a b c‖ ↔ EuclideanGeometry.angle b a c = 2 * Real.pi / 3 := by
  obtain ⟨ab, -, ca⟩ := ne_of_F H.ne'
  have nb := norm_dir ab.symm
  have nc := norm_dir ca
  have db := dir_mul b a
  have dc := dir_mul c a
  have rb : 0 < ‖b - a‖ := norm_pos_iff.2 (sub_ne_zero.2 ab.symm)
  have rc : 0 < ‖c - a‖ := norm_pos_iff.2 (sub_ne_zero.2 ca)
  rw [third_iff, bound_eq]
  constructor
  · rintro ⟨v, r, s, t, -, hs, ht, -, h2, h3⟩
    -- the direction of `c - a` is that of `b - a`, turned by `ω`
    have v0 : v ≠ 0 := by
      rintro rfl
      rw [mul_zero] at h3
      exact (mul_ne_zero ω_ne (sub_ne_zero.2 ca)) h3
    have nv : 0 < ‖v‖ := norm_pos_iff.2 v0
    have mb : b - a = s * (ω * v) := by linear_combination ω * h2 - (b - a) * cube_ω
    have mc : c - a = t * (ω ^ 2 * v) := by linear_combination ω ^ 2 * h3 - (c - a) * cube_ω
    have lb : ‖b - a‖ = s * ‖v‖ := by
      rw [mb, norm_mul, norm_mul, norm_ω, norm_real, Real.norm_of_nonneg hs, one_mul]
    have lc : ‖c - a‖ = t * ‖v‖ := by
      rw [mc, norm_mul, norm_mul, norm_pow, norm_ω, norm_real, Real.norm_of_nonneg ht]; ring
    have s0 : s ≠ 0 := by rintro rfl; rw [lb] at rb; simp at rb
    have t0 : t ≠ 0 := by rintro rfl; rw [lc] at rc; simp at rc
    have i : ⟪b - a, c - a⟫ = s * t * ‖v‖ ^ 2 * (-1/2) := by
      have vv : ((‖v‖ ^ 2 : ℝ) : ℂ) = conj v * v := by
        rw [mul_comm, mul_conj, normSq_eq_norm_sq]
      rw [Complex.inner, mul_comm, mb, mc, show conj ((s:ℂ) * (ω * v)) * (t * (ω ^ 2 * v)) =
        ((s * t * ‖v‖ ^ 2 : ℝ) : ℂ) * ω by
          rw [ofReal_mul, vv]
          simp only [map_mul, conj_ofReal, conj_ω]; push_cast
          linear_combination s * t * conj v * v * ω * cube_ω, re_ofReal_mul, ω_re]
    rw [dir, dir, real_inner_smul_left, real_inner_smul_right, i, lb, lc]
    field_simp
  · intro k
    have e : dir c a = ω * dir b a := by
      refine (turn_or nb nc k).resolve_right fun k => ?_
      -- the turn by `ω²` belongs to the clockwise order
      have uu : conj (dir b a) * dir b a = 1 := by
        rw [mul_comm, mul_conj, normSq_eq_norm_sq, nb]; simp
      have i2 : (ω ^ 2).im = -(√3 / 2) := by rw [← conj_ω, conj_im, ω_im]
      have : conj (b - a) * (c - a) = ((‖b - a‖ * ‖c - a‖ : ℝ) : ℂ) * ω ^ 2 := by
        rw [dc, k]
        nth_rewrite 1 [db]
        simp only [map_mul, conj_ofReal, norm_mul, norm_real, norm_norm, norm_pow, norm_ω, nb]
        push_cast
        linear_combination (‖b - a‖ * ‖c - a‖ * ω ^ 2 : ℂ) * uu
      rw [F_cross, this, im_ofReal_mul, i2] at H
      have : 0 < ‖b - a‖ * ‖c - a‖ * √3 := by positivity
      linarith
    refine ⟨ω ^ 2 * dir b a, 0, ‖b - a‖, ‖c - a‖, le_rfl, rb.le, rc.le, by simp, ?_, ?_⟩
    · linear_combination ω ^ 2 * db
    · rw [e] at dc; linear_combination ω * dc

/-- `geo.shapes.well.proof`. "In counterclockwise order the corners of a triangle" is
`0 < F a b c`, where `F` is the area with its sign (`Parts.parts`). -/
theorem well (a b c : ℂ) :
    -- (a)
    (∀ p, 3 * ‖Q a b c‖ ≤ S a b c p) ∧
    -- (b)
    (0 < F a b c → EuclideanGeometry.angle b a c < 2 * Real.pi / 3 →
      EuclideanGeometry.angle c b a < 2 * Real.pi / 3 →
      EuclideanGeometry.angle a c b < 2 * Real.pi / 3 →
      (∃! p, S a b c p = 3 * ‖Q a b c‖) ∧
      ∃ m, IsLeast (Set.range (S a b c)) m ∧ m ^ 2 = 9 * ‖Q a b c‖ ^ 2 ∧
        m ^ 2 = (‖b - c‖ ^ 2 + ‖c - a‖ ^ 2 + ‖a - b‖ ^ 2) / 2 + 2 * √3 * F a b c) ∧
    -- (c)
    (0 < F a b c → 2 * Real.pi / 3 ≤ EuclideanGeometry.angle b a c →
      (∀ p, p ≠ a → S a b c a < S a b c p) ∧ S a b c a = ‖a - b‖ + ‖a - c‖ ∧
      (EuclideanGeometry.angle b a c = 2 * Real.pi / 3 →
        ‖a - b‖ + ‖a - c‖ = 3 * ‖Q a b c‖) ∧
      (2 * Real.pi / 3 < EuclideanGeometry.angle b a c →
        3 * ‖Q a b c‖ < ‖a - b‖ + ‖a - c‖)) := by
  refine ⟨bound, fun H ha hb hc => ?_, fun H ha => ⟨(fermat H.ne').2 ha, S_corner, ?_, ?_⟩⟩
  · obtain ⟨f, u, r, s, t, m, -, hr, hs, ht, ea, eb, ec⟩ := star H ha hb hc
    have e := at_star hr hs ht ea eb ec
    refine ⟨⟨f, e, fun p hp => ?_⟩, 3 * ‖Q a b c‖, ⟨⟨f, e⟩, ?_⟩, by ring, ?_⟩
    · by_contra ne
      exact (m p ne).ne (e.trans hp.symm)
    · rintro _ ⟨p, rfl⟩; exact bound p
    · rw [← value]; ring
  · intro k; rw [← S_corner]; exact (corner_iff H).2 k
  · intro k
    rw [← S_corner]
    exact lt_of_le_of_ne (bound a) fun e => k.ne' ((corner_iff H).1 e.symm)

/-! ### The equilateral triangles around three points -/

/-- `x, y, z` are the corners of an equilateral triangle whose side lines pass through `a`, `b`,
`c`, one through each. The corner opposite the line through `a` is called `x`, and so on. -/
structure Around (a b c x y z : ℂ) : Prop where
  eq : Equilateral x y z
  ha : a ∈ line[ℝ, y, z]
  hb : b ∈ line[ℝ, z, x]
  hc : c ∈ line[ℝ, x, y]

/-- The altitude: the distance of the corner `x` from the line `y z`. -/
def altitude (x y z : ℂ) : ℝ := Metric.infDist x (line[ℝ, y, z] : Set ℂ)

/-- The unit vector perpendicular to the side opposite `x`, out of the triangle. -/
def out (x y z : ℂ) : ℂ := -((‖x - g x y z‖⁻¹ : ℝ) • (x - g x y z))

variable {x y z : ℂ}

lemma eq_next (e : Equilateral x y z) : Equilateral y z x := by
  obtain ⟨h1, h2, h3⟩ := e
  refine ⟨fun k => h1 ?_, h3, (h2.trans h3).symm⟩
  rw [k, sub_self, norm_zero] at h2
  exact sub_eq_zero.1 (norm_eq_zero.1 (h3.symm.trans h2.symm))

/-- `x - g` has the length `side/√3`. -/
lemma radius (e : Equilateral x y z) : ‖x - g x y z‖ ^ 2 = ‖x - y‖ ^ 2 / 3 := by
  have k := e.2.2
  have k' := e.2.1.trans k
  have h1 : ‖z - x‖ ^ 2 = ‖x - y‖ ^ 2 := by rw [k]
  have h2 : ‖y - z‖ ^ 2 = ‖x - y‖ ^ 2 := by rw [k']
  unfold g
  simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, add_re, add_im, div_ofNat_re,
    div_ofNat_im] at h1 h2 ⊢
  linear_combination 2/9 * h1 - 1/9 * h2

lemma radius_pos (e : Equilateral x y z) : 0 < ‖x - g x y z‖ := by
  have := radius e
  have k : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 e.1)
  by_contra! h
  rw [le_antisymm h (norm_nonneg _)] at this
  have : 0 < ‖x - y‖ ^ 2 := by positivity
  linarith

lemma radius_next (e : Equilateral x y z) : ‖y - g x y z‖ = ‖x - g x y z‖ := by
  have := radius (eq_next e)
  rw [g_next, e.2.1, e.2.2, ← radius e] at this
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this

lemma norm_out (e : Equilateral x y z) : ‖out x y z‖ = 1 := by
  rw [out, norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (radius_pos e).ne']

/-- The three unit vectors have the sum `0`. -/
lemma out_sum (e : Equilateral x y z) : out x y z + out y z x + out z x y = 0 := by
  have h1 := radius_next e
  have h2 := radius_next (eq_next e)
  rw [g_next, h1] at h2
  rw [out, out, out, g_next, g_next, g_next, h1, h2, ← neg_add, ← neg_add, ← smul_add, ← smul_add,
    show x - g x y z + (y - g x y z) + (z - g x y z) = 0 by unfold g; ring, smul_zero, neg_zero]

/-- `out x y z` is perpendicular to the side `y z`. -/
lemma out_perp (e : Equilateral x y z) : ⟪z - y, out x y z⟫ = 0 := by
  have h1 : ‖z - x‖ ^ 2 = ‖x - y‖ ^ 2 := by rw [e.2.2]
  rw [out, inner_neg_right, real_inner_smul_right, neg_eq_zero]
  refine mul_eq_zero_of_right _ ?_
  unfold g
  simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, Complex.inner, mul_re, conj_re, conj_im,
    add_re, add_im, div_ofNat_re, div_ofNat_im] at h1 ⊢
  linear_combination -1/3 * h1

lemma on_line (e : Equilateral x y z) {q : ℂ} (h : q ∈ line[ℝ, y, z]) (p : ℂ) :
    ⟪q - p, out x y z⟫ = ⟪y - p, out x y z⟫ := by
  obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 h
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, show r • (z - y) + y - p =
    r • (z - y) + (y - p) by ring, inner_add_left, real_inner_smul_left, out_perp e]
  ring

/-- For the corner `x` and a point `q` of the line `y z` the inner product is the altitude. -/
lemma altitude_eq (e : Equilateral x y z) {q : ℂ} (h : q ∈ line[ℝ, y, z]) :
    ⟪q - x, out x y z⟫ = altitude x y z := by
  -- the foot is the midpoint of `y` and `z`
  have mid : (y + z) / 2 ∈ line[ℝ, y, z] := by
    refine mem_affineSpan_pair_iff_exists_lineMap_eq.2 ⟨1/2, ?_⟩
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, real_smul]; push_cast; ring
  have r := radius_pos e
  have foot : (y + z) / 2 - x = ((3 / 2 * ‖x - g x y z‖ : ℝ) : ℂ) * out x y z := by
    have rc : (‖x - g x y z‖ : ℂ) ≠ 0 := by exact_mod_cast r.ne'
    rw [out, real_smul]; push_cast; field_simp; unfold g; ring
  have n := norm_out e
  have val : ⟪(y + z) / 2 - x, out x y z⟫ = ‖(y + z) / 2 - x‖ := by
    rw [foot, ← real_smul, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul, n,
      Real.norm_of_nonneg (by positivity)]; ring
  rw [on_line e h, ← on_line e mid]
  apply le_antisymm
  · refine (Metric.le_infDist ⟨_, mid⟩).2 fun q hq => ?_
    rw [on_line e mid, ← on_line e hq, dist_comm, dist_eq_norm]
    simpa [n] using real_inner_le_norm (q - x) (out x y z)
  · rw [val, ← dist_eq_norm, dist_comm]
    exact Metric.infDist_le_dist_of_mem mid

/-- Step 1. The sum of the three inner products is the altitude, for every `p`. -/
lemma sum_out (A : Around a b c x y z) (p : ℂ) :
    ⟪a - p, out x y z⟫ + ⟪b - p, out y z x⟫ + ⟪c - p, out z x y⟫ = altitude x y z := by
  obtain ⟨e, ha, hb, hc⟩ := A
  have e' := eq_next e
  have e'' := eq_next e'
  -- the sum does not depend on `p`
  have shift : ⟪a - p, out x y z⟫ + ⟪b - p, out y z x⟫ + ⟪c - p, out z x y⟫ =
      ⟪a - x, out x y z⟫ + ⟪b - x, out y z x⟫ + ⟪c - x, out z x y⟫ := by
    have := congrArg (fun w => ⟪x - p, w⟫) (out_sum e)
    simp only [inner_add_right, inner_zero_right] at this
    have k (q w : ℂ) : ⟪q - p, w⟫ = ⟪q - x, w⟫ + ⟪x - p, w⟫ := by
      rw [← inner_add_left, sub_add_sub_cancel]
    rw [k a, k b, k c]; linarith
  -- at the corner `x` two terms are `0`
  have hb0 : ⟪b - x, out y z x⟫ = 0 := by
    rw [on_line e' hb, ← on_line e' (right_mem_affineSpan_pair ℝ z x)]; simp
  have hc0 : ⟪c - x, out z x y⟫ = 0 := by rw [on_line e'' hc]; simp
  rw [shift, hb0, hc0, altitude_eq e ha]; ring

/-- Step 2. -/
lemma altitude_le (A : Around a b c x y z) (p : ℂ) : altitude x y z ≤ S a b c p := by
  have e' := eq_next A.eq
  have k {q w : ℂ} (h : ‖w‖ = 1) : ⟪q - p, w⟫ ≤ ‖p - q‖ := by
    have := real_inner_le_norm (q - p) w
    rwa [h, mul_one, norm_sub_rev] at this
  rw [← sum_out A p, S]
  linarith [k (q := a) (norm_out A.eq), k (q := b) (norm_out e'),
    k (q := c) (norm_out (eq_next e'))]

/-- The corner opposite the line through `f + ru`, for the lines through `f + ru`, `f + sωu`,
`f + tω²u` perpendicular to `u`, `ωu`, `ω²u`. -/
def corner (f u : ℂ) (r s t : ℝ) : ℂ :=
  f + 2 / 3 * (r + s * ω + t * ω ^ 2 - (r + s + t)) * u

lemma corner_next (f u : ℂ) (r s t : ℝ) : corner f (ω * u) s t r =
    f + 2 / 3 * ((r + s * ω + t * ω ^ 2) - (r + s + t) * ω) * u := by
  unfold corner; linear_combination 2 / 3 * r * u * cube_ω

lemma corner_next' (f u : ℂ) (r s t : ℝ) : corner f (ω ^ 2 * u) t r s =
    f + 2 / 3 * ((r + s * ω + t * ω ^ 2) - (r + s + t) * ω ^ 2) * u := by
  unfold corner; linear_combination 2 / 3 * (r + s * ω) * u * cube_ω

/-- The line of two of the corners passes through `f + ru`. -/
lemma corner_line (f u : ℂ) {r s t : ℝ} (h : 0 < r + s + t) :
    f + r * u ∈ line[ℝ, corner f (ω * u) s t r, corner f (ω ^ 2 * u) t r s] := by
  refine mem_affineSpan_pair_iff_exists_lineMap_eq.2 ⟨1/2 - (s - t) / (2 * (r + s + t)), ?_⟩
  have n : (r + s + t : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, real_smul, corner_next, corner_next']
  push_cast
  field_simp
  linear_combination -2 * r * (r + s + t) * u * sum_ω

/-- Step 3. The three lines form an equilateral triangle, `u`, `ωu`, `ω²u` point out of it, and its
altitude is `r + s + t`. -/
lemma build {f u : ℂ} {r s t : ℝ} (hu : ‖u‖ = 1) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (ea : a - f = r * u) (eb : b - f = s * (ω * u)) (ec : c - f = t * (ω ^ 2 * u)) :
    ∃ x y z, Around a b c x y z ∧ altitude x y z = S a b c f := by
  have h : 0 < r + s + t := by positivity
  have uu : ⟪u, u⟫ = (1:ℝ) := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have n1 : ‖ω * u‖ = 1 := by rw [norm_mul, norm_ω, hu, one_mul]
  have n2 : ‖ω ^ 2 * u‖ = 1 := by rw [norm_mul, norm_pow, norm_ω, hu]; norm_num
  set x := corner f u r s t with hx
  set y := corner f (ω * u) s t r with hy
  set z := corner f (ω ^ 2 * u) t r s with hz
  have hy' := corner_next f u r s t
  have hz' := corner_next' f u r s t
  rw [← hy] at hy'
  rw [← hz] at hz'
  set q := (2 / 3 * (r + s + t) : ℝ) * u with hq
  have q0 : -q ≠ 0 := by
    rw [neg_ne_zero, hq]
    exact mul_ne_zero (by exact_mod_cast (by positivity : 2 / 3 * (r + s + t) ≠ 0))
      (norm_ne_zero_iff.1 (by rw [hu]; norm_num))
  set o := f + 2 / 3 * (r + s * ω + t * ω ^ 2) * u with ho
  have xo : x = o + -q := by rw [hx, corner, ho, hq]; push_cast; ring
  have yo : y = o + ω * -q := by rw [hy', ho, hq]; push_cast; ring
  have zo : z = o + ω ^ 2 * -q := by rw [hz', ho, hq]; push_cast; ring
  have eq : Equilateral x y z := by
    rw [xo, yo, zo, equilateral_shift]; exact (turn_ccw q0).1
  have go : g x y z = o := by
    rw [xo, yo, zo]; unfold g; linear_combination -q / 3 * sum_ω
  have w4 : ω ^ 2 * (ω ^ 2 * u) = ω * u := by linear_combination ω * u * cube_ω
  have w3 : ω * (ω ^ 2 * u) = u := by linear_combination u * cube_ω
  have A : Around a b c x y z := by
    refine ⟨eq, ?_, ?_, ?_⟩
    · rw [show a = f + r * u by linear_combination ea]; exact corner_line f u h
    · have := corner_line f (ω * u) (r := s) (s := t) (t := r) (by linarith)
      rw [← mul_assoc, ← pow_two, ← mul_assoc (ω ^ 2), show ω ^ 2 * ω = 1 by
        linear_combination cube_ω, one_mul] at this
      rwa [show b = f + s * (ω * u) by linear_combination eb]
    · have := corner_line f (ω ^ 2 * u) (r := t) (s := r) (t := s) (by linarith)
      rw [w3, w4] at this
      rwa [show c = f + t * (ω ^ 2 * u) by linear_combination ec]
  -- the unit vectors out of the triangle
  have nq : ‖-q‖ = 2 / 3 * (r + s + t) := by
    rw [norm_neg, hq, norm_mul, hu, norm_real, Real.norm_of_nonneg (by positivity), mul_one]
  have nc : ((2 / 3 * (r + s + t) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : 2 / 3 * (r + s + t) ≠ 0)
  have unit {w v : ℂ} (hw : ‖w‖ = 1) (hv : v = o + w * -q) :
      -((‖v - o‖⁻¹ : ℝ) • (v - o)) = w * u := by
    rw [hv, add_sub_cancel_left, norm_mul, hw, one_mul, nq, real_smul, hq, ofReal_inv]
    field_simp
  have u1 : out x y z = u := by
    rw [out, go, unit norm_one (by rw [xo, one_mul]), one_mul]
  have u2 : out y z x = ω * u := by rw [out, g_next, go, unit norm_ω yo]
  have u3 : out z x y = ω ^ 2 * u := by
    rw [out, g_next, g_next, go, unit (by rw [norm_pow, norm_ω]; norm_num) zo]
  refine ⟨x, y, z, A, ?_⟩
  rw [← sum_out A f, u1, u2, u3, ea, eb, ec, ← real_smul, ← real_smul, ← real_smul,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, n1, n2, S, norm_sub_rev f,
    norm_sub_rev f, norm_sub_rev f, ea, eb, ec, norm_mul, norm_mul, norm_mul (t : ℂ), hu, n1, n2,
    norm_real, norm_real, norm_real, Real.norm_of_nonneg hr.le, Real.norm_of_nonneg hs.le,
    Real.norm_of_nonneg ht.le]
  ring

/-- `x.geo.shapes.around.solution`. Parts (a) and (b): the largest altitude of an equilateral
triangle around `a, b, c` is the smallest sum of distances. -/
theorem around (a b c : ℂ) (H : 0 < F a b c)
    (ha : EuclideanGeometry.angle b a c < 2 * Real.pi / 3)
    (hb : EuclideanGeometry.angle c b a < 2 * Real.pi / 3)
    (hc : EuclideanGeometry.angle a c b < 2 * Real.pi / 3) :
    (∀ x y z, Around a b c x y z → ∀ p, altitude x y z ≤ S a b c p) ∧
    ∃ m, IsGreatest {l | ∃ x y z, Around a b c x y z ∧ altitude x y z = l} m ∧
      IsLeast (Set.range (S a b c)) m := by
  refine ⟨fun x y z A => altitude_le A, ?_⟩
  obtain ⟨f, u, r, s, t, m, hu, hr, hs, ht, ea, eb, ec⟩ := star H ha hb hc
  refine ⟨S a b c f, ⟨build hu hr hs ht ea eb ec, ?_⟩, ⟨f, rfl⟩, ?_⟩
  · rintro _ ⟨x, y, z, A, rfl⟩; exact altitude_le A f
  · rintro _ ⟨p, rfl⟩
    by_cases h : p = f
    · rw [h]
    · exact (m p h).le

end Arche.Lessons.Next.N10Shapes.Well
