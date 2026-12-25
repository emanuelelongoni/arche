import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.BoatInThePainting.Claim8

open scoped RealInnerProductSpace
open Matrix

/-!
Certificate for the claim `m8` of `dev.geo.infinity.frames.boat-in-the-painting`, the problem "Is
there a place for the camera?".

The planes `E` and `E'` are Euclidean planes `ℝ²`, and the space is the Euclidean `ℝ³`. New
coordinates at right angles in a plane are a zero point `O` and an orthonormal basis `b`.
-/

/-- The Euclidean plane. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The Euclidean space of dimension 3. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The vector with the height `h` and the two other coordinates of `x`, the height first. -/
def hvec (h : ℝ) (x : E2) : Fin 3 → ℝ := ![h, x 0, x 1]

/-- The point with the coordinates `(s, t)`, for the zero point `O` and the orthonormal basis `b`. -/
noncomputable def place (O : E2) (b : OrthonormalBasis (Fin 2) ℝ E2) (s t : ℝ) : E2 :=
  O + (s • b 0 + t • b 1)

/-- The projective map given by the matrix `M` is affine: there is an affine map `g` of the plane
such that `M` sends the vector `(1, x)` to a multiple of `(1, g(x))` for every point `x`. -/
def IsAffine (M : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∃ g : E2 →ᵃ[ℝ] E2, ∀ x, ∃ c : ℝ, c ≠ 0 ∧ M *ᵥ hvec 1 x = c • hvec 1 (g x)

/-! ### Coordinates in the two planes -/

theorem hvec_add (h k : ℝ) (x y : E2) : hvec (h + k) (x + y) = hvec h x + hvec k y := by
  ext i
  fin_cases i <;> simp [hvec]

theorem hvec_smul (c h : ℝ) (x : E2) : hvec (c * h) (c • x) = c • hvec h x := by
  ext i
  fin_cases i <;> simp [hvec]

theorem hvec_eq_zero {h : ℝ} {x : E2} (h0 : hvec h x = 0) : h = 0 ∧ x = 0 := by
  have h1 := congrFun h0 0
  have h2 := congrFun h0 1
  have h3 := congrFun h0 2
  simp only [hvec, cons_val, Pi.zero_apply] at h1 h2 h3
  refine ⟨h1, ?_⟩
  ext i
  fin_cases i
  exacts [h2, h3]

/-- The last two coordinates of a vector. -/
def tl (w : Fin 3 → ℝ) : E2 := !₂[w 1, w 2]

theorem hvec_tl (w : Fin 3 → ℝ) : hvec (w 0) (tl w) = w := by
  ext i
  fin_cases i <;> simp [hvec, tl]

theorem mulVec_height (M : Matrix (Fin 3) (Fin 3) ℝ) (h : ℝ) (x : E2) :
    (M *ᵥ hvec h x) 0 = M 0 0 * h + (M 0 1 * x 0 + M 0 2 * x 1) := by
  simp only [mulVec, dotProduct, Fin.sum_univ_three, hvec, cons_val]
  ring

/-- Two orthogonal vectors of length 1 are an orthonormal basis of the plane. -/
theorem exists_onb {u v : E2} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) :
    ∃ b : OrthonormalBasis (Fin 2) ℝ E2, b 0 = u ∧ b 1 = v := by
  have ho : Orthonormal ℝ ![u, v] := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · fin_cases i
      exacts [hu, hv]
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact huv
      · exact (real_inner_comm _ _).trans huv
      · exact absurd rfl hij
  have hc : Fintype.card (Fin 2) = Module.finrank ℝ E2 := by simp
  refine ⟨(basisOfOrthonormalOfCardEqFinrank ho hc).toOrthonormalBasis (by simpa using ho), ?_, ?_⟩
    <;> simp

/-- If the first row of `M` is `(m, 0, 0)`, then the map is affine. -/
theorem affine_of_row {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.det ≠ 0) (h1 : M 0 1 = 0)
    (h2 : M 0 2 = 0) : IsAffine M := by
  have h0 : M 0 0 ≠ 0 := by
    intro h0
    apply hM
    rw [det_fin_three, h0, h1, h2]
    ring
  let L : E2 →ₗ[ℝ] E2 :=
    { toFun := fun x => (M 0 0)⁻¹ • tl (M *ᵥ hvec 0 x)
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp [tl, mulVec, dotProduct, Fin.sum_univ_three, hvec] <;> ring
      map_smul' := fun a x => by
        ext i
        fin_cases i <;> simp [tl, mulVec, dotProduct, Fin.sum_univ_three, hvec] <;> ring }
  refine ⟨L.toAffineMap + AffineMap.const ℝ E2 ((M 0 0)⁻¹ • tl (M *ᵥ hvec 1 0)), fun x =>
    ⟨M 0 0, h0, ?_⟩⟩
  have h3 : M *ᵥ hvec 1 x = M *ᵥ hvec 0 x + M *ᵥ hvec 1 0 := by
    rw [← mulVec_add, ← hvec_add, zero_add, add_zero]
  have h4 : (M *ᵥ hvec 1 x) 0 = M 0 0 := by
    rw [mulVec_height, h1, h2]
    ring
  rw [← hvec_smul, mul_one]
  conv_lhs => rw [← hvec_tl (M *ᵥ hvec 1 x), h4]
  congr 1
  change _ = M 0 0 • ((M 0 0)⁻¹ • tl (M *ᵥ hvec 0 x) + (M 0 0)⁻¹ • tl (M *ᵥ hvec 1 0))
  rw [← smul_add, smul_smul, mul_inv_cancel₀ h0, one_smul, h3]
  ext i
  fin_cases i <;> simp [tl]

/-- Part 1 for vectors: in the new coordinates `M` is a multiple of `(h, s, t) ↦ (t, p s, q h)`. -/
theorem normal_form {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.det ≠ 0) (hA : ¬ IsAffine M) :
    ∃ (O : E2) (b : OrthonormalBasis (Fin 2) ℝ E2) (O' : E2) (b' : OrthonormalBasis (Fin 2) ℝ E2)
      (p q c : ℝ), 0 < p ∧ 0 < q ∧ c ≠ 0 ∧ ∀ h s t : ℝ,
        M *ᵥ hvec h (h • O + (s • b 0 + t • b 1)) =
          c • hvec t (t • O' + ((p * s) • b' 0 + (q * h) • b' 1)) := by
  have hinj : ∀ w, M *ᵥ w = 0 → w = 0 := fun w hw => by
    by_contra h
    exact hM (exists_mulVec_eq_zero_iff.1 ⟨w, h, hw⟩)
  -- the line `ℓ` that goes to infinity has the direction `τ`, and `ν` is orthogonal to it
  have hsq : 0 < M 0 1 ^ 2 + M 0 2 ^ 2 := by
    by_contra! h
    have h1 : M 0 1 ^ 2 = 0 := by nlinarith [sq_nonneg (M 0 1), sq_nonneg (M 0 2)]
    have h2 : M 0 2 ^ 2 = 0 := by nlinarith [sq_nonneg (M 0 1), sq_nonneg (M 0 2)]
    exact hA (affine_of_row hM (pow_eq_zero_iff two_ne_zero |>.1 h1)
      (pow_eq_zero_iff two_ne_zero |>.1 h2))
  obtain ⟨N, hN, hNN⟩ : ∃ N : ℝ, 0 < N ∧ N ^ 2 = M 0 1 ^ 2 + M 0 2 ^ 2 :=
    ⟨√(M 0 1 ^ 2 + M 0 2 ^ 2), Real.sqrt_pos.2 hsq, Real.sq_sqrt hsq.le⟩
  have hN0 := hN.ne'
  let ν : E2 := !₂[M 0 1 / N, M 0 2 / N]
  let τ : E2 := !₂[-(M 0 2 / N), M 0 1 / N]
  have hunit : (M 0 1 / N) ^ 2 + (M 0 2 / N) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, ← hNN, div_self (pow_ne_zero 2 hN0)]
  have hν : ‖ν‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simpa [ν, Fin.sum_univ_two] using hunit
  have hτ : ‖τ‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simpa [τ, Fin.sum_univ_two, add_comm] using hunit
  have hτν : ⟪τ, ν⟫ = 0 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, τ, ν]
    simp
    ring
  obtain ⟨b, hb0, hb1⟩ := exists_onb hτ hν hτν
  have hτ0 : τ ≠ 0 := fun h => by simp [h] at hτ
  -- the images of a point of `ℓ`, of `τ` and of `ν`
  let Y : E2 := tl (M *ᵥ hvec 1 (-(M 0 0 / N) • ν))
  let Y1 : E2 := tl (M *ᵥ hvec 0 τ)
  let Y2 : E2 := tl (M *ᵥ hvec 0 ν)
  have e0 : M *ᵥ hvec 1 (-(M 0 0 / N) • ν) = hvec 0 Y := by
    have : (M *ᵥ hvec 1 (-(M 0 0 / N) • ν)) 0 = 0 := by
      rw [mulVec_height]
      simp only [ν, PiLp.smul_apply, smul_eq_mul, cons_val]
      field_simp
      linear_combination M 0 0 * hNN
    rw [← this, hvec_tl]
  have e1 : M *ᵥ hvec 0 τ = hvec 0 Y1 := by
    have : (M *ᵥ hvec 0 τ) 0 = 0 := by
      rw [mulVec_height]
      simp only [τ, cons_val]
      ring
    conv_rhs => rw [← this, hvec_tl]
  have e2 : M *ᵥ hvec 0 ν = hvec N Y2 := by
    have : (M *ᵥ hvec 0 ν) 0 = N := by
      rw [mulVec_height]
      simp only [ν, cons_val]
      field_simp
      linear_combination -hNN
    conv_rhs => rw [← this, hvec_tl]
  have hY1 : Y1 ≠ 0 := by
    intro h
    refine hτ0 (hvec_eq_zero (hinj (hvec 0 τ) ?_)).2
    rw [e1, h]
    ext i
    fin_cases i <;> simp [hvec]
  have hn1 : 0 < ‖Y1‖ := norm_pos_iff.2 hY1
  -- the zero point on `ℓ` is moved by `σ`
  let σ : ℝ := -(⟪Y1, Y⟫ / ‖Y1‖ ^ 2)
  let Y0 : E2 := Y + σ • Y1
  have e3 : M *ᵥ hvec 1 (-(M 0 0 / N) • ν + σ • τ) = hvec 0 Y0 := by
    have h1 : hvec 1 (-(M 0 0 / N) • ν + σ • τ) = hvec 1 (-(M 0 0 / N) • ν) + σ • hvec 0 τ := by
      rw [← hvec_smul, ← hvec_add, mul_zero, add_zero]
    rw [h1, mulVec_add, mulVec_smul, e0, e1, ← hvec_smul, ← hvec_add, mul_zero, add_zero]
  have hY0 : Y0 ≠ 0 := by
    intro h
    refine one_ne_zero (hvec_eq_zero (hinj (hvec 1 (-(M 0 0 / N) • ν + σ • τ)) ?_)).1
    rw [e3, h]
    ext i
    fin_cases i <;> simp [hvec]
  have hn0 : 0 < ‖Y0‖ := norm_pos_iff.2 hY0
  have horth : ⟪Y1, Y0⟫ = 0 := by
    simp only [Y0, σ, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
    ring
  obtain ⟨b', hb0', hb1'⟩ := exists_onb (u := ‖Y1‖⁻¹ • Y1) (v := ‖Y0‖⁻¹ • Y0)
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn1.ne'])
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn0.ne'])
    (by rw [inner_smul_left, inner_smul_right, horth, mul_zero, mul_zero])
  refine ⟨-(M 0 0 / N) • ν + σ • τ, b, N⁻¹ • Y2, b', ‖Y1‖ / N, ‖Y0‖ / N, N, div_pos hn1 hN,
    div_pos hn0 hN, hN0, fun h s t => ?_⟩
  have h1 : hvec h (h • (-(M 0 0 / N) • ν + σ • τ) + (s • τ + t • ν)) =
      h • hvec 1 (-(M 0 0 / N) • ν + σ • τ) + (s • hvec 0 τ + t • hvec 0 ν) := by
    rw [← hvec_smul, ← hvec_smul, ← hvec_smul, ← hvec_add, ← hvec_add]
    simp
  rw [hb0, hb1, hb0', hb1', h1, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, mulVec_smul, e3,
    e1, e2, ← hvec_smul, ← hvec_smul, ← hvec_smul, ← hvec_smul, ← hvec_add, ← hvec_add]
  congr 1
  · ring
  · simp only [smul_add, smul_smul]
    have k1 : N * (t * N⁻¹) = t := by field_simp
    have k2 : N * (‖Y1‖ / N * s * ‖Y1‖⁻¹) = s := by field_simp
    have k3 : N * (‖Y0‖ / N * h * ‖Y0‖⁻¹) = h := by field_simp
    rw [k1, k2, k3]
    abel

/-! ### The two planes in space -/

/-- `e`, `m`, `m'` have the length 1, `m` and `m'` are orthogonal to `e`, and neither of them is a
multiple of the other. -/
def Position (e m m' : E3) : Prop :=
  ‖e‖ = 1 ∧ ‖m‖ = 1 ∧ ‖m'‖ = 1 ∧ ⟪e, m⟫ = 0 ∧ ⟪e, m'⟫ = 0 ∧ LinearIndependent ℝ ![m, m']

/-- The place `s e + t m + (q/p) m'` of the point `(s, t)` of the painting. -/
noncomputable def painting (p q : ℝ) (e m m' : E3) (x : E2) : E3 :=
  x 0 • e + x 1 • m + (q / p) • m'

/-- The place `s' e + t' m' + p m` of the point `(s', t')` of the photograph. -/
noncomputable def photo (p : ℝ) (e m m' : E3) (y : E2) : E3 := y 0 • e + y 1 • m' + p • m

/-- For orthonormal `e`, `m` the map `(s, t) ↦ s e + t m + v` is an isometry onto the plane through
`v` with the directions `e`, `m`. -/
theorem plane_map {e m : E3} (he : ‖e‖ = 1) (hm : ‖m‖ = 1) (hem : ⟪e, m⟫ = 0) (v : E3) :
    Isometry (fun x : E2 => x 0 • e + x 1 • m + v) ∧
      Set.range (fun x : E2 => x 0 • e + x 1 • m + v) =
        (AffineSubspace.mk' v (Submodule.span ℝ {e, m}) : Set E3) ∧
      Module.finrank ℝ (Submodule.span ℝ {e, m}) = 2 := by
  have hn : ∀ a b : ℝ, ‖a • e + b • m‖ ^ 2 = a ^ 2 + b ^ 2 := fun a b => by
    rw [norm_add_sq_real, norm_smul, norm_smul, he, hm, inner_smul_left, inner_smul_right, hem,
      mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring
  refine ⟨Isometry.of_dist_eq fun x y => ?_, ?_, ?_⟩
  · rw [EuclideanSpace.dist_eq x y, dist_eq_norm, eq_comm, Real.sqrt_eq_iff_eq_sq (by positivity)
      (norm_nonneg _)]
    have h1 : x 0 • e + x 1 • m + v - (y 0 • e + y 1 • m + v) =
        (x 0 - y 0) • e + (x 1 - y 1) • m := by module
    rw [h1, hn, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  · ext P
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_pair]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x 0, x 1, by simp⟩
    · rintro ⟨a, b, h⟩
      exact ⟨!₂[a, b], by simp [h]⟩
  · have hi : LinearIndependent ℝ ![e, m] := by
      rw [LinearIndependent.pair_iff]
      intro a b h
      have h1 := hn a b
      rw [h, norm_zero] at h1
      constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]
    have h1 := finrank_span_eq_card hi
    rwa [Matrix.range_cons_cons_empty, Fintype.card_fin] at h1

theorem Position.indep {e m m' : E3} (h : Position e m m') {a b c : ℝ}
    (h0 : a • e + b • m + c • m' = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  obtain ⟨he, -, -, hem, hem', hi⟩ := h
  have h1 := congrArg (fun x => ⟪e, x⟫) h0
  simp only [inner_add_right, inner_smul_right, hem, hem', real_inner_self_eq_norm_sq, he,
    inner_zero_right] at h1
  have ha : a = 0 := by linarith
  rw [ha, zero_smul, zero_add] at h0
  exact ⟨ha, LinearIndependent.pair_iff.1 hi _ _ h0⟩

/-- The square of the distance of the lens from the point `(0, 1)` of the painting. -/
theorem dist_sq {e m m' : E3} (h : Position e m m') (p q : ℝ) :
    ‖painting p q e m m' !₂[0, 1]‖ ^ 2 = 1 + 2 * (q / p) * ⟪m, m'⟫ + (q / p) ^ 2 := by
  have h1 : painting p q e m m' !₂[0, 1] = m + (q / p) • m' := by simp [painting]
  rw [h1, norm_add_sq_real, norm_smul, h.2.1, h.2.2.1, inner_smul_right, mul_one, Real.norm_eq_abs,
    sq_abs]
  ring

/-- If the lens has the same distance from the point `(0, 1)` of the painting in two positions, the
angles between the planes are the same. -/
theorem angle_eq {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {e₁ m₁ m₁' e₂ m₂ m₂' : E3}
    (h₁ : Position e₁ m₁ m₁') (h₂ : Position e₂ m₂ m₂')
    (h : ‖painting p q e₁ m₁ m₁' !₂[0, 1]‖ = ‖painting p q e₂ m₂ m₂' !₂[0, 1]‖) :
    InnerProductGeometry.angle m₁ m₁' = InnerProductGeometry.angle m₂ m₂' := by
  have h3 := dist_sq h₁ p q
  rw [h, dist_sq h₂ p q] at h3
  have hr : 0 < q / p := div_pos hq hp
  have h4 : ⟪m₁, m₁'⟫ = ⟪m₂, m₂'⟫ := by
    apply mul_left_cancel₀ (mul_pos two_pos hr).ne'
    linarith
  rw [InnerProductGeometry.angle, InnerProductGeometry.angle, h₁.2.1, h₁.2.2.1, h₂.2.1, h₂.2.2.1,
    h4]

/-- Every angle strictly between 0 and `π` is possible. -/
theorem exists_position {θ : ℝ} (h0 : 0 < θ) (hπ : θ < Real.pi) :
    ∃ e m m' : E3, Position e m m' ∧ InnerProductGeometry.angle m m' = θ := by
  have hs := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  have hm : ‖(!₂[0, 1, 0] : E3)‖ = 1 := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have hm' : ‖(!₂[0, Real.cos θ, Real.sin θ] : E3)‖ = 1 := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  refine ⟨!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, Real.cos θ, Real.sin θ],
    ⟨by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three], hm, hm',
      by simp [PiLp.inner_apply, Fin.sum_univ_three],
      by simp [PiLp.inner_apply, Fin.sum_univ_three], ?_⟩, ?_⟩
  · rw [LinearIndependent.pair_iff]
    intro a b h
    have h1 := congrArg (fun x : E3 => x 1) h
    have h2 := congrArg (fun x : E3 => x 2) h
    simp at h1 h2
    have hb := h2.resolve_right hs.ne'
    rw [hb, zero_mul, add_zero] at h1
    exact ⟨h1, hb⟩
  · rw [InnerProductGeometry.angle, hm, hm']
    have h1 : ⟪(!₂[0, 1, 0] : E3), !₂[0, Real.cos θ, Real.sin θ]⟫ = Real.cos θ := by
      simp [PiLp.inner_apply, Fin.sum_univ_three]
    rw [h1, mul_one, div_one, Real.arccos_cos h0.le hπ.le]

/-- The claim `m8`. -/
theorem certificate :
    -- new coordinates with a zero point and an orthonormal basis do not change distances
    (∀ (O : E2) (b : OrthonormalBasis (Fin 2) ℝ E2),
      Isometry (fun x : E2 => place O b (x 0) (x 1)) ∧
      Function.Bijective (fun x : E2 => place O b (x 0) (x 1))) ∧
    -- Part 1: let `f` be given by an invertible matrix, the height first, and not affine
    (∀ M : Matrix (Fin 3) (Fin 3) ℝ, M.det ≠ 0 → ¬ IsAffine M →
      ∃ (O : E2) (b : OrthonormalBasis (Fin 2) ℝ E2) (O' : E2)
        (b' : OrthonormalBasis (Fin 2) ℝ E2) (p q : ℝ), 0 < p ∧ 0 < q ∧
        -- exactly the points with `t = 0` go to infinity
        (∀ s t : ℝ, (M *ᵥ hvec 1 (place O b s t)) 0 = 0 ↔ t = 0) ∧
        -- the points at infinity go to the line `t' = 0`, or to infinity
        (∀ s t : ℝ, t ≠ 0 → ∃ c : ℝ, c ≠ 0 ∧
          M *ᵥ hvec 0 (s • b 0 + t • b 1) = c • hvec 1 (place O' b' (p * s / t) 0)) ∧
        -- the point `(s, t)` goes to `(p s / t, q / t)`
        (∀ s t : ℝ, t ≠ 0 → ∃ c : ℝ, c ≠ 0 ∧
          M *ᵥ hvec 1 (place O b s t) = c • hvec 1 (place O' b' (p * s / t) (q / t))) ∧
        -- the same for all vectors: up to a factor, `(h, s, t)` goes to `(t, p s, q h)`
        ∃ c : ℝ, c ≠ 0 ∧ ∀ h s t : ℝ, M *ᵥ hvec h (h • O + (s • b 0 + t • b 1)) =
          c • hvec t (t • O' + ((p * s) • b' 0 + (q * h) • b' 1))) ∧
    -- Part 2: the lens is the zero of `ℝ³`
    (∀ p q : ℝ, 0 < p → 0 < q → ∀ e m m' : E3, Position e m m' →
      -- the painting and the photograph are put isometrically onto planes that do not contain 0
      (Isometry (painting p q e m m') ∧
        Set.range (painting p q e m m') =
          (AffineSubspace.mk' ((q / p) • m') (Submodule.span ℝ {e, m}) : Set E3) ∧
        Module.finrank ℝ (Submodule.span ℝ {e, m}) = 2 ∧
        0 ∉ Set.range (painting p q e m m')) ∧
      (Isometry (photo p e m m') ∧
        Set.range (photo p e m m') =
          (AffineSubspace.mk' (p • m) (Submodule.span ℝ {e, m'}) : Set E3) ∧
        Module.finrank ℝ (Submodule.span ℝ {e, m'}) = 2 ∧
        0 ∉ Set.range (photo p e m m')) ∧
      -- the place of `(p s / t, q / t)` is `p / t` times the place of `(s, t)`, and no other point
      -- of the second plane lies on the line through 0 and the place of `(s, t)`
      (∀ s t : ℝ, t ≠ 0 →
        photo p e m m' !₂[p * s / t, q / t] = (p / t) • painting p q e m m' !₂[s, t] ∧
        ∀ y : E2, photo p e m m' y ∈ Submodule.span ℝ {painting p q e m m' !₂[s, t]} ↔
          y = !₂[p * s / t, q / t]) ∧
      -- for `t = 0` this line does not meet the second plane
      (∀ (s : ℝ) (y : E2),
        photo p e m m' y ∉ Submodule.span ℝ {painting p q e m m' !₂[s, 0]})) ∧
    -- Part 3: each angle strictly between 0 and `π` is possible
    (∀ θ : ℝ, 0 < θ → θ < Real.pi →
      ∃ e m m' : E3, Position e m m' ∧ InnerProductGeometry.angle m m' = θ) ∧
    -- different angles give different distances of the lens from the point `(0, 1)` of the painting,
    -- and so there are infinitely many positions
    (∀ p q : ℝ, 0 < p → 0 < q →
      (∀ e₁ m₁ m₁' e₂ m₂ m₂' : E3, Position e₁ m₁ m₁' → Position e₂ m₂ m₂' →
        ‖painting p q e₁ m₁ m₁' !₂[0, 1]‖ = ‖painting p q e₂ m₂ m₂' !₂[0, 1]‖ →
        InnerProductGeometry.angle m₁ m₁' = InnerProductGeometry.angle m₂ m₂') ∧
      {d : ℝ | ∃ e m m' : E3, Position e m m' ∧
        d = ‖painting p q e m m' !₂[0, 1]‖}.Infinite) := by
  refine ⟨fun O b => ?_, fun M hM hA => ?_, fun p q hp hq e m m' h => ?_,
    fun θ h0 hπ => exists_position h0 hπ, fun p q hp hq =>
      ⟨fun _ _ _ _ _ _ h₁ h₂ h => angle_eq hp hq h₁ h₂ h, ?_⟩⟩
  · have h1 : (fun x : E2 => place O b (x 0) (x 1)) =
        (IsometryEquiv.addLeft O) ∘ b.repr.symm := by
      funext x
      simp [place, ← b.sum_repr_symm, Fin.sum_univ_two]
    rw [h1]
    exact ⟨(IsometryEquiv.addLeft O).isometry.comp b.repr.symm.isometry,
      (IsometryEquiv.addLeft O).bijective.comp b.repr.symm.bijective⟩
  · obtain ⟨O, b, O', b', p, q, c, hp, hq, hc, hM'⟩ := normal_form hM hA
    have h1 : ∀ s t : ℝ, M *ᵥ hvec 1 (place O b s t) =
        c • hvec t (t • O' + ((p * s) • b' 0 + q • b' 1)) := fun s t => by
      have := hM' 1 s t
      rwa [one_smul, mul_one] at this
    refine ⟨O, b, O', b', p, q, hp, hq, fun s t => ?_, fun s t ht => ⟨c * t, mul_ne_zero hc ht, ?_⟩,
      fun s t ht => ⟨c * t, mul_ne_zero hc ht, ?_⟩, c, hc, hM'⟩
    · rw [h1]
      simp [hvec, hc]
    · have h2 := hM' 0 s t
      rw [zero_smul, zero_add, mul_zero] at h2
      rw [h2, mul_smul c t, ← hvec_smul t, mul_one, place, smul_add t, smul_add t, smul_smul, smul_smul,
        mul_div_cancel₀ _ ht, mul_zero]
    · rw [h1, mul_smul c t, ← hvec_smul t, mul_one, place, smul_add t, smul_add t, smul_smul, smul_smul,
        mul_div_cancel₀ _ ht, mul_div_cancel₀ _ ht]
  · have hp0 := hp.ne'
    have hq0 := hq.ne'
    obtain ⟨a1, a2, a3⟩ := plane_map h.1 h.2.1 h.2.2.2.1 ((q / p) • m')
    obtain ⟨b1, b2, b3⟩ := plane_map h.1 h.2.2.1 h.2.2.2.2.1 (p • m)
    -- a point of the second plane on the line through 0 and the place of `(s, t)`
    have key : ∀ (s t c : ℝ) (y : E2), c • painting p q e m m' !₂[s, t] = photo p e m m' y →
        c * s = y 0 ∧ c * t = p ∧ c * (q / p) = y 1 := by
      intro s t c y hc
      have h1 : (c * s - y 0) • e + (c * t - p) • m + (c * (q / p) - y 1) • m' = 0 := by
        rw [← sub_eq_zero.2 hc]
        simp only [painting, photo, cons_val_zero, cons_val_one]
        module
      obtain ⟨h2, h3, h4⟩ := h.indep h1
      exact ⟨sub_eq_zero.1 h2, sub_eq_zero.1 h3, sub_eq_zero.1 h4⟩
    have hmul : ∀ s t : ℝ, t ≠ 0 →
        photo p e m m' !₂[p * s / t, q / t] = (p / t) • painting p q e m m' !₂[s, t] := by
      intro s t ht
      simp only [painting, photo, cons_val_zero, cons_val_one, smul_add, smul_smul]
      have k1 : p / t * s = p * s / t := by ring
      have k2 : p / t * t = p := by field_simp
      have k3 : p / t * (q / p) = q / t := by field_simp
      rw [k1, k2, k3]
      abel
    refine ⟨⟨a1, a2, a3, ?_⟩, ⟨b1, b2, b3, ?_⟩, fun s t ht => ⟨hmul s t ht, fun y => ?_⟩,
      fun s y hy => ?_⟩
    · rintro ⟨x, hx⟩
      exact div_ne_zero hq0 hp0 (h.indep hx).2.2
    · rintro ⟨y, hy⟩
      refine hp0 (h.indep (a := y 0) (b := p) (c := y 1) ?_).2.1
      rw [← hy, photo]
      abel
    · rw [Submodule.mem_span_singleton]
      constructor
      · rintro ⟨c, hc⟩
        obtain ⟨h1, h2, h3⟩ := key s t c y hc
        have h4 : c = p / t := by rw [eq_div_iff ht, h2]
        ext i
        fin_cases i
        · change y 0 = p * s / t
          rw [← h1, h4]
          ring
        · change y 1 = q / t
          rw [← h3, h4]
          field_simp
      · rintro rfl
        exact ⟨_, (hmul s t ht).symm⟩
    · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hy
      have h1 := (key s 0 c y hc).2.1
      rw [mul_zero] at h1
      exact hp0 h1.symm
  · have h1 : ∀ θ : Set.Ioo (0 : ℝ) Real.pi, ∃ d : ℝ, ∃ e m m' : E3, Position e m m' ∧
        InnerProductGeometry.angle m m' = θ ∧ d = ‖painting p q e m m' !₂[0, 1]‖ := fun θ => by
      obtain ⟨e, m, m', h2, h3⟩ := exists_position θ.2.1 θ.2.2
      exact ⟨_, e, m, m', h2, h3, rfl⟩
    choose d hd using h1
    have : Infinite (Set.Ioo (0 : ℝ) Real.pi) := (Set.Ioo_infinite Real.pi_pos).to_subtype
    refine Set.infinite_of_injective_forall_mem (f := d) (fun θ₁ θ₂ h => ?_) fun θ => ?_
    · obtain ⟨e₁, m₁, m₁', h₁, k₁, l₁⟩ := hd θ₁
      obtain ⟨e₂, m₂, m₂', h₂, k₂, l₂⟩ := hd θ₂
      exact Subtype.ext (by
        rw [← k₁, ← k₂, angle_eq hp hq h₁ h₂ (by rw [← l₁, ← l₂, h])])
    · obtain ⟨e, m, m', h₁, -, h₂⟩ := hd θ
      exact ⟨e, m, m', h₁, h₂⟩

end Arche.Developments.BoatInThePainting.Claim8
