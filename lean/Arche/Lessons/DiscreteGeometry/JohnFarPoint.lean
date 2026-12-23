import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic

/-!
# Ellipsoids that are larger than a ball

Steps 3 and 4 of `geo.discrete.john.proof`; the certificate is in `John.lean`. An ellipsoid `c + A B` is given by a point `c` and a
linear map `A` of `ℝ ^ d`; its volume is `|det A|` times that of the unit ball `B`.
-/

namespace Arche.Lessons.DiscreteGeometry.JohnFarPoint

open Metric Set Filter Topology MeasureTheory
open scoped Pointwise

variable {d : ℕ}

/-- The space `ℝ ^ d`. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- `c + A B ⊆ K`, where `B` is the closed unit ball. -/
def Inside (K : Set (E d)) (c : E d) (A : E d →ₗ[ℝ] E d) : Prop :=
  ∀ z : E d, ‖z‖ ≤ 1 → c + A z ∈ K

/-! ### Convex sets and their supporting half-spaces -/

/-- A closed convex set is determined by its supporting half-spaces: `h_{y} ≤ h_K` on unit vectors
gives `y ∈ K`. -/
lemma mem_of_support {K : Set (E d)} (cK : Convex ℝ K) (hK : IsClosed K) (nK : K.Nonempty) {y : E d}
    (h : ∀ u : E d, ‖u‖ = 1 → ∃ k ∈ K, inner ℝ y u ≤ inner ℝ k u) : y ∈ K := by
  by_contra hy
  obtain ⟨f, r, hf, hr⟩ := geometric_hahn_banach_closed_point cK hK hy
  obtain ⟨v, rfl⟩ := (InnerProductSpace.toDual ℝ (E d)).surjective f
  simp only [InnerProductSpace.toDual_apply_apply] at hf hr
  have v0 : v ≠ 0 := by
    rintro rfl
    obtain ⟨k, hk⟩ := nK
    have := hf k hk
    simp only [inner_zero_left] at this hr; linarith
  have nv : 0 < ‖v‖ := norm_pos_iff.2 v0
  obtain ⟨k, hk, hyk⟩ := h (‖v‖⁻¹ • v) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ nv.ne'])
  rw [real_inner_smul_right, real_inner_smul_right] at hyk
  have h1 := le_of_mul_le_mul_left hyk (inv_pos.2 nv)
  have h2 := hf k hk
  rw [real_inner_comm] at h2 hr
  linarith

/-! ### The ellipsoid with one special half-axis -/

/-- The linear map that multiplies by `a` in the direction of `e` and by `b` in the orthogonal
directions. -/
noncomputable def stretch (e : E d) (a b : ℝ) : E d →ₗ[ℝ] E d :=
  b • LinearMap.id + (a - b) • (innerₛₗ ℝ e).smulRight e

lemma stretch_apply (e : E d) (a b : ℝ) (z : E d) :
    stretch e a b z = b • z + ((a - b) * inner ℝ e z) • e := by
  simp [stretch, smul_smul]

/-- `det = a b^(d-1)`. -/
lemma det_stretch {e : E d} (he : ‖e‖ = 1) {a b : ℝ} (hb : b ≠ 0) :
    LinearMap.det (stretch e a b) = a * b ^ (d - 1) := by
  have h : stretch e a b =
      b • LinearMap.transvection (((a - b) / b) • (innerₛₗ ℝ e)) e := by
    ext1 z
    rw [stretch_apply]
    simp only [LinearMap.smul_apply, LinearMap.transvection.apply, innerₛₗ_apply_apply, smul_add,
      smul_smul, smul_eq_mul]
    congr 2; field_simp
  have d0 : d ≠ 0 := by
    rintro rfl
    have : e = 0 := Subsingleton.elim _ _
    simp [this] at he
  rw [h, LinearMap.det_smul, LinearMap.transvection.det]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero d0
  simp only [finrank_euclideanSpace, Fintype.card_fin, LinearMap.smul_apply, innerₛₗ_apply_apply,
    real_inner_self_eq_norm_sq, he, smul_eq_mul, Nat.succ_eq_add_one, Nat.add_sub_cancel]
  rw [pow_succ]; field_simp; ring

/-- The support function of the ellipsoid with the centre `τ e`:
`τ v + √(a² v² + b² (1 - v²))` with `v = ⟨u, e⟩`. If it is at most that of `K`, the ellipsoid lies
in `K`. -/
lemma stretch_inside {K : Set (E d)} (cK : Convex ℝ K) (hK : IsClosed K) (nK : K.Nonempty)
    {e : E d} (he : ‖e‖ = 1) (τ a b : ℝ)
    (h : ∀ u : E d, ‖u‖ = 1 → ∃ k ∈ K, τ * inner ℝ e u +
      √(a ^ 2 * inner ℝ e u ^ 2 + b ^ 2 * (1 - inner ℝ e u ^ 2)) ≤ inner ℝ k u) :
    Inside K (τ • e) (stretch e a b) := by
  intro z hz
  refine mem_of_support cK hK nK fun u hu => ?_
  obtain ⟨k, hk, hle⟩ := h u hu
  refine ⟨k, hk, le_trans ?_ hle⟩
  have h1 : inner ℝ (stretch e a b z) u = inner ℝ z (stretch e a b u) := by
    rw [stretch_apply, stretch_apply, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, real_inner_comm e z]
    ring
  have h2 : ‖stretch e a b u‖ ^ 2 = a ^ 2 * inner ℝ e u ^ 2 + b ^ 2 * (1 - inner ℝ e u ^ 2) := by
    rw [stretch_apply, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
      real_inner_smul_right, he, hu, real_inner_comm e u]
    simp only [Real.norm_eq_abs, mul_one, sq_abs]; ring
  rw [inner_add_left, real_inner_smul_left, h1, ← h2, Real.sqrt_sq (norm_nonneg _)]
  have := real_inner_le_norm z (stretch e a b u)
  nlinarith [norm_nonneg (stretch e a b u)]

/-- `|⟨e, u⟩| ≤ 1` for unit vectors. -/
lemma inner_unit {e u : E d} (he : ‖e‖ = 1) (hu : ‖u‖ = 1) :
    -1 ≤ inner ℝ e u ∧ inner ℝ e u ≤ 1 := by
  have := abs_real_inner_le_norm e u
  rw [he, hu, one_mul] at this
  exact abs_le.1 this

/-! ### Step 3: a far point -/

/-- The gain of volume in step 3: `a² b^(2d-2) > 1` for small `t`, as `d q < 1`. -/
lemma gain3 (m : ℕ) {q : ℝ} (q0 : 0 < q) (q1 : (m + 1) * q < 1) :
    ∃ t : ℝ, 0 < t ∧ 0 < 1 - t * (2 * q / (1 - q)) ∧ t < 1 ∧ t < 1 / q ∧
      1 < (1 + t) ^ 2 * (1 - t * (2 * q / (1 - q))) ^ m := by
  have q2 : q < 1 := by nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  set c := 2 * q / (1 - q) with hc
  have c0 : 0 < c := by have : 0 < 1 - q := by linarith
                        positivity
  -- the derivative at `t = 0`
  have hδ : 0 < 2 - m * c := by
    have h1 : 0 < 1 - q := by linarith
    have : m * c = 2 * (m * q) / (1 - q) := by rw [hc]; ring
    rw [this, sub_pos, div_lt_iff₀ h1]; linarith
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < 1 - t * c :=
    nhdsWithin_le_nhds ((by fun_prop : Continuous fun t : ℝ => 1 - t * c).continuousAt.eventually
      (lt_mem_nhds (by simp)))
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < 2 - m * c - 2 * m * c * t :=
    nhdsWithin_le_nhds ((by fun_prop : Continuous fun t : ℝ => 2 - m * c - 2 * m * c * t).continuousAt.eventually
      (lt_mem_nhds (by simpa using hδ)))
  have h3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < min 1 (1 / q) :=
    nhdsWithin_le_nhds (gt_mem_nhds (by positivity))
  obtain ⟨t, ⟨⟨t1, t2⟩, t3⟩, t0⟩ := (((h1.and h2).and h3).and self_mem_nhdsWithin).exists
  have t0 : 0 < t := t0
  refine ⟨t, t0, t1, t3.trans_le (min_le_left _ _), t3.trans_le (min_le_right _ _), ?_⟩
  have be : 1 - m * (t * c) ≤ (1 - t * c) ^ m := by
    have := one_add_mul_le_pow (a := -(t * c)) (by linarith) m
    calc _ = 1 + m * (-(t * c)) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  calc 1 < (1 + 2 * t) * (1 - m * (t * c)) := by nlinarith [mul_pos t0 t2]
    _ ≤ (1 + 2 * t) * (1 - t * c) ^ m := by gcongr
    _ ≤ _ := by
      have : 0 < (1 - t * c) ^ m := pow_pos t1 m
      gcongr; nlinarith

/-- The gain of volume in step 4: `a² b^(2d-2) > 1` for small `t`, as `d q² < 1`. -/
lemma gain4 (m : ℕ) {q : ℝ} (q0 : 0 < q) (q1 : (m + 1) * q ^ 2 < 1) :
    ∃ t : ℝ, 0 < t ∧ 0 < 1 - t * (q ^ 2 / (1 - q ^ 2)) ∧
      1 < (1 + t) * (1 - t * (q ^ 2 / (1 - q ^ 2))) ^ m := by
  have q2 : 0 < 1 - q ^ 2 := by nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m), sq_nonneg q]
  set c := q ^ 2 / (1 - q ^ 2) with hc
  have c0 : 0 < c := by positivity
  have hδ : 0 < 1 - m * c := by
    have : m * c = (m * q ^ 2) / (1 - q ^ 2) := by rw [hc]; ring
    rw [this, sub_pos, div_lt_iff₀ q2]; linarith
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < 1 - t * c :=
    nhdsWithin_le_nhds ((by fun_prop : Continuous fun t : ℝ => 1 - t * c).continuousAt.eventually
      (lt_mem_nhds (by simp)))
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < 1 - m * c - m * c * t :=
    nhdsWithin_le_nhds ((by fun_prop : Continuous fun t : ℝ => 1 - m * c - m * c * t).continuousAt.eventually
      (lt_mem_nhds (by simpa using hδ)))
  obtain ⟨t, ⟨t1, t2⟩, t0⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
  have t0 : 0 < t := t0
  refine ⟨t, t0, t1, ?_⟩
  have be : 1 - m * (t * c) ≤ (1 - t * c) ^ m := by
    have := one_add_mul_le_pow (a := -(t * c)) (by linarith) m
    calc _ = 1 + m * (-(t * c)) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  calc 1 < (1 + t) * (1 - m * (t * c)) := by nlinarith [mul_pos t0 t2]
    _ ≤ _ := by gcongr

/-- A nonzero point is `s e` with a unit vector `e`. -/
lemma direction {x : E d} (hx : 0 < ‖x‖) : ∃ e : E d, ‖e‖ = 1 ∧ x = ‖x‖ • e :=
  ⟨‖x‖⁻¹ • x, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx.ne'],
    by rw [smul_smul, mul_inv_cancel₀ hx.ne', one_smul]⟩

lemma dim_pos {e : E d} (he : ‖e‖ = 1) : ∃ m, d = m + 1 := by
  cases d with
  | zero => have : e = 0 := Subsingleton.elim _ _
            simp [this] at he
  | succ m => exact ⟨m, rfl⟩

/-- **Step 3.** If `B ⊆ K` and `K` contains a point `x` with `|x| > d`, then `B` is not the largest
ellipsoid. -/
lemma step3 {K : Set (E d)} (cK : Convex ℝ K) (hK : IsClosed K) (hB : ∀ z : E d, ‖z‖ ≤ 1 → z ∈ K)
    {x : E d} (hx : x ∈ K) (hd : (d : ℝ) < ‖x‖) :
    ∃ c A, Inside K c A ∧ 1 < |LinearMap.det A| := by
  have s0 : 0 < ‖x‖ := (Nat.cast_nonneg d).trans_lt hd
  obtain ⟨e, he, hxe⟩ := direction s0
  obtain ⟨m, rfl⟩ := dim_pos he
  set s := ‖x‖ with hs
  set q := 1 / s with hq
  have q0 : 0 < q := by positivity
  have qs : q * s = 1 := by rw [hq]; field_simp
  have qd : (m + 1) * q < 1 := by
    rw [hq, mul_one_div, div_lt_one s0]; exact_mod_cast hd
  have q1 : 0 < 1 - q := by nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  obtain ⟨t, t0, tb, t1, ts, tv⟩ := gain3 m q0 qd
  have ts' : t < s := by rwa [hq, one_div_one_div] at ts
  set β := 1 - t * (2 * q / (1 - q)) with hβ
  have hb : (√β) ^ 2 = β := Real.sq_sqrt tb.le
  refine ⟨t • e, stretch e (1 + t) (√β), stretch_inside cK hK ⟨x, hx⟩ he t _ _ fun u hu => ?_, ?_⟩
  · obtain ⟨v1, v2⟩ := inner_unit he hu
    set v := inner ℝ e u with hv
    rw [hb]
    have bq : β * (1 - q) = 1 - q - 2 * t * q := by rw [hβ]; field_simp
    rcases le_total v q with h | h
    · -- `D(v) ≥ 0` on `[-1, q]`, from its two zeros
      refine ⟨u, hB u hu.le, ?_⟩
      have D : (1 - t * v) ^ 2 - ((1 + t) ^ 2 * v ^ 2 + β * (1 - v ^ 2)) =
          2 * t / (1 - q) * ((q - v) * (v + 1)) := by
        have : β = 1 - 2 * t * q / (1 - q) := by rw [hβ]; ring
        rw [this]; field_simp; ring
      have D0 : 0 ≤ 2 * t / (1 - q) * ((q - v) * (v + 1)) :=
        mul_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
      have : √((1 + t) ^ 2 * v ^ 2 + β * (1 - v ^ 2)) ≤ 1 - t * v :=
        Real.sqrt_le_iff.2 ⟨by nlinarith, by linarith⟩
      rw [real_inner_self_eq_norm_sq, hu]; linarith
    · -- for `v ≥ q` compare with the point `x`
      refine ⟨x, hx, ?_⟩
      have v0 : 0 < v := q0.trans_le h
      have e1 : inner ℝ x u = s * v := by rw [hxe, real_inner_smul_left]
      have D : (s - t) ^ 2 * v ^ 2 - ((1 + t) ^ 2 * v ^ 2 + β * (1 - v ^ 2)) =
          β * (s ^ 2 * v ^ 2 - 1) := by
        have hs' : s = 1 / q := by rw [hq, one_div_one_div]
        have : β = 1 - 2 * t * q / (1 - q) := by rw [hβ]; ring
        rw [this, hs']; field_simp; ring
      have sv : 1 ≤ s * v := by rw [← qs, mul_comm q s]; gcongr
      have D0 : 0 ≤ β * (s ^ 2 * v ^ 2 - 1) := mul_nonneg tb.le (by nlinarith)
      have : √((1 + t) ^ 2 * v ^ 2 + β * (1 - v ^ 2)) ≤ (s - t) * v :=
        Real.sqrt_le_iff.2 ⟨by apply mul_nonneg <;> linarith, by rw [mul_pow]; linarith⟩
      rw [e1]; linarith
  · have sb : 0 < √β := Real.sqrt_pos.2 tb
    rw [det_stretch he sb.ne', Nat.add_sub_cancel, abs_of_pos (by positivity)]
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [one_pow, mul_pow, ← pow_mul, mul_comm m 2, pow_mul, hb]; exact tv

/-- **Step 4.** If `B ⊆ K = -K` and `K` contains `x` with `|x| > √d`, then `B` is not the largest
ellipsoid. -/
lemma step4 {K : Set (E d)} (cK : Convex ℝ K) (hK : IsClosed K) (hB : ∀ z : E d, ‖z‖ ≤ 1 → z ∈ K)
    (sK : ∀ z ∈ K, -z ∈ K) {x : E d} (hx : x ∈ K) (hd : √(d : ℝ) < ‖x‖) :
    ∃ c A, Inside K c A ∧ 1 < |LinearMap.det A| := by
  have s0 : 0 < ‖x‖ := (Real.sqrt_nonneg _).trans_lt hd
  obtain ⟨e, he, hxe⟩ := direction s0
  obtain ⟨m, rfl⟩ := dim_pos he
  set s := ‖x‖ with hs
  set q := 1 / s with hq
  have q0 : 0 < q := by positivity
  have hs' : s = 1 / q := by rw [hq, one_div_one_div]
  have qd : (m + 1) * q ^ 2 < 1 := by
    have : ((m + 1 : ℕ) : ℝ) < s ^ 2 := (Real.sqrt_lt' s0).1 hd
    rw [hq, div_pow, one_pow, mul_one_div, div_lt_one (by positivity)]; exact_mod_cast this
  have q1 : 0 < 1 - q ^ 2 := by nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m), sq_nonneg q]
  obtain ⟨t, t0, tb, tv⟩ := gain4 m q0 qd
  set β := 1 - t * (q ^ 2 / (1 - q ^ 2)) with hβ
  have hb : (√β) ^ 2 = β := Real.sq_sqrt tb.le
  have ha : (√(1 + t)) ^ 2 = 1 + t := Real.sq_sqrt (by linarith)
  refine ⟨(0 : ℝ) • e, stretch e (√(1 + t)) (√β),
    stretch_inside cK hK ⟨x, hx⟩ he 0 _ _ fun u hu => ?_, ?_⟩
  · set v := inner ℝ e u with hv
    rw [hb, ha, zero_mul, zero_add]
    have e1 : inner ℝ x u = s * v := by rw [hxe, real_inner_smul_left]
    rcases le_total (v ^ 2) (q ^ 2) with h | h
    · refine ⟨u, hB u hu.le, ?_⟩
      have D : 1 - ((1 + t) * v ^ 2 + β * (1 - v ^ 2)) = t / (1 - q ^ 2) * (q ^ 2 - v ^ 2) := by
        rw [hβ]; field_simp; ring
      have D0 : 0 ≤ t / (1 - q ^ 2) * (q ^ 2 - v ^ 2) := mul_nonneg (by positivity) (by linarith)
      rw [real_inner_self_eq_norm_sq, hu]
      exact Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
    · have D : s ^ 2 * v ^ 2 - ((1 + t) * v ^ 2 + β * (1 - v ^ 2)) = β * (s ^ 2 * v ^ 2 - 1) := by
        rw [hβ, hs']; field_simp; ring
      have sv : 1 ≤ s ^ 2 * v ^ 2 := by
        calc (1 : ℝ) = s ^ 2 * q ^ 2 := by rw [hs']; field_simp
          _ ≤ _ := by gcongr
      have D0 : 0 ≤ β * (s ^ 2 * v ^ 2 - 1) := mul_nonneg tb.le (by linarith)
      have key : √((1 + t) * v ^ 2 + β * (1 - v ^ 2)) ≤ |s * v| := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by rw [mul_pow]; linarith)
      rcases le_total 0 (s * v) with h' | h'
      · exact ⟨x, hx, by rw [e1]; rwa [abs_of_nonneg h'] at key⟩
      · exact ⟨-x, sK x hx, by rw [inner_neg_left, e1]; rwa [abs_of_nonpos h'] at key⟩
  · have sb : 0 < √β := Real.sqrt_pos.2 tb
    have sa : 0 < √(1 + t) := Real.sqrt_pos.2 (by linarith)
    rw [det_stretch he sb.ne', Nat.add_sub_cancel, abs_of_pos (by positivity)]
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [one_pow, mul_pow, ← pow_mul, mul_comm m 2, pow_mul, hb, ha]; exact tv

end Arche.Lessons.DiscreteGeometry.JohnFarPoint
