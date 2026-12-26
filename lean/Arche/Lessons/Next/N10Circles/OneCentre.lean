import Arche.Lessons.Next.N10Circles.MirrorPairs

/-! geo.circles.one-centre.proof: an inversion gives two nested circles one centre. -/

noncomputable section
namespace Arche.Lessons.Next.N10Circles.OneCentre

open Complex OnePoint MirrorPairs
open Arche.Lessons.CircleInversion.Shared
open scoped ComplexConjugate

variable {R r δ : ℝ}

/-- A mirror image of a finite point `x` that is again finite lies on the ray from the centre
through `x`. -/
lemma ray {a : ℂ} {s : ℝ} (hs : 0 < s) {x y : ℂ} (h : inv a s x = y) :
    x ≠ a ∧ ∃ k : ℝ, 0 < k ∧ y - a = k * (x - a) ∧ k * normSq (x - a) = s ^ 2 := by
  have hx : x ≠ a := by
    rintro rfl; rw [inv_centre] at h; exact OnePoint.coe_ne_infty y h.symm
  have hN : 0 < normSq (x - a) := normSq_pos.mpr (sub_ne_zero.mpr hx)
  refine ⟨hx, s ^ 2 / normSq (x - a), by positivity, ?_, by field_simp⟩
  rw [inv_coe s hx, OnePoint.coe_eq_coe] at h
  rw [← h, add_sub_cancel_left, ← ofReal_pow, CircleInversion.Touching.div_conj]

/-- For real points the mirror images are given by a product. -/
lemma real_mirror {a s : ℝ} (hs : 0 < s) (x y : ℝ) :
    inv (a : ℂ) s ((x : ℂ) : Plane) = ((y : ℂ) : Plane) ↔ (x - a) * (y - a) = s ^ 2 := by
  constructor
  · intro h
    obtain ⟨-, k, -, h1, h2⟩ := ray hs h
    have h1' : y - a = k * (x - a) := by exact_mod_cast h1
    rw [← ofReal_sub, normSq_ofReal] at h2
    rw [h1', ← h2]; ring
  · intro h
    have hx : x - a ≠ 0 := by rintro h0; rw [h0] at h; nlinarith
    have hx' : (x : ℂ) ≠ a := fun e => hx (sub_eq_zero.mpr (ofReal_injective e))
    rw [inv_coe s hx', OnePoint.coe_eq_coe, ← ofReal_sub, conj_ofReal]
    norm_cast
    rw [← h, mul_div_cancel_left₀ _ hx]; ring

/-- Step 1: points that are mirror images in both circles are real. -/
lemma pair_real (hδ : 0 < δ) (hr : 0 < r) (hR : δ + r < R) {u v : Plane}
    (h1 : inv 0 R u = v) (h2 : inv δ r u = v) :
    ∃ x y : ℝ, u = (x : ℂ) ∧ v = (y : ℂ) ∧ x ≠ 0 ∧ x ≠ δ ∧ y ≠ 0 ∧ y ≠ δ := by
  have hR0 : 0 < R := by linarith
  have hδ' : (δ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hδ.ne'
  -- the mirror image of `∞` is `0` in `K` and `δ` in `L`
  have fin {u v : Plane} (h1 : inv 0 R u = v) (h2 : inv δ r u = v) : ∃ x : ℂ, u = x := by
    induction u using OnePoint.rec with
    | infty =>
      rw [inv_infty] at h1 h2
      exact absurd (OnePoint.coe_eq_coe.mp (h2.trans h1.symm)) hδ'
    | coe x => exact ⟨x, rfl⟩
  have h1' : inv 0 R v = u := by rw [← h1, inv_involutive 0 hR0 u]
  have h2' : inv δ r v = u := by rw [← h2, inv_involutive δ hr u]
  obtain ⟨x, rfl⟩ := fin h1 h2
  obtain ⟨y, rfl⟩ := fin h1' h2'
  -- the two rays
  obtain ⟨x0, k, hk, e1, n1⟩ := ray hR0 h1
  obtain ⟨xδ, l, hl, e2, n2⟩ := ray hr h2
  obtain ⟨y0, -⟩ := ray hR0 h1'
  obtain ⟨yδ, -⟩ := ray hr h2'
  have hne : x ≠ y := by
    -- otherwise `x` is on both circles
    rintro rfl
    have a : ‖x‖ = R := by
      have := (CircleInversion.Circles.fixed 0 hR0 x).mp h1
      rwa [mem_circle_coe, sub_zero] at this
    have b : ‖x - δ‖ = r := by
      have := (CircleInversion.Circles.fixed δ hr x).mp h2
      rwa [mem_circle_coe] at this
    have := norm_add_le (x - δ) (δ : ℂ)
    rw [sub_add_cancel, a, b, norm_real, Real.norm_of_nonneg hδ.le] at this
    linarith
  have r1 := congrArg re e1
  have i1 := congrArg im e1
  have r2 := congrArg re e2
  have i2 := congrArg im e2
  simp only [sub_zero, re_ofReal_mul, im_ofReal_mul, sub_re, sub_im, ofReal_re, ofReal_im]
    at r1 i1 r2 i2
  -- the line through `x` and `y` contains `0` and `δ`
  have hx : x.im = 0 := by
    by_contra him
    have kl : k = l := mul_right_cancel₀ him (i1.symm.trans i2)
    rw [← kl, r1] at r2
    have : (k - 1) * δ = 0 := by linarith
    have k1 : k = 1 := by linarith [(mul_eq_zero.mp this).resolve_right hδ.ne']
    rw [k1] at r1 i1
    exact hne (Complex.ext (by linarith) (by linarith))
  have hy : y.im = 0 := by rw [i1, hx, mul_zero]
  have ex : x = (x.re : ℂ) := Complex.ext rfl (by simp [hx])
  have ey : y = (y.re : ℂ) := Complex.ext rfl (by simp [hy])
  rw [ex] at x0 xδ
  rw [ey] at y0 yδ
  exact ⟨x.re, y.re, congrArg _ ex, congrArg _ ey, by exact_mod_cast x0, by exact_mod_cast xδ,
    by exact_mod_cast y0, by exact_mod_cast yδ⟩

/-- Step 2: the product and the sum. -/
lemma sum_product (hδ : 0 < δ) (hr : 0 < r) (hR : δ + r < R) (x y : ℝ) :
    (inv 0 R ((x : ℂ) : Plane) = ((y : ℂ) : Plane) ∧
      inv δ r ((x : ℂ) : Plane) = ((y : ℂ) : Plane)) ↔
      x * y = R ^ 2 ∧ x + y = (R ^ 2 + δ ^ 2 - r ^ 2) / δ := by
  have a := real_mirror (a := 0) (by linarith : 0 < R) x y
  rw [ofReal_zero, sub_zero, sub_zero] at a
  rw [a, real_mirror hr, eq_div_iff hδ.ne']
  refine and_congr_right fun h => ?_
  constructor <;> intro h' <;> linarith

/-- Step 3: the two solutions. -/
lemma roots (hδ : 0 < δ) (hr : 0 < r) (hR : δ + r < R) : ∃ z z' : ℝ,
    0 < z ∧ z < R ∧ R < z' ∧ δ < z ∧ z < δ + r ∧ z * z' = R ^ 2 ∧
      z + z' = (R ^ 2 + δ ^ 2 - r ^ 2) / δ := by
  set S := (R ^ 2 + δ ^ 2 - r ^ 2) / δ with hS
  have disc : S ^ 2 - 4 * R ^ 2 =
      ((R - δ) ^ 2 - r ^ 2) * ((R + δ) ^ 2 - r ^ 2) / δ ^ 2 := by
    rw [hS]; field_simp; ring
  have dpos : 0 < S ^ 2 - 4 * R ^ 2 := by
    rw [disc]
    have a : 0 < (R - δ) ^ 2 - r ^ 2 := by nlinarith
    have b : 0 < (R + δ) ^ 2 - r ^ 2 := by nlinarith
    positivity
  have Spos : 0 < S := div_pos (by nlinarith) hδ
  set q := Real.sqrt (S ^ 2 - 4 * R ^ 2) with hq
  have qpos : 0 < q := Real.sqrt_pos.mpr dpos
  have q2 : q ^ 2 = S ^ 2 - 4 * R ^ 2 := Real.sq_sqrt dpos.le
  obtain ⟨z, hz⟩ : ∃ z, z = (S - q) / 2 := ⟨_, rfl⟩
  obtain ⟨z', hz'⟩ : ∃ z', z' = (S + q) / 2 := ⟨_, rfl⟩
  have prod : z * z' = R ^ 2 := by rw [hz, hz']; linear_combination -q2 / 4
  have sum : z + z' = S := by rw [hz, hz']; ring
  have lt : z < z' := by linarith
  have R0 : 0 < R := by linarith
  have z'0 : 0 < z' := by linarith
  have z0 : 0 < z := by
    by_contra h; push Not at h
    have : 0 < R ^ 2 := by positivity
    nlinarith
  have zR : z < R := by by_contra h; push Not at h; nlinarith
  have Rz' : R < z' := by by_contra h; push Not at h; nlinarith
  have shifted : (z - δ) * (z' - δ) = r ^ 2 := by
    have : S * δ = R ^ 2 + δ ^ 2 - r ^ 2 := by rw [hS]; field_simp
    rw [← sum] at this; linarith
  have big : r < z' - δ := by linarith
  refine ⟨z, z', z0, zR, Rz', ?_, ?_, prod, sum⟩
  · by_contra h; push Not at h
    have : 0 < r ^ 2 := by positivity
    nlinarith
  · by_contra h; push Not at h
    nlinarith

/-- Step 4: an inversion with the centre `z'` makes `I z` the centre of every circle in which `z`
and `z'` are mirror images. -/
lemma to_centre {C : Set Plane} (hC : GenCircle C) {z z' : ℂ} (hz : z ≠ z')
    (h : mirror C z = z') {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ s, 0 < s ∧ inv z' ρ '' C = circle (CircleInversion.Circles.fin z' ρ z) s := by
  have mem := invPerm_mem z' hρ
  have h1 := images mem hC h
  have hG := (conj_product mem C hC).1
  change mirror (inv z' ρ '' C) (inv z' ρ z) = inv z' ρ z' at h1
  change GenCircle (inv z' ρ '' C) at hG
  rw [inv_centre, CircleInversion.Circles.inv_fin ρ hz] at h1
  exact (centre hG _).mp (by rw [← h1, mirror_invol hG])

/-- geo.circles.one-centre.proof. -/
theorem one_centre (hδ : 0 < δ) (hr : 0 < r) (hR : δ + r < R) : ∃ z z' : ℝ,
    -- the two solutions of the equation, and where they lie
    (z < z' ∧ (∀ x : ℝ, x ^ 2 - (R ^ 2 + δ ^ 2 - r ^ 2) / δ * x + R ^ 2 = 0 ↔ x = z ∨ x = z') ∧
      0 < z ∧ z < R ∧ R < z' ∧ δ < z ∧ z < δ + r ∧
      (z : ℂ) ∈ Metric.ball (δ : ℂ) r ∧ (z' : ℂ) ∉ Metric.closedBall (0 : ℂ) R) ∧
    -- (a) they are the only pair of mirror images in both circles
    (∀ u v : Plane, (mirror (circle 0 R) u = v ∧ mirror (circle δ r) u = v) ↔
      (u = (z : ℂ) ∧ v = (z' : ℂ)) ∨ (u = (z' : ℂ) ∧ v = (z : ℂ))) ∧
    -- (b)
    ∀ ρ : ℝ, 0 < ρ → ∃ (c : ℂ) (s t : ℝ), inv z' ρ (z : ℂ) = c ∧ 0 < s ∧ 0 < t ∧
      inv z' ρ '' circle 0 R = circle c s ∧ inv z' ρ '' circle δ r = circle c t := by
  have R0 : 0 < R := by linarith
  obtain ⟨z, z', z0, zR, Rz', δz, zδ, prod, sum⟩ := roots hδ hr hR
  have key (x y : ℝ) (e1 : x * y = R ^ 2) (e2 : x + y = (R ^ 2 + δ ^ 2 - r ^ 2) / δ) :
      (x = z ∧ y = z') ∨ (x = z' ∧ y = z) := by
    have : (x - z) * (x - z') = 0 := by
      linear_combination x * (e2 - sum) - e1 + prod
    rcases mul_eq_zero.mp this with h | h
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  have pair : ∀ u v : Plane, (mirror (circle 0 R) u = v ∧ mirror (circle δ r) u = v) ↔
      (u = (z : ℂ) ∧ v = (z' : ℂ)) ∨ (u = (z' : ℂ) ∧ v = (z : ℂ)) := by
    intro u v
    rw [mirror_circle 0 R0, mirror_circle δ hr]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨x, y, rfl, rfl, -⟩ := pair_real hδ hr hR h1 h2
      obtain ⟨e1, e2⟩ := (sum_product hδ hr hR x y).mp ⟨h1, h2⟩
      rcases key x y e1 e2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact (sum_product hδ hr hR _ _).mpr ⟨prod, sum⟩
      · exact (sum_product hδ hr hR _ _).mpr ⟨by rw [mul_comm, prod], by rw [add_comm, sum]⟩
  refine ⟨z, z', ⟨by linarith, fun x => ?_, z0, zR, Rz', δz, zδ, ?_, ?_⟩, pair, fun ρ hρ => ?_⟩
  · rw [← sum, ← prod, show x ^ 2 - (z + z') * x + z * z' = (x - z) * (x - z') by ring,
      mul_eq_zero, sub_eq_zero, sub_eq_zero]
  · rw [mem_ball_iff_norm, ← ofReal_sub, norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  · rw [mem_closedBall_iff_norm, sub_zero, norm_real, Real.norm_of_nonneg (by linarith), not_le]
    exact Rz'
  · have hne : (z : ℂ) ≠ z' := fun e => by have := ofReal_injective e; linarith
    obtain ⟨m1, m2⟩ := (pair (z : ℂ) (z' : ℂ)).mpr (Or.inl ⟨rfl, rfl⟩)
    obtain ⟨s, hs, e1⟩ := to_centre (Or.inl ⟨0, R, R0, rfl⟩) hne m1 hρ
    obtain ⟨t, ht, e2⟩ := to_centre (Or.inl ⟨δ, r, hr, rfl⟩) hne m2 hρ
    exact ⟨_, s, t, CircleInversion.Circles.inv_fin ρ hne, hs, ht, e1, e2⟩

end Arche.Lessons.Next.N10Circles.OneCentre
end
