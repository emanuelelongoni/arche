import Arche.Lessons.CircleInversion.Touching
import Arche.Lessons.ProjectivePlanes.MobiusCircles

/-! geo.inversion.circles.proof: inversion is conjugation followed by a fractional linear map. -/

noncomputable section
namespace Arche.Lessons.CircleInversion.Circles

open Complex OnePoint Shared Filter Topology
open scoped ComplexConjugate
open Arche.Lessons.ProjectivePlanes.MobiusCircles (Mat det act br bracket byEquation inverse Circle N)

/-! ### Step 1, part (a) -/

/-- The finite part of the inversion. -/
def fin (c : ℂ) (r : ℝ) (x : ℂ) : ℂ := c + (r : ℂ) ^ 2 / conj (x - c)

lemma inv_fin {c x : ℂ} (r : ℝ) (h : x ≠ c) : inv c r x = (fin c r x : Plane) := inv_coe r h

lemma conj_sub_ne {c x : ℂ} (h : x ≠ c) : conj (x - c) ≠ 0 :=
  (map_ne_zero _).mpr (sub_ne_zero.mpr h)

lemma fin_sub {c z w : ℂ} (r : ℝ) (hz : z ≠ c) (hw : w ≠ c) :
    conj (fin c r z - fin c r w) = (r : ℂ) ^ 2 * (w - z) / ((z - c) * (w - c)) := by
  have h1 := sub_ne_zero.mpr hz
  have h2 := sub_ne_zero.mpr hw
  rw [fin, fin, add_sub_add_left_eq_sub, map_sub, map_div₀, map_div₀, conj_conj, conj_conj,
    map_pow, conj_ofReal, div_sub_div _ _ h1 h2]
  congr 1; ring

lemma distances {c z w : ℂ} (r : ℝ) (hz : z ≠ c) (hw : w ≠ c) :
    ‖fin c r z - fin c r w‖ = r ^ 2 * ‖z - w‖ / (‖z - c‖ * ‖w - c‖) := by
  rw [← norm_conj, fin_sub r hz hw, norm_div, norm_mul, norm_mul, norm_pow, norm_real,
    Real.norm_eq_abs, sq_abs, norm_sub_rev w z]

lemma fixed (c : ℂ) {r : ℝ} (hr : 0 < r) (z : Plane) : inv c r z = z ↔ z ∈ circle c r := by
  induction z using OnePoint.rec with
  | infty => simp
  | coe x =>
    rw [mem_circle_coe]
    by_cases h : x = c
    · simp [h, hr.ne]
    have hn := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    rw [inv_fin r h, OnePoint.coe_eq_coe, fin, ← eq_sub_iff_add_eq', div_eq_iff (conj_sub_ne h),
      mul_conj, normSq_eq_norm_sq, ← ofReal_pow, ofReal_inj,
      pow_left_inj₀ hr.le hn.le two_ne_zero, eq_comm]

/-! ### Fractional linear maps on the extended plane

The certificate of geo.projective.mobius-circles works with homogeneous coordinates `(x, y)`. -/

def rep (z : Plane) : ℂ × ℂ := OnePoint.elim z ((1, 0) : ℂ × ℂ) (fun x => (x, 1))
@[simp] lemma rep_infty : rep ∞ = (1, 0) := rfl
@[simp] lemma rep_coe (x : ℂ) : rep x = (x, 1) := rfl

/-- The point with given homogeneous coordinates. -/
def pt (v : ℂ × ℂ) : Plane := if v.2 = 0 then ∞ else ((v.1 / v.2 : ℂ) : Plane)

/-- The map `z ↦ (a z + b) / (c z + d)`. -/
def mob (M : Mat) (z : Plane) : Plane := pt (act M (rep z))

lemma mob_coe (M : Mat) (x : ℂ) : mob M x =
    if M.c * x + M.d = 0 then ∞ else (((M.a * x + M.b) / (M.c * x + M.d) : ℂ) : Plane) := by
  simp [mob, pt, act]
lemma mob_infty (M : Mat) : mob M ∞ = if M.c = 0 then ∞ else ((M.a / M.c : ℂ) : Plane) := by
  simp [mob, pt, act]

lemma rep_pt {v : ℂ × ℂ} (h : v ≠ 0) : ∃ k : ℂ, k ≠ 0 ∧ v = k • rep (pt v) := by
  by_cases h2 : v.2 = 0
  · have h1 : v.1 ≠ 0 := fun h1 => h (Prod.ext h1 h2)
    exact ⟨v.1, h1, by simp [pt, h2, Prod.ext_iff]⟩
  · exact ⟨v.2, h2, by ext <;> simp [pt, h2]; field_simp⟩

lemma rep_ne (z : Plane) : rep z ≠ 0 := by
  induction z using OnePoint.rec with
  | infty => simp [Prod.ext_iff]
  | coe x => simp [Prod.ext_iff]

lemma pt_smul {k : ℂ} (hk : k ≠ 0) (z : Plane) : pt (k • rep z) = z := by
  induction z using OnePoint.rec with
  | infty => simp [pt]
  | coe x => simp [pt, hk]

lemma act_smul (M : Mat) (k : ℂ) (v : ℂ × ℂ) : act M (k • v) = k • act M v := by
  ext <;> simp [act] <;> ring

lemma act_ne {M : Mat} (hM : det M ≠ 0) {v : ℂ × ℂ} (h : v ≠ 0) : act M v ≠ 0 := by
  intro h0
  have z : act M 0 = 0 := by simp [act]
  exact h ((inverse M hM).1.injective (h0.trans z.symm))

lemma mob_rep {M : Mat} (hM : det M ≠ 0) (z : Plane) :
    ∃ k : ℂ, k ≠ 0 ∧ act M (rep z) = k • rep (mob M z) := rep_pt (act_ne hM (rep_ne z))

lemma mob_inverse {M : Mat} (hM : det M ≠ 0) (z : Plane) :
    mob M (mob (Arche.Lessons.ProjectivePlanes.MobiusCircles.inv M) z) = z := by
  obtain ⟨-, h2, h3⟩ := inverse M hM
  obtain ⟨k, hk, e⟩ := mob_rep h3 z
  have e1 : rep (mob (Arche.Lessons.ProjectivePlanes.MobiusCircles.inv M) z) =
      k⁻¹ • act (Arche.Lessons.ProjectivePlanes.MobiusCircles.inv M) (rep z) := by
    rw [e, smul_smul, inv_mul_cancel₀ hk, one_smul]
  rw [mob, e1, act_smul, h2 (rep z), pt_smul (inv_ne_zero hk)]

lemma mob_injective {M : Mat} (hM : det M ≠ 0) : Function.Injective (mob M) := by
  intro z w h
  obtain ⟨k, hk, e⟩ := mob_rep hM z
  obtain ⟨l, hl, e'⟩ := mob_rep hM w
  have : act M (rep z) = act M ((k / l) • rep w) := by
    rw [act_smul, e, e', h, smul_smul, div_mul_cancel₀ _ hl]
  have := (inverse M hM).1.injective this
  rw [← pt_smul one_ne_zero z, one_smul, this, pt_smul (div_ne_zero hk hl)]

/-! The two models of generalised circles. -/

lemma cone_scale {S : Set (ℂ × ℂ)} (hS : Circle S) {k : ℂ} (hk : k ≠ 0) (v : ℂ × ℂ) :
    k • v ∈ S ↔ v ∈ S := by
  have hk' : k * conj k ≠ 0 := mul_ne_zero hk ((map_ne_zero _).mpr hk)
  rcases hS with ⟨B, D, -, -, rfl⟩ | ⟨m, r, -, rfl⟩
  · simp only [Set.mem_ofPred_eq, ProjectivePlanes.MobiusCircles.line, N, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, map_mul]
    constructor
    · intro h; apply mul_left_cancel₀ hk'; linear_combination h
    · intro h; linear_combination (k * conj k) * h
  · simp only [Set.mem_ofPred_eq, ProjectivePlanes.MobiusCircles.sphere, N, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    simp only [map_sub, map_mul]
    constructor
    · intro h; apply mul_left_cancel₀ hk'; linear_combination h
    · intro h; linear_combination (k * conj k) * h

lemma gen_to_cone {C : Set Plane} (h : GenCircle C) :
    ∃ S, Circle S ∧ ∀ z, z ∈ C ↔ rep z ∈ S := by
  rcases h with ⟨a, s, hs, rfl⟩ | ⟨w, t, hw, rfl⟩
  · refine ⟨_, Or.inr ⟨a, s ^ 2, by positivity, rfl⟩, fun z => ?_⟩
    induction z using OnePoint.rec with
    | infty => simp [ProjectivePlanes.MobiusCircles.sphere, N]
    | coe x =>
      simp only [mem_circle_coe, rep_coe, Set.mem_ofPred_eq, ProjectivePlanes.MobiusCircles.sphere,
        N, mul_one, mul_conj, normSq_eq_norm_sq, norm_one, one_pow, ofReal_one, ofReal_inj]
      rw [pow_left_inj₀ (norm_nonneg _) hs.le two_ne_zero]
  · refine ⟨_, Or.inl ⟨conj w, ((-2 * t : ℝ) : ℂ), (map_ne_zero _).mpr hw, conj_ofReal _, rfl⟩,
      fun z => ?_⟩
    induction z using OnePoint.rec with
    | infty => simp [ProjectivePlanes.MobiusCircles.line, N]
    | coe x =>
      simp only [mem_line_coe, rep_coe, Set.mem_ofPred_eq, ProjectivePlanes.MobiusCircles.line,
        N, mul_one, map_one, conj_conj]
      have e : conj w * x + w * conj x = ((2 * (conj w * x).re : ℝ) : ℂ) := by
        rw [← add_conj]; simp
      rw [e, ← ofReal_add, ofReal_eq_zero]
      constructor <;> intro h <;> linarith

lemma cone_to_gen {C : Set Plane} {S : Set (ℂ × ℂ)} (hS : Circle S)
    (h : ∀ z, z ∈ C ↔ rep z ∈ S) : GenCircle C := by
  rcases hS with ⟨B, D, hB, hD, rfl⟩ | ⟨m, r, hr, rfl⟩
  · refine Or.inr ⟨conj B, -D.re / 2, (map_ne_zero _).mpr hB, ?_⟩
    ext z
    rw [h]
    induction z using OnePoint.rec with
    | infty => simp [ProjectivePlanes.MobiusCircles.line, N]
    | coe x =>
      simp only [mem_line_coe, rep_coe, Set.mem_ofPred_eq, ProjectivePlanes.MobiusCircles.line,
        N, mul_one, map_one, conj_conj]
      have e : B * x + conj B * conj x = ((2 * (B * x).re : ℝ) : ℂ) := by
        rw [← add_conj, map_mul]
      rw [e, ← conj_eq_iff_re.mp hD, ← ofReal_add, ofReal_eq_zero, ofReal_re]
      constructor <;> intro h <;> linarith
  · refine Or.inl ⟨m, Real.sqrt r, Real.sqrt_pos.mpr hr, ?_⟩
    ext z
    rw [h]
    induction z using OnePoint.rec with
    | infty => simp [ProjectivePlanes.MobiusCircles.sphere, N]
    | coe x =>
      simp only [mem_circle_coe, rep_coe, Set.mem_ofPred_eq, ProjectivePlanes.MobiusCircles.sphere,
        N, mul_one, mul_conj, normSq_eq_norm_sq, norm_one, one_pow, ofReal_one, ofReal_inj]
      rw [← pow_left_inj₀ (norm_nonneg _) (Real.sqrt_nonneg r) two_ne_zero, Real.sq_sqrt hr.le]

/-- geo.projective.mobius-circles on the extended plane. -/
lemma mob_gen {M : Mat} (hM : det M ≠ 0) {C : Set Plane} (h : GenCircle C) :
    GenCircle (mob M '' C) := by
  obtain ⟨S, hS, e⟩ := gen_to_cone h
  have hS' := (byEquation M hM).2 S hS
  refine cone_to_gen hS' fun z => ⟨?_, ?_⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨k, hk, e'⟩ := mob_rep hM y
    rw [← cone_scale hS' hk, ← e']
    exact Set.mem_image_of_mem _ ((e y).mp hy)
  · rintro ⟨v, hv, e'⟩
    have hv0 : v ≠ 0 := by
      rintro rfl
      exact rep_ne z (by rw [← e']; simp [act])
    obtain ⟨k, hk, ev⟩ := rep_pt hv0
    refine ⟨pt v, (e _).mpr ((cone_scale hS hk _).mp (ev ▸ hv)), ?_⟩
    have : act M (rep (pt v)) = k⁻¹ • rep z := by
      rw [← e']; nth_rw 2 [ev]; rw [act_smul, smul_smul, inv_mul_cancel₀ hk, one_smul]
    rw [mob, this, pt_smul (inv_ne_zero hk)]

/-! ### Step 2, part (b) -/

/-- The reflection in the real axis. -/
def bar (z : Plane) : Plane := OnePoint.elim z ∞ (fun x => ((conj x : ℂ) : Plane))
@[simp] lemma bar_infty : bar ∞ = ∞ := rfl
@[simp] lemma bar_coe (x : ℂ) : bar x = ((conj x : ℂ) : Plane) := rfl

lemma bar_bar : Function.Involutive bar := by
  intro z; induction z using OnePoint.rec <;> simp

lemma bar_gen {C : Set Plane} (h : GenCircle C) : GenCircle (bar '' C) := by
  rcases h with ⟨a, s, hs, rfl⟩ | ⟨w, t, hw, rfl⟩
  · refine Or.inl ⟨conj a, s, hs, Touching.image_eq_of_iff bar_bar fun z => ?_⟩
    induction z using OnePoint.rec with
    | infty => simp
    | coe x => rw [bar_coe, mem_circle_coe, mem_circle_coe, ← map_sub, norm_conj]
  · refine Or.inr ⟨conj w, t, (map_ne_zero _).mpr hw, Touching.image_eq_of_iff bar_bar fun z => ?_⟩
    induction z using OnePoint.rec with
    | infty => simp
    | coe x => rw [bar_coe, mem_line_coe, mem_line_coe, ← map_mul, conj_re]

/-- The matrix of `g`. -/
def g (c : ℂ) (r : ℝ) : Mat := ⟨c, (r : ℂ) ^ 2 - c * conj c, 1, -conj c⟩

lemma g_det (c : ℂ) (r : ℝ) : det (g c r) = -(r : ℂ) ^ 2 := by simp [det, g]; ring

lemma g_det_ne (c : ℂ) {r : ℝ} (hr : 0 < r) : det (g c r) ≠ 0 := by
  rw [g_det]; exact neg_ne_zero.mpr (pow_ne_zero 2 (ofReal_ne_zero.mpr hr.ne'))

lemma inv_eq (c : ℂ) (r : ℝ) (z : Plane) : inv c r z = mob (g c r) (bar z) := by
  induction z using OnePoint.rec with
  | infty => rw [bar_infty, mob_infty]; simp [g]
  | coe x =>
    rw [bar_coe, mob_coe]
    by_cases h : x = c
    · simp [h, g]
    have h1 := conj_sub_ne h
    rw [map_sub] at h1
    rw [inv_coe r h, ite_eq_right (by simpa [g, ← sub_eq_add_neg] using h1), OnePoint.coe_eq_coe, map_sub]
    simp only [g]
    rw [one_mul, ← sub_eq_add_neg]
    field_simp
    ring

lemma inv_gen (c : ℂ) {r : ℝ} (hr : 0 < r) {C : Set Plane} (h : GenCircle C) :
    GenCircle (inv c r '' C) := by
  have : inv c r '' C = mob (g c r) '' (bar '' C) := by
    rw [Set.image_image]; exact Set.image_congr fun z _ => inv_eq c r z
  rw [this]; exact mob_gen (g_det_ne c hr) (bar_gen h)

/-- A generalised circle is a line if and only if it contains `∞`. -/
lemma kind {C : Set Plane} (h : GenCircle C) : (IsLine C ↔ ∞ ∈ C) ∧ (IsCircle C ↔ ∞ ∉ C) := by
  have a : IsLine C → ∞ ∈ C := by rintro ⟨w, t, -, rfl⟩; exact infty_mem_line w t
  have b : IsCircle C → ∞ ∉ C := by rintro ⟨w, t, -, rfl⟩; exact infty_notMem_circle w t
  exact ⟨⟨a, fun hi => h.resolve_left fun hc => b hc hi⟩,
    ⟨b, fun hi => h.resolve_right fun hl => hi (a hl)⟩⟩

lemma infty_mem_image (c : ℂ) {r : ℝ} (hr : 0 < r) (C : Set Plane) :
    (∞ ∈ inv c r '' C ↔ (c : Plane) ∈ C) ∧ ((c : Plane) ∈ inv c r '' C ↔ ∞ ∈ C) := by
  have hi := (inv_involutive c hr).injective
  constructor
  · conv_lhs => rw [← inv_centre c r]
    exact hi.mem_set_image
  · conv_lhs => rw [← inv_infty c r]
    exact hi.mem_set_image

/-- `I` preserves each line through `c`. -/
lemma line_through (c : ℂ) {r : ℝ} (hr : 0 < r) {C : Set Plane} (h : IsLine C)
    (hc : (c : Plane) ∈ C) : inv c r '' C = C := by
  obtain ⟨w, t, hw, rfl⟩ := h
  rw [mem_line_coe] at hc
  refine Touching.image_eq_of_iff (inv_involutive c hr) fun z => ?_
  induction z using OnePoint.rec with
  | infty => simp [hc]
  | coe x =>
    by_cases hx : x = c
    · simp [hx, hc]
    have hn : 0 < r ^ 2 / normSq (x - c) :=
      div_pos (by positivity) (normSq_pos.mpr (sub_ne_zero.mpr hx))
    rw [inv_coe r hx, mem_line_coe, mem_line_coe, ← ofReal_pow, Touching.div_conj, mul_add, add_re,
      hc, mul_left_comm, re_ofReal_mul, mul_sub, sub_re, hc]
    constructor
    · intro h; rw [h]; ring
    · intro h
      have : r ^ 2 / normSq (x - c) * ((conj w * x).re - t) = 0 := by linarith
      linarith [(mul_eq_zero.mp this).resolve_left hn.ne']

/-- The image of a circle that does not pass through `c`. -/
lemma circle_image (c a : ℂ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (h : s ≠ ‖a - c‖) :
    inv c r '' circle a s = circle (c + (r : ℂ) ^ 2 * (a - c) / ((‖a - c‖ ^ 2 - s ^ 2 : ℝ) : ℂ))
      (r ^ 2 * s / |‖a - c‖ ^ 2 - s ^ 2|) := by
  set d := a - c with hd
  set Δ := ‖d‖ ^ 2 - s ^ 2 with hΔ
  have hΔ0 : Δ ≠ 0 := by
    intro h0
    exact h ((pow_left_inj₀ hs.le (norm_nonneg _) two_ne_zero).mp (by linarith))
  have hc : (r : ℂ) ^ 2 * d / (Δ : ℂ) = ((r ^ 2 / Δ : ℝ) : ℂ) * d := by push_cast; ring
  have hd2 : d.re ^ 2 + d.im ^ 2 = Δ + s ^ 2 := by
    rw [hΔ, ← normSq_eq_norm_sq, normSq_apply]; ring
  have rad : 0 ≤ r ^ 2 * s / |Δ| := by positivity
  have crit (y : ℂ) (S : ℝ) (hS : 0 ≤ S) : ‖y‖ = S ↔ y.re ^ 2 + y.im ^ 2 = S ^ 2 := by
    rw [← pow_left_inj₀ (norm_nonneg _) hS two_ne_zero, ← normSq_eq_norm_sq, normSq_apply]
    ring_nf
  refine Touching.image_eq_of_iff (inv_involutive c hr) fun z => ?_
  induction z using OnePoint.rec with
  | infty =>
    rw [inv_infty, mem_circle_coe, hc, crit _ _ rad, div_pow, sq_abs]
    simp only [infty_notMem_circle, false_iff]
    intro h0
    simp only [sub_re, sub_im, add_re, add_im, re_ofReal_mul, im_ofReal_mul] at h0
    field_simp at h0
    have : r ^ 4 * Δ = 0 := by linear_combination h0 - r ^ 4 * hd2
    exact hΔ0 ((mul_eq_zero.mp this).resolve_left (by positivity))
  | coe x =>
    by_cases hx : x = c
    · rw [hx, inv_centre, mem_circle_coe]
      simp only [infty_notMem_circle, iff_false]
      rw [norm_sub_rev]; exact h.symm
    have hN : 0 < normSq (x - c) := normSq_pos.mpr (sub_ne_zero.mpr hx)
    -- the equation for `ζ = z - c`, where `z` is the image of `x`
    have he : (x.re - a.re) ^ 2 + (x.im - a.im) ^ 2 =
        normSq (x - c) - 2 * (d.re * (x.re - c.re) + d.im * (x.im - c.im)) + (Δ + s ^ 2) := by
      rw [normSq_apply, ← hd2, hd]; simp only [sub_re, sub_im]; ring
    rw [inv_coe r hx, mem_circle_coe, mem_circle_coe, crit _ _ hs.le, crit _ _ rad, div_pow, sq_abs,
      sub_re, sub_im, he, hc, add_sub_add_left_eq_sub, ← ofReal_pow, Touching.div_conj]
    simp only [sub_re, sub_im, re_ofReal_mul, im_ofReal_mul]
    set m := normSq (x - c) with hm
    have hm' : m = (x.re - c.re) ^ 2 + (x.im - c.im) ^ 2 := by
      rw [hm, normSq_apply, sub_re, sub_im]; ring
    set ζ := x.re - c.re
    set η := x.im - c.im
    set q := d.re * ζ + d.im * η with hq
    have expand : (r ^ 2 / m * ζ - r ^ 2 / Δ * d.re) ^ 2 + (r ^ 2 / m * η - r ^ 2 / Δ * d.im) ^ 2 -
        (r ^ 2 * s) ^ 2 / Δ ^ 2 = r ^ 4 / (m * Δ) * (Δ - 2 * q + m) := by
      have : (r ^ 2 / m * ζ - r ^ 2 / Δ * d.re) ^ 2 + (r ^ 2 / m * η - r ^ 2 / Δ * d.im) ^ 2 =
          r ^ 4 / m ^ 2 * (ζ ^ 2 + η ^ 2) - 2 * (r ^ 4 / (m * Δ)) * q +
            r ^ 4 / Δ ^ 2 * (d.re ^ 2 + d.im ^ 2) := by
        rw [hq]; field_simp; ring
      rw [this, ← hm', hd2]; field_simp; ring
    have hf : r ^ 4 / (m * Δ) ≠ 0 := div_ne_zero (by positivity) (mul_ne_zero hN.ne' hΔ0)
    rw [← sub_eq_zero (b := (r ^ 2 * s) ^ 2 / Δ ^ 2), expand, mul_eq_zero, or_iff_right hf]
    constructor <;> intro h <;> linarith

/-! ### Step 3, parts (c) and (d) -/

/-- The factor `z - w`; it is `1`, that is, deleted, if one of the points is `∞`. -/
def gap (z w : Plane) : ℂ := OnePoint.elim z 1 (fun x => OnePoint.elim w 1 (fun y => x - y))

/-- The cross ratio of grp.linear.cross-ratio, for four different points. -/
def cr (z₁ z₂ z₃ z₄ : Plane) : ℂ := gap z₄ z₂ * gap z₃ z₁ / (gap z₄ z₁ * gap z₃ z₂)

structure Different (z₁ z₂ z₃ z₄ : Plane) : Prop where
  h12 : z₁ ≠ z₂
  h13 : z₁ ≠ z₃
  h14 : z₁ ≠ z₄
  h23 : z₂ ≠ z₃
  h24 : z₂ ≠ z₄
  h34 : z₃ ≠ z₄

lemma cr_br {z₁ z₂ z₃ z₄ : Plane} (h : Different z₁ z₂ z₃ z₄) : cr z₁ z₂ z₃ z₄ =
    br (rep z₄) (rep z₂) * br (rep z₃) (rep z₁) / (br (rep z₄) (rep z₁) * br (rep z₃) (rep z₂)) := by
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := h
  induction z₁ using OnePoint.rec <;> induction z₂ using OnePoint.rec <;>
    induction z₃ using OnePoint.rec <;> induction z₄ using OnePoint.rec <;>
    first
      | contradiction
      | (simp [cr, gap, br]; done)
      | (simp [cr, gap, br]; rw [← neg_div_neg_eq]; simp)

lemma br_ne {z w : Plane} (h : z ≠ w) : br (rep z) (rep w) ≠ 0 := by
  induction z using OnePoint.rec <;> induction w using OnePoint.rec
  · exact absurd rfl h
  · simp [br]
  · simp [br]
  · simpa [br, sub_eq_zero] using h

/-- Fractional linear maps preserve the cross ratio. -/
lemma cr_mob {M : Mat} (hM : det M ≠ 0) {z₁ z₂ z₃ z₄ : Plane} (h : Different z₁ z₂ z₃ z₄) :
    cr (mob M z₁) (mob M z₂) (mob M z₃) (mob M z₄) = cr z₁ z₂ z₃ z₄ := by
  have hi := mob_injective hM
  have h' : Different (mob M z₁) (mob M z₂) (mob M z₃) (mob M z₄) :=
    ⟨hi.ne h.h12, hi.ne h.h13, hi.ne h.h14, hi.ne h.h23, hi.ne h.h24, hi.ne h.h34⟩
  rw [cr_br h, cr_br h']
  have key (z w : Plane) : ∀ k l : ℂ, act M (rep z) = k • rep (mob M z) →
      act M (rep w) = l • rep (mob M w) →
      k * l * br (rep (mob M z)) (rep (mob M w)) = det M * br (rep z) (rep w) := by
    intro k l e e'
    rw [← bracket, e, e']; simp [br]; ring
  obtain ⟨k₁, n₁, e₁⟩ := mob_rep hM z₁
  obtain ⟨k₂, n₂, e₂⟩ := mob_rep hM z₂
  obtain ⟨k₃, n₃, e₃⟩ := mob_rep hM z₃
  obtain ⟨k₄, n₄, e₄⟩ := mob_rep hM z₄
  have a := key z₄ z₂ _ _ e₄ e₂
  have b := key z₃ z₁ _ _ e₃ e₁
  have c := key z₄ z₁ _ _ e₄ e₁
  have d := key z₃ z₂ _ _ e₃ e₂
  rw [div_eq_div_iff (mul_ne_zero (br_ne h'.h14.symm) (br_ne h'.h23.symm))
    (mul_ne_zero (br_ne h.h14.symm) (br_ne h.h23.symm))]
  have n : k₁ * k₂ * k₃ * k₄ * det M ^ 2 ≠ 0 := by positivity
  apply mul_left_cancel₀ n
  calc _ = (k₄ * k₂ * br (rep (mob M z₄)) (rep (mob M z₂))) *
        (k₃ * k₁ * br (rep (mob M z₃)) (rep (mob M z₁))) *
        ((det M * br (rep z₄) (rep z₁)) * (det M * br (rep z₃) (rep z₂))) := by ring
    _ = _ := by rw [a, b, ← c, ← d]; ring

lemma cr_bar {z₁ z₂ z₃ z₄ : Plane} :
    cr (bar z₁) (bar z₂) (bar z₃) (bar z₄) = conj (cr z₁ z₂ z₃ z₄) := by
  have e (z w : Plane) : gap (bar z) (bar w) = conj (gap z w) := by
    induction z using OnePoint.rec <;> induction w using OnePoint.rec <;> simp [gap]
  simp only [cr, e, map_div₀, map_mul]

lemma cr_inv (c : ℂ) {r : ℝ} (hr : 0 < r) {z₁ z₂ z₃ z₄ : Plane} (h : Different z₁ z₂ z₃ z₄) :
    cr (inv c r z₁) (inv c r z₂) (inv c r z₃) (inv c r z₄) = conj (cr z₁ z₂ z₃ z₄) := by
  have hi := bar_bar.injective
  rw [inv_eq, inv_eq, inv_eq, inv_eq, cr_mob (g_det_ne c hr) ⟨hi.ne h.h12, hi.ne h.h13, hi.ne h.h14,
    hi.ne h.h23, hi.ne h.h24, hi.ne h.h34⟩, cr_bar]

/-- The only generalised circle through `∞, 0, 1` is the real line. -/
lemma real_line {C : Set Plane} (h : GenCircle C) (h1 : ∞ ∈ C) (h2 : ((0 : ℂ) : Plane) ∈ C)
    (h3 : ((1 : ℂ) : Plane) ∈ C) : C = line I 0 := by
  obtain ⟨w, t, hw, rfl⟩ := (kind h).1.mpr h1
  rw [mem_line_coe] at h2 h3
  have ht : t = 0 := by simpa using h2.symm
  have hre : w.re = 0 := by simpa [ht] using h3
  have him : w.im ≠ 0 := fun h0 => hw (Complex.ext hre h0)
  ext z
  induction z using OnePoint.rec with
  | infty => simp
  | coe x => simp [mem_line_coe, ht, hre, him]

/-- The map that sends `z₁, z₂, z₃` to `∞, 0, 1`. -/
def h₀ (z₁ z₂ z₃ : Plane) : Mat :=
  ⟨(rep z₂).2 * br (rep z₃) (rep z₁), -(rep z₂).1 * br (rep z₃) (rep z₁),
    (rep z₁).2 * br (rep z₃) (rep z₂), -(rep z₁).1 * br (rep z₃) (rep z₂)⟩

lemma act_h₀ (z₁ z₂ z₃ z : Plane) : act (h₀ z₁ z₂ z₃) (rep z) =
    (br (rep z) (rep z₂) * br (rep z₃) (rep z₁), br (rep z) (rep z₁) * br (rep z₃) (rep z₂)) := by
  ext <;> simp only [act, h₀, br] <;> ring

lemma concyclic_iff {z₁ z₂ z₃ z₄ : Plane} (h : Different z₁ z₂ z₃ z₄) :
    (∃ C, GenCircle C ∧ z₁ ∈ C ∧ z₂ ∈ C ∧ z₃ ∈ C ∧ z₄ ∈ C) ↔ (cr z₁ z₂ z₃ z₄).im = 0 := by
  have n31 := br_ne h.h13.symm
  have n32 := br_ne h.h23.symm
  have hM : det (h₀ z₁ z₂ z₃) ≠ 0 := by
    have : det (h₀ z₁ z₂ z₃) =
        -(br (rep z₁) (rep z₂) * br (rep z₃) (rep z₁) * br (rep z₃) (rep z₂)) := by
      simp only [det, h₀, br]; ring
    rw [this]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (br_ne h.h12) n31) n32)
  have self (z : Plane) : br (rep z) (rep z) = 0 := by simp [br]; ring
  have e1 : mob (h₀ z₁ z₂ z₃) z₁ = ∞ := by rw [mob, act_h₀, self]; simp [pt]
  have e2 : mob (h₀ z₁ z₂ z₃) z₂ = ((0 : ℂ) : Plane) := by
    rw [mob, act_h₀, self]; simp [pt, br_ne h.h12.symm, n32]
  have e3 : mob (h₀ z₁ z₂ z₃) z₃ = ((1 : ℂ) : Plane) := by
    rw [mob, act_h₀, mul_comm (br (rep z₃) (rep z₂))]
    simp [pt, n31, n32]
  have e4 : mob (h₀ z₁ z₂ z₃) z₄ = (cr z₁ z₂ z₃ z₄ : Plane) := by
    rw [mob, act_h₀, cr_br h]; simp [pt, br_ne h.h14.symm, n32]
  have hi := mob_injective hM
  have real (x : ℂ) : (x : Plane) ∈ line I 0 ↔ x.im = 0 := by rw [mem_line_coe]; simp
  constructor
  · rintro ⟨C, hC, m1, m2, m3, m4⟩
    have := real_line (mob_gen hM hC) (e1 ▸ Set.mem_image_of_mem _ m1)
      (e2 ▸ Set.mem_image_of_mem _ m2) (e3 ▸ Set.mem_image_of_mem _ m3)
    rw [← real, ← this, ← e4]
    exact Set.mem_image_of_mem _ m4
  · intro him
    have hl : GenCircle (line I 0) := Or.inr ⟨I, 0, I_ne_zero, rfl⟩
    have hM' := (inverse _ hM).2.2
    refine ⟨_, mob_gen hM' hl, ?_⟩
    have back {z y : Plane} (e : mob (h₀ z₁ z₂ z₃) z = y) (hy : y ∈ line I 0) :
        z ∈ mob (Arche.Lessons.ProjectivePlanes.MobiusCircles.inv (h₀ z₁ z₂ z₃)) '' line I 0 :=
      ⟨y, hy, hi (by rw [mob_inverse hM, e])⟩
    exact ⟨back e1 (infty_mem_line _ _), back e2 ((real 0).mpr rfl), back e3 ((real 1).mpr rfl),
      back e4 ((real _).mpr him)⟩

/-! ### Step 4, part (e) -/

attribute [local instance] Complex.finrank_real_complex_fact

/-- The derivative: conjugation followed by a multiplication. -/
def derivative (c : ℂ) (r : ℝ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  (-(r : ℂ) ^ 2 / conj (z - c) ^ 2) • (conjCLE : ℂ →L[ℝ] ℂ)

lemma derivative_apply (c : ℂ) (r : ℝ) (z h : ℂ) :
    derivative c r z h = -(r : ℂ) ^ 2 * conj h / conj (z - c) ^ 2 := by
  simp [derivative]; ring

/-- The formula for the difference. -/
lemma difference {c z h : ℂ} (r : ℝ) (hz : z ≠ c) (hh : z + h ≠ c) :
    fin c r (z + h) - fin c r z = -(r : ℂ) ^ 2 * conj h / (conj (z + h - c) * conj (z - c)) := by
  have h1 := conj_sub_ne hz
  have h2 := conj_sub_ne hh
  rw [fin, fin, add_sub_add_left_eq_sub, div_sub_div _ _ h2 h1]
  congr 1
  simp only [map_sub, map_add]; ring

lemma hasDerivative {c z : ℂ} (r : ℝ) (hz : z ≠ c) :
    HasFDerivAt (fin c r) (derivative c r z) z := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have h1 := conj_sub_ne hz
  -- the error is `conj h` times a factor that tends to `0`
  let e : ℂ → ℂ := fun h => (r : ℂ) ^ 2 * conj h / (conj (z + h - c) * conj (z - c) ^ 2)
  have near : ∀ᶠ h in 𝓝 (0 : ℂ), z + h ≠ c := by
    have : ContinuousAt (fun h : ℂ => z + h) 0 := by fun_prop
    exact this.eventually_ne (by simpa using hz)
  have eq : (fun h => fin c r (z + h) - fin c r z - derivative c r z h) =ᶠ[𝓝 0]
      fun h => conj h * e h := by
    filter_upwards [near] with h hh
    have h2 := conj_sub_ne hh
    rw [difference r hz hh, derivative_apply]
    have : conj (z + h - c) = conj (z - c) + conj h := by simp only [map_sub, map_add]; ring
    simp only [e]
    rw [this] at h2 ⊢
    field_simp
    ring
  have lim : Tendsto e (𝓝 0) (𝓝 0) := by
    have n : Continuous fun h : ℂ => (r : ℂ) ^ 2 * conj h := continuous_const.mul continuous_conj
    have d : Continuous fun h : ℂ => conj (z + h - c) * conj (z - c) ^ 2 :=
      (continuous_conj.comp ((continuous_const.add continuous_id).sub continuous_const)).mul
        continuous_const
    have := (n.tendsto 0).div (d.tendsto 0) (by simpa [sub_eq_zero] using h1)
    rw [map_zero, mul_zero, zero_div] at this
    exact this
  refine eq.trans_isLittleO ?_
  have big : (fun h : ℂ => conj h) =O[𝓝 0] fun h : ℂ => h :=
    Asymptotics.isBigO_of_le _ fun h => by rw [norm_conj]
  simpa using big.mul_isLittleO ((Asymptotics.isLittleO_one_iff ℂ).mpr lim)

lemma angles {c z : ℂ} {r : ℝ} (hr : 0 < r) (hz : z ≠ c) {h k : ℂ} (h0 : h ≠ 0) (k0 : k ≠ 0) :
    InnerProductGeometry.angle (derivative c r z h) (derivative c r z k) =
        InnerProductGeometry.angle h k ∧
      Complex.orientation.oangle (derivative c r z h) (derivative c r z k) =
        -Complex.orientation.oangle h k := by
  have n : -(r : ℂ) ^ 2 / conj (z - c) ^ 2 ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (ofReal_ne_zero.mpr hr.ne')))
      (pow_ne_zero 2 (conj_sub_ne hz))
  have e (y : ℂ) : derivative c r z y = -(r : ℂ) ^ 2 / conj (z - c) ^ 2 * conj y := by
    simp [derivative]
  set q := -(r : ℂ) ^ 2 / conj (z - c) ^ 2 with hq
  have ch : conj h ≠ 0 := (map_ne_zero _).mpr h0
  have ck : conj k ≠ 0 := (map_ne_zero _).mpr k0
  rw [e, e]
  constructor
  · rw [angle_eq_abs_arg (mul_ne_zero n ch) (mul_ne_zero n ck), angle_eq_abs_arg h0 k0,
      mul_div_mul_left _ _ n, ← map_div₀, arg_conj]
    split_ifs with hp
    · rw [hp]
    · rw [abs_neg]
  · rw [Complex.oangle, Complex.oangle]
    have : conj (q * conj h) * (q * conj k) = ((normSq q : ℝ) : ℂ) * conj (conj h * k) := by
      rw [normSq_eq_conj_mul_self]; simp only [map_mul, conj_conj]; ring
    rw [this, arg_ofReal_mul (normSq_pos.mpr n), arg_conj_coe_angle]

/-- geo.inversion.circles.proof. -/
theorem circles (c : ℂ) {r : ℝ} (hr : 0 < r) :
    -- (a)
    ((∀ z, inv c r (inv c r z) = z) ∧ (∀ z, inv c r z = z ↔ z ∈ circle c r) ∧
      ∀ z w : ℂ, z ≠ c → w ≠ c → ∃ z' w' : ℂ, inv c r z = z' ∧ inv c r w = w' ∧
        ‖z' - w'‖ = r ^ 2 * ‖z - w‖ / (‖z - c‖ * ‖w - c‖)) ∧
    -- (b)
    ((∀ C, GenCircle C → GenCircle (inv c r '' C)) ∧
      (∀ C, IsLine C → (c : Plane) ∈ C → inv c r '' C = C) ∧
      (∀ C, IsLine C → (c : Plane) ∉ C → IsCircle (inv c r '' C) ∧ (c : Plane) ∈ inv c r '' C) ∧
      (∀ C, IsCircle C → (c : Plane) ∈ C → IsLine (inv c r '' C) ∧ (c : Plane) ∉ inv c r '' C) ∧
      ∀ a s, 0 < s → s ≠ ‖a - c‖ → inv c r '' circle a s =
        circle (c + (r : ℂ) ^ 2 * (a - c) / ((‖a - c‖ ^ 2 - s ^ 2 : ℝ) : ℂ))
          (r ^ 2 * s / |‖a - c‖ ^ 2 - s ^ 2|)) ∧
    -- (c)
    (∀ z₁ z₂ z₃ z₄, Different z₁ z₂ z₃ z₄ →
      cr (inv c r z₁) (inv c r z₂) (inv c r z₃) (inv c r z₄) = conj (cr z₁ z₂ z₃ z₄) ∧
      ‖cr (inv c r z₁) (inv c r z₂) (inv c r z₃) (inv c r z₄)‖ = ‖cr z₁ z₂ z₃ z₄‖) ∧
    -- (d)
    (∀ z₁ z₂ z₃ z₄, Different z₁ z₂ z₃ z₄ →
      ((∃ C, GenCircle C ∧ z₁ ∈ C ∧ z₂ ∈ C ∧ z₃ ∈ C ∧ z₄ ∈ C) ↔ (cr z₁ z₂ z₃ z₄).im = 0)) ∧
    -- (e)
    ∀ z, z ≠ c → (∀ᶠ x in 𝓝 z, inv c r (x : ℂ) = (fin c r x : Plane)) ∧
      HasFDerivAt (fin c r) (derivative c r z) z ∧
      (∀ h, derivative c r z h = -(r : ℂ) ^ 2 * conj h / conj (z - c) ^ 2) ∧
      ∀ h k, h ≠ 0 → k ≠ 0 →
        InnerProductGeometry.angle (derivative c r z h) (derivative c r z k) =
          InnerProductGeometry.angle h k ∧
        Complex.orientation.oangle (derivative c r z h) (derivative c r z k) =
          -Complex.orientation.oangle h k := by
  refine ⟨⟨inv_involutive c hr, fixed c hr, fun z w hz hw => ⟨_, _, inv_fin r hz, inv_fin r hw,
    distances r hz hw⟩⟩, ⟨fun C => inv_gen c hr, fun C => line_through c hr, fun C hC hc => ?_,
    fun C hC hc => ?_, fun a s hs h => circle_image c a hr hs h⟩, fun _ _ _ _ h => ?_,
    fun _ _ _ _ h => concyclic_iff h, fun z hz => ⟨?_, hasDerivative r hz, derivative_apply c r z,
    fun h k => angles hr hz⟩⟩
  · obtain ⟨i1, i2⟩ := infty_mem_image c hr C
    exact ⟨(kind (inv_gen c hr (Or.inr hC))).2.mpr (mt i1.mp hc),
      i2.mpr ((kind (Or.inr hC)).1.mp hC)⟩
  · obtain ⟨i1, i2⟩ := infty_mem_image c hr C
    exact ⟨(kind (inv_gen c hr (Or.inl hC))).1.mpr (i1.mpr hc),
      mt i2.mp ((kind (Or.inl hC)).2.mp hC)⟩
  · rw [cr_inv c hr h, norm_conj]; exact ⟨rfl, rfl⟩
  · filter_upwards [isOpen_ne.mem_nhds hz] with x hx using inv_fin r hx

end Arche.Lessons.CircleInversion.Circles
end
