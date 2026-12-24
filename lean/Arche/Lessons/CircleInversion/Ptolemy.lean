import Arche.Lessons.CircleInversion.Circles
import Arche.Lessons.PlaneGeometry.Ptolemy

/-! geo.inversion.ptolemy.proof: the case of equality in Ptolemy's inequality. -/

noncomputable section
namespace Arche.Lessons.CircleInversion.Ptolemy

open Complex OnePoint Shared Circles
open scoped ComplexConjugate

/-! ### Step 1: the condition -/

/-- The angle at `z` under which one sees the diagonal from `a` to `c`. -/
def view (a c z : ℂ) : ℂ := (a - z) / (c - z)

lemma condition {a b c d : ℂ} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d)
    (cd : c ≠ d) : ‖a - c‖ * ‖b - d‖ = ‖a - b‖ * ‖c - d‖ + ‖b - c‖ * ‖a - d‖ ↔
      ∃ q : ℝ, 0 < q ∧ view a c b = -q * view a c d := by
  have := ((PlaneGeometry.Ptolemy.identity a b c d ab ac ad bc bd cd).1).2
  rw [PlaneGeometry.Ptolemy.lhs, PlaneGeometry.Ptolemy.rhs] at this
  rw [this, PlaneGeometry.Ptolemy.pos]
  refine exists_congr fun q => and_congr_right fun _ => ?_
  have h1 := sub_ne_zero.mpr bc
  have h2 := sub_ne_zero.mpr ad
  have h3 := sub_ne_zero.mpr cd
  have h4 := sub_ne_zero.mpr bc.symm
  rw [PlaneGeometry.Ptolemy.Q, view, view, div_eq_iff (mul_ne_zero h1 h2), mul_div_assoc',
    div_eq_div_iff h4 h3]
  constructor <;> intro h <;> linear_combination h

/-- The quotient is the cross ratio of `d, b, c, a`. -/
lemma cross {a b c d : ℂ} : cr d b c a = view a c b / view a c d := by
  simp only [cr, gap, view, OnePoint.elim_some]
  rw [div_div_div_eq, mul_comm (c - b)]

/-! ### Step 2: the sides of the line -/

/-- The function `s`, which vanishes on the line through `a` and `c` only. -/
def side (a c z : ℂ) : ℝ := ((a - z) * conj (c - z)).im

lemma side_affine (a c z w : ℂ) (t : ℝ) :
    side a c (AffineMap.lineMap z w t) = (1 - t) * side a c z + t * side a c w := by
  simp [side, AffineMap.lineMap_apply]; ring

lemma side_eq (a c z : ℂ) (h : a ≠ c) : side a c z = -normSq (c - a) * ((z - a) / (c - a)).im := by
  have h' : c - a ≠ 0 := sub_ne_zero.mpr h.symm
  have : (a - z) * conj (c - z) =
      ((normSq (c - a) : ℝ) : ℂ) * (-((z - a) / (c - a)) * (1 - conj ((z - a) / (c - a)))) := by
    have h2 : conj (c - a) ≠ 0 := (map_ne_zero _).mpr h'
    rw [← mul_conj, map_div₀]
    field_simp
    simp only [map_sub]; ring
  rw [side, this, im_ofReal_mul]
  simp only [mul_im, neg_im, neg_re, sub_re, sub_im, one_re, one_im, conj_re, conj_im]; ring

lemma mem_line_iff {a c : ℂ} (h : a ≠ c) (z : ℂ) : z ∈ line[ℝ, a, c] ↔ side a c z = 0 := by
  have h' : c - a ≠ 0 := sub_ne_zero.mpr h.symm
  rw [side_eq a c z h, mul_eq_zero, or_iff_right (neg_ne_zero.mpr (normSq_pos.mpr h').ne'),
    mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    rw [AffineMap.lineMap_apply]
    simp [h']
  · intro h0
    refine ⟨((z - a) / (c - a)).re, ?_⟩
    have : (((z - a) / (c - a)).re : ℂ) = (z - a) / (c - a) := Complex.ext rfl (by simpa using h0.symm)
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, real_smul, this, div_mul_cancel₀ _ h']
    ring

/-- The points `b` and `d` lie on different sides of the line if and only if `s` has different
signs. -/
lemma opposite_iff {a c : ℂ} (h : a ≠ c) (b d : ℂ) :
    line[ℝ, a, c].SOppSide b d ↔ side a c b * side a c d < 0 := by
  rw [AffineSubspace.SOppSide, AffineSubspace.wOppSide_iff_exists_wbtw, mem_line_iff h,
    mem_line_iff h]
  constructor
  · rintro ⟨⟨p, hp, t, ⟨t0, t1⟩, rfl⟩, hb, hd⟩
    rw [mem_line_iff h, side_affine] at hp
    have t0' : t ≠ 0 := by rintro rfl; simp at hp; exact hb hp
    have t1' : t ≠ 1 := by rintro rfl; simp at hp; exact hd hp
    have p0 : 0 < t := lt_of_le_of_ne t0 t0'.symm
    have p1 : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne t1 t1')
    have : (1 - t) * (side a c b * side a c d) = -(t * side a c d ^ 2) := by
      linear_combination side a c d * hp
    have h2 : 0 < t * side a c d ^ 2 := by positivity
    by_contra hn
    push Not at hn
    have := mul_nonneg p1.le hn
    linarith
  · intro hneg
    have hb : side a c b ≠ 0 := by rintro h0; rw [h0, zero_mul] at hneg; exact lt_irrefl _ hneg
    have hd : side a c d ≠ 0 := by rintro h0; rw [h0, mul_zero] at hneg; exact lt_irrefl _ hneg
    refine ⟨⟨AffineMap.lineMap b d (side a c b / (side a c b - side a c d)), ?_, _, ?_, rfl⟩,
      hb, hd⟩
    · have hne : side a c b - side a c d ≠ 0 := by
        intro h0
        rw [sub_eq_zero.mp h0] at hneg
        exact absurd hneg (not_lt.mpr (mul_self_nonneg _))
      rw [mem_line_iff h, side_affine]
      field_simp; ring
    · rcases mul_neg_iff.mp hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨div_nonneg h1.le (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
      · exact ⟨div_nonneg_of_nonpos h1.le (by linarith),
          (div_le_one_of_neg (by linarith)).mpr (by linarith)⟩

lemma view_im {a c z : ℂ} : (view a c z).im = side a c z / ‖c - z‖ ^ 2 := by
  rw [view, div_eq_mul_inv, inv_def, ← mul_assoc, side, ← normSq_eq_norm_sq, mul_comm,
    im_ofReal_mul]
  ring

/-- Step 2 for the numbers `u` and `v`. -/
lemma sides {a b c d : ℂ} (ac : a ≠ c) (bc : b ≠ c) (cd : c ≠ d) :
    line[ℝ, a, c].SOppSide b d ↔ (view a c b).im * (view a c d).im < 0 := by
  have h1 : 0 < ‖c - b‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr bc.symm)) 2
  have h2 : 0 < ‖c - d‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr cd)) 2
  rw [opposite_iff ac, view_im, view_im, div_mul_div_comm, div_lt_iff₀ (mul_pos h1 h2), zero_mul]

/-! ### Step 3: the two cases -/

/-- A point of the line lies between `a` and `c` if and only if the quotient is negative. -/
lemma between_iff {a c z : ℂ} (ac : a ≠ c) (az : a ≠ z) (cz : c ≠ z) (h : (view a c z).im = 0) :
    Sbtw ℝ a z c ↔ (view a c z).re < 0 := by
  have h' : c - a ≠ 0 := sub_ne_zero.mpr ac.symm
  have hz : z ∈ line[ℝ, a, c] := by
    rw [mem_line_iff ac]
    rw [view_im, div_eq_zero_iff] at h
    exact h.resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr cz)))
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz
  have e : AffineMap.lineMap a c t = a + t * (c - a) := by
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, real_smul, add_comm]
  have t0 : t ≠ 0 := by rintro rfl; simp at az
  have t1 : 1 - t ≠ 0 := by
    intro h1
    have : t = 1 := by linarith
    subst this
    simp at cz
  have v : view a c (AffineMap.lineMap a c t) = ((-t / (1 - t) : ℝ) : ℂ) := by
    have t1' : (1 - (t : ℂ)) ≠ 0 := by rw [← ofReal_one, ← ofReal_sub]; exact ofReal_ne_zero.mpr t1
    rw [view, e, show a - (a + t * (c - a)) = -t * (c - a) by ring,
      show c - (a + t * (c - a)) = (1 - t) * (c - a) by ring, mul_div_mul_right _ _ h']
    push_cast; rfl
  rw [v, ofReal_re, sbtw_iff_mem_image_Ioo_and_ne, and_iff_left ac,
    (AffineMap.lineMap_injective ℝ ac).mem_set_image]
  constructor
  · rintro ⟨h0, h1⟩
    exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  · intro hneg
    rcases div_neg_iff.mp hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · linarith
    · exact ⟨by linarith, by linarith⟩

/-- A line in the sense of `Shared` that contains `a` and `c`. -/
lemma on_line {a c z w : ℂ} {t : ℝ} (hw : w ≠ 0) (ha : (a : Plane) ∈ line w t)
    (hc : (c : Plane) ∈ line w t) (hz : (z : Plane) ∈ line w t) : side a c z = 0 := by
  rw [mem_line_coe] at ha hc hz
  simp only [mul_re, conj_re, conj_im] at ha hc hz
  have h1 : w.re * (a.re - z.re) + w.im * (a.im - z.im) = 0 := by linarith
  have h2 : w.re * (c.re - z.re) + w.im * (c.im - z.im) = 0 := by linarith
  have e : side a c z = (a.im - z.im) * (c.re - z.re) - (a.re - z.re) * (c.im - z.im) := by
    simp [side]; ring
  rw [e]
  by_cases h : w.re = 0
  · have him : w.im ≠ 0 := fun h0 => hw (Complex.ext h h0)
    apply mul_left_cancel₀ him
    linear_combination (c.re - z.re) * h1 - (a.re - z.re) * h2
  · apply mul_left_cancel₀ h
    linear_combination -(c.im - z.im) * h1 + (a.im - z.im) * h2

lemma line_of_side {a c : ℂ} (ac : a ≠ c) : ∃ w t, w ≠ 0 ∧ (a : Plane) ∈ line w t ∧
    (c : Plane) ∈ line w t ∧ ∀ z, side a c z = 0 → (z : Plane) ∈ line w t := by
  refine ⟨I * (c - a), (conj (I * (c - a)) * a).re, mul_ne_zero I_ne_zero (sub_ne_zero.mpr ac.symm),
    by rw [mem_line_coe], ?_, fun z hz => ?_⟩
  · rw [mem_line_coe]; simp; ring
  · rw [mem_line_coe]
    simp [side] at hz ⊢
    linarith

/-- (a) The points lie on a circle, and `b` and `d` lie on different sides of the line through `a`
and `c`. -/
def CaseA (a b c d : ℂ) : Prop :=
  (∃ m ρ, 0 < ρ ∧ (a : Plane) ∈ circle m ρ ∧ (b : Plane) ∈ circle m ρ ∧ (c : Plane) ∈ circle m ρ ∧
    (d : Plane) ∈ circle m ρ) ∧ line[ℝ, a, c].SOppSide b d

/-- (b) The points lie on a line, and exactly one of `b` and `d` lies between `a` and `c`. -/
def CaseB (a b c d : ℂ) : Prop :=
  (∃ w t, w ≠ 0 ∧ (a : Plane) ∈ line w t ∧ (b : Plane) ∈ line w t ∧ (c : Plane) ∈ line w t ∧
    (d : Plane) ∈ line w t) ∧ Xor (Sbtw ℝ a b c) (Sbtw ℝ a d c)

/-- geo.inversion.ptolemy.proof. -/
theorem ptolemy {a b c d : ℂ} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d)
    (cd : c ≠ d) : ‖a - c‖ * ‖b - d‖ = ‖a - b‖ * ‖c - d‖ + ‖b - c‖ * ‖a - d‖ ↔
      CaseA a b c d ∨ CaseB a b c d := by
  rw [condition ab ac ad bc bd cd]
  set u := view a c b with hu
  set v := view a c d with hv
  have u0 : u ≠ 0 := div_ne_zero (sub_ne_zero.mpr ab) (sub_ne_zero.mpr bc.symm)
  have v0 : v ≠ 0 := div_ne_zero (sub_ne_zero.mpr ad) (sub_ne_zero.mpr cd)
  have diff : Different (d : Plane) b c a := by
    constructor <;> rw [Ne, OnePoint.coe_eq_coe] <;> first | assumption | (apply Ne.symm; assumption)
  have side0 {z : ℂ} (cz : c ≠ z) : (view a c z).im = 0 ↔ side a c z = 0 := by
    rw [view_im, div_eq_zero_iff, or_iff_left (pow_ne_zero 2
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr cz)))]
  constructor
  · rintro ⟨q, hq, e⟩
    have im : u.im = -q * v.im := by rw [e, ← ofReal_neg, im_ofReal_mul]
    have re : u.re = -q * v.re := by rw [e, ← ofReal_neg, re_ofReal_mul]
    by_cases h : v.im = 0
    · -- all four points on the line
      right
      have h' : u.im = 0 := by rw [im, h, mul_zero]
      obtain ⟨w, t, hw, la, lc, all⟩ := line_of_side ac
      refine ⟨⟨w, t, hw, la, all b ((side0 bc.symm).mp h'), lc, all d ((side0 cd).mp h)⟩, ?_⟩
      have vre : v.re ≠ 0 := fun h0 => v0 (Complex.ext h0 h)
      rw [between_iff ac ab bc.symm h', between_iff ac ad cd h, ← hu, ← hv, re]
      rcases lt_or_gt_of_ne vre with hn | hp
      · exact Or.inr ⟨hn, not_lt.mpr (by nlinarith)⟩
      · exact Or.inl ⟨by nlinarith, not_lt.mpr hp.le⟩
    · left
      have opp : u.im * v.im < 0 := by
        rw [im]
        have : 0 < v.im ^ 2 := by positivity
        nlinarith
      refine ⟨?_, (sides ac bc cd).mpr opp⟩
      have real : (cr d b c a).im = 0 := by
        rw [cross, ← hu, ← hv, e, mul_div_cancel_right₀ _ v0, ← ofReal_neg, ofReal_im]
      obtain ⟨C, hC, md, mb, mc, ma⟩ := (concyclic_iff diff).mpr real
      rcases hC with ⟨m, ρ, hρ, rfl⟩ | ⟨w, t, hw, rfl⟩
      · exact ⟨m, ρ, hρ, ma, mb, mc, md⟩
      · -- it is not a line, because `d` is not on the line through `a` and `c`
        exact absurd ((side0 cd).mpr (on_line hw ma mc md)) h
  · rintro (⟨⟨m, ρ, hρ, ma, mb, mc, md⟩, opp⟩ | ⟨⟨w, t, hw, la, lb, lc, ld⟩, x⟩)
    · rw [sides ac bc cd, ← hu, ← hv] at opp
      have real := (concyclic_iff diff).mp ⟨_, Or.inl ⟨m, ρ, hρ, rfl⟩, md, mb, mc, ma⟩
      rw [cross, ← hu, ← hv] at real
      have e : u = -((-(u / v).re : ℝ) : ℂ) * v := by
        have : (((u / v).re : ℝ) : ℂ) = u / v := Complex.ext rfl (by simpa using real.symm)
        rw [ofReal_neg, neg_neg, this, div_mul_cancel₀ _ v0]
      refine ⟨-(u / v).re, ?_, e⟩
      have im := congrArg Complex.im e
      rw [← ofReal_neg, im_ofReal_mul] at im
      by_contra hn
      push Not at hn
      rw [im] at opp
      nlinarith [sq_nonneg v.im]
    · have hb : u.im = 0 := (side0 bc.symm).mpr (on_line hw la lc lb)
      have hd : v.im = 0 := (side0 cd).mpr (on_line hw la lc ld)
      rw [between_iff ac ab bc.symm hb, between_iff ac ad cd hd, ← hu, ← hv] at x
      have ure : u.re ≠ 0 := fun h0 => u0 (Complex.ext h0 hb)
      have vre : v.re ≠ 0 := fun h0 => v0 (Complex.ext h0 hd)
      refine ⟨-(u.re / v.re), ?_, ?_⟩
      · rw [neg_pos, div_neg_iff]
        rcases x with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨h1, lt_of_le_of_ne (not_lt.mp h2) vre.symm⟩
        · exact Or.inl ⟨lt_of_le_of_ne (not_lt.mp h2) ure.symm, h1⟩
      · rw [← ofReal_neg, neg_neg]
        apply Complex.ext
        · rw [re_ofReal_mul, div_mul_cancel₀ _ vre]
        · rw [im_ofReal_mul, hb, hd, mul_zero]

end Arche.Lessons.CircleInversion.Ptolemy
end
