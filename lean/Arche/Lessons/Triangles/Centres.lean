import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Norm
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Tactic

/-! The definitions of `geo.triangles.centres`, in the complex plane, by their geometric meaning,
and the formulas that follow from them. -/

noncomputable section
namespace Arche.Lessons.Triangles.Centres
open Complex ComplexConjugate

/-! ### Definitions -/

/-- The line through `x` and `y`. -/
def line (x y : ℂ) : Set ℂ := {z | ∃ t : ℝ, z = x + t * (y - x)}

/-- Three points that are not on one line. -/
def Triangle (a b c : ℂ) : Prop := ¬ Collinear ℝ ({a, b, c} : Set ℂ)

/-- The distance of `z` from the line `x y`: the infimum of the distances from its points. -/
def lineDist (z x y : ℂ) : ℝ := Metric.infDist z (line x y)

/-- `p` and `q` are on the same side of `L`: the segment between them does not meet `L`. -/
def SameSide (L : Set ℂ) (p q : ℂ) : Prop := p ∉ L ∧ q ∉ L ∧ Disjoint (segment ℝ p q) L

/-- `p` and `q` are on different sides of `L`: the segment between them meets `L`. -/
def OppSide (L : Set ℂ) (p q : ℂ) : Prop := p ∉ L ∧ q ∉ L ∧ (segment ℝ p q ∩ L).Nonempty

/-- `p` is inside the triangle: a mean of the vertices with three positive weights. -/
def Inside (a b c p : ℂ) : Prop :=
  ∃ x y z : ℝ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1 ∧ p = x * a + y * b + z * c

/-- The circle about `o` with radius `R` contains `a`, `b`, `c`. -/
def IsCircumcircle (a b c o : ℂ) (R : ℝ) : Prop := dist a o = R ∧ dist b o = R ∧ dist c o = R

/-- All three side lines have the distance `r` from `p`. -/
def Equidistant (a b c p : ℂ) (r : ℝ) : Prop :=
  lineDist p b c = r ∧ lineDist p c a = r ∧ lineDist p a b = r

/-- `i` is the incentre and `r` the inradius. -/
def IsIncentre (a b c i : ℂ) (r : ℝ) : Prop := Inside a b c i ∧ Equidistant a b c i r

/-- `j` is the excentre opposite `a` and `r` its exradius. -/
def IsExcentre (a b c j : ℂ) (r : ℝ) : Prop :=
  OppSide (line b c) j a ∧ SameSide (line c a) j b ∧ SameSide (line a b) j c ∧
    Equidistant a b c j r

def Equilateral (a b c : ℂ) : Prop := dist a b = dist b c ∧ dist b c = dist c a

/-! ### Signed areas -/

/-- Twice the signed area of `x`, `y`, `z`. -/
def det (x y z : ℂ) : ℝ := (y - x).re * (z - x).im - (y - x).im * (z - x).re

lemma det_rot (x y z : ℂ) : det y z x = det x y z := by simp [det]; ring

lemma mem_line {x y z : ℂ} (h : x ≠ y) : z ∈ line x y ↔ det x y z = 0 := by
  constructor
  · rintro ⟨t, rfl⟩; simp [det]; ring
  · intro hz
    have hn : normSq (y - x) ≠ 0 := by simpa [normSq_eq_zero, sub_eq_zero] using h.symm
    rw [normSq_apply] at hn
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t * ((y-x).re * (y-x).re + (y-x).im * (y-x).im) =
        (y-x).re * (z-x).re + (y-x).im * (z-x).im := ⟨_, div_mul_cancel₀ _ hn⟩
    unfold det at hz
    refine ⟨t, ?_⟩
    apply Complex.ext
    · apply mul_right_cancel₀ hn
      simp only [add_re, re_ofReal_mul]
      simp only [sub_re, sub_im] at *
      linear_combination (-(y.im - x.im)) * hz - (y.re - x.re) * ht
    · apply mul_right_cancel₀ hn
      simp only [add_im, im_ofReal_mul]
      simp only [sub_re, sub_im] at *
      linear_combination (y.re - x.re) * hz - (y.im - x.im) * ht

lemma triangle_iff {a b c : ℂ} : Triangle a b c ↔ det a b c ≠ 0 := by
  unfold Triangle
  rw [not_iff_comm, not_not, collinear_iff_of_mem (p₀ := a) (by simp)]
  constructor
  · intro h
    by_cases hab : a = b
    · subst hab
      refine ⟨c - a, ?_⟩
      rintro p (rfl | rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
    · obtain ⟨t, ht⟩ := (mem_line hab).2 h
      refine ⟨b - a, ?_⟩
      rintro p (rfl | rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨t, by simp [ht]; ring⟩
  · rintro ⟨v, h⟩
    obtain ⟨s, hs⟩ := h b (by simp)
    obtain ⟨t, ht⟩ := h c (by simp)
    simp only [vadd_eq_add, real_smul] at hs ht
    rw [hs, ht]; simp [det]; ring

lemma Triangle.rot {a b c : ℂ} (h : Triangle a b c) : Triangle b c a := by
  rw [triangle_iff, det_rot]; exact triangle_iff.1 h

lemma Triangle.ne {a b c : ℂ} (h : Triangle a b c) : a ≠ b := by
  rintro rfl; exact triangle_iff.1 h (by simp [det])

/-! ### Distances and sides, for a line given as a level set -/

/-- If `|e| = 1`, then `Re (z ē)` measures lengths in one direction. -/
lemma infDist_level {e : ℂ} (he : ‖e‖ = 1) (k : ℝ) (z : ℂ) :
    Metric.infDist z {w | (w * conj e).re = k} = |(z * conj e).re - k| := by
  set g := (z * conj e).re - k with hg
  have hee : e * conj e = 1 := by rw [mul_conj, normSq_eq_norm_sq, he]; simp
  have hm : z - g * e ∈ {w | (w * conj e).re = k} := by
    have : (z - g * e) * conj e = z * conj e - g := by linear_combination (-(g:ℂ)) * hee
    rw [Set.mem_ofPred, this, sub_re, ofReal_re, hg]; ring
  apply le_antisymm
  · refine (Metric.infDist_le_dist_of_mem hm).trans (le_of_eq ?_)
    rw [dist_eq, sub_sub_cancel, norm_mul, he, mul_one, norm_real, Real.norm_eq_abs]
  · rw [Metric.le_infDist ⟨_, hm⟩]
    intro w hw
    have : g = ((z - w) * conj e).re := by
      rw [sub_mul, sub_re, Set.mem_ofPred.1 hw]
    rw [this, dist_eq]
    refine (abs_re_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, norm_conj, he, mul_one]

/-- The distance from a line is twice the area divided by the length of the base. -/
lemma lineDist_eq {x y : ℂ} (h : x ≠ y) (z : ℂ) : lineDist z x y = |det x y z| / dist x y := by
  have hn : (0:ℝ) < dist x y := dist_pos.2 h
  have hn' : ((dist x y : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  set e : ℂ := I * (y - x) / (dist x y : ℝ) with he
  have e1 : ‖e‖ = 1 := by
    rw [he, norm_div, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs, abs_of_pos hn,
      dist_comm, dist_eq, div_self]
    rw [dist_comm, dist_eq] at hn; exact hn.ne'
  have key : ∀ w, (w * conj e).re - (x * conj e).re = det x y w / dist x y := by
    intro w
    rw [← sub_re, ← sub_mul, he, map_div₀, conj_ofReal, ← mul_div_assoc, div_ofReal_re]
    congr 1
    simp [det]; ring
  have hL : line x y = {w | (w * conj e).re = (x * conj e).re} := by
    ext w
    rw [mem_line h, Set.mem_ofPred, ← sub_eq_zero (a := (w * conj e).re), key, div_eq_zero_iff,
      or_iff_left hn.ne']
  rw [lineDist, hL, infDist_level e1, key, abs_div, abs_of_pos hn]

/-- A function that is affine on segments and vanishes exactly on `L` tells the sides of `L`. -/
lemma side_iff {L : Set ℂ} {g : ℂ → ℝ} (hL : ∀ z, z ∈ L ↔ g z = 0)
    (hg : ∀ p q : ℂ, ∀ s t : ℝ, s + t = 1 → g (s * p + t * q) = s * g p + t * g q) (p q : ℂ) :
    (SameSide L p q ↔ 0 < g p * g q) ∧ (OppSide L p q ↔ g p * g q < 0) := by
  have opp : OppSide L p q ↔ g p * g q < 0 := by
    constructor
    · rintro ⟨hp, hq, z, ⟨s, t, hs, ht, hst, rfl⟩, hz⟩
      rw [hL] at hp hq hz
      simp only [real_smul] at hz
      rw [hg p q s t hst] at hz
      have hs' : 0 < s := by
        rcases hs.eq_or_lt with h | h
        · subst h; simp at hst; subst hst; simp at hz; exact absurd hz hq
        · exact h
      have : s * (g p * g q) = - (t * (g q)^2) := by linear_combination g q * hz
      have ht' : 0 < t := by
        rcases ht.eq_or_lt with h | h
        · subst h; simp at hst; subst hst; simp at hz; exact absurd hz hp
        · exact h
      have h2 : 0 < t * (g q)^2 := by positivity
      by_contra hc
      have := mul_nonneg hs'.le (not_lt.1 hc)
      linarith
    · intro h
      have hp : g p ≠ 0 := by rintro h0; simp [h0] at h
      have hq : g q ≠ 0 := by rintro h0; simp [h0] at h
      refine ⟨by rwa [hL], by rwa [hL], ?_⟩
      have hd : g p - g q ≠ 0 := by
        intro h0; rw [sub_eq_zero.1 h0] at h; nlinarith [sq_nonneg (g q)]
      have hsum : -g q / (g p - g q) + g p / (g p - g q) = 1 := by field_simp; ring
      have hd2 : 0 < (g p - g q)^2 := by positivity
      refine ⟨_, ⟨-g q / (g p - g q), g p / (g p - g q), ?_, ?_, hsum, rfl⟩, ?_⟩
      · rw [show -g q / (g p - g q) = (g q ^ 2 - g p * g q) / (g p - g q)^2 by field_simp; ring]
        apply div_nonneg _ hd2.le; nlinarith [sq_nonneg (g q)]
      · rw [show g p / (g p - g q) = (g p ^ 2 - g p * g q) / (g p - g q)^2 by field_simp]
        apply div_nonneg _ hd2.le; nlinarith [sq_nonneg (g p)]
      · rw [hL]; simp only [real_smul]; rw [hg _ _ _ _ hsum]; field_simp; ring
  refine ⟨?_, opp⟩
  have : SameSide L p q ↔ (g p ≠ 0 ∧ g q ≠ 0 ∧ ¬ OppSide L p q) := by
    unfold SameSide OppSide
    rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty, hL, hL]
    tauto
  rw [this, opp, not_lt]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact lt_of_le_of_ne h3 (mul_ne_zero h1 h2).symm
  · intro h
    exact ⟨left_ne_zero_of_mul h.ne', right_ne_zero_of_mul h.ne', h.le⟩

lemma det_affine (x y p q : ℂ) (s t : ℝ) (h : s + t = 1) :
    det x y (s * p + t * q) = s * det x y p + t * det x y q := by
  obtain rfl : s = 1 - t := by linarith
  simp [det]; ring

lemma sameSide_iff {x y : ℂ} (h : x ≠ y) (p q : ℂ) :
    SameSide (line x y) p q ↔ 0 < det x y p * det x y q :=
  (side_iff (fun _ => mem_line h) (det_affine x y) p q).1

lemma oppSide_iff {x y : ℂ} (h : x ≠ y) (p q : ℂ) :
    OppSide (line x y) p q ↔ det x y p * det x y q < 0 :=
  (side_iff (fun _ => mem_line h) (det_affine x y) p q).2

/-! ### Weights: every point is a mean of the vertices, with quotients of areas as weights -/

lemma det_sum (a b c p : ℂ) : det b c p + det c a p + det a b p = det a b c := by
  simp [det]; ring

lemma det_combo (a b c p : ℂ) :
    (det a b c : ℂ) * p = det b c p * a + det c a p * b + det a b p * c := by
  apply Complex.ext <;> simp [det] <;> ring

lemma det_mean (a b c : ℂ) {x y z : ℝ} (h : x + y + z = 1) :
    det b c (x * a + y * b + z * c) = x * det a b c := by
  obtain rfl : x = 1 - y - z := by linarith
  simp [det]; ring

lemma inside_iff {a b c : ℂ} (h : Triangle a b c) (p : ℂ) : Inside a b c p ↔
    0 < det b c p * det a b c ∧ 0 < det c a p * det a b c ∧ 0 < det a b p * det a b c := by
  have hS := triangle_iff.1 h
  have hS2 : 0 < det a b c * det a b c := mul_self_pos.2 hS
  constructor
  · rintro ⟨x, y, z, hx, hy, hz, hs, rfl⟩
    have h1 := det_mean a b c hs
    have h2 := det_mean b c a (x := y) (y := z) (z := x) (by linarith)
    have h3 := det_mean c a b (x := z) (y := x) (z := y) (by linarith)
    rw [show (y * b + z * c + x * a : ℂ) = x * a + y * b + z * c by ring, det_rot a b c] at h2
    rw [show (z * c + x * a + y * b : ℂ) = x * a + y * b + z * c by ring, ← det_rot c a b] at h3
    rw [h1, h2, h3]
    simp only [mul_assoc]
    exact ⟨mul_pos hx hS2, mul_pos hy hS2, mul_pos hz hS2⟩
  · rintro ⟨h1, h2, h3⟩
    have q : ∀ u : ℝ, 0 < u * det a b c → 0 < u / det a b c := by
      intro u hu
      rw [show u / det a b c = u * det a b c / (det a b c * det a b c) by field_simp]
      exact div_pos hu hS2
    refine ⟨_, _, _, q _ h1, q _ h2, q _ h3, ?_, ?_⟩
    · rw [← add_div, ← add_div, det_sum, div_self hS]
    · have hS' : (det a b c : ℂ) ≠ 0 := by exact_mod_cast hS
      apply mul_left_cancel₀ hS'
      rw [det_combo]; push_cast; field_simp

/-- The triangle inequality is strict in a triangle. -/
lemma strict {a b c : ℂ} (h : Triangle a b c) : dist b c < dist c a + dist a b := by
  refine lt_of_le_of_ne (by linarith [dist_triangle b a c, dist_comm a b, dist_comm a c]) ?_
  intro e
  have : dist b a + dist a c = dist b c := by rw [e, dist_comm b a, dist_comm a c]; ring
  have w := (dist_add_dist_eq_iff.1 this).collinear
  exact h (by convert w using 1; ext x; simp; tauto)

/-- The points with equal distances from the side lines, sorted by the sides of the lines. The
distance `r` satisfies `r (± |bc| ± |ca| ± |ab|) = |S|`, where `S` is twice the area. -/
lemma signed_iff {a b c : ℂ} (h : Triangle a b c) {x y z : ℝ} (hx : x = 1 ∨ x = -1)
    (hy : y = 1 ∨ y = -1) (hz : z = 1 ∨ z = -1) (p : ℂ) (r : ℝ) :
    (Equidistant a b c p r ∧ 0 < x * (det b c p * det a b c) ∧
      0 < y * (det c a p * det a b c) ∧ 0 < z * (det a b p * det a b c)) ↔
    (0 < x * dist b c + y * dist c a + z * dist a b ∧
      p = ((x * dist b c : ℝ) * a + (y * dist c a : ℝ) * b + (z * dist a b : ℝ) * c) /
        ((x * dist b c + y * dist c a + z * dist a b : ℝ) : ℂ) ∧
      r = |det a b c| / (x * dist b c + y * dist c a + z * dist a b)) := by
  have hS := triangle_iff.1 h
  have ha : 0 < dist b c := dist_pos.2 h.rot.ne
  have hb : 0 < dist c a := dist_pos.2 h.rot.rot.ne
  have hc : 0 < dist a b := dist_pos.2 h.ne
  obtain ⟨σ, hσ, hσS⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ σ * det a b c = |det a b c| := by
    rcases lt_or_gt_of_ne hS with g | g
    · exact ⟨-1, .inr rfl, by rw [abs_of_neg g]; ring⟩
    · exact ⟨1, .inl rfl, by rw [abs_of_pos g]; ring⟩
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hSpos : 0 < |det a b c| := abs_pos.2 hS
  unfold Equidistant
  rw [lineDist_eq h.rot.ne, lineDist_eq h.rot.rot.ne, lineDist_eq h.ne, div_eq_iff ha.ne',
    div_eq_iff hb.ne', div_eq_iff hc.ne']
  have fwd : ∀ {ε D l : ℝ}, (ε = 1 ∨ ε = -1) → |D| = r * l → 0 < ε * (D * det a b c) →
      D = σ * ε * l * r := by
    intro ε D l hε hD hpos
    have e1 : D * det a b c = (σ * D) * |det a b c| := by
      rw [← hσS]; linear_combination (-(D * det a b c)) * hσ2
    rw [e1, ← mul_assoc] at hpos
    have h2 : 0 < ε * (σ * D) := pos_of_mul_pos_left hpos hSpos.le
    have h3 : |D| = ε * (σ * D) := by
      rw [← abs_of_pos h2, abs_mul, abs_mul]
      rcases hε with rfl | rfl <;> rcases hσ with rfl | rfl <;> simp
    have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    linear_combination (σ * ε) * hD - (σ * ε) * h3 - D * σ * σ * hε2 - D * hσ2
  have bwd : ∀ {ε D l : ℝ}, (ε = 1 ∨ ε = -1) → 0 < l → 0 < r → D = σ * ε * l * r →
      |D| = r * l ∧ 0 < ε * (D * det a b c) := by
    intro ε D l hε hl hr hD
    have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    constructor
    · rw [hD, abs_mul, abs_mul, abs_mul, abs_of_pos hl, abs_of_pos hr]
      rcases hε with rfl | rfl <;> rcases hσ with rfl | rfl <;> simp [mul_comm]
    · rw [show ε * (D * det a b c) = l * r * |det a b c| by
        rw [hD, ← hσS]; linear_combination (σ * l * r * det a b c) * hε2]
      positivity
  constructor
  · rintro ⟨⟨e1, e2, e3⟩, p1, p2, p3⟩
    have hr : 0 ≤ r := by
      by_contra hr
      nlinarith [abs_nonneg (det b c p)]
    have d1 := fwd hx e1 p1
    have d2 := fwd hy e2 p2
    have d3 := fwd hz e3 p3
    have hs := det_sum a b c p
    set K := x * dist b c + y * dist c a + z * dist a b with hK
    have hKr : K * r = |det a b c| := by
      rw [← hσS, ← hs, d1, d2, d3, hK]
      linear_combination (-(x * dist b c + y * dist c a + z * dist a b) * r) * hσ2
    have hKpos : 0 < K := pos_of_mul_pos_left (by rw [hKr]; exact hSpos) hr
    have hS' : (det a b c : ℂ) ≠ 0 := by exact_mod_cast hS
    have hK' : (K : ℂ) ≠ 0 := by exact_mod_cast hKpos.ne'
    have hSK : det a b c = σ * (K * r) := by
      rw [hKr, ← hσS]; linear_combination (-det a b c) * hσ2
    refine ⟨hKpos, ?_, by rw [eq_div_iff hKpos.ne', mul_comm, hKr]⟩
    rw [eq_div_iff hK']
    have hcom := det_combo a b c p
    have hσr : ((σ * r : ℝ) : ℂ) ≠ 0 := by
      have : σ * r ≠ 0 := by
        intro h0; apply hS; rw [hSK]; linear_combination K * h0
      exact_mod_cast this
    apply mul_left_cancel₀ hσr
    rw [d1, d2, d3, hSK] at hcom
    push_cast at hcom ⊢
    linear_combination hcom
  · rintro ⟨hK, hp, hr⟩
    have hrpos : 0 < r := by rw [hr]; positivity
    set K := x * dist b c + y * dist c a + z * dist a b with hKd
    have hS : det a b c = σ * (K * r) := by
      rw [hr, mul_div_cancel₀ _ hK.ne', ← hσS]; linear_combination (-det a b c) * hσ2
    have hp' : p = ((x * dist b c / K : ℝ) : ℂ) * a + ((y * dist c a / K : ℝ) : ℂ) * b +
        ((z * dist a b / K : ℝ) : ℂ) * c := by rw [hp]; push_cast; ring
    have hs : x * dist b c / K + y * dist c a / K + z * dist a b / K = 1 := by
      rw [← add_div, ← add_div, ← hKd, div_self hK.ne']
    have h1 := det_mean a b c hs
    have h2 := det_mean b c a (x := y * dist c a / K) (y := z * dist a b / K)
      (z := x * dist b c / K) (by linarith)
    have h3 := det_mean c a b (x := z * dist a b / K) (y := x * dist b c / K)
      (z := y * dist c a / K) (by linarith)
    rw [← hp'] at h1
    rw [show ∀ u v w : ℂ, v + w + u = u + v + w by intros; ring, ← hp', det_rot a b c] at h2
    rw [show ∀ u v w : ℂ, w + u + v = u + v + w by intros; ring, ← hp', ← det_rot c a b] at h3
    obtain ⟨q1, s1⟩ := bwd (D := det b c p) hx ha hrpos (by rw [h1, hS]; field_simp)
    obtain ⟨q2, s2⟩ := bwd (D := det c a p) hy hb hrpos (by rw [h2, hS]; field_simp)
    obtain ⟨q3, s3⟩ := bwd (D := det a b p) hz hc hrpos (by rw [h3, hS]; field_simp)
    exact ⟨⟨q1, q2, q3⟩, s1, s2, s3⟩

lemma isExcentre_iff {a b c : ℂ} (h : Triangle a b c) (p : ℂ) (r : ℝ) :
    IsExcentre a b c p r ↔ (det b c p * det a b c < 0 ∧ 0 < det c a p * det a b c ∧
      0 < det a b p * det a b c ∧ Equidistant a b c p r) := by
  unfold IsExcentre
  rw [oppSide_iff h.rot.ne, sameSide_iff h.rot.rot.ne, sameSide_iff h.ne, det_rot a b c,
    ← det_rot c a b]

end Arche.Lessons.Triangles.Centres
