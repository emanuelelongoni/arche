import Arche.Lessons.Astra.GrpCrystalPatterns4.Stretch

noncomputable section

namespace Arche.Lessons.Astra.GrpCrystalPatterns4.Areas

open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Astra.GrpCrystalPatterns1 Shared Lattices Rows Catalogue
open Arche.Lessons.Astra.GrpCrystalPatterns4 Rigid Stretch

def GridLattice (p q : ℂ) : AddSubgroup ℂ := (lc p q).range

def LeastLength (L : AddSubgroup ℂ) (r : ℝ) : Prop :=
  (∃ z ∈ L, z ≠ 0 ∧ ‖z‖ = r) ∧ ∀ z ∈ L, z ≠ 0 → r ≤ ‖z‖

theorem basis_invariance {p q u v : ℂ} (hd : D p q ≠ 0) (he : D u v ≠ 0)
    (h : GridLattice p q = GridLattice u v) : |D p q| = |D u v| := by
  have bound {p q u v : ℂ} (hu : u ∈ GridLattice p q) (hv : v ∈ GridLattice p q)
      (hne : D u v ≠ 0) : |D p q| ≤ |D u v| := by
    obtain ⟨⟨a,b⟩, rfl⟩ := hu
    obtain ⟨⟨c,d⟩, rfl⟩ := hv
    let m : ℤ := a*d-b*c
    have eq : D (lc p q (a,b)) (lc p q (c,d)) = (m : ℝ) * D p q := by
      simp only [D, lc_re, lc_im, m, Int.cast_sub, Int.cast_mul]
      ring
    have hm : m ≠ 0 := by
      intro hz
      apply hne
      rw [eq, hz]
      simp
    rw [eq, abs_mul]
    have hm' : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
    nlinarith [abs_nonneg (D p q)]
  have p_mem : p ∈ GridLattice p q := ⟨(1,0), by simp [lc_apply]⟩
  have q_mem : q ∈ GridLattice p q := ⟨(0,1), by simp [lc_apply]⟩
  have u_mem : u ∈ GridLattice u v := ⟨(1,0), by simp [lc_apply]⟩
  have v_mem : v ∈ GridLattice u v := ⟨(0,1), by simp [lc_apply]⟩
  exact le_antisymm (bound (h.symm ▸ u_mem) (h.symm ▸ v_mem) he)
    (bound (h ▸ p_mem) (h ▸ q_mem) hd)

theorem image_lattice (F : ℂ ≃ₗ[ℝ] ℂ) (p q z : ℂ) :
    F z ∈ GridLattice (F p) (F q) ↔ z ∈ GridLattice p q := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w, F.injective ?_⟩
    rw [← hw]
    simp [lc_apply, ← zsmul_eq_mul, map_add, map_zsmul]
  · rintro ⟨w, rfl⟩
    exact ⟨w, by simp [lc_apply, ← zsmul_eq_mul, map_add, map_zsmul]⟩

private theorem linear_coords (F : ℂ ≃ₗ[ℝ] ℂ) (z : ℂ) :
    F z = z.re • F 1 + z.im • F Complex.I := by
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hz, map_add, map_smul, map_smul]

private theorem linear_area (F : ℂ ≃ₗ[ℝ] ℂ) (p q : ℂ) :
    D (F p) (F q) = D p q * D (F 1) (F Complex.I) := by
  rw [linear_coords F p, linear_coords F q]
  simp [D]
  ring

theorem scale_area (F : ℂ ≃ₗ[ℝ] ℂ) {r : ℝ} (_hr : 0 < r)
    (hk : ∀ z, ‖F z‖ = r * ‖z‖) (p q : ℂ) :
    |D (F p) (F q)| = r ^ 2 * |D p q| := by
  have sq (z : ℂ) : Complex.normSq (F z) = r^2 * Complex.normSq z := by
    simp [Complex.normSq_eq_norm_sq, hk, mul_pow]
  let a := F 1
  let b := F Complex.I
  have ha : Complex.normSq a = r^2 := by simpa [a] using sq 1
  have hb : Complex.normSq b = r^2 := by simpa [b] using sq Complex.I
  have hab : Complex.normSq (a + b) = 2 * r^2 := by
    have h := sq (1 + Complex.I)
    rw [map_add] at h
    convert h using 1
    norm_num [Complex.normSq_apply]
    ring
  have dot : a.re * b.re + a.im * b.im = 0 := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im] at ha hb hab
    linarith only [hab, ha, hb]
  have area_sq : D a b ^ 2 =
      Complex.normSq a * Complex.normSq b - (a.re * b.re + a.im * b.im)^2 := by
    simp only [D, Complex.normSq_apply]
    ring
  have area : |D a b| = r^2 := by
    apply (sq_eq_sq₀ (abs_nonneg _) (sq_nonneg _)).mp
    rw [sq_abs, area_sq, dot, ha, hb]
    ring
  rw [linear_area, abs_mul, show |D (F 1) (F Complex.I)| = r^2 from area, mul_comm]

private theorem norm_min_image (F : ℂ ≃ₗ[ℝ] ℂ) (L S : AddSubgroup ℂ) {r s : ℝ}
    (hr : 0 < r) (hk : ∀ z, ‖F z‖ = r * ‖z‖)
    (hl : ∀ z, F z ∈ S ↔ z ∈ L) (hm : LeastLength L s) :
    LeastLength S (r * s) := by
  obtain ⟨⟨a, ha, han, hnorm⟩, least⟩ := hm
  refine ⟨⟨F a, (hl a).mpr ha, F.map_ne_zero_iff.mpr han, by rw [hk, hnorm]⟩, ?_⟩
  intro z hz hne
  obtain ⟨w, rfl⟩ := F.surjective z
  rw [hk]
  exact mul_le_mul_of_nonneg_left (least _ ((hl w).mp hz) (F.map_ne_zero_iff.mp hne)) hr.le

private theorem least_unique {L : AddSubgroup ℂ} {r s : ℝ}
    (hr : LeastLength L r) (hs : LeastLength L s) : r = s := by
  obtain ⟨a, ha, h0, hA⟩ := hr.1
  obtain ⟨b, hb, h1, hB⟩ := hs.1
  exact le_antisymm (hB ▸ hr.2 b hb h1) (hA ▸ hs.2 a ha h0)

private theorem int_abs_lower {a : ℤ} (ha : a ≠ 0) : (1 : ℝ) ≤ |(a : ℝ)| := by
  exact_mod_cast Int.one_le_abs ha

theorem square_min : LeastLength (L .square) 1 := by
  refine ⟨⟨1, sq1, one_ne_zero, norm_one⟩, ?_⟩
  intro z hz hn
  obtain ⟨⟨a,b⟩, rfl⟩ := mem_L.mp hz
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by
      intro hb
      exact hn (by simp [lc_apply, ha, hb])
    have he : (lc (P .square) (Q .square) (a,b)).im = b := by simp [lc_im, P, Q]
    have hle := Complex.abs_im_le_norm (lc (P .square) (Q .square) (a,b))
    rw [he] at hle
    exact (int_abs_lower hb).trans hle
  · have he : (lc (P .square) (Q .square) (a,b)).re = a := by simp [lc_re, P, Q]
    have hle := Complex.abs_re_le_norm (lc (P .square) (Q .square) (a,b))
    rw [he] at hle
    exact (int_abs_lower ha).trans hle

theorem centred_min : LeastLength (L .centred) (Real.sqrt (1 / 2)) := by
  have hs : (Real.sqrt (1/2))^2 = (1/2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hc : ‖c‖ = Real.sqrt (1/2) := by
    apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Complex.sq_norm, hs]
    norm_num [c, Complex.normSq_apply]
  refine ⟨⟨c, ce_c, by rw [← norm_ne_zero_iff, hc]; positivity, hc⟩, ?_⟩
  intro z hz hn
  obtain ⟨⟨a,b⟩, rfl⟩ := mem_L.mp hz
  have hn2 : (0 : ℤ) < a ^ 2 + b ^ 2 := by
    by_cases ha : a = 0
    · have hb : b ≠ 0 := by
        intro hb
        exact hn (by simp [lc_apply, ha, hb])
      positivity
    · positivity
  have h1 : (1 : ℝ) ≤ (a : ℝ)^2 + (b : ℝ)^2 := by exact_mod_cast (show 1 ≤ a^2+b^2 by omega)
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mp
  rw [hs, Complex.sq_norm]
  norm_num [Complex.normSq_apply, lc_re, lc_im, P, Q, c, d]
  nlinarith

theorem stretched_min (b : Grid) (hb : b = .square ∨ b = .centred) :
    LeastLength (GridLattice (stretch (P b)) (stretch (Q b))) 1 := by
  have hL : ∀ z, stretch z ∈ GridLattice (stretch (P b)) (stretch (Q b)) ↔ z ∈ L b :=
    image_lattice stretch _ _
  have one_stretch : stretch 1 = 1 := by apply Complex.ext <;> simp
  have one_mem : (1 : ℂ) ∈ L b := by rcases hb with rfl | rfl; exact sq1; exact ce1
  refine ⟨⟨1, by rw [← one_stretch, hL]; exact one_mem, one_ne_zero, norm_one⟩, ?_⟩
  intro z hz hn
  obtain ⟨w, rfl⟩ := stretch.surjective z
  obtain ⟨⟨a,c'⟩, rfl⟩ := mem_L.mp ((hL w).mp hz)
  rcases hb with rfl | rfl
  · by_cases ha : a = 0
    · have hc : c' ≠ 0 := by
        intro hc
        exact hn (by simp [lc_apply, ha, hc])
      have h := int_abs_lower hc
      have him : (stretch (lc (P .square) (Q .square) (a,c'))).im = 4 * (c' : ℝ) := by
        simp [lc_im, P, Q]
      have hle := Complex.abs_im_le_norm (stretch (lc (P .square) (Q .square) (a,c')))
      rw [him, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] at hle
      linarith
    · have hre : (stretch (lc (P .square) (Q .square) (a,c'))).re = a := by simp [lc_re, P, Q]
      have hle := Complex.abs_re_le_norm (stretch (lc (P .square) (Q .square) (a,c')))
      rw [hre] at hle
      exact (int_abs_lower ha).trans hle
  · by_cases h : a = c'
    · subst c'
      have ha : a ≠ 0 := by
        intro ha
        exact hn (by simp [lc_apply, ha])
      have hre : (stretch (lc (P .centred) (Q .centred) (a,a))).re = a := by
        norm_num [lc_re, P, Q, c, d]
        ring
      have hle := Complex.abs_re_le_norm (stretch (lc (P .centred) (Q .centred) (a,a)))
      rw [hre] at hle
      exact (int_abs_lower ha).trans hle
    · have h2 := int_abs_lower (sub_ne_zero.mpr h)
      have him : (stretch (lc (P .centred) (Q .centred) (a,c'))).im = 2 * ((a - c' : ℤ) : ℝ) := by
        norm_num [lc_im, P, Q, c, d, Int.cast_sub]
        ring
      have hle := Complex.abs_im_le_norm (stretch (lc (P .centred) (Q .centred) (a,c')))
      rw [him, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hle
      linarith

theorem stretched_square_shortest (z : ℂ) :
    (z ∈ GridLattice (stretch (P .square)) (stretch (Q .square)) ∧ ‖z‖ = 1) ↔
      z = 1 ∨ z = -1 := by
  constructor
  · rintro ⟨hz, hn⟩
    obtain ⟨w, hw⟩ := stretch.surjective z
    subst z
    obtain ⟨⟨a,b⟩, rfl⟩ := (image_lattice stretch _ _ w).mp hz
    have hb : b = 0 := by
      by_contra hb
      have h := int_abs_lower hb
      have him : (stretch (lc (P .square) (Q .square) (a,b))).im = 4 * (b : ℝ) := by
        simp [lc_im, P, Q]
      have hle := Complex.abs_im_le_norm (stretch (lc (P .square) (Q .square) (a,b)))
      rw [him, hn, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] at hle
      linarith
    subst b
    have he : stretch (lc (P .square) (Q .square) (a,0)) = (a : ℂ) := by
      apply Complex.ext <;> simp [lc_re, lc_im, P, Q]
    rw [he] at hn ⊢
    have ha : |a| = 1 := by
      rw [Complex.norm_intCast] at hn
      exact_mod_cast hn
    rcases abs_choice a with r | r
    · left
      exact_mod_cast r.symm.trans ha
    · right
      have ha' : -a = 1 := r.symm.trans ha
      have h' : a = -1 := by omega
      exact_mod_cast h'
  · have h1 : stretch 1 = 1 := by apply Complex.ext <;> simp
    rintro (rfl | rfl)
    · exact ⟨⟨(1,0), by simp [lc_apply, P, h1]⟩, norm_one⟩
    · refine ⟨⟨(-1,0), ?_⟩, by simp⟩
      simp [lc_apply, P, h1]

theorem original_areas :
    |D (P .square) (Q .square)| = 1 ∧ |D (P .centred) (Q .centred)| = 1/2 := by
  norm_num [D, P, Q, c, d, Complex.div_re, Complex.div_im]

theorem stretched_areas :
    |D (stretch (P .square)) (stretch (Q .square))| = 4 ∧
    |D (stretch (P .centred)) (stretch (Q .centred))| = 2 := by
  norm_num [D, P, Q, c, d, Complex.div_re, Complex.div_im]

theorem area_ratios :
    |D (P .square) (Q .square)| / (1 : ℝ)^2 = 1 ∧
    |D (stretch (P .square)) (stretch (Q .square))| / (1 : ℝ)^2 = 4 ∧
    |D (P .centred) (Q .centred)| / (Real.sqrt (1/2))^2 = 1 ∧
    |D (stretch (P .centred)) (stretch (Q .centred))| / (1 : ℝ)^2 = 2 := by
  rw [original_areas.1, original_areas.2, stretched_areas.1, stretched_areas.2,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1/2)]
  norm_num

theorem lattice_not_similar (b : Grid) (hb : b = .square ∨ b = .centred)
    (F : ℂ ≃ₗ[ℝ] ℂ) (hs : Scale F) :
    ¬ ∀ z, F z ∈ GridLattice (stretch (P b)) (stretch (Q b)) ↔ z ∈ L b := by
  intro hl
  obtain ⟨r, hr, hscale⟩ := hs
  have hEq : GridLattice (F (P b)) (F (Q b)) = GridLattice (stretch (P b)) (stretch (Q b)) := by
    ext z
    obtain ⟨w, rfl⟩ := F.surjective z
    exact (image_lattice F (P b) (Q b) w).trans (hl w).symm
  have hArea := scale_area F hr hscale (P b) (Q b)
  have hdnF : D (F (P b)) (F (Q b)) ≠ 0 := by
    intro he
    rw [he, abs_zero] at hArea
    exact (mul_pos (sq_pos_of_pos hr) (abs_pos.mpr (nondegenerate b))).ne' hArea.symm
  have hdnS : D (stretch (P b)) (stretch (Q b)) ≠ 0 := by
    rcases hb with rfl | rfl
    · intro he
      simpa [he] using stretched_areas.1
    · intro he
      simpa [he] using stretched_areas.2
  have he := (basis_invariance hdnF hdnS hEq).symm.trans hArea
  rcases hb with rfl | rfl
  · have hm := least_unique (norm_min_image F _ _ hr hscale hl square_min)
      (stretched_min .square (.inl rfl))
    rw [stretched_areas.1, original_areas.1] at he
    rw [mul_one] at hm
    norm_num [hm] at he
  · have hm := least_unique (norm_min_image F _ _ hr hscale hl centred_min)
      (stretched_min .centred (.inr rfl))
    rw [stretched_areas.2, original_areas.2] at he
    have hsq := congrArg (· ^ (2 : ℕ)) hm
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1/2)] at hsq
    linarith

end Arche.Lessons.Astra.GrpCrystalPatterns4.Areas
