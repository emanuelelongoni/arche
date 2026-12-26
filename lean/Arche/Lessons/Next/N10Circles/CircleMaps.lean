import Arche.Lessons.Next.N10Circles.SharedD
import Arche.Lessons.First.G1Affine.LinesConverse

/-! geo.circles.circle-maps.proof: the bijections of the extended plane that carry generalised
circles to generalised circles. -/

noncomputable section
namespace Arche.Lessons.Next.N10Circles.CircleMaps

open Complex OnePoint SharedD
open Arche.Lessons.CircleInversion.Shared Arche.Lessons.CircleInversion.Circles
open Arche.Lessons.First.G1Affine
open scoped ComplexConjugate MatrixGroups

/-! ### Step 1: infinity may be assumed fixed -/

/-- The conclusion of part (a). -/
def Form (f : Plane → Plane) : Prop :=
  ∃ M : GL (Fin 2) ℂ, (∀ z, f z = M • z) ∨ ∀ z, f z = M • bar z

lemma form_of_smul {f : Plane → Plane} (H : GL (Fin 2) ℂ) (h : Form fun z => H • f z) : Form f := by
  obtain ⟨M, hM | hM⟩ := h
  · exact ⟨H⁻¹ * M, .inl fun z => by rw [mul_smul, ← hM, inv_smul_smul]⟩
  · exact ⟨H⁻¹ * M, .inr fun z => by rw [mul_smul, ← hM, inv_smul_smul]⟩

/-- Some fractional linear map sends a given point to `∞`. -/
lemma to_infty (p : Plane) : ∃ H : GL (Fin 2) ℂ, H • p = ∞ := by
  obtain ⟨q, hq⟩ : ∃ q, p ≠ q := by
    by_cases h : p = ∞
    · exact ⟨((0 : ℂ) : Plane), h ▸ infty_ne_coe _⟩
    · exact ⟨∞, h⟩
  exact ⟨(frame hq)⁻¹, by rw [inv_smul_eq_iff, frame_infty]⟩

/-! ### Step 2: the map is affine over the real numbers -/

/-- The finite part of a line is a line of the real plane `ℂ`. -/
lemma line_finite {w : ℂ} (hw : w ≠ 0) (t : ℝ) :
    line w t = insert ∞ ((↑) '' Lines.line ℝ ((t / normSq w) • w) (I * w)) := by
  have n : w.re ^ 2 + w.im ^ 2 ≠ 0 := by
    rw [sq, sq, ← normSq_apply]; exact (normSq_pos.mpr hw).ne'
  ext z
  induction z using OnePoint.rec with
  | infty => simp
  | coe x =>
    rw [mem_line_coe, Set.mem_insert_iff, or_iff_right (coe_ne_infty x),
      OnePoint.coe_injective.mem_set_image]
    constructor
    · intro h
      simp only [mul_re, conj_re, conj_im] at h
      refine ⟨(w.re * x.im - w.im * x.re) / normSq w, Complex.ext ?_ ?_⟩ <;>
        simp only [vadd_eq_add, add_re, add_im, smul_re, smul_im, smul_eq_mul, mul_re, mul_im, I_re,
          I_im, normSq_apply] <;> field_simp <;> rw [← h] <;> ring
    · rintro ⟨s, rfl⟩
      simp only [vadd_eq_add, add_re, add_im, smul_re, smul_im, smul_eq_mul, mul_re, mul_im, I_re,
        I_im, conj_re, conj_im, normSq_apply]
      field_simp; ring

lemma line_of_real {s : Set ℂ} (h : Lines.IsLine ℝ s) :
    IsLine (insert ∞ ((↑) '' s : Set Plane)) := by
  obtain ⟨P, v, hv, rfl⟩ := h
  obtain ⟨w, rfl⟩ : ∃ w, v = I * w := ⟨-I * v, by linear_combination v * I_mul_I⟩
  have hw : w ≠ 0 := right_ne_zero_of_mul hv
  refine ⟨w, (conj w * P).re, hw, ?_⟩
  rw [line_finite hw]
  congr 2
  refine Lines.line_rebase ?_
  have n : w.re ^ 2 + w.im ^ 2 ≠ 0 := by
    rw [sq, sq, ← normSq_apply]; exact (normSq_pos.mpr hw).ne'
  refine ⟨(w.im * P.re - w.re * P.im) / normSq w, Complex.ext ?_ ?_⟩ <;>
    simp only [vadd_eq_add, add_re, add_im, smul_re, smul_im, smul_eq_mul, mul_re, mul_im, I_re,
      I_im, conj_re, conj_im, normSq_apply] <;> field_simp <;> ring

lemma real_of_line {s : Set ℂ} (h : IsLine (insert ∞ ((↑) '' s : Set Plane))) :
    Lines.IsLine ℝ s := by
  obtain ⟨w, t, hw, e⟩ := h
  rw [line_finite hw] at e
  refine ⟨(t / normSq w) • w, I * w, mul_ne_zero I_ne_zero hw, ?_⟩
  ext x
  have := Set.ext_iff.mp e x
  simpa [coe_ne_infty, OnePoint.coe_injective.mem_set_image] using this

/-- Step 2. -/
lemma affine {f : Plane → Plane} (hf : Function.Bijective f) (hk : Keeps f) (hi : f ∞ = ∞) :
    ∃ α β γ : ℂ, ∀ z : ℂ, f z = ((α * z + β * conj z + γ : ℂ) : Plane) := by
  have fin (x : ℂ) : ∃ y : ℂ, (y : Plane) = f x :=
    ne_infty_iff_exists.mp fun h => coe_ne_infty x (hf.1 (h.trans hi.symm))
  choose g hg using fin
  have bij : Function.Bijective g := by
    constructor
    · intro x y h
      exact OnePoint.coe_injective (hf.1 (by rw [← hg, ← hg, h]))
    · intro y
      obtain ⟨x, hx⟩ := hf.2 y
      have : x ≠ ∞ := by rintro rfl; exact infty_ne_coe y (hi.symm.trans hx)
      obtain ⟨x, rfl⟩ := ne_infty_iff_exists.mp this
      exact ⟨x, OnePoint.coe_injective ((hg x).trans hx)⟩
  -- lines, together with `∞`, are the generalised circles that contain `∞`
  have lines : Lines.KeepsLines ℝ ℝ g := by
    intro s hs
    apply real_of_line
    have e : insert ∞ ((↑) '' (g '' s) : Set Plane) = f '' insert ∞ ((↑) '' s) := by
      rw [Set.image_insert_eq, hi, Set.image_image, Set.image_image]
      simp only [hg]
    rw [e]
    refine (kind (hk _ (.inr (line_of_real hs)))).1.mpr ⟨∞, Set.mem_insert _ _, hi⟩
  have rank : 2 ≤ Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]
  have card : 2 < Cardinal.mk ℝ :=
    lt_of_lt_of_le (by exact_mod_cast Cardinal.natCast_lt_aleph0 (n := 2)) (Cardinal.aleph0_le_mk ℝ)
  obtain ⟨L, hL⟩ := (LinesConverse.part_c rank card LinesConverse.aut_real bij).mp lines
  refine ⟨(L 1 - I * L I) / 2, (L 1 + I * L I) / 2, g 0, fun z => ?_⟩
  have a := hL 0 z
  simp only [vadd_eq_add, add_zero] at a
  have b : L z = z.re * L 1 + z.im * L I := by
    conv_lhs => rw [show z = z.re • (1 : ℂ) + z.im • I by simp [re_add_im]]
    rw [map_add, L.map_smul, L.map_smul, real_smul, real_smul]
  rw [← hg, a, b, OnePoint.coe_eq_coe]
  conv_rhs => rw [← re_add_im z]
  simp only [map_add, map_mul, conj_ofReal, conj_I]
  linear_combination ((z.im : ℂ) * L I) * I_mul_I

/-! ### Step 3: one circle decides -/

/-- A circle that goes to itself under the half turn around `γ` has the centre `γ`. -/
lemma centre {a γ : ℂ} {s : ℝ} (hs : 0 < s)
    (h : ∀ w : ℂ, (w : Plane) ∈ circle a s → ((2 * γ - w : ℂ) : Plane) ∈ circle a s) : a = γ := by
  have e : circle a s = circle (2 * γ - a) s := by
    ext z
    induction z using OnePoint.rec with
    | infty => simp
    | coe x =>
      have n : ‖2 * γ - x - a‖ = ‖x - (2 * γ - a)‖ := by
        rw [← norm_neg]; congr 1; ring
      rw [mem_circle_coe, mem_circle_coe, ← n]
      constructor
      · intro k; exact (mem_circle_coe _ _ _).mp (h x ((mem_circle_coe _ _ _).mpr k))
      · intro k
        have := (mem_circle_coe _ _ _).mp (h (2 * γ - x) ((mem_circle_coe _ _ _).mpr k))
        rwa [sub_sub_cancel] at this
  have := (circle_inj hs hs e).1
  linear_combination this / 2

lemma norm_sum (α β z : ℂ) (h : ‖z‖ = 1) :
    ‖α * z + β * conj z‖ ^ 2 = ‖α‖ ^ 2 + ‖β‖ ^ 2 + 2 * (α * conj β * z ^ 2).re := by
  have n : normSq z = 1 := by rw [normSq_eq_norm_sq, h]; norm_num
  rw [← normSq_eq_norm_sq, normSq_add, normSq_mul, normSq_mul, normSq_conj, n, normSq_eq_norm_sq,
    normSq_eq_norm_sq, map_mul, conj_conj, mul_one, mul_one]
  congr 3; ring

lemma one_vanishes {f : Plane → Plane} (hk : Keeps f) (hi : f ∞ = ∞) (hf : Function.Injective f)
    {α β γ : ℂ} (h : ∀ z : ℂ, f z = ((α * z + β * conj z + γ : ℂ) : Plane)) : α * β = 0 := by
  have g : GenCircle (circle 0 1) := .inl ⟨0, 1, one_pos, rfl⟩
  have no : ∞ ∉ f '' circle 0 1 := by
    rw [← hi, hf.mem_set_image]; exact infty_notMem_circle _ _
  obtain ⟨a, s, hs, e⟩ := (kind (hk _ g)).2.mpr no
  have on {z : ℂ} (hz : ‖z‖ = 1) : f z ∈ circle a s := by
    rw [← e]; exact ⟨z, by simpa using hz, rfl⟩
  -- with `z` also `-z` is on the unit circle
  obtain rfl : a = γ := by
    refine centre hs fun w hw => ?_
    rw [← e] at hw
    obtain ⟨z, hz, hzw⟩ := hw
    induction z using OnePoint.rec with
    | infty => exact (infty_notMem_circle _ _ hz).elim
    | coe z =>
      rw [h, OnePoint.coe_eq_coe] at hzw
      have := on (z := -z) (by simpa using hz)
      rw [h] at this
      convert this using 2
      rw [← hzw, map_neg]; ring
  have const {z : ℂ} (hz : ‖z‖ = 1) :
      ‖α‖ ^ 2 + ‖β‖ ^ 2 + 2 * (α * conj β * z ^ 2).re = s ^ 2 := by
    have := on hz
    rw [h, mem_circle_coe, add_sub_cancel_right] at this
    rw [← norm_sum α β z hz, this]
  -- the real part takes the values `|α β|` and `-|α β|`
  by_contra n
  set p := α * conj β with hp
  have p0 : p ≠ 0 := by
    rw [hp]; exact mul_ne_zero (left_ne_zero_of_mul n) ((map_ne_zero _).mpr (right_ne_zero_of_mul n))
  have q0 : (‖p‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr p0)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (conj p / ‖p‖) two_pos
  have nz : ‖z‖ = 1 := by
    have : ‖z‖ ^ 2 = 1 := by
      rw [← norm_pow, hz, norm_div, norm_conj, norm_real, norm_norm,
        div_self (norm_ne_zero_iff.mpr p0)]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
  have v1 : p * z ^ 2 = (‖p‖ : ℂ) := by
    rw [hz, mul_div_assoc', mul_conj, normSq_eq_norm_sq]; push_cast; field_simp
  have v2 : p * (I * z) ^ 2 = ((-‖p‖ : ℝ) : ℂ) := by
    rw [mul_pow, I_sq]; push_cast; rw [← v1]; ring
  have c1 := const nz
  have c2 := const (z := I * z) (by rw [norm_mul, norm_I, one_mul, nz])
  rw [v1, ofReal_re] at c1
  rw [v2, ofReal_re] at c2
  have := norm_pos_iff.mpr p0
  linarith

lemma infinity_fixed {f : Plane → Plane} (hf : Function.Bijective f) (hk : Keeps f)
    (hi : f ∞ = ∞) : Form f := by
  obtain ⟨α, β, γ, h⟩ := affine hf hk hi
  have ne : ¬(α = 0 ∧ β = 0) := by
    rintro ⟨rfl, rfl⟩
    have : f ((0 : ℂ) : Plane) = f ((1 : ℂ) : Plane) := by rw [h, h]; simp
    simpa using hf.1 this
  rcases mul_eq_zero.mp (one_vanishes hk hi hf.1 h) with rfl | rfl
  · have b0 : β ≠ 0 := fun b => ne ⟨rfl, b⟩
    refine ⟨gl β γ 0 1 (by simpa using b0), .inr fun z => ?_⟩
    induction z using OnePoint.rec with
    | infty => rw [bar_infty, gl_infty, ite_eq_left rfl, hi]
    | coe z => rw [bar_coe, gl_coe, h]; simp
  · have a0 : α ≠ 0 := fun a => ne ⟨a, rfl⟩
    refine ⟨gl α γ 0 1 (by simpa using a0), .inl fun z => ?_⟩
    induction z using OnePoint.rec with
    | infty => rw [gl_infty, ite_eq_left rfl, hi]
    | coe z => rw [gl_coe, h]; simp

/-- Part (a). -/
theorem part_a {f : Plane → Plane} (hf : Function.Bijective f) (hk : Keeps f) : Form f := by
  obtain ⟨H, hH⟩ := to_infty (f ∞)
  exact form_of_smul H (infinity_fixed ((MulAction.bijective H).comp hf)
    ((keeps_smul H).comp hk) hH)

/-! ### Step 4: three points -/

/-- There is exactly one generalised circle through three points. -/
lemma circle_through {x y z : Plane} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    ∃! K, GenCircle K ∧ x ∈ K ∧ y ∈ K ∧ z ∈ K := by
  -- a map with `∞ ↦ x`, `0 ↦ y`, `1 ↦ z`
  obtain ⟨H, h1, h2, h3⟩ : ∃ H : GL (Fin 2) ℂ, H • (∞ : Plane) = x ∧
      H • ((0 : ℂ) : Plane) = y ∧ H • ((1 : ℂ) : Plane) = z := by
    set F := frame xy
    have fi : F • (∞ : Plane) = x := frame_infty xy
    have f0 : F • ((0 : ℂ) : Plane) = y := frame_zero xy
    obtain ⟨k, hk⟩ : ∃ k : ℂ, (k : Plane) = F⁻¹ • z := ne_infty_iff_exists.mp fun h => xz (by
      rw [← fi, ← h, smul_inv_smul])
    have k0 : k ≠ 0 := by
      rintro rfl
      exact yz (by rw [← f0, hk, smul_inv_smul])
    obtain ⟨s, si⟩ := Arche.Lessons.CircleInversion.Moebius.scalingMap k k0
    refine ⟨F * Arche.Lessons.CircleInversion.Moebius.scaling k k0, ?_, ?_, ?_⟩
    · rw [mul_smul, si, fi]
    · rw [mul_smul, s, mul_zero, f0]
    · rw [mul_smul, s, mul_one, hk, smul_inv_smul]
  have r : GenCircle (line I 0) := .inr ⟨I, 0, I_ne_zero, rfl⟩
  refine ⟨(fun p => H • p) '' line I 0, ⟨keeps_smul H _ r, ⟨_, infty_mem_line _ _, h1⟩,
    ⟨_, by simp, h2⟩, ⟨_, by simp, h3⟩⟩, ?_⟩
  rintro K ⟨hK, kx, ky, kz⟩
  have back {p q : Plane} (e : H • p = q) (hq : q ∈ K) : p ∈ (fun p => H⁻¹ • p) '' K :=
    ⟨q, hq, by rw [← e]; exact inv_smul_smul H p⟩
  rw [← real_line (keeps_smul H⁻¹ K hK) (back h1 kx) (back h2 ky) (back h3 kz), Set.image_image]
  simp

/-- A map with the property that fixes three points is the identity or the inversion. -/
lemma fixes_three {e s : Plane → Plane} (he : Form e) {K : Set Plane} (hs : InversionIn K s)
    {x y z : Plane} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (kx : x ∈ K) (ky : y ∈ K) (kz : z ∈ K)
    (ex : e x = x) (ey : e y = y) (ez : e z = z) : e = id ∨ e = s := by
  obtain ⟨S, hS⟩ := inversion_form hs
  obtain ⟨M, hM | hM⟩ := he
  · left; funext p
    rw [hM]
    exact three_fixed M xy xz yz (by rw [← hM, ex]) (by rw [← hM, ey]) (by rw [← hM, ez]) p
  · right
    -- `e ∘ s` is fractional linear and fixes the three points
    have es (p : Plane) : e (s p) = (M * cj S) • p := by
      rw [hM, hS, bar_smul, bar_bar, mul_smul]
    have fx {p : Plane} (kp : p ∈ K) (ep : e p = p) : (M * cj S) • p = p := by
      rw [← es, inversion_fixes hs kp, ep]
    funext p
    have := three_fixed _ xy xz yz (fx kx ex) (fx ky ey) (fx kz ez) (s p)
    rwa [← es, inversion_invol hs] at this

/-- The inverse of a map as in (a) composed with another one is again of this form. -/
lemma form_quotient {f f' : Plane → Plane} (h : Form f) (h' : Form f') :
    ∃ e, Form e ∧ f' = f ∘ e ∧ ∀ x, f x = f' x → e x = x := by
  have inj : Function.Injective f := by
    obtain ⟨M, hM | hM⟩ := h
    · intro x y e; rw [hM, hM] at e; exact MulAction.injective M e
    · intro x y e; rw [hM, hM] at e; exact bar_bar.injective (MulAction.injective M e)
  suffices ∃ e, Form e ∧ f' = f ∘ e by
    obtain ⟨e, he, k⟩ := this
    exact ⟨e, he, k, fun x hx => inj (by rw [hx, k]; rfl)⟩
  obtain ⟨M, hM | hM⟩ := h <;> obtain ⟨N, hN | hN⟩ := h'
  · exact ⟨_, ⟨M⁻¹ * N, .inl fun _ => rfl⟩, funext fun z => by
      rw [Function.comp, hM, hN, mul_smul, smul_inv_smul]⟩
  · exact ⟨_, ⟨M⁻¹ * N, .inr fun _ => rfl⟩, funext fun z => by
      rw [Function.comp, hM, hN, mul_smul, smul_inv_smul]⟩
  · refine ⟨fun z => bar ((M⁻¹ * N) • z), ⟨cj (M⁻¹ * N), .inr fun z => bar_smul _ _⟩,
      funext fun z => ?_⟩
    rw [Function.comp, hM, hN, bar_bar, mul_smul, smul_inv_smul]
  · refine ⟨fun z => bar ((M⁻¹ * N) • bar z), ⟨cj (M⁻¹ * N), .inl fun z => ?_⟩,
      funext fun z => ?_⟩
    · change bar ((M⁻¹ * N) • bar z) = _
      rw [bar_smul, bar_bar]
    · rw [Function.comp, hM, hN, bar_bar, mul_smul, smul_inv_smul]

/-! ### Step 5: products of inversions -/

/-- `f` is a product of finitely many inversions. -/
def IsProduct (f : Plane → Plane) : Prop := ∃ L, (∀ s ∈ L, IsInversion s) ∧ f = prod L

lemma IsProduct.comp {f g : Plane → Plane} (hf : IsProduct f) (hg : IsProduct g) :
    IsProduct (f ∘ g) := by
  obtain ⟨L, hL, rfl⟩ := hf
  obtain ⟨K, hK, rfl⟩ := hg
  exact ⟨L ++ K, fun s hs => (List.mem_append.mp hs).elim (hL s) (hK s), (prod_append L K).symm⟩

lemma product_one {s : Plane → Plane} (h : IsInversion s) : IsProduct s :=
  ⟨[s], by simpa using h, rfl⟩

lemma product_keeps {f : Plane → Plane} (h : IsProduct f) : Function.Bijective f ∧ Keeps f := by
  obtain ⟨L, hL, rfl⟩ := h
  induction L with
  | nil => exact ⟨Function.bijective_id, fun C hC => by simpa [prod] using hC⟩
  | cons s L ih =>
    obtain ⟨i, k⟩ := ih fun t ht => hL t (List.mem_cons_of_mem _ ht)
    obtain ⟨C, -, hC⟩ := hL s List.mem_cons_self
    exact ⟨(inversion_invol hC).bijective.comp i, (inversion_keeps hC).comp k⟩

lemma product_bar : IsProduct bar := refl_I ▸ product_one (isInversion_refl I_ne_zero 0)

/-- Shifts: two parallel lines. -/
lemma product_shift (b : ℂ) : IsProduct fun z => gl 1 b 0 1 (by simp) • z := by
  by_cases hb : b = 0
  · refine ⟨[], by simp, funext fun z => ?_⟩
    subst hb
    induction z using OnePoint.rec with
    | infty => rw [gl_infty]; simp [prod]
    | coe x => rw [gl_coe]; simp [prod]
  convert (product_one (isInversion_refl hb (normSq b / 2))).comp
    (product_one (isInversion_refl hb 0)) using 1
  funext z
  induction z using OnePoint.rec with
  | infty => rw [gl_infty]; simp
  | coe x =>
    have b' : conj b ≠ 0 := (map_ne_zero _).mpr hb
    have n : (normSq b : ℂ) ≠ 0 := ofReal_ne_zero.mpr (normSq_pos.mpr hb).ne'
    have re : (conj b * (-(b / conj b) * conj x)).re = -(conj b * x).re := by
      rw [show conj b * (-(b / conj b) * conj x) = -conj (conj b * x) by
        rw [map_mul, conj_conj]; field_simp, neg_re, conj_re]
    have re' : (((conj b * x).re : ℝ) : ℂ) = (conj b * x + b * conj x) / 2 := by
      rw [re_eq_add_conj, map_mul, conj_conj]
    rw [gl_coe, Function.comp, refl_zero hb, refl_coe, re]
    push_cast
    rw [re', ← mul_conj]
    simp only [zero_mul, zero_add, one_ne_zero, ite_false, div_one, one_mul, OnePoint.coe_eq_coe]
    generalize conj b = v at b' ⊢
    field_simp
    ring

/-- Turns about `0`: two lines through `0`. -/
lemma product_turn {u : ℂ} (hu : ‖u‖ = 1) (h) : IsProduct fun z => gl u 0 0 1 h • z := by
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq u two_pos
  have nv : v * conj v = 1 := by
    have : ‖v‖ ^ 2 = 1 := by rw [← norm_pow, hv, hu]
    rw [mul_conj, normSq_eq_norm_sq, this, ofReal_one]
  have v0 : v ≠ 0 := left_ne_zero_of_mul (nv ▸ one_ne_zero)
  have v' : conj v ≠ 0 := (map_ne_zero _).mpr v0
  have w0 : I * v ≠ 0 := mul_ne_zero I_ne_zero v0
  convert (product_one (isInversion_refl w0 0)).comp product_bar using 1
  funext z
  induction z using OnePoint.rec with
  | infty => rw [gl_infty]; simp
  | coe x =>
    rw [gl_coe, Function.comp, bar_coe, refl_zero w0]
    simp only [zero_mul, zero_add, one_ne_zero, ite_false, div_one, add_zero, map_mul, conj_I,
      conj_conj, OnePoint.coe_eq_coe]
    rw [← hv, eq_inv_of_mul_eq_one_right nv]
    field_simp

/-- Stretchings: two circles around `0`. -/
lemma product_stretch {t : ℝ} (ht : 0 < t) (h) :
    IsProduct fun z => gl (t : ℂ) 0 0 1 h • z := by
  convert (product_one (isInversion_inv 0 (Real.sqrt_pos.mpr ht))).comp
    (product_one (isInversion_inv 0 one_pos)) using 1
  funext z
  induction z using OnePoint.rec with
  | infty => rw [gl_infty]; simp
  | coe x =>
    by_cases hx : x = 0
    · subst hx; rw [gl_coe]; simp
    have x' : conj x ≠ 0 := (map_ne_zero _).mpr hx
    rw [gl_coe, Function.comp, inv_coe 1 hx, inv_coe _ (by simpa using x'), ← ofReal_pow,
      Real.sq_sqrt ht.le]
    simp

/-- `z ↦ a z + b`. -/
lemma product_affine {a : ℂ} (ha : a ≠ 0) (b : ℂ) (h) : IsProduct fun z => gl a b 0 1 h • z := by
  have n : (‖a‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha)
  have u0 : a / ‖a‖ ≠ 0 := div_ne_zero ha n
  convert (product_shift b).comp ((product_turn (u := a / ‖a‖) (by
    rw [norm_div, norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr ha)])
    (by simpa using u0)).comp (product_stretch (norm_pos_iff.mpr ha) (by simpa using n))) using 1
  funext z
  induction z using OnePoint.rec with
  | infty => simp only [Function.comp, gl_infty, ite_true]
  | coe x =>
    simp only [Function.comp, gl_coe, zero_mul, zero_add, one_ne_zero, ite_false, div_one,
      add_zero, one_mul]
    rw [OnePoint.coe_eq_coe]; field_simp

/-- `z ↦ 1 / z`: the inversion in the unit circle and conjugation. -/
lemma product_recip : IsProduct fun z => recip • z := by
  convert product_bar.comp (product_one (isInversion_inv 0 one_pos)) using 1
  funext z
  rw [recip]
  induction z using OnePoint.rec with
  | infty => rw [gl_infty]; simp
  | coe x =>
    by_cases hx : x = 0
    · subst hx; rw [gl_coe]; simp
    · rw [gl_coe, Function.comp, inv_coe 1 hx]; simp [hx]

lemma product_smul (M : GL (Fin 2) ℂ) : IsProduct fun z => M • z := by
  rcases factor M with ⟨a, b, h, a0, e⟩ | ⟨a, b, h, c, d, k, a0, c0, e⟩
  · rw [funext e]; exact product_affine a0 b h
  · rw [funext e]
    exact (product_affine a0 b h).comp (product_recip.comp (product_affine c0 d k))

/-- geo.circles.circle-maps.proof, all three parts. `Keeps f` says that the image of every
generalised circle under `f` is a generalised circle, and `bar` is conjugation with `bar ∞ = ∞`. -/
theorem circle_maps {f : Plane → Plane} (hf : Function.Bijective f) (hk : Keeps f) :
    -- (a)
    (∃ g, IsFrac g ∧ ((∀ z, f z = g z) ∨ ∀ z, f z = g (bar z))) ∧
    -- (b)
    (∀ f' : Plane → Plane, Function.Bijective f' → Keeps f' → ∀ x y z : Plane, x ≠ y → x ≠ z →
      y ≠ z → f x = f' x → f y = f' y → f z = f' z →
      (∃! K, GenCircle K ∧ x ∈ K ∧ y ∈ K ∧ z ∈ K) ∧
      ∀ K, GenCircle K → x ∈ K → y ∈ K → z ∈ K →
        (∃ s, InversionIn K s) ∧ ∀ s, InversionIn K s → f' = f ∨ f' = f ∘ s) ∧
    -- (c)
    ∀ h : Plane → Plane, (Function.Bijective h ∧ Keeps h) ↔
      ∃ L : List (Plane → Plane), (∀ s ∈ L, IsInversion s) ∧ h = L.foldr (· ∘ ·) id := by
  refine ⟨?_, fun f' hf' hk' x y z xy xz yz hx hy hz => ⟨circle_through xy xz yz,
    fun K hK kx ky kz => ⟨exists_inversion hK, fun s hs => ?_⟩⟩, fun h => ⟨?_, product_keeps⟩⟩
  · obtain ⟨M, hM⟩ := part_a hf hk
    exact ⟨_, ⟨M, fun _ => rfl⟩, hM⟩
  · obtain ⟨e, he, k, fix⟩ := form_quotient (part_a hf hk) (part_a hf' hk')
    rcases fixes_three he hs xy xz yz kx ky kz (fix x hx) (fix y hy) (fix z hz) with rfl | rfl
    · exact .inl k
    · exact .inr k
  · rintro ⟨hb, hh⟩
    obtain ⟨M, hM | hM⟩ := part_a hb hh
    · rw [funext hM]; exact product_smul M
    · rw [show h = (fun z => M • z) ∘ bar from funext hM]
      exact (product_smul M).comp product_bar

end Arche.Lessons.Next.N10Circles.CircleMaps
end
