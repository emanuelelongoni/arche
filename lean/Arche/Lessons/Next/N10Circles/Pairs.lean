import Arche.Lessons.CircleInversion.Coaxal
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-! Certificate for `geo.circles.pairs.proof`: two generalised circles can be carried to two others
by inversions if and only if a number agrees. -/

noncomputable section
namespace Arche.Lessons.Next.N10Circles.Pairs

open Complex OnePoint
open Arche.Lessons.CircleInversion
open Shared Touching Coaxal
open scoped ComplexConjugate

/-! ### Definitions -/

/-- An oriented circle whose circle is `A`. -/
def vecOf (A : Set Plane) : E :=
  open Classical in if h : GenCircle A then (exists_oriented h).choose else 0

/-- The number `γ(A, B) = |⟨v, v'⟩|` of two generalised circles. -/
def gam (A B : Set Plane) : ℝ := |form (vecOf A) (vecOf B)|

/-- A product of finitely many inversions in generalised circles. -/
def Product (f : Plane → Plane) : Prop :=
  ∃ L : List (Plane → Plane), (∀ s ∈ L, ∃ C, InversionIn C s) ∧ f = L.foldr (· ∘ ·) id

/-- The number does not depend on the vectors. -/
lemma gam_eq {v u : E} (hv : Oriented v) (hu : Oriented u) : gam (K v) (K u) = |form v u| := by
  have key {v : E} (hv : Oriented v) : vecOf (K v) = v ∨ vecOf (K v) = -v := by
    rw [vecOf, dite_eq_left (K_genCircle hv)]
    have := (exists_oriented (K_genCircle hv)).choose_spec
    exact (K_eq_iff hv this.1).mp this.2.symm
  rw [gam]
  rcases key hv with e | e <;> rcases key hu with e' | e' <;> rw [e, e'] <;>
    simp [form_neg_left, form_neg_right]

lemma Product.comp {f g : Plane → Plane} (hf : Product f) (hg : Product g) : Product (f ∘ g) := by
  obtain ⟨L, hL, rfl⟩ := hf
  obtain ⟨M, hM, rfl⟩ := hg
  refine ⟨L ++ M, fun s hs => (List.mem_append.mp hs).elim (hL s) (hM s), ?_⟩
  clear hL
  induction L with
  | nil => rfl
  | cons s L ih => rw [List.cons_append, List.foldr_cons, List.foldr_cons, ← ih]; rfl

lemma product_id : Product id := ⟨[], by simp, rfl⟩
lemma product_one {C : Set Plane} {I : Plane → Plane} (h : InversionIn C I) : Product I :=
  ⟨[I], by simpa using ⟨C, h⟩, rfl⟩
lemma product_inv (c : ℂ) {r : ℝ} (hr : 0 < r) : Product (inv c r) :=
  product_one (Or.inl ⟨c, r, hr, rfl, rfl⟩)
lemma product_refl {w : ℂ} (hw : w ≠ 0) (t : ℝ) : Product (refl w t) :=
  product_one (Or.inr ⟨w, t, hw, rfl, rfl⟩)

/-! ### Step 1 -/

lemma inversion_vec {C : Set Plane} {I : Plane → Plane} (h : InversionIn C I) :
    ∃ n, Oriented n ∧ I = invVec n := by
  have gen : GenCircle C := by
    rcases h with ⟨c, r, hr, e, -⟩ | ⟨w, t, hw, e, -⟩
    · exact Or.inl ⟨c, r, hr, e⟩
    · exact Or.inr ⟨w, t, hw, e⟩
  obtain ⟨n, hn, rfl⟩ := exists_oriented gen
  exact ⟨n, hn, eq_invVec hn h⟩

/-- A product of inversions is bijective, and it does not change the number. -/
lemma invariant {f : Plane → Plane} (hf : Product f) : Function.Bijective f ∧
    ∀ v u, Oriented v → Oriented u → ∃ v' u', Oriented v' ∧ Oriented u' ∧ f '' K v = K v' ∧
      f '' K u = K u' ∧ form v' u' = form v u := by
  obtain ⟨L, hL, rfl⟩ := hf
  induction L with
  | nil => exact ⟨Function.bijective_id, fun v u hv hu =>
      ⟨v, u, hv, hu, Set.image_id _, Set.image_id _, rfl⟩⟩
  | cons s L ih =>
    obtain ⟨hb, H⟩ := ih fun s hs => hL s (List.mem_cons_of_mem _ hs)
    obtain ⟨C, hC⟩ := hL s List.mem_cons_self
    obtain ⟨n, hn, rfl⟩ := inversion_vec hC
    refine ⟨(invVec_invol hn).bijective.comp hb, fun v u hv hu => ?_⟩
    obtain ⟨v', u', hv', hu', e, e', h⟩ := H v u hv hu
    refine ⟨sigma n v', sigma n u', sigma_oriented hn hv', sigma_oriented hn hu', ?_, ?_, ?_⟩
    · rw [List.foldr_cons, Set.image_comp, e, image_K hn]
    · rw [List.foldr_cons, Set.image_comp, e', image_K hn]
    · rw [form_sigma hn, h]

lemma gam_image {f : Plane → Plane} (hf : Product f) {A B : Set Plane} (hA : GenCircle A)
    (hB : GenCircle B) : gam (f '' A) (f '' B) = gam A B := by
  obtain ⟨v, hv, rfl⟩ := exists_oriented hA
  obtain ⟨u, hu, rfl⟩ := exists_oriented hB
  obtain ⟨v', u', hv', hu', e, e', h⟩ := (invariant hf).2 v u hv hu
  rw [e, e', gam_eq hv' hu', gam_eq hv hu, h]

lemma image_eq {f : Plane → Plane} (hf : Product f) {A B : Set Plane}
    (h : ∀ z, z ∈ A ↔ f z ∈ B) : f '' A = B := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩; exact (h y).mp hy
  · intro hz
    obtain ⟨y, rfl⟩ := (invariant hf).1.2 z
    exact ⟨y, (h y).mpr hz, rfl⟩

/-! ### Step 2: shifts, turns and stretchings -/

/-- The map `z ↦ q z + b`, with `∞ ↦ ∞`. -/
def aff (q b : ℂ) (z : Plane) : Plane := OnePoint.elim z ∞ (fun x => ((q * x + b : ℂ) : Plane))

@[simp] lemma aff_infty (q b : ℂ) : aff q b ∞ = ∞ := rfl
@[simp] lemma aff_coe (q b x : ℂ) : aff q b x = ((q * x + b : ℂ) : Plane) := rfl

/-- A product of two inversions. -/
def Two (f : Plane → Plane) : Prop :=
  ∃ C C' s s', InversionIn C s ∧ InversionIn C' s' ∧ f = s' ∘ s

lemma Two.product {f : Plane → Plane} (h : Two f) : Product f := by
  obtain ⟨C, C', s, s', h, h', rfl⟩ := h
  exact (product_one h').comp (product_one h)

/-- The reflection in the line through `a` with the normal `w` of length one. -/
lemma refl_unit {w : ℂ} (hw : ‖w‖ = 1) (a x : ℂ) :
    refl w (conj w * a).re x = ((a - w ^ 2 * conj (x - a) : ℂ) : Plane) := by
  have h1 : conj w * w = 1 := by rw [← normSq_eq_conj_mul_self, normSq_eq_norm_sq, hw]; simp
  have h2 : (((2 * ((conj w * x).re - (conj w * a).re)) / 1 : ℝ) : ℂ) =
      conj w * (x - a) + w * conj (x - a) := by
    have := add_conj (conj w * (x - a))
    rw [map_mul, conj_conj] at this
    rw [this, mul_sub (conj w), sub_re]; push_cast; ring
  rw [refl_coe, normSq_eq_norm_sq, hw, one_pow, h2, OnePoint.coe_eq_coe]
  linear_combination (a - x) * h1

/-- A shift is the product of two reflections in parallel lines. -/
lemma two_shift (b : ℂ) : Two (aff 1 b) := by
  by_cases hb : b = 0
  · refine ⟨_, _, refl 1 0, refl 1 0, Or.inr ⟨1, 0, one_ne_zero, rfl, rfl⟩,
      Or.inr ⟨1, 0, one_ne_zero, rfl, rfl⟩, ?_⟩
    ext1 z
    induction z using OnePoint.rec with
    | infty => rfl
    | coe x =>
      rw [Function.comp_apply, refl_coe, refl_coe, aff_coe, OnePoint.coe_eq_coe, hb]
      apply Complex.ext <;> simp; ring
  · refine ⟨_, _, refl b 0, refl b (normSq b / 2), Or.inr ⟨b, 0, hb, rfl, rfl⟩,
      Or.inr ⟨b, _, hb, rfl, rfl⟩, ?_⟩
    have hN : normSq b ≠ 0 := (normSq_pos.mpr hb).ne'
    ext1 z
    induction z using OnePoint.rec with
    | infty => rfl
    | coe x =>
      rw [Function.comp_apply, refl_coe, refl_coe, aff_coe, OnePoint.coe_eq_coe]
      set y := (2 * ((conj b * x).re - 0)) / normSq b with hy
      have e : (conj b * (x - (y : ℂ) * b)).re = -(conj b * x).re := by
        rw [show conj b * (x - (y : ℂ) * b) = conj b * x - (y : ℂ) * (conj b * b) by ring,
          ← normSq_eq_conj_mul_self, sub_re, ← ofReal_mul, ofReal_re, hy]
        field_simp; ring
      have e' : (2 * (-(conj b * x).re - normSq b / 2)) / normSq b = -y - 1 := by
        rw [hy]; field_simp; ring
      rw [e, e']; push_cast; ring

/-- A turn about `a` is the product of two reflections in lines through `a`. -/
lemma two_turn {u : ℂ} (hu : ‖u‖ = 1) (a : ℂ) : Two (aff u (a - u * a)) := by
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq u two_pos
  have hv1 : ‖v‖ = 1 := by
    have : ‖v‖ ^ 2 = 1 := by rw [← norm_pow, hv, hu]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
  have v0 : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv1]; norm_num)
  refine ⟨_, _, refl 1 (conj 1 * a).re, refl v (conj v * a).re,
    Or.inr ⟨1, _, one_ne_zero, rfl, rfl⟩, Or.inr ⟨v, _, v0, rfl, rfl⟩, ?_⟩
  ext1 z
  induction z using OnePoint.rec with
  | infty => rfl
  | coe x =>
    rw [Function.comp_apply, refl_unit norm_one, refl_unit hv1, aff_coe, OnePoint.coe_eq_coe, hv]
    simp only [map_sub, map_mul, map_pow, map_one, conj_conj]
    ring

/-- A stretching about `a` is the product of the inversions with the radii `1` and `√t`. -/
lemma two_stretch {t : ℝ} (ht : 0 < t) (a : ℂ) : Two (aff t (a - t * a)) := by
  refine ⟨_, _, inv a 1, inv a √t, Or.inl ⟨a, 1, one_pos, rfl, rfl⟩,
    Or.inl ⟨a, √t, Real.sqrt_pos.mpr ht, rfl, rfl⟩, ?_⟩
  ext1 z
  induction z using OnePoint.rec with
  | infty => rw [Function.comp_apply, inv_infty, inv_centre, aff_infty]
  | coe x =>
    by_cases hx : x = a
    · rw [Function.comp_apply, hx, inv_centre, inv_infty, aff_coe, OnePoint.coe_eq_coe]; ring
    have h0 : x - a ≠ 0 := sub_ne_zero.mpr hx
    have h1 : conj (x - a) ≠ 0 := (map_ne_zero _).mpr h0
    have h2 : a + ((1 : ℝ) : ℂ) ^ 2 / conj (x - a) ≠ a := by
      rw [Ne, add_eq_left]; exact div_ne_zero (by norm_num) h1
    have h3 : ((√t : ℝ) : ℂ) ^ 2 = t := by rw [← ofReal_pow, Real.sq_sqrt ht.le]
    rw [Function.comp_apply, inv_coe _ hx, inv_coe _ h2, aff_coe, OnePoint.coe_eq_coe, h3,
      add_sub_cancel_left, map_div₀, conj_conj, map_pow, conj_ofReal, ofReal_one, one_pow,
      div_div_eq_mul_div, div_one]
    ring

/-- A stretching and a turn about `0` and then a shift. -/
lemma product_aff {t : ℝ} (ht : 0 < t) {u : ℂ} (hu : ‖u‖ = 1) (b : ℂ) : Product (aff (t * u) b) := by
  have := (two_shift b).product.comp
    ((two_turn hu 0).product.comp (two_stretch ht 0).product)
  convert this using 1
  ext1 z
  induction z using OnePoint.rec with
  | infty => rfl
  | coe x => simp only [Function.comp_apply, aff_coe, OnePoint.coe_eq_coe]; ring

lemma unit_mul {u : ℂ} (hu : ‖u‖ = 1) : conj u * u = 1 := by
  rw [← normSq_eq_conj_mul_self, normSq_eq_norm_sq, hu]; simp

lemma aff_line {t : ℝ} (ht : 0 < t) {u : ℂ} (hu : ‖u‖ = 1) (b n : ℂ) (s : ℝ) :
    aff (t * u) b '' line n s = line (u * n) (t * s + (conj (u * n) * b).re) := by
  refine image_eq (product_aff ht hu b) fun z => ?_
  induction z using OnePoint.rec with
  | infty => simp
  | coe x =>
    have e : conj (u * n) * (t * u * x + b) = (t : ℂ) * (conj n * x) + conj (u * n) * b := by
      rw [map_mul]; linear_combination (t : ℂ) * conj n * x * unit_mul hu
    rw [aff_coe, mem_line_coe, mem_line_coe, e, add_re, re_ofReal_mul, add_left_inj,
      mul_right_inj' ht.ne']

lemma aff_circle {t : ℝ} (ht : 0 < t) (b a : ℂ) (s : ℝ) :
    aff (t * 1) b '' circle a s = circle (t * a + b) (t * s) := by
  refine image_eq (product_aff ht norm_one b) fun z => ?_
  induction z using OnePoint.rec with
  | infty => simp
  | coe x =>
    rw [aff_coe, mem_circle_coe, mem_circle_coe,
      show (t : ℂ) * 1 * x + b - (t * a + b) = t * (x - a) by ring, norm_mul, norm_real,
      Real.norm_of_nonneg ht.le, mul_right_inj' ht.ne']

/-! ### Step 3: the three simple forms -/

lemma line_scale {r : ℝ} (hr : r ≠ 0) (n : ℂ) (s : ℝ) : line (r * n) (r * s) = line n s := by
  ext z
  induction z using OnePoint.rec with
  | infty => simp
  | coe x => rw [mem_line_coe, mem_line_coe, map_mul, conj_ofReal, mul_assoc, re_ofReal_mul,
      mul_right_inj' hr]

lemma line_neg (n : ℂ) (s : ℝ) : line (-n) (-s) = line n s := by
  simpa using line_scale (r := -1) (by norm_num) n s

/-- The vector `(0, n, 2 s)` of a line whose normal `n` has the length one. -/
def lv (n : ℂ) (s : ℝ) : E := (0, n, 2 * s)

lemma lv_oriented {n : ℂ} (hn : ‖n‖ = 1) (s : ℝ) : Oriented (lv n s) := by
  have : normSq n = 1 := by rw [normSq_eq_norm_sq, hn, one_pow]
  rw [normSq_apply] at this
  rw [oriented_iff]; simp only [lv]; linarith

lemma K_lv (n : ℂ) (s : ℝ) : K (lv n s) = line n s := by
  rw [K_line rfl]; simp only [lv]; congr 1; ring

lemma gam_lines {n m : ℂ} (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (s t : ℝ) :
    gam (line n s) (line m t) = |(conj n * m).re| := by
  rw [← K_lv, ← K_lv, gam_eq (lv_oriented hn s) (lv_oriented hm t), form_eq]
  simp [lv]

lemma unit_line {A : Set Plane} (h : IsLine A) : ∃ n s, ‖n‖ = 1 ∧ A = line n s := by
  obtain ⟨w, t, hw, rfl⟩ := h
  have h0 : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  refine ⟨(‖w‖⁻¹ : ℝ) * w, ‖w‖⁻¹ * t, ?_, (line_scale (inv_ne_zero h0) w t).symm⟩
  rw [norm_mul, norm_real, norm_inv, norm_norm, inv_mul_cancel₀ h0]

/-- Two numbers of length one with the same `|Re|` are equal, conjugate, or the negative of this. -/
lemma units {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (h : |a.re| = |b.re|) :
    b = a ∨ b = -a ∨ b = conj a ∨ b = -conj a := by
  have ha' : a.re ^ 2 + a.im ^ 2 = 1 := by
    have := normSq_eq_norm_sq a; rw [ha, normSq_apply] at this; linarith
  have hb' : b.re ^ 2 + b.im ^ 2 = 1 := by
    have := normSq_eq_norm_sq b; rw [hb, normSq_apply] at this; linarith
  have i : a.im ^ 2 = b.im ^ 2 := by
    have := (sq_eq_sq_iff_abs_eq_abs _ _).mpr h; linarith
  rcases abs_eq_abs.mp h with h1 | h1 <;> rcases sq_eq_sq_iff_eq_or_eq_neg.mp i with h2 | h2
  · exact Or.inl (Complex.ext h1.symm h2.symm)
  · exact Or.inr (Or.inr (Or.inl (Complex.ext h1.symm (by simp [h2]))))
  · exact Or.inr (Or.inr (Or.inr (Complex.ext (by simp [h1]) (by simp [h2]))))
  · exact Or.inr (Or.inl (Complex.ext (by simp [h1]) (by simp [h2])))

/-- The line through the point `x` with the normal `n`. -/
def through (n x : ℂ) : Set Plane := line n (conj n * x).re

lemma through_neg (n x : ℂ) : through (-n) x = through n x := by
  rw [through, map_neg, neg_mul, neg_re, line_neg]; rfl

lemma mem_through (n x y : ℂ) : (y : Plane) ∈ through n x ↔ (conj n * (y - x)).re = 0 := by
  rw [through, mem_line_coe, mul_sub, sub_re, sub_eq_zero]

lemma aff_through {u : ℂ} (hu : ‖u‖ = 1) (n x x' : ℂ) :
    aff ((1 : ℝ) * u) (x' - u * x) '' through n x = through (u * n) x' := by
  rw [through, aff_line one_pos hu, through]
  congr 1
  have : conj (u * n) * x' = conj (u * n) * (x' - u * x) + conj n * x := by
    rw [map_mul]; linear_combination (conj n * x) * unit_mul hu
  rw [this, add_re]; ring

/-- The mirror image of a line in another line through the same point. -/
lemma refl_through {m : ℂ} (hm : ‖m‖ = 1) (n x : ℂ) :
    refl m (conj m * x).re '' through n x = through (m ^ 2 * conj n) x := by
  have m0 : m ≠ 0 := norm_ne_zero_iff.mp (by rw [hm]; norm_num)
  refine image_eq (product_refl m0 _) fun z => ?_
  induction z using OnePoint.rec with
  | infty => simp [through]
  | coe y =>
    have e : conj (m ^ 2 * conj n) * (x - m ^ 2 * conj (y - x) - x) =
        -conj (conj n * (y - x)) := by
      simp only [map_mul, map_pow, conj_conj]
      linear_combination -(n * conj (y - x)) * (conj m * m + 1) * unit_mul hm
    rw [refl_unit hm, mem_through, mem_through, e, neg_re, conj_re, neg_eq_zero]

lemma cross_case {A B A' B' : Set Plane} (h : Cross A B) (h' : Cross A' B')
    (hg : gam A B = gam A' B') : ∃ f, Product f ∧ f '' A = A' ∧ f '' B = B' := by
  obtain ⟨l1, l2, -, x, x1, x2⟩ := h
  obtain ⟨l1', l2', -, x', x1', x2'⟩ := h'
  obtain ⟨n, s, hn, rfl⟩ := unit_line l1
  obtain ⟨k, s₂, hk, rfl⟩ := unit_line l2
  obtain ⟨m, s', hm, rfl⟩ := unit_line l1'
  obtain ⟨j, s₂', hj, rfl⟩ := unit_line l2'
  rw [gam_lines hn hk, gam_lines hm hj] at hg
  rw [mem_line_coe] at x1 x2 x1' x2'
  subst x1 x2 x1' x2'
  change ∃ f, Product f ∧ f '' through n x = through m x' ∧ f '' through k x = through j x'
  -- a turn and a shift carry the first line and the point to the other ones
  have hu : ‖m * conj n‖ = 1 := by rw [norm_mul, norm_conj, hm, hn, one_mul]
  have un : m * conj n * n = m := by linear_combination m * unit_mul hn
  have pf := product_aff one_pos hu (x' - m * conj n * x)
  have f1 := aff_through hu n x x'
  have f2 := aff_through hu k x x'
  rw [un] at f1
  set u := m * conj n with hu'
  -- the second lines make the same angle with the first one
  have nk : conj m * (u * k) = conj n * k := by
    rw [hu']; linear_combination conj n * k * unit_mul hm
  have back (y : ℂ) : m * (conj m * y) = y := by linear_combination y * unit_mul hm
  have m0 : m ≠ 0 := norm_ne_zero_iff.mp (by rw [hm]; norm_num)
  have mirror : m ^ 2 * conj (u * k) = m * conj (conj n * k) := by
    rw [← nk, map_mul (starRingEnd ℂ) (conj m), conj_conj]; ring
  have mm : m ^ 2 * conj m = m := by linear_combination m * unit_mul hm
  have pr := (product_refl m0 (conj m * x').re).comp pf
  have g1 := refl_through hm m x'
  have g2 := refl_through hm (u * k) x'
  rw [mm] at g1
  rcases units (by rw [norm_mul, norm_conj, hn, hk, one_mul])
    (by rw [norm_mul, norm_conj, hm, hj, one_mul]) hg with e | e | e | e
  · refine ⟨_, pf, f1, ?_⟩
    rw [f2, ← back (u * k), nk, ← e, back]
  · refine ⟨_, pf, f1, ?_⟩
    rw [f2, ← back (u * k), nk, ← through_neg, ← mul_neg, ← e, back]
  · refine ⟨_, pr, by rw [Set.image_comp, f1, g1], ?_⟩
    rw [Set.image_comp, f2, g2, mirror, ← e, back]
  · refine ⟨_, pr, by rw [Set.image_comp, f1, g1], ?_⟩
    rw [Set.image_comp, f2, g2, mirror, ← through_neg, ← mul_neg, ← e, back]

/-- Two parallel lines have one normal. -/
lemma one_normal {A B : Set Plane} (h : Parallel A B) (hg : gam A B = 1) :
    ∃ n s t, ‖n‖ = 1 ∧ s ≠ t ∧ A = line n s ∧ B = line n t := by
  obtain ⟨l1, l2, hne, -⟩ := h
  obtain ⟨n, s, hn, rfl⟩ := unit_line l1
  obtain ⟨k, t, hk, rfl⟩ := unit_line l2
  rw [gam_lines hn hk] at hg
  have back : n * (conj n * k) = k := by linear_combination k * unit_mul hn
  have cases := units (a := 1) norm_one
    (by rw [norm_mul, norm_conj, hn, hk, one_mul] : ‖conj n * k‖ = 1) (by rw [hg]; simp)
  simp only [map_one] at cases
  have : conj n * k = 1 ∨ conj n * k = -1 := by tauto
  rcases this with e | e <;> rw [e] at back
  · rw [mul_one] at back
    subst back
    exact ⟨n, s, t, hn, fun e => hne (by rw [e]), rfl, rfl⟩
  · have back : k = -n := by rw [← back]; ring
    subst back
    have : line (-n) t = line n (-t) := by rw [← line_neg n, neg_neg]
    rw [this] at hne ⊢
    exact ⟨n, s, -t, hn, fun e => hne (by rw [e]), rfl, rfl⟩

lemma parallel_case {A B A' B' : Set Plane} (h : Parallel A B) (h' : Parallel A' B')
    (hg : gam A B = 1) (hg' : gam A' B' = 1) : ∃ f, Product f ∧ f '' A = A' ∧ f '' B = B' := by
  obtain ⟨n, s, t, hn, hst, rfl, rfl⟩ := one_normal h hg
  obtain ⟨m, s', t', hm, hst', rfl, rfl⟩ := one_normal h' hg'
  have main {m : ℂ} {s' t' : ℝ} (hm : ‖m‖ = 1) (hc : 0 < (s' - t') / (s - t)) :
      ∃ f, Product f ∧ f '' line n s = line m s' ∧ f '' line n t = line m t' := by
    set c := (s' - t') / (s - t) with hc'
    have hu : ‖m * conj n‖ = 1 := by rw [norm_mul, norm_conj, hm, hn, one_mul]
    have un : m * conj n * n = m := by linear_combination m * unit_mul hn
    have key : c * (s - t) = s' - t' := div_mul_cancel₀ _ (sub_ne_zero.mpr hst)
    have b : (conj m * (((s' - c * s : ℝ) : ℂ) * m)).re = s' - c * s := by
      rw [show conj m * (((s' - c * s : ℝ) : ℂ) * m) = ((s' - c * s : ℝ) : ℂ) by
        linear_combination ((s' - c * s : ℝ) : ℂ) * unit_mul hm, ofReal_re]
    refine ⟨_, product_aff hc hu (((s' - c * s : ℝ) : ℂ) * m), ?_, ?_⟩ <;>
      rw [aff_line hc hu, un, b] <;> congr 1 <;> linarith
  rcases (div_ne_zero (sub_ne_zero.mpr hst') (sub_ne_zero.mpr hst)).lt_or_gt with hc | hc
  · -- otherwise turn the normal of the second pair round
    have := main (m := -m) (s' := -s') (t' := -t') (by rw [norm_neg, hm]) (by
      rw [show -s' - -t' = -(s' - t') by ring, neg_div]; linarith)
    rwa [line_neg, line_neg] at this
  · exact main hm hc

lemma gam_circles (a b : ℂ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    gam (circle a s) (circle b t) = |(s ^ 2 + t ^ 2 - ‖a - b‖ ^ 2) / (2 * s * t)| := by
  rw [← K_vec a hs, ← K_vec b ht, gam_eq (vec_oriented a hs.ne') (vec_oriented b ht.ne'),
    form_vec a b hs.ne' ht.ne']

lemma inv_circle (a : ℂ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    inv a r '' circle a s = circle a (r ^ 2 / s) := by
  refine image_eq (product_inv a hr) fun z => ?_
  have h2 : 0 < r ^ 2 / s := by positivity
  induction z using OnePoint.rec with
  | infty => simp [h2.ne]
  | coe x =>
    by_cases hx : x = a
    · simp [hx, hs.ne]
    have h0 : 0 < ‖x - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
    rw [inv_coe _ hx, mem_circle_coe, mem_circle_coe, add_sub_cancel_left, norm_div, norm_conj,
      norm_pow, norm_real, Real.norm_of_nonneg hr.le, div_eq_div_iff h0.ne' hs.ne',
      mul_right_inj' (by positivity : r ^ 2 ≠ 0), eq_comm]

/-- The number `(ρ + 1 / ρ) / 2` for the quotient `ρ` of the radii. -/
lemma gam_concentric (a : ℂ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    gam (circle a s) (circle a t) = (s / t + 1 / (s / t)) / 2 := by
  rw [gam_circles a a hs ht, sub_self, norm_zero, abs_of_pos (by norm_num; positivity)]
  field_simp; ring

/-- The number determines the quotient up to `ρ ↦ 1 / ρ`. -/
lemma quotient {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : (x + 1 / x) / 2 = (y + 1 / y) / 2) :
    x = y ∨ x = 1 / y := by
  have : (x - y) * (x * y - 1) = 0 := by field_simp at h; linarith
  rcases mul_eq_zero.mp this with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (by rw [eq_div_iff hy.ne']; linarith)

lemma concentric_case {A B A' B' : Set Plane} (h : Concentric A B) (h' : Concentric A' B')
    (hg : gam A B = gam A' B') : ∃ f, Product f ∧ f '' A = A' ∧ f '' B = B' := by
  obtain ⟨a, R, R', hR, hR', rfl, rfl⟩ := h
  obtain ⟨b, S, S', hS, hS', rfl, rfl⟩ := h'
  rw [gam_concentric a hR hR', gam_concentric b hS hS'] at hg
  -- if the quotients agree, a stretching and a shift are enough
  have main {R R' : ℝ} (hR : 0 < R) (hR' : 0 < R') (hq : R / R' = S / S') :
      ∃ f, Product f ∧ f '' circle a R = circle b S ∧ f '' circle a R' = circle b S' := by
    have hc : 0 < S / R := div_pos hS hR
    rw [div_eq_div_iff hR'.ne' hS'.ne'] at hq
    have e1 : S / R * R = S := div_mul_cancel₀ _ hR.ne'
    have e2 : S / R * R' = S' := by field_simp; linarith
    refine ⟨_, product_aff hc norm_one (b - ((S / R : ℝ) : ℂ) * a), ?_, ?_⟩
    · rw [aff_circle hc, add_sub_cancel, e1]
    · rw [aff_circle hc, add_sub_cancel, e2]
  rcases quotient (div_pos hR hR') (div_pos hS hS') hg with hq | hq
  · exact main hR hR' hq
  · -- the inversion that exchanges the two circles
    obtain ⟨f, hf, f1, f2⟩ := main hR' hR (by
      rw [one_div_div] at hq
      rw [← inv_div, hq, inv_div])
    have pos : 0 < √(R * R') := Real.sqrt_pos.mpr (mul_pos hR hR')
    have sq : √(R * R') ^ 2 = R * R' := Real.sq_sqrt (mul_pos hR hR').le
    refine ⟨_, hf.comp (product_inv a pos), ?_, ?_⟩
    · rw [Set.image_comp, inv_circle a pos hR, sq, mul_div_cancel_left₀ _ hR.ne', f1]
    · rw [Set.image_comp, inv_circle a pos hR', sq, mul_div_cancel_right₀ _ hR'.ne', f2]

lemma idOrInv {J : Plane → Plane} (h : IdOrInv J) : Product J ∧ Function.Involutive J := by
  rcases h with rfl | ⟨c, r, hr, rfl⟩
  · exact ⟨product_id, fun _ => rfl⟩
  · exact ⟨product_inv c hr, inv_involutive c hr⟩

/-- Step 3. -/
lemma exists_product {A B A' B' : Set Plane} (hA : GenCircle A) (hB : GenCircle B)
    (hA' : GenCircle A') (hB' : GenCircle B') (hne : A ≠ B) (hne' : A' ≠ B')
    (hg : gam A B = gam A' B') : ∃ f, Product f ∧ f '' A = A' ∧ f '' B = B' := by
  have form_of {A B : Set Plane} (hA : GenCircle A) (hB : GenCircle B) (hne : A ≠ B) :
      ∃ J, IdOrInv J ∧ (gam A B < 1 → Cross (J '' A) (J '' B)) ∧
        (gam A B = 1 → Parallel (J '' A) (J '' B)) ∧
        (1 < gam A B → Concentric (J '' A) (J '' B)) := by
    obtain ⟨v, hv, rfl⟩ := exists_oriented hA
    obtain ⟨u, hu, rfl⟩ := exists_oriented hB
    rw [gam_eq hv hu]
    exact (coaxal hne hv hu rfl rfl).2.2.1
  obtain ⟨J, hJ, j1, j2, j3⟩ := form_of hA hB hne
  obtain ⟨J', hJ', j1', j2', j3'⟩ := form_of hA' hB' hne'
  obtain ⟨pJ, -⟩ := idOrInv hJ
  obtain ⟨pJ', iJ'⟩ := idOrInv hJ'
  have g := gam_image pJ hA hB
  have g' := gam_image pJ' hA' hB'
  obtain ⟨f, hf, f1, f2⟩ : ∃ f, Product f ∧ f '' (J '' A) = J' '' A' ∧ f '' (J '' B) = J' '' B' := by
    rcases lt_trichotomy (gam A B) 1 with h | h | h
    · exact cross_case (j1 h) (j1' (hg ▸ h)) (by rw [g, g', hg])
    · exact parallel_case (j2 h) (j2' (hg ▸ h)) (by rw [g, h]) (by rw [g', ← hg, h])
    · exact concentric_case (j3 h) (j3' (hg ▸ h)) (by rw [g, g', hg])
  have back (C : Set Plane) : J' '' (J' '' C) = C := by
    rw [← Set.image_comp, iJ'.comp_self, Set.image_id]
  exact ⟨_, pJ'.comp (hf.comp pJ), by rw [Set.image_comp, Set.image_comp, f1, back],
    by rw [Set.image_comp, Set.image_comp, f2, back]⟩

/-! ### Step 4: the angle -/

/-- `t ≠ 0` is a direction of the tangent of the generalised circle `A` at its finite point `x`. For
a circle it is orthogonal to the radius, and a line is its own tangent. -/
def TangentAt (A : Set Plane) (x t : ℂ) : Prop := (x : Plane) ∈ A ∧ t ≠ 0 ∧
  ((∃ a s, 0 < s ∧ A = circle a s ∧ (conj (x - a) * t).re = 0) ∨
    ∃ w c, w ≠ 0 ∧ A = line w c ∧ (conj w * t).re = 0)

/-- The inversion around a point `x` of a generalised circle turns it into a line, and this line has
the direction of the tangent at `x`. -/
lemma to_line {A : Set Plane} {x t : ℂ} (h : TangentAt A x t) : ∃ v n s, Oriented v ∧ K v = A ∧
    ‖n‖ = 1 ∧ sigma (unitAt x) v = lv n s ∧ inv x 1 '' A = line n s ∧ (conj n * t).re = 0 := by
  obtain ⟨hx, -, h⟩ := h
  -- a vector whose normal at `x` is orthogonal to `t`
  obtain ⟨v, hv, rfl, ht⟩ : ∃ v, Oriented v ∧ K v = A ∧
      (conj (v.2.1 - v.1 * x) * t).re = 0 := by
    rcases h with ⟨a, s, hs, rfl, ht⟩ | ⟨w, c, hw, rfl, ht⟩
    · refine ⟨vec a s, vec_oriented a hs.ne', K_vec a hs, ?_⟩
      have : (vec a s).2.1 - (vec a s).1 * x = ((-(1 / s) : ℝ) : ℂ) * (x - a) := by
        simp only [vec, real_smul]; push_cast; ring
      rw [this, map_mul, conj_ofReal, mul_assoc, re_ofReal_mul, ht, mul_zero]
    · have h0 : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
      refine ⟨lv ((‖w‖⁻¹ : ℝ) * w) (‖w‖⁻¹ * c), lv_oriented ?_ _,
        by rw [K_lv, line_scale (inv_ne_zero h0)], ?_⟩
      · rw [norm_mul, norm_real, norm_inv, norm_norm, inv_mul_cancel₀ h0]
      · simp only [lv, ofReal_zero, zero_mul, sub_zero]
        rw [map_mul, conj_ofReal, mul_assoc, re_ofReal_mul, ht, mul_zero]
  have hn := unitAt_oriented x
  have hf : form v (unitAt x) = v.1 / 2 := by
    rw [mem_K, form_p_coe] at hx
    rw [form_eq]
    simp only [vec, one_div, inv_one, one_smul, normSq_apply]
    linarith
  have e : sigma (unitAt x) v = lv (v.2.1 - v.1 * x) ((sigma (unitAt x) v).2.2 / 2) := by
    rw [sigma, hf, mul_div_cancel₀ _ (two_ne_zero (α := ℝ))]
    coords <;> simp [lv, vec]; ring
  have o := sigma_oriented hn hv
  have n1 : ‖v.2.1 - v.1 * x‖ = 1 := by
    rw [e, oriented_iff] at o
    have := normSq_eq_norm_sq (v.2.1 - v.1 * x)
    rw [normSq_apply] at this
    simp only [lv, zero_mul, sub_zero] at o
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp (by linarith)
  refine ⟨v, _, _, hv, rfl, n1, e, ?_, ht⟩
  rw [← invVec_unitAt, image_K hn, e, K_lv]
  simp [lv]

/-- For two lines the number is the cosine of the angle between them. -/
lemma cos_lines {n m t u : ℂ} (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (t0 : t ≠ 0) (u0 : u ≠ 0)
    (ht : (conj n * t).re = 0) (hu : (conj m * u).re = 0) :
    |(conj n * m).re| = |Real.cos (InnerProductGeometry.angle t u)| := by
  have dir {n t : ℂ} (hn : ‖n‖ = 1) (ht : (conj n * t).re = 0) : ∃ c : ℝ, t = c * (I * n) := by
    refine ⟨(conj n * t).im, ?_⟩
    have : conj n * t = ((conj n * t).im : ℂ) * I := by
      apply Complex.ext <;> simp only [re_ofReal_mul, im_ofReal_mul, I_re, I_im] <;> linarith
    linear_combination n * this - t * unit_mul hn
  obtain ⟨c, rfl⟩ := dir hn ht
  obtain ⟨d, rfl⟩ := dir hm hu
  have c0 : c ≠ 0 := by rintro rfl; simp at t0
  have d0 : d ≠ 0 := by rintro rfl; simp at u0
  have i : inner ℝ ((c : ℂ) * (I * n)) ((d : ℂ) * (I * m)) = c * d * (conj n * m).re := by
    rw [Complex.inner, show (d : ℂ) * (I * m) * conj ((c : ℂ) * (I * n)) =
      ((c * d : ℝ) : ℂ) * (conj n * m) by
        simp only [map_mul, conj_ofReal, conj_I]; push_cast
        linear_combination -(c * d * conj n * m : ℂ) * I_mul_I, re_ofReal_mul]
  rw [InnerProductGeometry.cos_angle, i]
  simp only [norm_mul, norm_real, norm_I, hn, hm, mul_one, Real.norm_eq_abs]
  rw [abs_div, abs_mul, abs_mul, abs_mul, abs_abs, abs_abs]
  field_simp

/-- If two generalised circles cross at an angle `θ`, the number is `|cos θ|`. -/
lemma gam_angle {A B : Set Plane} {x t u : ℂ} (hA : TangentAt A x t) (hB : TangentAt B x u) :
    gam A B = |Real.cos (InnerProductGeometry.angle t u)| := by
  obtain ⟨v, n, s, hv, eA, hn, -, iA, ht⟩ := to_line hA
  obtain ⟨w, m, s', hw, eB, hm, -, iB, hu⟩ := to_line hB
  rw [← gam_image (product_inv x one_pos) (eA ▸ K_genCircle hv) (eB ▸ K_genCircle hw), iA, iB,
    gam_lines hn hm, cos_lines hn hm hA.2.1 hB.2.1 ht hu]

/-- `geo.circles.pairs.proof`. The number is well defined; it decides whether two generalised
circles can be carried to two others by a product of inversions; and the two formulas. -/
theorem pairs :
    (∀ A B, GenCircle A → GenCircle B → ∀ v u, Oriented v → Oriented u → K v = A → K u = B →
      gam A B = |form v u|) ∧
    (∀ K₁ K₂ L₁ L₂, GenCircle K₁ → GenCircle K₂ → GenCircle L₁ → GenCircle L₂ → K₁ ≠ K₂ →
      L₁ ≠ L₂ → ((∃ f, Product f ∧ f '' K₁ = L₁ ∧ f '' K₂ = L₂) ↔ gam K₁ K₂ = gam L₁ L₂)) ∧
    (∀ (a b : ℂ) (s s' : ℝ), 0 < s → 0 < s' →
      gam (circle a s) (circle b s') = |(s ^ 2 + s' ^ 2 - ‖a - b‖ ^ 2) / (2 * s * s')|) ∧
    ∀ A B x t u, TangentAt A x t → TangentAt B x u →
      gam A B = |Real.cos (InnerProductGeometry.angle t u)| := by
  refine ⟨?_, fun K₁ K₂ L₁ L₂ h1 h2 h3 h4 hK hL => ⟨?_, exists_product h1 h2 h3 h4 hK hL⟩,
    fun a b s s' hs hs' => gam_circles a b hs hs', fun A B x t u hA hB => gam_angle hA hB⟩
  · rintro A B - - v u hv hu rfl rfl
    exact gam_eq hv hu
  · rintro ⟨f, hf, rfl, rfl⟩
    exact (gam_image hf h1 h2).symm

end Arche.Lessons.Next.N10Circles.Pairs
end
