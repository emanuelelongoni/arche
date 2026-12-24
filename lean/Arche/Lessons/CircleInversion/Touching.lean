import Arche.Lessons.CircleInversion.Shared

/-! geo.inversion.touching.proof: inversion acts on oriented circles as a reflection. -/

noncomputable section
namespace Arche.Lessons.CircleInversion.Touching

open Complex OnePoint Shared
open scoped ComplexConjugate

/-- The reflection of the vector `n`. -/
def sigma (n x : E) : E := x - (2 * form x n) • n

/-! ### Step 1 -/

lemma sigma_add (n x y : E) : sigma n (x + y) = sigma n x + sigma n y := by
  simp only [sigma, form_add_left, mul_add, add_smul]; abel

lemma sigma_smul (n : E) (t : ℝ) (x : E) : sigma n (t • x) = t • sigma n x := by
  simp only [sigma, form_smul_left, smul_sub, smul_smul]
  congr 2; ring

lemma sigma_neg (n x : E) : sigma n (-x) = -sigma n x := by
  simpa using sigma_smul n (-1) x

lemma form_sigma_n {n : E} (hn : Oriented n) (x : E) : form (sigma n x) n = -form x n := by
  rw [sigma, form_sub_left, form_smul_left, show form n n = 1 from hn]; ring

lemma sigma_sigma {n : E} (hn : Oriented n) (x : E) : sigma n (sigma n x) = x := by
  rw [sigma, form_sigma_n hn, sigma]; simp

lemma form_sigma {n : E} (hn : Oriented n) (x y : E) :
    form (sigma n x) (sigma n y) = form x y := by
  simp only [sigma, form_sub_left, form_sub_right, form_smul_left, form_smul_right,
    show form n n = 1 from hn, form_comm n y]
  ring

lemma sigma_oriented {n v : E} (hn : Oriented n) (hv : Oriented v) : Oriented (sigma n v) := by
  rw [Oriented, form_sigma hn]; exact hv

/-! ### Step 2 -/

/-- The inversion in the circle of an oriented circle, by its formula. -/
def invVec (n : E) : Plane → Plane :=
  if n.1 = 0 then refl n.2.1 (n.2.2 / 2) else inv ((1 / n.1 : ℝ) • n.2.1) (1 / |n.1|)

lemma w_ne_zero {n : E} (hn : Oriented n) (hk : n.1 = 0) : n.2.1 ≠ 0 := by
  rintro h0
  rw [oriented_iff, hk, h0] at hn
  norm_num at hn

lemma invVec_in {n : E} (hn : Oriented n) : InversionIn (K n) (invVec n) := by
  by_cases hk : n.1 = 0
  · exact Or.inr ⟨_, _, w_ne_zero hn hk, K_line hk, by simp [invVec, hk]⟩
  · exact Or.inl ⟨_, _, by positivity, K_circle hn hk, by simp [invVec, hk]⟩

/-- A vector `(k, w, m)` with form zero and `k > 0` is `k` times the vector of `w / k`. -/
lemma isotropic {u : E} (h : form u u = 0) (hk : u.1 ≠ 0) :
    u = u.1 • p (((1 / u.1 : ℝ) • u.2.1 : ℂ) : Plane) := by
  rw [form_eq] at h
  apply E_ext <;> simp [normSq_apply] <;> field_simp
  linarith

/-- Compare two vectors entry by entry. -/
macro "coords" : tactic => `(tactic| (apply E_ext <;> simp only [Prod.smul_fst, Prod.smul_snd,
  Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, smul_eq_mul,
  real_smul, re_ofReal_mul, im_ofReal_mul, sub_re, sub_im, add_re, add_im, neg_re, neg_im,
  p_coe, p_infty, zero_re, zero_im, normSq_apply]))

/-- Division by a conjugate only scales. -/
lemma div_conj (r : ℝ) (z : ℂ) : (r : ℂ) / conj z = ((r / normSq z : ℝ) : ℂ) * z := by
  by_cases h : z = 0
  · simp [h]
  have h1 : conj z ≠ 0 := (map_ne_zero _).mpr h
  rw [ofReal_div, normSq_eq_conj_mul_self]
  field_simp

lemma point_line {n : E} (hn : Oriented n) (hk : n.1 = 0) (z : Plane) :
    sigma n (p z) = p (invVec n z) := by
  have h1 := (oriented_iff n).mp hn
  rw [hk] at h1
  have h2 : normSq n.2.1 = 1 := by rw [normSq_apply]; linarith
  induction z using OnePoint.rec with
  | infty => rw [sigma, form_comm, form_p_infty, hk]; simp [invVec, hk]
  | coe x =>
    simp only [invVec, hk, ite_true, refl_coe, h2, sigma, form_comm (p x), form_p_coe]
    coords <;> simp only [mul_re, conj_re, conj_im, hk]
    · ring
    · ring
    · ring
    · linear_combination (-4 * ((n.2.1.re * x.re + n.2.1.im * x.im) - n.2.2 / 2) ^ 2) * h1

lemma point_circle {n : E} (hn : Oriented n) (hk : n.1 ≠ 0) (z : Plane) :
    ∃ t : ℝ, 0 < t ∧ sigma n (p z) = t • p (invVec n z) := by
  have h1 := (oriented_iff n).mp hn
  have hI : invVec n = inv ((1 / n.1 : ℝ) • n.2.1) (1 / |n.1|) := by simp [invVec, hk]
  rw [hI]
  set c : ℂ := (1 / n.1 : ℝ) • n.2.1 with hc
  have cre : n.2.1.re = n.1 * c.re := by simp [hc]; field_simp
  have cim : n.2.1.im = n.1 * c.im := by simp [hc]; field_simp
  rw [cre, cim] at h1
  have centre : sigma n (p ∞) = (n.1 ^ 2) • p c := by
    rw [sigma, form_comm, form_p_infty]
    coords
    · ring
    · rw [cre]; ring
    · rw [cim]; ring
    · linear_combination -h1
  induction z using OnePoint.rec with
  | infty => exact ⟨n.1 ^ 2, by positivity, by rw [centre, inv_infty]⟩
  | coe x =>
    by_cases hx : x = c
    · refine ⟨(n.1 ^ 2)⁻¹, by positivity, ?_⟩
      rw [hx, inv_centre]
      have := congrArg (sigma n) centre
      rw [sigma_sigma hn, sigma_smul] at this
      rw [this, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    · have hN : 0 < normSq (x - c) := normSq_pos.mpr (sub_ne_zero.mpr hx)
      have first : (sigma n (p x)).1 = n.1 ^ 2 * normSq (x - c) := by
        rw [sigma, form_comm, form_p_coe]
        simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul, p_coe, normSq_apply, sub_re, sub_im]
        rw [cre, cim]; linear_combination -h1
      refine ⟨n.1 ^ 2 * normSq (x - c), by positivity, ?_⟩
      have iso := isotropic (u := sigma n (p x)) (by rw [form_sigma hn, form_p_self])
        (by rw [first]; positivity)
      rw [iso, first]
      congr 3
      have hN' : (x.re - c.re) ^ 2 + (x.im - c.im) ^ 2 ≠ 0 := by
        rw [normSq_apply, sub_re, sub_im] at hN; rw [sq, sq]; exact hN.ne'
      have e2 : ((1 / |n.1| : ℝ) : ℂ) ^ 2 = ((1 / n.1 ^ 2 : ℝ) : ℂ) := by
        rw [← ofReal_pow, div_pow, one_pow, sq_abs]
      rw [inv_coe _ hx, OnePoint.coe_eq_coe, e2, div_conj, sigma, form_comm, form_p_coe]
      apply Complex.ext <;> simp only [Prod.smul_snd, Prod.snd_sub, Prod.smul_fst, Prod.fst_sub,
        real_smul, re_ofReal_mul, im_ofReal_mul, sub_re, sub_im, add_re, add_im, p_coe,
        normSq_apply] <;> rw [cre, cim] <;> field_simp
      · linear_combination -c.re * h1
      · linear_combination -c.im * h1

/-- Step 2 of geo.inversion.touching.proof: the vector of a point goes to a positive multiple of
the vector of its image. -/
lemma point {n : E} (hn : Oriented n) (z : Plane) :
    ∃ t : ℝ, 0 < t ∧ sigma n (p z) = t • p (invVec n z) := by
  by_cases hk : n.1 = 0
  · exact ⟨1, one_pos, by rw [point_line hn hk, one_smul]⟩
  · exact point_circle hn hk z

/-- The inversion in a generalised circle is determined by this set. -/
lemma eq_invVec {n : E} (hn : Oriented n) {I : Plane → Plane} (h : InversionIn (K n) I) :
    I = invVec n := by
  rcases h with ⟨c, r, hr, e, rfl⟩ | ⟨w, t, hw, e, rfl⟩
  · by_cases hk : n.1 = 0
    · have : (∞ : Plane) ∈ circle c r := by rw [← e, K_line hk]; exact infty_mem_line _ _
      exact absurd this (infty_notMem_circle _ _)
    · rw [K_circle hn hk] at e
      obtain ⟨rfl, rfl⟩ := circle_inj (by positivity) hr e
      simp [invVec, hk]
  · have hk : n.1 = 0 := by
      have : (∞ : Plane) ∈ K n := by rw [e]; exact infty_mem_line _ _
      rw [mem_K, form_p_infty] at this
      linarith
    have hw2 : normSq w ≠ 0 := (normSq_pos.mpr hw).ne'
    -- the line `w, t` is the zero set of the vector `(0, w, 2 t)`, a multiple of `n`
    obtain ⟨q, hq⟩ := multiple_of_subset (v := n) (u := ((0, w, 2 * t) : E)) hn (by
      intro x hx
      rw [e, mem_line_coe] at hx
      rw [mem_K, form_p_coe]
      simp only [mul_re, conj_re, conj_im] at hx ⊢
      linarith)
    have h1 : w = (q : ℂ) * n.2.1 := by simpa using congrArg (fun v : E => v.2.1) hq
    have h2 : 2 * t = q * n.2.2 := by simpa using congrArg (fun v : E => v.2.2) hq
    have ht : t = q * n.2.2 / 2 := by linarith
    have hq0 : q ≠ 0 := by rintro rfl; simp at h1; exact hw h1
    have hN : normSq n.2.1 ≠ 0 := (normSq_pos.mpr (w_ne_zero hn hk)).ne'
    ext1 z
    induction z using OnePoint.rec with
    | infty => simp [invVec, hk]
    | coe x =>
      simp only [invVec, hk, ite_true]
      rw [refl_coe, refl_coe, OnePoint.coe_eq_coe, h1, ht]
      congr 1
      rw [map_mul, conj_ofReal, mul_assoc, re_ofReal_mul, normSq_mul, normSq_ofReal, ← mul_assoc,
        ← ofReal_mul]
      congr 2
      field_simp

/-! ### Step 3, part (a) -/

lemma invVec_invol {n : E} (hn : Oriented n) : Function.Involutive (invVec n) := by
  intro z
  obtain ⟨s, hs, e1⟩ := point hn z
  obtain ⟨t, ht, e2⟩ := point hn (invVec n z)
  have := congrArg (sigma n) e1
  rw [sigma_sigma hn, sigma_smul, e2, smul_smul] at this
  have h0 : form (p z) (p (invVec n (invVec n z))) = 0 := by
    conv_lhs => rw [this, form_smul_left, form_p_self, mul_zero]
  exact (form_p_eq_zero.mp h0).symm

/-- The two numbers have the same sign. -/
lemma same_sign {n : E} (hn : Oriented n) (v : E) (z : Plane) :
    ∃ t : ℝ, 0 < t ∧ form v (p z) = t * form (sigma n v) (p (invVec n z)) := by
  obtain ⟨t, ht, e⟩ := point hn z
  exact ⟨t, ht, by rw [← form_sigma hn, e, form_smul_right]⟩

lemma image_eq_of_iff {f : Plane → Plane} (hf : Function.Involutive f) {A B : Set Plane}
    (h : ∀ z, z ∈ A ↔ f z ∈ B) : f '' A = B := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩; exact (h y).mp hy
  · intro hz; exact ⟨f z, (h _).mpr (by rwa [hf z]), hf z⟩

lemma image_K {n : E} (hn : Oriented n) (v : E) : invVec n '' K v = K (sigma n v) := by
  refine image_eq_of_iff (invVec_invol hn) fun z => ?_
  obtain ⟨t, ht, e⟩ := same_sign hn v z
  rw [mem_K, mem_K, e, mul_eq_zero, or_iff_right ht.ne']

lemma image_D {n : E} (hn : Oriented n) (v : E) : invVec n '' D v = D (sigma n v) := by
  refine image_eq_of_iff (invVec_invol hn) fun z => ?_
  obtain ⟨t, ht, e⟩ := same_sign hn v z
  rw [mem_D, mem_D, e, mul_pos_iff_of_pos_left ht]

/-! ### Step 4, part (b) -/

lemma centres {v v' : E} (hv : Oriented v) (hv' : Oriented v') (hk : v.1 ≠ 0) (hk' : v'.1 ≠ 0) :
    form v v' = ((1 / v.1) ^ 2 + (1 / v'.1) ^ 2 -
      ‖(1 / v.1 : ℝ) • v.2.1 - (1 / v'.1 : ℝ) • v'.2.1‖ ^ 2) / (2 * (1 / v.1) * (1 / v'.1)) := by
  rw [oriented_iff] at hv hv'
  rw [form_eq, ← normSq_eq_norm_sq, normSq_apply]
  simp only [real_smul, sub_re, sub_im, re_ofReal_mul, im_ofReal_mul]
  have hm : v.2.2 = (v.2.1.re ^ 2 + v.2.1.im ^ 2 - 1) / v.1 := by field_simp; linarith
  have hm' : v'.2.2 = (v'.2.1.re ^ 2 + v'.2.1.im ^ 2 - 1) / v'.1 := by field_simp; linarith
  rw [hm, hm']
  field_simp
  ring

/-! ### Step 5, part (c) -/

/-- The case in which the common point is `∞`. -/
lemma touch_infty {v v' : E} (hv : Oriented v) (hv' : Oriented v') (h : Touch (K v) (K v'))
    (hD : Disjoint (D v) (D v')) (h1 : (∞ : Plane) ∈ K v) (h2 : (∞ : Plane) ∈ K v') :
    form v v' = -1 ∧ ∃ t : ℝ, v + v' = t • p ∞ := by
  have k1 : v.1 = 0 := by rw [mem_K, form_p_infty] at h1; linarith
  have k2 : v'.1 = 0 := by rw [mem_K, form_p_infty] at h2; linarith
  rw [oriented_iff, k1] at hv
  rw [oriented_iff, k2] at hv'
  -- the lines are parallel
  have par : v.2.1.re * v'.2.1.im - v.2.1.im * v'.2.1.re = 0 := by
    by_contra hd
    set d := v.2.1.re * v'.2.1.im - v.2.1.im * v'.2.1.re with hd'
    let x : ℂ := ⟨(v.2.2 * v'.2.1.im - v.2.1.im * v'.2.2) / (2 * d),
      (v.2.1.re * v'.2.2 - v.2.2 * v'.2.1.re) / (2 * d)⟩
    have hx : (x : Plane) ∈ K v ∧ (x : Plane) ∈ K v' := by
      rw [mem_K, mem_K, form_p_coe, form_p_coe, k1, k2]
      constructor
      · dsimp only [x]; field_simp; rw [hd']; ring
      · dsimp only [x]; field_simp; rw [hd']; ring
    exact OnePoint.coe_ne_infty x (h.2.unique hx ⟨h1, h2⟩)
  set q := v.2.1.re * v'.2.1.re + v.2.1.im * v'.2.1.im with hq
  have q2 : q ^ 2 = 1 := by
    have : q ^ 2 + (v.2.1.re * v'.2.1.im - v.2.1.im * v'.2.1.re) ^ 2 =
      (v.2.1.re ^ 2 + v.2.1.im ^ 2) * (v'.2.1.re ^ 2 + v'.2.1.im ^ 2) := by rw [hq]; ring
    rw [par] at this; nlinarith
  have wre : v'.2.1.re = q * v.2.1.re := by
    rw [hq]; linear_combination -v'.2.1.re * hv - v.2.1.im * par
  have wim : v'.2.1.im = q * v.2.1.im := by
    rw [hq]; linear_combination -v'.2.1.im * hv + v.2.1.re * par
  rcases mul_self_eq_one_iff.mp ((sq q).symm.trans q2) with h3 | h3
  · -- the same direction: a common point of the half-planes
    exfalso
    rw [h3, one_mul] at wre wim
    let t := |v.2.2| + |v'.2.2| + 1
    refine Set.disjoint_left.mp hD
      (show ((⟨t * v.2.1.re, t * v.2.1.im⟩ : ℂ) : Plane) ∈ D v from ?_) ?_ <;>
      rw [mem_D, form_p_coe]
    · rw [k1]; dsimp only
      have : t * (v.2.1.re ^ 2 + v.2.1.im ^ 2) = t := by linear_combination t * hv
      have := le_abs_self v.2.2
      have := abs_nonneg v.2.2
      have := abs_nonneg v'.2.2
      nlinarith
    · rw [k2, wre, wim]; dsimp only
      have : t * (v.2.1.re ^ 2 + v.2.1.im ^ 2) = t := by linear_combination t * hv
      have := le_abs_self v'.2.2
      have := abs_nonneg v.2.2
      have := abs_nonneg v'.2.2
      nlinarith
  · refine ⟨by rw [form_eq, k1, k2]; linarith, v.2.2 + v'.2.2, ?_⟩
    rw [h3] at wre wim
    coords
    · rw [k1, k2]; ring
    · rw [wre]; ring
    · rw [wim]; ring
    · ring

lemma touch_form {v v' : E} (hv : Oriented v) (hv' : Oriented v') (h : Touch (K v) (K v'))
    (hD : Disjoint (D v) (D v')) :
    form v v' = -1 ∧ ∀ z, z ∈ K v → z ∈ K v' → ∃ t : ℝ, v + v' = t • p z := by
  suffices H : ∀ z, z ∈ K v → z ∈ K v' → form v v' = -1 ∧ ∃ t : ℝ, v + v' = t • p z by
    obtain ⟨z, ⟨h1, h2⟩, -⟩ := h.2
    exact ⟨(H z h1 h2).1, fun z h1 h2 => (H z h1 h2).2⟩
  intro z h1 h2
  induction z using OnePoint.rec with
  | infty => exact touch_infty hv hv' h hD h1 h2
  | coe x =>
    -- the inversion in the unit circle around `x` moves the common point to `∞`
    have hn := vec_oriented x (one_ne_zero (α := ℝ))
    set n := vec x 1 with hn'
    have hb := (invVec_invol hn).bijective
    have hx : invVec n x = ∞ := by
      have hnk : n.1 = 1 := by simp [hn', vec]
      have hnw : n.2.1 = x := by simp [hn', vec]
      simp [invVec, hnk, hnw]
    have key := touch_infty (sigma_oriented hn hv) (sigma_oriented hn hv')
      (by rw [← image_K hn, ← image_K hn, touch_image hb]; exact h)
      (by rw [← image_D hn, ← image_D hn, Set.disjoint_image_iff hb.1]; exact hD)
      (by rw [← image_K hn, ← hx]; exact Set.mem_image_of_mem _ h1)
      (by rw [← image_K hn, ← hx]; exact Set.mem_image_of_mem _ h2)
    rw [form_sigma hn] at key
    refine ⟨key.1, ?_⟩
    obtain ⟨t, ht⟩ := key.2
    obtain ⟨s, hs, e⟩ := point hn x
    rw [hx] at e
    refine ⟨t * s⁻¹, ?_⟩
    have := congrArg (sigma n) ht
    rw [← sigma_add, sigma_sigma hn, sigma_smul] at this
    rw [this, mul_smul]
    congr 1
    have e' := congrArg (sigma n) e
    rw [sigma_sigma hn, sigma_smul] at e'
    rw [e', smul_smul, inv_mul_cancel₀ hs.ne', one_smul]

/-- geo.inversion.touching.proof. The parts (a), (b) and (c); `I` is any map that is the
inversion in the generalised circle `K n`. -/
theorem touching {n : E} (hn : Oriented n) {I : Plane → Plane} (hI : InversionIn (K n) I) :
    ((∀ (s t : ℝ) (x y : E), sigma n (s • x + t • y) = s • sigma n x + t • sigma n y) ∧
      (∀ x, sigma n (sigma n x) = x) ∧ (∀ x y, form (sigma n x) (sigma n y) = form x y) ∧
      ∀ v, Oriented v → Oriented (sigma n v) ∧ I '' K v = K (sigma n v) ∧
        I '' D v = D (sigma n v)) ∧
    (∀ v v', Oriented v → Oriented v' → v.1 ≠ 0 → v'.1 ≠ 0 →
      form v v' = ((1 / v.1) ^ 2 + (1 / v'.1) ^ 2 -
        ‖(1 / v.1 : ℝ) • v.2.1 - (1 / v'.1 : ℝ) • v'.2.1‖ ^ 2) /
          (2 * (1 / v.1) * (1 / v'.1))) ∧
    ∀ v v', Oriented v → Oriented v' → Touch (K v) (K v') → Disjoint (D v) (D v') →
      form v v' = -1 ∧ ∀ z, z ∈ K v → z ∈ K v' → ∃ t : ℝ, v + v' = t • p z := by
  rw [eq_invVec hn hI]
  exact ⟨⟨fun s t x y => by rw [sigma_add, sigma_smul, sigma_smul], sigma_sigma hn,
    form_sigma hn, fun v hv => ⟨sigma_oriented hn hv, image_K hn v, image_D hn v⟩⟩,
    fun v v' hv hv' => centres hv hv', fun v v' hv hv' => touch_form hv hv'⟩

/-! ### The converse, and discs

These corollaries are used for beads and packings; they are not part of the statement. -/

/-- If the sum of two oriented circles is a positive multiple of a point, they touch there and have
disjoint interiors. -/
lemma touch_of_add {v v' : E} (hv : Oriented v) (hv' : Oriented v') {t : ℝ} (ht : 0 < t)
    {z : Plane} (h : v + v' = t • p z) :
    Touch (K v) (K v') ∧ Disjoint (D v) (D v') ∧ z ∈ K v ∧ z ∈ K v' := by
  have e : v' = t • p z - v := by rw [← h]; abel
  have sum (y : Plane) : form v (p y) + form v' (p y) = t * form (p z) (p y) := by
    rw [← form_add_left, h, form_smul_left]
  have z1 : form v (p z) = 0 := by
    have := hv'
    rw [Oriented, e, form_sub_left, form_sub_right, form_sub_right, form_smul_left, form_smul_left,
      form_smul_right, form_smul_right, form_p_self, form_comm (p z) v, show form v v = 1 from hv]
      at this
    have : t * form v (p z) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left ht.ne'
  have z2 : form v' (p z) = 0 := by have := sum z; rw [form_p_self, z1] at this; linarith
  refine ⟨⟨fun hK => ?_, z, ⟨z1, z2⟩, fun y hy => ?_⟩, ?_, z1, z2⟩
  · have pos : ∀ s : ℝ, v = s • p z → False := by
      intro s hs
      have := hv
      rw [Oriented, hs, form_smul_left, form_smul_right, form_p_self] at this
      norm_num at this
    rcases (K_eq_iff hv hv').mp hK with rfl | rfl
    · refine pos (t / 2) ?_
      rw [div_eq_inv_mul, mul_smul, ← h, ← two_smul ℝ v', smul_smul]; norm_num
    · rw [add_neg_cancel] at h
      exact (smul_ne_zero ht.ne' (p_ne_zero z)) h.symm
  · have := sum y
    rw [show form v (p y) = 0 from hy.1, show form v' (p y) = 0 from hy.2, add_zero] at this
    exact (form_p_eq_zero.mp ((mul_eq_zero.mp this.symm).resolve_left ht.ne')).symm
  · rw [Set.disjoint_left]
    intro y h1 h2
    rw [mem_D] at h1 h2
    have := sum y
    have := form_p_nonpos z y
    nlinarith

/-- For two oriented circles whose curvatures have a positive sum, touching with disjoint
interiors means inner product `-1`. -/
lemma touch_iff {v v' : E} (hv : Oriented v) (hv' : Oriented v') (hk : 0 < v.1 + v'.1) :
    Touch (K v) (K v') ∧ Disjoint (D v) (D v') ↔ form v v' = -1 := by
  refine ⟨fun h => (touch_form hv hv' h.1 h.2).1, fun h => ?_⟩
  have iso : form (v + v') (v + v') = 0 := by
    rw [form_add_left, form_add_right, form_add_right, form_comm v' v, h,
      show form v v = 1 from hv, show form v' v' = 1 from hv']; norm_num
  have := touch_of_add hv hv' (t := (v + v').1) hk (isotropic iso hk.ne')
  exact ⟨this.1, this.2.1⟩

lemma form_vec (a b : ℂ) {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    form (vec a s) (vec b t) = (s ^ 2 + t ^ 2 - ‖a - b‖ ^ 2) / (2 * s * t) := by
  have := centres (vec_oriented a hs) (vec_oriented b ht) (by simpa [vec]) (by simpa [vec])
  simpa [vec, hs, ht] using this

/-- Two circles touch and have disjoint open discs if and only if the distance of the centres is
the sum of the radii. -/
lemma outside_iff (a b : ℂ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Touch (circle a s) (circle b t) ∧ Disjoint (Metric.ball a s) (Metric.ball b t) ↔
      ‖a - b‖ = s + t := by
  have hd : Disjoint (Metric.ball a s) (Metric.ball b t) ↔ Disjoint (D (vec a s)) (D (vec b t)) := by
    rw [Set.disjoint_left, Set.disjoint_left]
    constructor
    · intro h z h1 h2
      induction z using OnePoint.rec with
      | infty => exact infty_notMem_D_vec a hs h1
      | coe x =>
        rw [mem_D_vec_coe _ _ hs] at h1
        rw [mem_D_vec_coe _ _ ht] at h2
        exact h (mem_ball_iff_norm.mpr h1) (mem_ball_iff_norm.mpr h2)
    · intro h x h1 h2
      exact h ((mem_D_vec_coe a x hs).mpr (mem_ball_iff_norm.mp h1))
        ((mem_D_vec_coe b x ht).mpr (mem_ball_iff_norm.mp h2))
  rw [hd, ← K_vec a hs, ← K_vec b ht, touch_iff (vec_oriented a hs.ne') (vec_oriented b ht.ne')
    (by simp only [vec]; positivity), form_vec a b hs.ne' ht.ne', div_eq_iff (by positivity),
    ← pow_left_inj₀ (norm_nonneg _) (by positivity : 0 ≤ s + t) two_ne_zero]
  constructor <;> intro h <;> linarith

/-- A circle touches a circle of radius `R` and has its open disc in the disc of the other if and
only if its radius is smaller than `R` and the distance of the centres is the difference. -/
lemma inside_iff (x a : ℂ) {s R : ℝ} (hs : 0 < s) (hR : 0 < R) :
    Touch (circle x s) (circle a R) ∧ Metric.ball x s ⊆ Metric.ball a R ↔
      s < R ∧ ‖x - a‖ = R - s := by
  have o1 := vec_oriented x hs.ne'
  have o2 := oriented_neg (vec_oriented a hR.ne')
  rw [← K_vec x hs, ← K_vec a hR, ← K_neg (vec a R)]
  constructor
  · rintro ⟨h1, h2⟩
    have hd : Disjoint (D (vec x s)) (D (-vec a R)) := by
      rw [Set.disjoint_left]
      intro z hz hz'
      induction z using OnePoint.rec with
      | infty => exact infty_notMem_D_vec x hs hz
      | coe y =>
        have := h2 (mem_ball_iff_norm.mpr ((mem_D_vec_coe x y hs).mp hz))
        have := (mem_D_vec_coe a y hR).mpr (mem_ball_iff_norm.mp this)
        rw [mem_D_neg] at hz'
        exact lt_asymm hz' this
    have f := (touch_form o1 o2 h1 hd).1
    rw [form_neg_right, form_vec x a hs.ne' hR.ne', neg_inj, div_eq_one_iff_eq (by positivity)] at f
    have sq : ‖x - a‖ ^ 2 = (R - s) ^ 2 := by linarith
    have hle : ‖x - a‖ < R := mem_ball_iff_norm.mp (h2 (Metric.mem_ball_self hs))
    have hne : s ≠ R := by
      rintro rfl
      rw [sub_self, zero_pow two_ne_zero] at sq
      have : x = a := sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp sq))
      exact h1.1 (by rw [this, K_neg])
    have hsR : s < R := by
      refine lt_of_le_of_ne ?_ hne
      by_contra hlt
      push Not at hlt
      -- two opposite points of the small disc have a distance larger than `2 R`
      have hin (t : ℝ) (ht : |t| < s) : ‖x + t - a‖ < R :=
        mem_ball_iff_norm.mp (h2 (mem_ball_iff_norm.mpr (by simpa using ht)))
      have e1 := hin ((R + s) / 2) (by rw [abs_of_pos (by positivity)]; linarith)
      have e2 := hin (-((R + s) / 2)) (by
        rw [abs_neg, abs_of_pos (by positivity)]; linarith)
      have e3 := norm_sub_le (x + ((R + s) / 2 : ℝ) - a) (x + (-((R + s) / 2) : ℝ) - a)
      rw [show x + ((R + s) / 2 : ℝ) - a - (x + (-((R + s) / 2) : ℝ) - a) = ((R + s : ℝ) : ℂ) by
        push_cast; ring, norm_real, Real.norm_of_nonneg (by positivity)] at e3
      linarith
    exact ⟨hsR, (pow_left_inj₀ (norm_nonneg _) (by linarith) two_ne_zero).mp sq⟩
  · rintro ⟨h1, h2⟩
    refine ⟨((touch_iff o1 o2 ?_).mpr ?_).1, Metric.ball_subset_ball' ?_⟩
    · simp only [vec, Prod.fst_neg]
      have : 1 / R < 1 / s := one_div_lt_one_div_of_lt hs h1
      linarith
    · rw [form_neg_right, form_vec x a hs.ne' hR.ne', h2, neg_inj, div_eq_one_iff_eq (by positivity)]
      ring
    · rw [dist_eq_norm, h2]; linarith

end Arche.Lessons.CircleInversion.Touching
end
