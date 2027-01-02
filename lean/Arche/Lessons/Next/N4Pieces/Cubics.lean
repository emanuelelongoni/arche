import Arche.Lessons.Next.N4Pieces.Components
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic

/-! The real cubic polynomials without a multiple root form two pieces. -/

namespace Arche.Lessons.Next.N4Pieces.Cubics

open Set Topology Complex

/-- The point `(a, b, c)` of space. -/
abbrev Space : Type := ℝ × ℝ × ℝ

/-- The value of `x³ + a x² + b x + c` at a complex number. -/
def val (p : Space) (z : ℂ) : ℂ := z ^ 3 + p.1 * z ^ 2 + p.2.1 * z + p.2.2

/-- The value of `x³ + a x² + b x + c` at a real number. -/
def rval (p : Space) (x : ℝ) : ℝ := x ^ 3 + p.1 * x ^ 2 + p.2.1 * x + p.2.2

/-- The polynomials with three different complex roots. -/
def X : Set Space := {p | {z : ℂ | val p z = 0}.ncard = 3}

/-- The number of real roots. -/
noncomputable def realRoots (p : Space) : ℕ := {x : ℝ | rval p x = 0}.ncard

/-- The discriminant as a polynomial in `a`, `b`, `c`. -/
def D (p : Space) : ℝ :=
  p.1 ^ 2 * p.2.1 ^ 2 - 4 * p.2.1 ^ 3 - 4 * p.1 ^ 3 * p.2.2 - 27 * p.2.2 ^ 2
    + 18 * p.1 * p.2.1 * p.2.2

lemma D_continuous : Continuous D := by unfold D; fun_prop

lemma val_real (p : Space) (x : ℝ) : val p x = (rval p x : ℂ) := by
  simp [val, rval]

/-- The numbers `r, s, t` are the roots of `p`, with their multiplicities. -/
def Roots (p : Space) (r s t : ℂ) : Prop := ∀ z, val p z = (z - r) * (z - s) * (z - t)

/-- The coefficients are polynomials in the roots. -/
lemma Roots.coeff {p : Space} {r s t : ℂ} (h : Roots p r s t) :
    (p.1 : ℂ) = -(r + s + t) ∧ (p.2.1 : ℂ) = r * s + r * t + s * t ∧ (p.2.2 : ℂ) = -(r * s * t) := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h (-1)
  simp only [val] at h0 h1 h2
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (h1 + h2) / 2 - h0
  · linear_combination (h1 - h2) / 2
  · linear_combination h0

/-- The known fact about `Δ`: it is a polynomial in the coefficients. -/
lemma Roots.disc {p : Space} {r s t : ℂ} (h : Roots p r s t) :
    (D p : ℂ) = (r - s) ^ 2 * (r - t) ^ 2 * (s - t) ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := h.coeff
  simp only [D, ofReal_add, ofReal_sub, ofReal_mul, ofReal_pow, ofReal_ofNat, h1, h2, h3]
  ring

lemma Roots.set {p : Space} {r s t : ℂ} (h : Roots p r s t) :
    {z : ℂ | val p z = 0} = {r, s, t} := by
  ext z
  show val p z = 0 ↔ z = r ∨ z = s ∨ z = t
  rw [h z, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero, or_assoc]

/-- The three roots are different exactly if `p` is in `X`. -/
lemma Roots.mem_X {p : Space} {r s t : ℂ} (h : Roots p r s t) :
    p ∈ X ↔ r ≠ s ∧ r ≠ t ∧ s ≠ t := by
  show {z : ℂ | val p z = 0}.ncard = 3 ↔ _
  rw [h.set]
  constructor
  · intro h3
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
    · rw [insert_eq_of_mem (mem_insert _ _)] at h3
      have := ncard_insert_le r {t}
      rw [ncard_singleton] at this
      omega
    · rw [insert_eq_of_mem (mem_insert_of_mem _ rfl)] at h3
      have := ncard_insert_le s {r}
      rw [ncard_singleton] at this
      omega
    · rw [pair_eq_singleton] at h3
      have := ncard_insert_le r {s}
      rw [ncard_singleton] at this
      omega
  · rintro ⟨h1, h2, h3⟩
    exact ncard_eq_three.2 ⟨r, s, t, h1, h2, h3, rfl⟩

/-- The roots are different exactly if the discriminant is not `0`. -/
lemma Roots.mem_X_iff {p : Space} {r s t : ℂ} (h : Roots p r s t) : p ∈ X ↔ D p ≠ 0 := by
  rw [h.mem_X, ← ofReal_ne_zero, h.disc]
  simp only [ne_eq, mul_eq_zero, pow_eq_zero_iff, OfNat.ofNat_ne_zero, not_false_eq_true,
    sub_eq_zero, not_or, and_assoc]

/-- A real polynomial of degree 3 has a real root. -/
lemma exists_real_root (p : Space) : ∃ r : ℝ, rval p r = 0 := by
  obtain ⟨a, b, c⟩ := p
  set M : ℝ := 1 + |a| + |b| + |c| with hM
  have ha := abs_nonneg a
  have hb := abs_nonneg b
  have hc := abs_nonneg c
  have hM1 : 1 ≤ M := by linarith
  have k1 : |a| * M ^ 2 + |b| * M + |c| ≤ (M - 1) * M ^ 2 := by
    have e1 : |b| * M ≤ |b| * M ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hb
    have e2 : |c| * 1 ≤ |c| * M ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hc
    have e3 : (M - 1) * M ^ 2 = |a| * M ^ 2 + |b| * M ^ 2 + |c| * M ^ 2 := by rw [hM]; ring
    linarith
  have hM2 : 0 < M ^ 2 := by positivity
  have a1 := mul_le_mul_of_nonneg_right (neg_abs_le a) hM2.le
  have a2 := mul_le_mul_of_nonneg_right (le_abs_self a) hM2.le
  have b1 := mul_le_mul_of_nonneg_right (neg_abs_le b) (zero_le_one.trans hM1)
  have b2 := mul_le_mul_of_nonneg_right (le_abs_self b) (zero_le_one.trans hM1)
  have h1 : rval (a, b, c) (-M) ≤ 0 := by
    simp only [rval]; nlinarith [le_abs_self c]
  have h2 : 0 ≤ rval (a, b, c) M := by
    simp only [rval]; nlinarith [neg_abs_le c]
  have hcont : Continuous (rval (a, b, c)) := by unfold rval; fun_prop
  obtain ⟨r, -, hr⟩ := intermediate_value_Icc (by linarith : -M ≤ M) hcont.continuousOn ⟨h1, h2⟩
  exact ⟨r, hr⟩

/-- Over the complex numbers the polynomial splits; one of the roots can be taken real. -/
lemma exists_roots (p : Space) : ∃ (r : ℝ) (s t : ℂ), Roots p r s t := by
  obtain ⟨r, hr⟩ := exists_real_root p
  have hr' : val p r = 0 := by rw [val_real, hr, ofReal_zero]
  -- the quadratic factor has the discriminant `d`
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq
    (((p.1 : ℂ) + r) ^ 2 - 4 * (p.2.1 + r * (p.1 + r))) two_pos
  refine ⟨r, (-(p.1 + r) + w) / 2, (-(p.1 + r) - w) / 2, fun z => ?_⟩
  simp only [val] at hr' ⊢
  linear_combination hr' + (z - r) / 4 * hw

/-- With a root that is not real, the polynomial has the conjugate one. -/
lemma conj_root {p : Space} {z : ℂ} (h : val p z = 0) : val p (starRingEnd ℂ z) = 0 := by
  have := congrArg (starRingEnd ℂ) h
  simpa [val] using this

/-! Step 1 -/

/-- The polynomial with the real roots `r₁, r₂, r₃`. -/
def ofReals (q : Space) : Space :=
  (-(q.1 + q.2.1 + q.2.2), q.1 * q.2.1 + q.1 * q.2.2 + q.2.1 * q.2.2, -(q.1 * q.2.1 * q.2.2))

/-- The polynomial with the roots `r`, `u + iv`, `u - iv`. -/
def ofPair (q : Space) : Space :=
  (-(q.1 + 2 * q.2.1), 2 * q.1 * q.2.1 + q.2.1 ^ 2 + q.2.2 ^ 2, -(q.1 * (q.2.1 ^ 2 + q.2.2 ^ 2)))

/-- The triples `r₁ < r₂ < r₃`. -/
def T : Set Space := {q | q.1 < q.2.1 ∧ q.2.1 < q.2.2}

/-- The triples `(r, u, v)` with `v > 0`. -/
def T' : Set Space := {q | 0 < q.2.2}

lemma roots_ofReals (q : Space) : Roots (ofReals q) q.1 q.2.1 q.2.2 := fun z => by
  simp only [val, ofReals]; push_cast; ring

lemma roots_ofPair (q : Space) :
    Roots (ofPair q) q.1 (q.2.1 + q.2.2 * I) (q.2.1 - q.2.2 * I) := fun z => by
  simp only [val, ofPair]; push_cast
  linear_combination ((z - q.1) * q.2.2 ^ 2) * I_sq

lemma T_convex : Convex ℝ T := by
  intro x hx y hy a b ha hb hab
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := hy
  have key : ∀ {s t s' t' : ℝ}, s < t → s' < t' → a * s + b * s' < a * t + b * t' := by
    intro s t s' t' h h'
    rcases ha.lt_or_eq with h0 | h0
    · nlinarith [mul_lt_mul_of_pos_left h h0, mul_le_mul_of_nonneg_left h'.le hb]
    · subst h0
      have : b = 1 := by linarith
      subst this; linarith
  exact ⟨key h1 h3, key h2 h4⟩

lemma T'_convex : Convex ℝ T' := by
  intro x hx y hy a b ha hb hab
  have hx' : 0 < x.2.2 := hx
  have hy' : 0 < y.2.2 := hy
  show 0 < a * x.2.2 + b * y.2.2
  rcases ha.lt_or_eq with h0 | h0
  · nlinarith [mul_pos h0 hx', mul_nonneg hb hy'.le]
  · subst h0
    have : b = 1 := by linarith
    subst this; linarith

lemma three_path : IsPathConnected (ofReals '' T) :=
  (T_convex.isPathConnected ⟨(0, 1, 2), by norm_num [T]⟩).image (by unfold ofReals; fun_prop)

lemma one_path : IsPathConnected (ofPair '' T') :=
  (T'_convex.isPathConnected ⟨(0, 0, 1), by norm_num [T']⟩).image (by unfold ofPair; fun_prop)

/-! Step 2 -/

/-- With three real roots `Δ` is the square of a real number different from `0`. -/
lemma three_facts {q : Space} (hq : q ∈ T) :
    ofReals q ∈ X ∧ realRoots (ofReals q) = 3 ∧ 0 < D (ofReals q) := by
  obtain ⟨h1, h2⟩ := hq
  have hD : D (ofReals q) = ((q.1 - q.2.1) * (q.1 - q.2.2) * (q.2.1 - q.2.2)) ^ 2 := by
    have := (roots_ofReals q).disc
    have h : (D (ofReals q) : ℂ) =
        (((q.1 - q.2.1) * (q.1 - q.2.2) * (q.2.1 - q.2.2)) ^ 2 : ℝ) := by
      rw [this]; push_cast; ring
    exact_mod_cast h
  have hpos : 0 < D (ofReals q) := by
    rw [hD]
    have : (q.1 - q.2.1) * (q.1 - q.2.2) * (q.2.1 - q.2.2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (sub_ne_zero.2 h1.ne) (sub_ne_zero.2 (h1.trans h2).ne))
        (sub_ne_zero.2 h2.ne)
    positivity
  refine ⟨(roots_ofReals q).mem_X_iff.2 hpos.ne', ?_, hpos⟩
  refine ncard_eq_three.2 ⟨q.1, q.2.1, q.2.2, h1.ne, (h1.trans h2).ne, h2.ne, ?_⟩
  ext x
  have hx : rval (ofReals q) x = (x - q.1) * (x - q.2.1) * (x - q.2.2) := by
    simp only [rval, ofReals]; ring
  show rval (ofReals q) x = 0 ↔ x = q.1 ∨ x = q.2.1 ∨ x = q.2.2
  rw [hx, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero, or_assoc]

/-- With a pair of conjugate roots `Δ` is `-4v²` times the square of `|r - u - iv|²`. -/
lemma one_facts {q : Space} (hq : q ∈ T') :
    ofPair q ∈ X ∧ realRoots (ofPair q) = 1 ∧ D (ofPair q) < 0 := by
  have hv : 0 < q.2.2 := hq
  have hD : D (ofPair q) = -4 * q.2.2 ^ 2 * ((q.1 - q.2.1) ^ 2 + q.2.2 ^ 2) ^ 2 := by
    have := (roots_ofPair q).disc
    have e1 : ((q.2.1 : ℂ) + q.2.2 * I - (q.2.1 - q.2.2 * I)) ^ 2 = -4 * q.2.2 ^ 2 := by
      linear_combination (4 * (q.2.2 : ℂ) ^ 2) * I_sq
    have e2 : ((q.1 : ℂ) - (q.2.1 + q.2.2 * I)) * (q.1 - (q.2.1 - q.2.2 * I)) =
        (q.1 - q.2.1) ^ 2 + q.2.2 ^ 2 := by
      linear_combination (-(q.2.2 : ℂ) ^ 2) * I_sq
    have h : (D (ofPair q) : ℂ) =
        (-4 * q.2.2 ^ 2 * ((q.1 - q.2.1) ^ 2 + q.2.2 ^ 2) ^ 2 : ℝ) := by
      rw [this, e1, ← mul_pow, e2]; push_cast; ring
    exact_mod_cast h
  have hneg : D (ofPair q) < 0 := by
    rw [hD]
    have : 0 < q.2.2 ^ 2 * ((q.1 - q.2.1) ^ 2 + q.2.2 ^ 2) ^ 2 := by positivity
    linarith
  refine ⟨(roots_ofPair q).mem_X_iff.2 hneg.ne, ?_, hneg⟩
  refine ncard_eq_one.2 ⟨q.1, ?_⟩
  ext x
  have hx : rval (ofPair q) x = (x - q.1) * ((x - q.2.1) ^ 2 + q.2.2 ^ 2) := by
    simp only [rval, ofPair]; ring
  have hp : (x - q.2.1) ^ 2 + q.2.2 ^ 2 ≠ 0 := by positivity
  show rval (ofPair q) x = 0 ↔ x = q.1
  rw [hx, mul_eq_zero, or_iff_left hp, sub_eq_zero]

lemma eq_of_roots {p p' : Space} {r s t : ℂ} (h : Roots p r s t) (h' : Roots p' r s t) :
    p = p' := by
  obtain ⟨a1, a2, a3⟩ := h.coeff
  obtain ⟨b1, b2, b3⟩ := h'.coeff
  exact Prod.ext (ofReal_injective (a1.trans b1.symm))
    (Prod.ext (ofReal_injective (a2.trans b2.symm)) (ofReal_injective (a3.trans b3.symm)))

/-- Three different real numbers can be put in order. -/
lemma sorted {p : Space} {r s t : ℝ} (h : Roots p r s t) (h1 : r ≠ s) (h2 : r ≠ t) (h3 : s ≠ t) :
    p ∈ ofReals '' T := by
  have go : ∀ {x y z : ℝ}, x < y → y < z → Roots p x y z → p ∈ ofReals '' T :=
    fun {x y z} hx hy hr => ⟨(x, y, z), ⟨hx, hy⟩, eq_of_roots (roots_ofReals (x, y, z)) hr⟩
  rcases h1.lt_or_gt with a | a <;> rcases h2.lt_or_gt with b | b <;>
    rcases h3.lt_or_gt with c | c
  · exact go a c h
  · exact go b c fun z => by rw [h z]; ring
  · exact absurd (a.trans c) b.not_gt
  · exact go b a fun z => by rw [h z]; ring
  · exact go a b fun z => by rw [h z]; ring
  · exact absurd (b.trans c) a.not_gt
  · exact go c b fun z => by rw [h z]; ring
  · exact go c a fun z => by rw [h z]; ring

lemma pair_form {p : Space} {r : ℝ} {w : ℂ} (h : Roots p r w (starRingEnd ℂ w)) (hw : w.im ≠ 0) :
    p ∈ ofPair '' T' := by
  have e1 : (w.re : ℂ) + w.im * I = w := re_add_im w
  have e2 : (w.re : ℂ) - w.im * I = starRingEnd ℂ w := by
    apply Complex.ext <;> simp
  rcases hw.lt_or_gt with hn | hp
  · refine ⟨(r, w.re, -w.im), neg_pos.2 hn, eq_of_roots (roots_ofPair _) fun z => ?_⟩
    have f1 : (w.re : ℂ) + ((-w.im : ℝ) : ℂ) * I = starRingEnd ℂ w := by
      rw [← e2]; push_cast; ring
    have f2 : (w.re : ℂ) - ((-w.im : ℝ) : ℂ) * I = w := by
      rw [ofReal_neg, neg_mul, sub_neg_eq_add, e1]
    rw [h z]
    show _ = (z - (r : ℂ)) * (z - ((w.re : ℂ) + ((-w.im : ℝ) : ℂ) * I)) *
      (z - ((w.re : ℂ) - ((-w.im : ℝ) : ℂ) * I))
    rw [f1, f2]; ring
  · refine ⟨(r, w.re, w.im), hp, eq_of_roots (roots_ofPair _) fun z => ?_⟩
    rw [h z]
    show _ = (z - (r : ℂ)) * (z - ((w.re : ℂ) + (w.im : ℂ) * I)) *
      (z - ((w.re : ℂ) - (w.im : ℂ) * I))
    rw [e1, e2]

/-- A polynomial in `X` has three real roots or one. -/
lemma cases_X {p : Space} (hp : p ∈ X) : p ∈ ofReals '' T ∨ p ∈ ofPair '' T' := by
  obtain ⟨r, s, t, h⟩ := exists_roots p
  obtain ⟨h1, h2, h3⟩ := h.mem_X.1 hp
  -- a root that is not real has its conjugate as the third root
  have key : ∀ {s t : ℂ}, Roots p r s t → s ≠ t → s.im ≠ 0 → p ∈ ofPair '' T' := by
    intro s t h _ hs
    have hc : starRingEnd ℂ s ∈ {z : ℂ | val p z = 0} :=
      conj_root (by rw [h s]; ring)
    rw [h.set] at hc
    rcases hc with hc | hc | hc
    · exact absurd (by simpa using congrArg Complex.im hc) hs
    · exact absurd (conj_eq_iff_im.1 hc) hs
    · rw [mem_singleton_iff] at hc
      exact pair_form (hc ▸ h) hs
  by_cases hs : s.im = 0
  · by_cases ht : t.im = 0
    · left
      have es : ((s.re : ℝ) : ℂ) = s := Complex.ext rfl (by simp [hs])
      have et : ((t.re : ℝ) : ℂ) = t := Complex.ext rfl (by simp [ht])
      rw [← es, ← et] at h h3
      rw [← es] at h1
      rw [← et] at h2
      exact sorted h (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3)
    · exact Or.inr (key (s := t) (t := s) (fun z => by rw [h z]; ring) h3.symm ht)
  · exact Or.inr (key h h3 hs)

lemma three_eq : {p | p ∈ X ∧ realRoots p = 3} = ofReals '' T := by
  ext p
  constructor
  · rintro ⟨hp, h3⟩
    rcases cases_X hp with h | ⟨q, hq, rfl⟩
    · exact h
    · have h3' : realRoots (ofPair q) = 3 := h3
      have := (one_facts hq).2.1
      omega
  · rintro ⟨q, hq, rfl⟩
    exact ⟨(three_facts hq).1, (three_facts hq).2.1⟩

lemma one_eq : {p | p ∈ X ∧ realRoots p = 1} = ofPair '' T' := by
  ext p
  constructor
  · rintro ⟨hp, h1⟩
    rcases cases_X hp with ⟨q, hq, rfl⟩ | h
    · have h1' : realRoots (ofReals q) = 1 := h1
      have := (three_facts hq).2.1
      omega
    · exact h
  · rintro ⟨q, hq, rfl⟩
    exact ⟨(one_facts hq).1, (one_facts hq).2.1⟩

lemma three_or_one {p : Space} (hp : p ∈ X) :
    (realRoots p = 3 ∧ 0 < D p) ∨ (realRoots p = 1 ∧ D p < 0) := by
  rcases cases_X hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  · exact Or.inl (three_facts hq).2
  · exact Or.inr (one_facts hq).2

lemma X_eq : X = {p | D p ≠ 0} := by
  ext p
  obtain ⟨r, s, t, h⟩ := exists_roots p
  exact h.mem_X_iff

lemma X_open : IsOpen X := by
  rw [X_eq]
  exact isOpen_ne_fun D_continuous continuous_const

/-- The two sets of polynomials inside `X`, given by the sign of `Δ`. -/
def piece (i : Bool) : Set X := if i then {p | 0 < D p} else {p | D p < 0}

lemma piece_three : piece true = Subtype.val ⁻¹' {p | p ∈ X ∧ realRoots p = 3} := by
  ext p
  show 0 < D p ↔ p.1 ∈ X ∧ realRoots p = 3
  rcases three_or_one p.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨fun _ => ⟨p.2, h1⟩, fun _ => h2⟩
  · exact ⟨fun h => absurd h h2.not_gt, fun h => absurd (h1.symm.trans h.2) (by norm_num)⟩

lemma piece_one : piece false = Subtype.val ⁻¹' {p | p ∈ X ∧ realRoots p = 1} := by
  ext p
  show D p < 0 ↔ p.1 ∈ X ∧ realRoots p = 1
  rcases three_or_one p.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨fun h => absurd h h2.not_gt, fun h => absurd (h1.symm.trans h.2) (by norm_num)⟩
  · exact ⟨fun _ => ⟨p.2, h1⟩, fun _ => h2⟩

lemma X_pieces : Components.ArePieces piece := Components.pieces piece
  (by
    have hc : Continuous fun p : X => D p := D_continuous.comp continuous_subtypeVal
    rintro (_ | _)
    · exact isOpen_lt hc continuous_const
    · exact isOpen_lt continuous_const hc)
  (by
    rintro (_ | _)
    · rw [piece_one]
      exact (one_eq ▸ one_path).preimage_coe fun _ h => h.1
    · rw [piece_three]
      exact (three_eq ▸ three_path).preimage_coe fun _ h => h.1)
  (by
    rintro x (_ | _) (_ | _) h1 h2
    · rfl
    · exact absurd (show 0 < D x from h2) (show D x < 0 from h1).not_gt
    · exact absurd (show 0 < D x from h1) (show D x < 0 from h2).not_gt
    · rfl)
  (by
    intro x
    rcases three_or_one x.2 with ⟨-, h⟩ | ⟨-, h⟩
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩)

/-! Step 3 -/

/-- If `Δ = 0`, two of the roots are equal. -/
lemma multiple {p : Space} (h : D p = 0) : ∃ r s : ℂ, Roots p r r s := by
  obtain ⟨r, s, t, hr⟩ := exists_roots p
  have h0 := hr.disc
  rw [h, ofReal_zero, eq_comm, mul_eq_zero, mul_eq_zero, pow_eq_zero_iff two_ne_zero,
    pow_eq_zero_iff two_ne_zero, pow_eq_zero_iff two_ne_zero, sub_eq_zero, sub_eq_zero,
    sub_eq_zero] at h0
  rcases h0 with (e | e) | e
  · exact ⟨r, t, by rw [← e] at hr; exact hr⟩
  · exact ⟨r, s, fun z => by rw [hr z, ← e]; ring⟩
  · exact ⟨s, r, fun z => by rw [hr z, ← e]; ring⟩

/-- x.top.connected.cubics.solution. The polynomials without a multiple root and with three real
roots form a path connected set, and so do those with one; the set `X` is open and these two sets
are its components; on every way from one to the other there is a polynomial with a multiple root. -/
theorem cubics :
    -- (a)
    (IsPathConnected {p | p ∈ X ∧ realRoots p = 3} ∧
      IsPathConnected {p | p ∈ X ∧ realRoots p = 1}) ∧
    -- (b): `Δ` is the polynomial `D`, and its sign tells the two cases apart
    ((∀ p : Space, ∃ r s t : ℂ, Roots p r s t) ∧
      (∀ (p : Space) (r s t : ℂ), Roots p r s t →
        (D p : ℂ) = (r - s) ^ 2 * (r - t) ^ 2 * (s - t) ^ 2) ∧
      ∀ p ∈ X, (realRoots p = 3 ∧ 0 < D p) ∨ (realRoots p = 1 ∧ D p < 0)) ∧
    (IsOpen X ∧ Nat.card (ConnectedComponents X) = 2 ∧
      (∀ p : X, connectedComponent p = {q : X | realRoots q = realRoots p}) ∧
      (∃ p : X, realRoots p = 3) ∧ ∃ p : X, realRoots p = 1) ∧
    -- (c)
    ∀ (p q : Space) (γ : Path p q), p ∈ X → realRoots p = 3 → q ∈ X → realRoots q = 1 →
      ∃ (t : unitInterval) (r s : ℂ), ∀ z, val (γ t) z = (z - r) ^ 2 * (z - s) := by
  refine ⟨⟨three_eq ▸ three_path, one_eq ▸ one_path⟩, ⟨fun p => ?_, fun p r s t h => h.disc,
    fun p => three_or_one⟩, ⟨X_open, ?_, fun p => ?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨r, s, t, h⟩ := exists_roots p
    exact ⟨r, s, t, h⟩
  · rw [X_pieces.2.1, Nat.card_eq_fintype_card, Fintype.card_bool]
  · rcases three_or_one p.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [X_pieces.1 true p h2, piece_three, h1]
      ext q
      exact and_iff_right q.2
    · rw [X_pieces.1 false p h2, piece_one, h1]
      ext q
      exact and_iff_right q.2
  · -- `x³ - x`
    have h : ofReals (-1, 0, 1) = (0, -1, 0) := by norm_num [ofReals]
    have hf := three_facts (q := (-1, 0, 1)) (by norm_num [T])
    rw [h] at hf
    exact ⟨⟨(0, -1, 0), hf.1⟩, hf.2.1⟩
  · -- `x³ + x`
    have h : ofPair (0, 0, 1) = (0, 1, 0) := by norm_num [ofPair]
    have hf := one_facts (q := (0, 0, 1)) (by norm_num [T'])
    rw [h] at hf
    exact ⟨⟨(0, 1, 0), hf.1⟩, hf.2.1⟩
  · intro p q γ hp h3 hq h1
    have hD0 : 0 < D p := by
      rcases three_or_one hp with h | h
      · exact h.2
      · omega
    have hD1 : D q < 0 := by
      rcases three_or_one hq with h | h
      · omega
      · exact h.2
    have hc : Continuous fun t => D (γ t) := D_continuous.comp γ.continuous
    obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hc
      ⟨1, by simpa using hD1.le⟩ ⟨0, by simpa using hD0.le⟩
    obtain ⟨r, s, h⟩ := multiple ht
    exact ⟨t, r, s, fun z => by rw [h z]; ring⟩

end Arche.Lessons.Next.N4Pieces.Cubics
