import Arche.Lessons.Triangles.Centres

/-! What `geo.triangles.centres` says about its objects: they exist and are unique, and exactly
four points have equal distances from the three side lines. Then the behaviour of all the names
under a similarity `z ↦ k z + m`. -/

noncomputable section
namespace Arche.Lessons.Triangles.Centres
open Complex ComplexConjugate

variable {a b c : ℂ}

lemma Equidistant.rot {p : ℂ} {r : ℝ} (h : Equidistant a b c p r) : Equidistant b c a p r :=
  ⟨h.2.1, h.2.2, h.1⟩

lemma Inside.rot {p : ℂ} (h : Inside a b c p) : Inside b c a p := by
  obtain ⟨x, y, z, hx, hy, hz, hs, hp⟩ := h
  exact ⟨y, z, x, hy, hz, hx, by linarith, by rw [hp]; ring⟩

lemma IsIncentre.rot {p : ℂ} {r : ℝ} (h : IsIncentre a b c p r) : IsIncentre b c a p r :=
  ⟨h.1.rot, h.2.rot⟩

lemma incentre_iff (h : Triangle a b c) (p : ℂ) (r : ℝ) : IsIncentre a b c p r ↔
    p = ((dist b c : ℝ) * a + (dist c a : ℝ) * b + (dist a b : ℝ) * c) /
        ((dist b c + dist c a + dist a b : ℝ) : ℂ) ∧
      r = |det a b c| / (dist b c + dist c a + dist a b) := by
  have k := signed_iff h (.inl rfl) (.inl rfl) (.inl rfl) p r
  simp only [one_mul] at k
  have ha : 0 < dist b c := dist_pos.2 h.rot.ne
  have hK : 0 < dist b c + dist c a + dist a b := by positivity
  rw [IsIncentre, inside_iff h, and_comm, k, and_iff_right hK]

lemma excentre_iff (h : Triangle a b c) (p : ℂ) (r : ℝ) : IsExcentre a b c p r ↔
    p = (-(dist b c : ℝ) * a + (dist c a : ℝ) * b + (dist a b : ℝ) * c) /
        ((-dist b c + dist c a + dist a b : ℝ) : ℂ) ∧
      r = |det a b c| / (-dist b c + dist c a + dist a b) := by
  have k := signed_iff h (.inr rfl) (.inl rfl) (.inl rfl) p r
  simp only [one_mul, neg_mul, ofReal_neg, neg_pos] at k
  have hK : 0 < -dist b c + dist c a + dist a b := by linarith [strict h]
  rw [and_iff_right hK] at k
  rw [isExcentre_iff h, neg_mul, ← k]; tauto

/-- No point has equal distances from the side lines and lies beyond a vertex: this would
contradict the triangle inequality. -/
lemma not_beyond (h : Triangle a b c) {p : ℂ} {r : ℝ} (e : Equidistant a b c p r)
    (h1 : 0 < det b c p * det a b c) (h2 : det c a p * det a b c < 0)
    (h3 : det a b p * det a b c < 0) : False := by
  have k := ((signed_iff h (.inl rfl) (.inr rfl) (.inr rfl) p r).1
    ⟨e, by linarith, by linarith, by linarith⟩).1
  linarith [strict h]

/-- A point with equal distances from the side lines is the incentre or an excentre. -/
lemma equidistant_cases (h : Triangle a b c) {p : ℂ} {r : ℝ} (e : Equidistant a b c p r) :
    IsIncentre a b c p r ∨ IsExcentre a b c p r ∨ IsExcentre b c a p r ∨ IsExcentre c a b p r := by
  have hS := triangle_iff.1 h
  have S1 : det b c a = det a b c := det_rot a b c
  have S2 : det c a b = det a b c := (det_rot c a b).symm
  have hs := det_sum a b c p
  have zero : ∀ {x y z : ℂ} (_ : x ≠ y), lineDist p x y = r → (det x y p = 0 ↔ r = 0) := by
    intro x y z hne hd
    rw [← hd, lineDist_eq hne, div_eq_zero_iff, abs_eq_zero, or_iff_left (dist_pos.2 hne).ne']
  have z1 := zero (z := 0) h.rot.ne e.1
  have z2 := zero (z := 0) h.rot.rot.ne e.2.1
  have z3 := zero (z := 0) h.ne e.2.2
  have hr : r ≠ 0 := by
    intro h0; apply hS; rw [← hs, z1.2 h0, z2.2 h0, z3.2 h0]; ring
  have n1 := mul_ne_zero (mt z1.1 hr) hS
  have n2 := mul_ne_zero (mt z2.1 hr) hS
  have n3 := mul_ne_zero (mt z3.1 hr) hS
  have hsum : det b c p * det a b c + det c a p * det a b c + det a b p * det a b c =
      det a b c * det a b c := by rw [← add_mul, ← add_mul, hs]
  have hS2 : 0 < det a b c * det a b c := mul_self_pos.2 hS
  rw [IsIncentre, inside_iff h, isExcentre_iff h, isExcentre_iff h.rot, isExcentre_iff h.rot.rot,
    S1, S2]
  rcases lt_or_gt_of_ne n1 with g1 | g1 <;> rcases lt_or_gt_of_ne n2 with g2 | g2 <;>
    rcases lt_or_gt_of_ne n3 with g3 | g3
  · linarith
  · exact (not_beyond h.rot.rot e.rot.rot (by rwa [S2]) (by rwa [S2]) (by rwa [S2])).elim
  · exact (not_beyond h.rot e.rot (by rwa [S1]) (by rwa [S1]) (by rwa [S1])).elim
  · exact .inr (.inl ⟨g1, g2, g3, e⟩)
  · exact (not_beyond h e g1 g2 g3).elim
  · exact .inr (.inr (.inl ⟨g2, g3, g1, e.rot⟩))
  · exact .inr (.inr (.inr ⟨g3, g1, g2, e.rot.rot⟩))
  · exact .inl ⟨⟨g1, g2, g3⟩, e⟩

/-- `geo.triangles.centres`: the incentre and the three excentres exist and are unique, together
with their radii, which are positive; they are four different points, and they are exactly the
points that have the same distance from all three side lines. -/
theorem four_centres (h : Triangle a b c) :
    ∃ i ia ib ic : ℂ, ∃ r ra rb rc : ℝ,
      (∀ p s, IsIncentre a b c p s ↔ p = i ∧ s = r) ∧
      (∀ p s, IsExcentre a b c p s ↔ p = ia ∧ s = ra) ∧
      (∀ p s, IsExcentre b c a p s ↔ p = ib ∧ s = rb) ∧
      (∀ p s, IsExcentre c a b p s ↔ p = ic ∧ s = rc) ∧
      (0 < r ∧ 0 < ra ∧ 0 < rb ∧ 0 < rc) ∧
      {p | ∃ s, Equidistant a b c p s} = {i, ia, ib, ic} ∧
      ({i, ia, ib, ic} : Set ℂ).ncard = 4 := by
  have I := incentre_iff h
  have A := excentre_iff h
  have B := excentre_iff h.rot
  have C := excentre_iff h.rot.rot
  have S1 : det b c a = det a b c := det_rot a b c
  have S2 : det c a b = det a b c := (det_rot c a b).symm
  have hS : 0 < |det a b c| := abs_pos.2 (triangle_iff.1 h)
  have ha : 0 < dist b c := dist_pos.2 h.rot.ne
  refine ⟨_, _, _, _, _, _, _, _, I, A, B, C, ⟨by positivity, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact div_pos hS (by linarith [strict h])
  · rw [S1]; exact div_pos hS (by linarith [strict h.rot])
  · rw [S2]; exact div_pos hS (by linarith [strict h.rot.rot])
  · ext p
    constructor
    · rintro ⟨s, e⟩
      rcases equidistant_cases h e with g | g | g | g
      · exact .inl ((I _ _).1 g).1
      · exact .inr (.inl ((A _ _).1 g).1)
      · exact .inr (.inr (.inl ((B _ _).1 g).1))
      · exact .inr (.inr (.inr ((C _ _).1 g).1))
    · rintro (g | g | g | g)
      · exact ⟨_, ((I _ _).2 ⟨g, rfl⟩).2⟩
      · exact ⟨_, ((A _ _).2 ⟨g, rfl⟩).2.2.2⟩
      · exact ⟨_, ((B _ _).2 ⟨g, rfl⟩).2.2.2.rot.rot⟩
      · exact ⟨_, ((C _ _).2 ⟨g, rfl⟩).2.2.2.rot⟩
  · have i := (inside_iff h _).1 ((I _ _).2 ⟨rfl, rfl⟩).1
    have ja := (isExcentre_iff h _ _).1 ((A _ _).2 ⟨rfl, rfl⟩)
    have jb := (isExcentre_iff h.rot _ _).1 ((B _ _).2 ⟨rfl, rfl⟩)
    have jc := (isExcentre_iff h.rot.rot _ _).1 ((C _ _).2 ⟨rfl, rfl⟩)
    rw [S1] at jb; rw [S2] at jc
    generalize (_ / _ : ℂ) = p at i
    generalize (_ / _ : ℂ) = pa at ja
    generalize (_ / _ : ℂ) = pb at jb
    generalize (_ / _ : ℂ) = pc at jc
    have d1 : p ≠ pa := by rintro rfl; linarith [i.1, ja.1]
    have d2 : p ≠ pb := by rintro rfl; linarith [i.2.1, jb.1]
    have d3 : p ≠ pc := by rintro rfl; linarith [i.2.2, jc.1]
    have d4 : pa ≠ pb := by rintro rfl; linarith [ja.1, jb.2.2.1]
    have d5 : pa ≠ pc := by rintro rfl; linarith [ja.1, jc.2.1]
    have d6 : pb ≠ pc := by rintro rfl; linarith [jb.1, jc.2.2.1]
    rw [Set.ncard_insert_of_notMem (by simp [d1, d2, d3]),
      Set.ncard_insert_of_notMem (by simp [d4, d5]), Set.ncard_pair d6]

lemma IsIncentre.unique (h : Triangle a b c) {p q : ℂ} {r s : ℝ} (hp : IsIncentre a b c p r)
    (hq : IsIncentre a b c q s) : p = q ∧ r = s := by
  rw [incentre_iff h] at hp hq
  exact ⟨hp.1.trans hq.1.symm, hp.2.trans hq.2.symm⟩

lemma IsExcentre.unique (h : Triangle a b c) {p q : ℂ} {r s : ℝ} (hp : IsExcentre a b c p r)
    (hq : IsExcentre a b c q s) : p = q ∧ r = s := by
  rw [excentre_iff h] at hp hq
  exact ⟨hp.1.trans hq.1.symm, hp.2.trans hq.2.symm⟩

/-! ### The circumcircle -/

lemma IsCircumcircle.rot {o : ℂ} {R : ℝ} (h : IsCircumcircle a b c o R) :
    IsCircumcircle b c a o R := ⟨h.2.1, h.2.2, h.1⟩

lemma dist_sq (z w : ℂ) : dist z w ^ 2 = (z.re - w.re)^2 + (z.im - w.im)^2 := by
  rw [dist_eq, Complex.sq_norm, normSq_apply]; simp; ring

lemma IsCircumcircle.unique (h : Triangle a b c) {o q : ℂ} {R s : ℝ}
    (ho : IsCircumcircle a b c o R) (hq : IsCircumcircle a b c q s) : o = q ∧ R = s := by
  have hS := triangle_iff.1 h
  obtain ⟨o1, o2, o3⟩ := ho
  obtain ⟨q1, q2, q3⟩ := hq
  have A := dist_sq a o; have B := dist_sq b o; have C := dist_sq c o
  have A' := dist_sq a q; have B' := dist_sq b q; have C' := dist_sq c q
  rw [o1] at A; rw [o2] at B; rw [o3] at C; rw [q1] at A'; rw [q2] at B'; rw [q3] at C'
  have : o = q := by
    apply Complex.ext
    · apply mul_left_cancel₀ hS
      simp only [det, sub_re, sub_im]
      linear_combination (c.im-a.im)/2*((B-A)-(B'-A')) - (b.im-a.im)/2*((C-A)-(C'-A'))
    · apply mul_left_cancel₀ hS
      simp only [det, sub_re, sub_im]
      linear_combination -(c.re-a.re)/2*((B-A)-(B'-A')) + (b.re-a.re)/2*((C-A)-(C'-A'))
  exact ⟨this, by rw [← o1, ← q1, this]⟩

/-- The circumcircle exists. -/
lemma exists_circumcircle (h : Triangle a b c) : ∃ o R, IsCircumcircle a b c o R ∧ 0 < R := by
  have hS := triangle_iff.1 h
  set S := det a b c with hSd
  set x := b - a
  set y := c - a
  set o : ℂ := a + ⟨((x.re^2+x.im^2)*y.im - (y.re^2+y.im^2)*x.im)/(2*S),
    ((y.re^2+y.im^2)*x.re - (x.re^2+x.im^2)*y.re)/(2*S)⟩ with ho
  have hd : S = x.re*y.im - x.im*y.re := by rw [hSd]; rfl
  have key : ∀ z : ℂ, 2*((z.re)*(o-a).re + (z.im)*(o-a).im) = z.re^2+z.im^2 →
      dist (a+z) o = dist a o := by
    intro z hz
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq, dist_sq]
    simp only [add_re, add_im, sub_re, sub_im] at *
    linear_combination -hz
  have hb := key x (by
    simp only [ho, add_sub_cancel_left]; field_simp; rw [hd]; ring)
  have hc := key y (by
    simp only [ho, add_sub_cancel_left]; field_simp; rw [hd]; ring)
  rw [show a + x = b by simp [x]] at hb
  rw [show a + y = c by simp [y]] at hc
  refine ⟨o, dist a o, ⟨rfl, hb, hc⟩, lt_of_le_of_ne dist_nonneg fun h0 => h.ne ?_⟩
  rw [← h0] at hb
  rw [dist_eq_zero.1 h0.symm, dist_eq_zero.1 hb]

lemma IsCircumcircle.pos (h : Triangle a b c) {o : ℂ} {R : ℝ} (ho : IsCircumcircle a b c o R) :
    0 < R := by
  obtain ⟨q, s, hq, hs⟩ := exists_circumcircle h
  rwa [(ho.unique h hq).2]

/-! ### Similarities -/

variable {k : ℂ} (m : ℂ)

lemma det_sim (k m x y z : ℂ) :
    det (k * x + m) (k * y + m) (k * z + m) = ‖k‖ ^ 2 * det x y z := by
  rw [Complex.sq_norm, normSq_apply]; simp [det]; ring

lemma dist_sim (k m x y : ℂ) : dist (k * x + m) (k * y + m) = ‖k‖ * dist x y := by
  rw [dist_eq, dist_eq, ← norm_mul]; congr 1; ring

lemma Triangle.sim (hk : k ≠ 0) (h : Triangle a b c) :
    Triangle (k * a + m) (k * b + m) (k * c + m) := by
  rw [triangle_iff, det_sim]
  exact mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.2 hk)) (triangle_iff.1 h)

lemma IsCircumcircle.sim {o : ℂ} {R : ℝ} (h : IsCircumcircle a b c o R) :
    IsCircumcircle (k * a + m) (k * b + m) (k * c + m) (k * o + m) (‖k‖ * R) := by
  simp only [IsCircumcircle, dist_sim, h.1, h.2.1, h.2.2, and_self]

lemma lineDist_sim (hk : k ≠ 0) {x y : ℂ} (h : x ≠ y) (z : ℂ) :
    lineDist (k * z + m) (k * x + m) (k * y + m) = ‖k‖ * lineDist z x y := by
  have hn : 0 < ‖k‖ := norm_pos_iff.2 hk
  have h' : k * x + m ≠ k * y + m := fun e => h (mul_left_cancel₀ hk (add_right_cancel e))
  have := dist_pos.2 h
  rw [lineDist_eq h', lineDist_eq h, det_sim, dist_sim, abs_mul, abs_of_pos (by positivity)]
  field_simp

lemma Equidistant.sim (hk : k ≠ 0) (h : Triangle a b c) {p : ℂ} {r : ℝ}
    (e : Equidistant a b c p r) :
    Equidistant (k * a + m) (k * b + m) (k * c + m) (k * p + m) (‖k‖ * r) := by
  obtain ⟨e1, e2, e3⟩ := e
  exact ⟨by rw [lineDist_sim m hk h.rot.ne, e1], by rw [lineDist_sim m hk h.rot.rot.ne, e2],
    by rw [lineDist_sim m hk h.ne, e3]⟩

lemma IsIncentre.sim (hk : k ≠ 0) (h : Triangle a b c) {p : ℂ} {r : ℝ}
    (i : IsIncentre a b c p r) :
    IsIncentre (k * a + m) (k * b + m) (k * c + m) (k * p + m) (‖k‖ * r) := by
  obtain ⟨⟨x, y, z, hx, hy, hz, hs, hp⟩, e⟩ := i
  refine ⟨⟨x, y, z, hx, hy, hz, hs, ?_⟩, e.sim m hk h⟩
  have hs' : (x + y + z : ℂ) = 1 := by exact_mod_cast hs
  rw [hp]; linear_combination (-m) * hs'

lemma IsExcentre.sim (hk : k ≠ 0) (h : Triangle a b c) {p : ℂ} {r : ℝ}
    (i : IsExcentre a b c p r) :
    IsExcentre (k * a + m) (k * b + m) (k * c + m) (k * p + m) (‖k‖ * r) := by
  have hn : 0 < ‖k‖ := norm_pos_iff.2 hk
  rw [isExcentre_iff h] at i
  rw [isExcentre_iff (h.sim m hk)]
  obtain ⟨i1, i2, i3, e⟩ := i
  have q : ∀ u v : ℝ, ‖k‖ ^ 2 * u * (‖k‖ ^ 2 * v) = ‖k‖ ^ 4 * (u * v) := by intros; ring
  simp only [det_sim, q]
  exact ⟨mul_neg_of_pos_of_neg (by positivity) i1, by positivity, by positivity, e.sim m hk h⟩

lemma Equilateral.sim (hk : k ≠ 0) : Equilateral (k * a + m) (k * b + m) (k * c + m) ↔
    Equilateral a b c := by
  have hn : ‖k‖ ≠ 0 := norm_ne_zero_iff.2 hk
  simp only [Equilateral, dist_sim, mul_right_inj' hn]

/-- The change of scale that carries the circumcircle to the unit circle. -/
lemma normalise (h : Triangle a b c) {o : ℂ} {R : ℝ} (ho : IsCircumcircle a b c o R) :
    ∃ k m : ℂ, k ≠ 0 ∧ ‖k‖ = 1 / R ∧ k * o + m = 0 ∧
      ‖k * a + m‖ = 1 ∧ ‖k * b + m‖ = 1 ∧ ‖k * c + m‖ = 1 := by
  have hR := ho.pos h
  have hk : ‖((1 / R : ℝ) : ℂ)‖ = 1 / R := by
    rw [norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have H := ho.sim (k := ((1 / R : ℝ) : ℂ)) (-(((1 / R : ℝ) : ℂ) * o))
  rw [hk, one_div_mul_cancel hR.ne', add_neg_cancel] at H
  obtain ⟨h1, h2, h3⟩ := H
  rw [dist_zero_right] at h1 h2 h3
  refine ⟨_, _, ?_, hk, add_neg_cancel _, h1, h2, h3⟩
  rw [← norm_ne_zero_iff, hk]; positivity

end Arche.Lessons.Triangles.Centres
