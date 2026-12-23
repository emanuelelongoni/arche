import Arche.Lessons.Triangles.EulerDistance
import Arche.Lessons.PlaneGeometry.EulerLine

/-! `geo.triangles.feuerbach.proof`: a square appears. -/

noncomputable section
namespace Arche.Lessons.Triangles.Feuerbach
open Complex Centres SquareRoots EulerDistance

/-- The nine-point circle: the circle through the midpoints of the sides. -/
def IsNinePoint (a b c n : ℂ) (ρ : ℝ) : Prop :=
  IsCircumcircle ((b + c)/2) ((c + a)/2) ((a + b)/2) n ρ

/-- Two circles touch from outside: one common point, and no point of one inside the other. -/
def TouchOutside (n : ℂ) (ρ : ℝ) (i : ℂ) (r : ℝ) : Prop :=
  (∃! x, x ∈ Metric.sphere n ρ ∩ Metric.sphere i r) ∧
    Disjoint (Metric.closedBall n ρ) (Metric.ball i r) ∧
    Disjoint (Metric.ball n ρ) (Metric.closedBall i r)

/-- The circle about `i` lies inside the circle about `n` and touches it: one common point, and
every other point of the disc about `i` is in the open disc about `n`. -/
def TouchInside (n : ℂ) (ρ : ℝ) (i : ℂ) (r : ℝ) : Prop :=
  ∃ x, Metric.sphere n ρ ∩ Metric.sphere i r = {x} ∧
    Metric.closedBall i r \ {x} ⊆ Metric.ball n ρ

variable {a b c o n i : ℂ} {R r ρ : ℝ}

/-- The midpoints of the sides are the vertices of a triangle. -/
lemma mid_triangle (T : Triangle a b c) :
    Triangle ((b + c)/2) ((c + a)/2) ((a + b)/2) := by
  rw [triangle_iff] at *
  have : det ((b + c)/2) ((c + a)/2) ((a + b)/2) = det a b c / 4 := by
    simp [det]; ring
  rw [this]; exact div_ne_zero T (by norm_num)

/-- The nine-point circle of a triangle on the unit circle has the centre `(a+b+c)/2` and the
radius `1/2`, by `geo.plane.euler-line`. -/
lemma nine_unit (T : Triangle a b c) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    IsNinePoint a b c ((a + b + c)/2) (1/2) := by
  have N : ∀ {z : ℂ}, ‖z‖ = 1 → PlaneGeometry.EulerLine.dot (z.re, z.im) (z.re, z.im) = 1^2 := by
    intro z hz
    have := Complex.sq_norm z
    rw [hz, normSq_apply] at this
    simp only [PlaneGeometry.EulerLine.dot]; linarith
  have E := PlaneGeometry.EulerLine.euler (a.re, a.im) (b.re, b.im) (c.re, c.im) 1 zero_le_one
    (N ha) (N hb) (N hc) (by
      have := triangle_iff.1 T
      simpa [PlaneGeometry.EulerLine.det, det] using this)
  obtain ⟨-, -, -, -, ⟨m1, -⟩, ⟨m2, -⟩, m3, -⟩ := E
  have D : ∀ x y : ℂ, PlaneGeometry.EulerLine.circle
      ((1/2 : ℝ) • ((a.re, a.im) + (b.re, b.im) + (c.re, c.im))) (1/2)
      (PlaneGeometry.EulerLine.mid (x.re, x.im) (y.re, y.im)) →
      dist ((x + y)/2) ((a + b + c)/2) = 1/2 := by
    intro x y h
    rw [← sq_eq_sq₀ dist_nonneg (by norm_num), dist_sq]
    simp [PlaneGeometry.EulerLine.circle, PlaneGeometry.EulerLine.mid,
      PlaneGeometry.EulerLine.dot] at h ⊢
    linear_combination h
  exact ⟨D _ _ m1, D _ _ m2, D _ _ m3⟩

/-- Steps 1 and 2 in the first scale: the nine-point circle has the radius `R/2`, and its centre
has the distances `R/2 - r` and `R/2 + r_A` from the incentre and the excentre. -/
lemma distances (T : Triangle a b c) (C : IsCircumcircle a b c o R) (M : IsNinePoint a b c n ρ)
    {ia ib ic : ℂ} {ra rb rc : ℝ}
    (hi : IsIncentre a b c i r) (ha : IsExcentre a b c ia ra) (hb : IsExcentre b c a ib rb)
    (hc : IsExcentre c a b ic rc) :
    ρ = R/2 ∧ dist n i = R/2 - r ∧ dist n ia = R/2 + ra ∧ dist n ib = R/2 + rb ∧
      dist n ic = R/2 + rc := by
  have hR := C.pos T
  obtain ⟨k, m, hk, hkR, ho, h1, h2, h3⟩ := normalise T C
  have T' := T.sim m hk
  obtain ⟨-, -, -, H⟩ := square_roots _ _ _ h1 h2 h3 T'.ne T'.rot.ne T'.rot.rot.ne
  obtain ⟨u, v, w, ea, eb, ec, ⟨fi, fa, fb, fc⟩, ⟨g1, g2⟩, ⟨g3, g4⟩, ⟨g5, g6⟩, g7, g8⟩ :=
    H _ _ _ _ _ _ _ _ (hi.sim m hk T) (ha.sim m hk T) (hb.sim m hk T.rot) (hc.sim m hk T.rot.rot)
  -- the centre of the nine-point circle
  have M' : IsNinePoint (k*a+m) (k*b+m) (k*c+m) (k*n+m) (‖k‖ * ρ) := by
    have := IsCircumcircle.sim (k := k) m M
    unfold IsNinePoint
    convert this using 1 <;> ring
  obtain ⟨en, eρ⟩ := IsCircumcircle.unique (mid_triangle T') M' (nine_unit T' h1 h2 h3)
  have en' : k*n+m = (u^2+v^2+w^2)/2 := by rw [en, ea, eb, ec]
  -- the common computation: `n - j = t²/2`
  have key : ∀ (j t : ℂ) (s : ℝ), (k*n+m) - (k*j+m) = t^2/2 → ‖k*j+m‖ = ‖t‖ →
      ‖k*j+m‖^2 = 1 + 2*(‖k‖*s) → dist n j = R/2 + s := by
    intro j t s h4 h5 h6
    have e := dist_sim k m n j
    rw [dist_eq, h4, norm_div, norm_pow, ← h5, h6, hkR] at e
    norm_num at e
    field_simp at e
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hkR] at eρ; field_simp at eρ; linarith
  · have := key i (u+v+w) (-r) (by rw [en', fi]; ring) g1 (by rw [g2]; ring)
    rw [this]; ring
  · exact key ia (-u+v+w) ra (by rw [en', fa]; ring) g3 g4
  · exact key ib (u-v+w) rb (by rw [en', fb]; ring) g5 g6
  · exact key ic (u+v-w) rc (by rw [en', fc]; ring) g7 g8

/-- If the distance `s` of the centres is `ρ - t`, a common point of the circles with the radii
`ρ` and `|t|` can only be the point `n + (ρ/s)(i - n)`. -/
lemma common {s t : ℝ} (hs : 0 < s) (hd : dist n i = s) (e : s = ρ - t) (x : ℂ) :
    dist x n = ρ ∧ dist x i ^ 2 = t ^ 2 ↔ 0 ≤ ρ ∧ x = n + (ρ/s : ℝ) * (i - n) := by
  have D := dist_sq n i; rw [hd] at D
  constructor
  · rintro ⟨h1, h2⟩
    have A := dist_sq x n; rw [h1] at A
    have B := dist_sq x i; rw [h2] at B
    refine ⟨h1 ▸ dist_nonneg, ?_⟩
    have q : (s*(x.re-n.re) - ρ*(i.re-n.re))^2 + (s*(x.im-n.im) - ρ*(i.im-n.im))^2 = 0 := by
      have p : 2*((x.re-n.re)*(i.re-n.re) + (x.im-n.im)*(i.im-n.im)) = 2*ρ*s := by
        have : t = ρ - s := by linarith
        rw [this] at B
        linear_combination -D - A + B
      linear_combination (-s^2) * A - ρ^2 * D - s*ρ*p
    have q1 : s*(x.re-n.re) - ρ*(i.re-n.re) = 0 := by nlinarith [sq_nonneg (s*(x.im-n.im) - ρ*(i.im-n.im)), sq_nonneg (s*(x.re-n.re) - ρ*(i.re-n.re))]
    have q2 : s*(x.im-n.im) - ρ*(i.im-n.im) = 0 := by nlinarith [sq_nonneg (s*(x.im-n.im) - ρ*(i.im-n.im)), sq_nonneg (s*(x.re-n.re) - ρ*(i.re-n.re))]
    apply Complex.ext
    · simp only [add_re, re_ofReal_mul, sub_re]; field_simp; linarith
    · simp only [add_im, im_ofReal_mul, sub_im]; field_simp; linarith
  · rintro ⟨h0, rfl⟩
    have f1 : dist (n + (ρ/s : ℝ) * (i - n)) n = ρ := by
      rw [dist_eq, add_sub_cancel_left, norm_mul, norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), ← dist_eq, dist_comm, hd]
      field_simp
    refine ⟨f1, ?_⟩
    have : (n + (ρ/s : ℝ) * (i - n)) - i = (((ρ - s)/s : ℝ) : ℂ) * (i - n) := by
      have : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
      push_cast; field_simp; ring
    rw [dist_eq, this, norm_mul, norm_real, Real.norm_eq_abs, ← dist_eq, dist_comm, hd, mul_pow,
      sq_abs]
    field_simp; rw [e]; ring

/-- Step 3 (b): the distance of the centres is the sum of the radii. -/
lemma outside (hρ : 0 < ρ) (hr : 0 < r) (hd : dist n i = ρ + r) : TouchOutside n ρ i r := by
  have k := common (n := n) (i := i) (ρ := ρ) (t := -r) (by linarith) hd (by ring)
  have k' : ∀ x, x ∈ Metric.sphere n ρ ∩ Metric.sphere i r ↔
      x = n + (ρ/(ρ+r) : ℝ) * (i - n) := by
    intro x
    rw [Set.mem_inter_iff, Metric.mem_sphere, Metric.mem_sphere,
      ← sq_eq_sq₀ (a := dist x i) dist_nonneg hr.le, ← neg_sq r, k, and_iff_right hρ.le]
  refine ⟨⟨_, (k' _).2 rfl, fun y hy => (k' _).1 hy⟩, ?_, ?_⟩
  · exact Metric.closedBall_disjoint_ball hd.ge
  · exact Metric.ball_disjoint_closedBall hd.ge

/-- Step 3 (a): the distance of the centres is the difference of the radii, and is not zero. -/
lemma inside (hr : 0 < r) (hrρ : r < ρ) (hd : dist n i = ρ - r) : TouchInside n ρ i r := by
  have k := common (n := n) (i := i) (ρ := ρ) (t := r) (by linarith) hd rfl
  have k' : ∀ x, x ∈ Metric.sphere n ρ ∩ Metric.sphere i r ↔
      x = n + (ρ/(ρ-r) : ℝ) * (i - n) := by
    intro x
    rw [Set.mem_inter_iff, Metric.mem_sphere, Metric.mem_sphere,
      ← sq_eq_sq₀ (a := dist x i) dist_nonneg hr.le, k, and_iff_right (by linarith)]
  refine ⟨_, Set.ext k', ?_⟩
  rintro x ⟨hx, hne⟩
  rw [Metric.mem_closedBall] at hx
  rw [Metric.mem_ball]
  have tri := dist_triangle x i n
  rw [dist_comm i n, hd] at tri
  refine lt_of_le_of_ne (by linarith) fun h => hne ((k' x).1 ⟨h, ?_⟩)
  rw [Metric.mem_sphere]; linarith

/-- `geo.triangles.feuerbach.proof`, for every triangle. -/
theorem feuerbach (a b c o n i ia ib ic : ℂ) (R ρ r ra rb rc : ℝ) (T : Triangle a b c)
    (C : IsCircumcircle a b c o R) (M : IsNinePoint a b c n ρ)
    (hi : IsIncentre a b c i r) (ha : IsExcentre a b c ia ra) (hb : IsExcentre b c a ib rb)
    (hc : IsExcentre c a b ic rc) :
    ρ = R/2 ∧
    (dist n i = R/2 - r ∧ (¬ Equilateral a b c → r < R/2 ∧ TouchInside n (R/2) i r) ∧
      (Equilateral a b c ↔ Metric.sphere i r = Metric.sphere n (R/2))) ∧
    (dist n ia = R/2 + ra ∧ TouchOutside n (R/2) ia ra) ∧
    (dist n ib = R/2 + rb ∧ TouchOutside n (R/2) ib rb) ∧
    (dist n ic = R/2 + rc ∧ TouchOutside n (R/2) ic rc) := by
  have hR := C.pos T
  obtain ⟨e0, e1, e2, e3, e4⟩ := distances T C M hi ha hb hc
  obtain ⟨_, _, _, _, r', ra', rb', rc', u1, u2, u3, u4, ⟨p1, p2, p3, p4⟩, -⟩ := four_centres T
  rw [← ((u1 _ _).1 hi).2] at p1
  rw [← ((u2 _ _).1 ha).2] at p2
  rw [← ((u3 _ _).1 hb).2] at p3
  rw [← ((u4 _ _).1 hc).2] at p4
  obtain ⟨-, -, le, eq⟩ := euler_distance a b c o i ia R r ra T C hi ha
  have main : ¬ Equilateral a b c → r < R/2 ∧ TouchInside n (R/2) i r := by
    intro h
    have : r < R/2 := by
      rcases le.lt_or_eq with g | g
      · linarith
      · exact absurd (eq.1 g.symm) h
    exact ⟨this, inside p1 this e1⟩
  refine ⟨e0, ⟨e1, main, ?_, ?_⟩, ⟨e2, outside (by linarith) p2 e2⟩,
    ⟨e3, outside (by linarith) p3 e3⟩, ⟨e4, outside (by linarith) p4 e4⟩⟩
  · intro h
    have g := eq.2 h
    have : n = i := dist_eq_zero.1 (by rw [e1]; linarith)
    rw [this, show R/2 = r by linarith]
  · -- the circles are different when the triangle is not equilateral
    intro h
    by_contra hE
    obtain ⟨-, x, hx, -⟩ := main hE
    rw [h, Set.inter_self] at hx
    have m1 : n + (R/2 : ℝ) ∈ ({x} : Set ℂ) := by
      rw [← hx, Metric.mem_sphere, dist_eq, add_sub_cancel_left, norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
    have m2 : n - (R/2 : ℝ) ∈ ({x} : Set ℂ) := by
      rw [← hx, Metric.mem_sphere, dist_eq, sub_sub_cancel_left, norm_neg, norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
    have : ((R : ℝ) : ℂ) = 0 := by
      rw [Set.mem_singleton_iff] at m1 m2
      push_cast at m1 m2
      linear_combination m1 - m2
    exact hR.ne' (by exact_mod_cast this)

end Arche.Lessons.Triangles.Feuerbach
