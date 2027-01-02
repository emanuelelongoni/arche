import Arche.Lessons.Next.N10Shapes.Shared
import Arche.Lessons.Next.N10Shapes.Feet

/-!
# Which two radii belong to a triangle

The proof of `geo.shapes.radii`. The midpoints of the arcs come from the certified `geo.shapes.arcs`,
and the length of a chord from the certified `geo.shapes.chords`.
-/

noncomputable section
namespace Arche.Lessons.Next.N10Shapes.Radii
open Complex ComplexConjugate Triangles.Centres Circles Shared
open scoped EuclideanGeometry

variable {a b c o i j m p : ℂ} {R r s : ℝ}

lemma dist_line (a m : ℂ) (t : ℝ) : dist a (a + t * (m - a)) = |t| * dist a m := by
  rw [dist_comm a, dist_eq, add_sub_cancel_left, norm_mul, norm_real, Real.norm_eq_abs, ← dist_eq,
    dist_comm m]

lemma line_dist (a m : ℂ) (t : ℝ) : dist (a + t * (m - a)) m = |1 - t| * dist a m := by
  rw [dist_eq, show a + t * (m - a) - m = ((1 - t : ℝ) : ℂ) * (a - m) by push_cast; ring, norm_mul,
    norm_real, Real.norm_eq_abs, ← dist_eq]

/-- Step 1, without the absolute value: `n` is the midpoint of the chord `a m`, `h = |an|`, and `x`
is the signed distance of `p` from `n`. -/
lemma cut (ha : dist a o = R) (hm : dist m o = R) (t : ℝ) :
    ∃ h x : ℝ, h = dist a m / 2 ∧ x = (t - 1 / 2) * dist a m ∧
      dist o ((a + m) / 2) ^ 2 = R ^ 2 - h ^ 2 ∧
      dist o (a + t * (m - a)) ^ 2 = R ^ 2 - h ^ 2 + x ^ 2 := by
  have e1 := dist_sq a o
  have e2 := dist_sq m o
  have e3 := dist_sq a m
  rw [ha] at e1
  rw [hm] at e2
  -- `o n` is perpendicular to the chord
  have p : (o.re - (a.re + m.re) / 2) * (m.re - a.re) + (o.im - (a.im + m.im) / 2) * (m.im - a.im)
      = 0 := by linear_combination (e2 - e1) / 2
  have n : dist o ((a + m) / 2) ^ 2 = R ^ 2 - (dist a m / 2) ^ 2 := by
    rw [dist_sq, div_pow, e3]; simp; linear_combination -(e1 + e2) / 2
  refine ⟨_, _, rfl, rfl, n, ?_⟩
  rw [← n, dist_sq, dist_sq, mul_pow, e3]
  simp
  linear_combination (1 - 2 * t) * p

/-- Step 1. The product of the two pieces of a chord. -/
lemma pieces (ha : dist a o = R) (hm : dist m o = R) (hp : p ∈ line a m) :
    dist a p * dist p m = |R ^ 2 - dist o p ^ 2| := by
  obtain ⟨t, rfl⟩ := hp
  obtain ⟨h, x, h1, h2, -, h3⟩ := cut ha hm t
  -- the two pieces are `|h + x|` and `|h - x|`
  have e1 : dist a (a + t * (m - a)) = |h + x| := by
    rw [dist_line, h1, h2, ← abs_of_nonneg (dist_nonneg (x := a) (y := m)), ← abs_mul,
      abs_of_nonneg (dist_nonneg (x := a) (y := m))]
    congr 1; ring
  have e2 : dist (a + t * (m - a)) m = |h - x| := by
    rw [line_dist, h1, h2, ← abs_of_nonneg (dist_nonneg (x := a) (y := m)), ← abs_mul,
      abs_of_nonneg (dist_nonneg (x := a) (y := m))]
    congr 1; ring
  rw [e1, e2, ← abs_mul, h3]; congr 1; ring

/-- A point of the line `a m` that is inside the circle is between `a` and `m`. -/
lemma between (ha : dist a o = R) (hm : dist m o = R) {t : ℝ}
    (hp : dist (a + t * (m - a)) o < R) : 0 < t ∧ t < 1 := by
  obtain ⟨h, x, h1, h2, -, h3⟩ := cut ha hm t
  rw [dist_comm] at hp
  have h4 := pow_lt_pow_left₀ hp dist_nonneg two_ne_zero
  rw [h3, h1, h2] at h4
  have h5 : 0 < (t * (1 - t)) * dist a m ^ 2 := by nlinarith
  have h6 := pos_of_mul_pos_left h5 (sq_nonneg _)
  constructor <;> by_contra hc <;> nlinarith

/-- The second point of a line through `a` on the circle is determined. -/
lemma second_unique {m' : ℂ} (ha : dist a o = R) (hm : dist m o = R) (hm' : dist m' o = R)
    (h2 : m' ≠ a) (hi : i ≠ a) (l1 : i ∈ line a m) (l2 : i ∈ line a m') : m' = m := by
  obtain ⟨t, ht⟩ := l1
  obtain ⟨t', ht'⟩ := l2
  have t0 : t' ≠ 0 := by rintro rfl; exact hi (by simpa using ht')
  have k : m' = a + ((t / t' : ℝ) : ℂ) * (m - a) := by
    have : (t' : ℂ) ≠ 0 := by exact_mod_cast t0
    push_cast; field_simp; linear_combination ht - ht'
  have e := pieces ha hm (p := m') ⟨_, k⟩
  rw [dist_comm o, hm', sub_self, abs_zero] at e
  rcases mul_eq_zero.1 e with e | e
  · exact absurd (dist_eq_zero.1 e).symm h2
  · exact dist_eq_zero.1 e

/-- The angles on the two sides of the bisector are half of the angle at `a`. -/
lemma half_angle (h : Bisects a b c m) (hm : m ≠ a) (hbc : b ≠ c) : ∠ b a m = ∠ b a c / 2 := by
  obtain ⟨⟨s, t, hs, ht, e⟩, h2⟩ := h
  have hst : (0 : ℝ) < s + t := by positivity
  have hst' : ((s + t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hst.ne'
  -- the ray meets the side `b c` in the point `x`
  have hx : Sbtw ℝ b (AffineMap.lineMap b c (t / (s + t))) c := by
    rw [sbtw_lineMap_iff]
    exact ⟨hbc, by positivity, by rw [div_lt_one hst]; linarith⟩
  have ray : SameRay ℝ (AffineMap.lineMap b c (t / (s + t)) -ᵥ a) (m -ᵥ a) := by
    have : m -ᵥ a = (s + t) • (AffineMap.lineMap b c (t / (s + t)) -ᵥ a) := by
      rw [vsub_eq_sub, vsub_eq_sub, e, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, real_smul,
        real_smul]
      push_cast at hst' ⊢
      field_simp; ring
    rw [this]
    exact SameRay.sameRay_pos_smul_right _ hst
  have := EuclideanGeometry.angle_add_angle_eq_of_sbtw_of_sameRay hx ray hm
  rw [← h2] at this; linarith

/-- The foot of the perpendicular from a point `p` of the ray from `a` through `m` to `a b`: the
distance is `|a p|` times the sine of the angle. -/
lemma foot_sine (hab : a ≠ b) {t : ℝ} (ht : 0 < t) (hp : p = a + t * (m - a)) :
    lineDist p a b = dist a p * Real.sin (∠ b a m) := by
  have A : ∠ b a p = ∠ b a m := by
    rw [EuclideanGeometry.angle, EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, vsub_eq_sub, hp,
      add_sub_cancel_left, ← real_smul, InnerProductGeometry.angle_smul_right_of_pos _ _ ht]
  have k := Feet.area_sine b a p
  have e : |det b a p| = |det a b p| := by
    rw [← abs_neg]; congr 1; simp [det]; ring
  rw [A, e, dist_comm b a] at k
  rw [lineDist_eq hab, ← k, div_eq_iff (dist_pos.2 hab).ne']; ring

/-- The chord `b m` is seen from `a` under the half angle, by `geo.shapes.chords`. -/
lemma half_chord (C : IsCircumcircle a b c o R) (hm : dist m o = R) (hab : a ≠ b) (hbm : b ≠ m)
    (hma : m ≠ a) : dist b m = 2 * R * Real.sin (∠ b a m) :=
  have K : IsCircumcircle a b m o R := ⟨C.1, C.2.1, hm⟩
  (chords.2.2 a b m o R (Coins.triangle_of_circle K hab hbm hma) K).1

/-- Part (a), steps 2 and 3. -/
lemma products (T : Triangle a b c) (C : IsCircumcircle a b c o R) (hi : IsIncentre a b c i r)
    (hj : IsExcentre a b c j s) :
    (∃! m, i ∈ line a m ∧ m ≠ a ∧ dist m o = R) ∧
    ∀ m, i ∈ line a m → m ≠ a → dist m o = R →
      (dist a i * dist i m = R ^ 2 - dist o i ^ 2 ∧ R ^ 2 - dist o i ^ 2 = 2 * R * r) ∧
      (dist a j * dist j m = dist o j ^ 2 - R ^ 2 ∧ dist o j ^ 2 - R ^ 2 = 2 * R * s) := by
  obtain ⟨jb, sb, hb⟩ := exists_excentre T.rot
  obtain ⟨jc, sc, hc⟩ := exists_excentre T.rot.rot
  obtain ⟨m, -, -, M, -, -, -, -, -, inside⟩ := arc_mids T C hi hj hb hc
  have hR := C.pos T
  have hia : i ≠ a := by rintro rfl; exact inside.ne C.1
  have hma : m ≠ a := by
    rintro rfl
    obtain ⟨t, ht⟩ := M.mem
    exact hia (by rw [ht]; ring)
  have uniq : ∀ m', i ∈ line a m' → m' ≠ a → dist m' o = R → m' = m := fun m' l n h =>
    second_unique C.1 M.on_circle h n hia M.mem l
  refine ⟨⟨m, ⟨M.mem, hma, M.on_circle⟩, fun m' h => uniq m' h.1 h.2.1 h.2.2⟩, ?_⟩
  intro m' l n h
  obtain rfl := uniq m' l n h
  have hbm : b ≠ m' := by
    rintro rfl
    have := M.left
    rw [dist_self, eq_comm, dist_eq_zero] at this
    exact inside.ne (this ▸ M.on_circle)
  -- `|IM| = |BM| = 2R sin (α/2)`
  have A := half_angle M.bisects hma T.rot.ne
  have chord : dist i m' = 2 * R * Real.sin (∠ b a c / 2) := by
    rw [← M.left, half_chord C h T.ne hbm hma, A]
  obtain ⟨t, ht⟩ := M.mem
  obtain ⟨t0, t1⟩ := between C.1 h (t := t) (by rw [← ht]; exact inside)
  -- Step 2
  have s2 : dist a i * dist i m' = R ^ 2 - dist o i ^ 2 := by
    rw [pieces C.1 h M.mem, abs_of_pos]
    rw [dist_comm o]
    linarith [pow_lt_pow_left₀ inside dist_nonneg two_ne_zero]
  have r1 : r = dist a i * Real.sin (∠ b a c / 2) := by
    rw [← A, ← foot_sine T.ne t0 ht]; exact hi.2.2.2.symm
  -- Step 3: `M` is the midpoint of `I` and `J`, and `J` is beyond `M`
  have hj' : j = a + ((2 - t : ℝ) : ℂ) * (m' - a) := by
    have := M.mid; push_cast; linear_combination -2 * this - ht
  have jm : dist j m' = dist i m' := by
    rw [ht, hj', line_dist, line_dist, ← abs_neg]; congr 2; ring
  have outside : R ^ 2 < dist o j ^ 2 := by
    obtain ⟨h', x, h1, h2, -, h3⟩ := cut C.1 h (2 - t)
    rw [hj', h3, h1, h2]
    have : 0 < dist a m' ^ 2 := pow_pos (dist_pos.2 n.symm) 2
    nlinarith [mul_pos (mul_pos (sub_pos.2 t1) (show 0 < 2 - t by linarith)) this]
  have s3 : dist a j * dist j m' = dist o j ^ 2 - R ^ 2 := by
    rw [pieces C.1 h ⟨_, hj'⟩, abs_of_neg (by linarith)]; ring
  have r2 : s = dist a j * Real.sin (∠ b a c / 2) := by
    rw [← A, ← foot_sine T.ne (show 0 < 2 - t by linarith) hj']; exact hj.2.2.2.2.2.symm
  refine ⟨⟨s2, ?_⟩, s3, ?_⟩
  · rw [← s2, chord, r1]; ring
  · rw [← s3, jm, chord, r2]; ring

/-- Step 4. -/
lemma necessary (T : Triangle a b c) (C : IsCircumcircle a b c o R) (hi : IsIncentre a b c i r) :
    2 * r ≤ R := by
  obtain ⟨j, s, hj⟩ := exists_excentre T
  obtain ⟨⟨m, ⟨h1, h2, h3⟩, -⟩, H⟩ := products T C hi hj
  have e := (H m h1 h2 h3).1.2
  have hR := C.pos T
  have : 0 ≤ R * (R - 2 * r) := by linarith [sq_nonneg (dist o i)]
  linarith [nonneg_of_mul_nonneg_right this hR]

/-- Step 5, for `d` and for `-d`. The corner is `(0, R)`, the base is at the height `-d - r`, and
the incentre is `(0, -d)`. -/
lemma sufficient {d x : ℝ} (hr : 0 < r) (hR : 0 < R) (hd : d ^ 2 = R ^ 2 - 2 * R * r)
    (hx : 0 < x) (hx2 : x ^ 2 = R ^ 2 - (d + r) ^ 2) :
    Triangle ⟨0, R⟩ ⟨x, -d - r⟩ ⟨-x, -d - r⟩ ∧
      IsCircumcircle ⟨0, R⟩ ⟨x, -d - r⟩ ⟨-x, -d - r⟩ 0 R ∧
      IsIncentre ⟨0, R⟩ ⟨x, -d - r⟩ ⟨-x, -d - r⟩ ⟨0, -d⟩ r := by
  have on : ∀ z : ℂ, z.re ^ 2 + z.im ^ 2 = R ^ 2 → dist z 0 = R := fun z hz => by
    refine (sq_eq_sq₀ dist_nonneg hR.le).1 ?_
    rw [dist_sq]; simpa using hz
  have dR : d < R := lt_of_pow_lt_pow_left₀ 2 hR.le (by rw [hd]; nlinarith [mul_pos hR hr])
  set A : ℂ := ⟨0, R⟩ with hA
  set B : ℂ := ⟨x, -d - r⟩ with hB
  set C : ℂ := ⟨-x, -d - r⟩ with hC
  have K : IsCircumcircle A B C 0 R :=
    ⟨on _ (by simp [hA]), on _ (by simp [hB]; linear_combination hx2),
      on _ (by simp [hC]; linear_combination hx2)⟩
  have T : Triangle A B C := by
    refine Coins.triangle_of_circle K ?_ ?_ ?_ <;> intro h <;> have := congrArg re h <;>
      simp [hA, hB, hC] at this <;> linarith
  refine ⟨T, K, ?_⟩
  obtain ⟨i, r', hi⟩ : ∃ i r', IsIncentre A B C i r' := ⟨_, _, (incentre_iff T _ _).2 ⟨rfl, rfl⟩⟩
  obtain ⟨ja, sa, ha⟩ := exists_excentre T
  obtain ⟨jb, sb, hb⟩ := exists_excentre T.rot
  obtain ⟨jc, sc, hc⟩ := exists_excentre T.rot.rot
  obtain ⟨m, -, -, M, -, -, -, -, -, inside⟩ := arc_mids T K hi ha hb hc
  obtain ⟨t, ht⟩ := M.mem
  -- the midpoint of the arc is `(0, -R)`, because `B` and `C` are mirror images
  have m1 := M.on_circle
  have re0 : m.re = 0 := by
    have e := congrArg (· ^ 2) (M.left.trans M.right.symm)
    simp only [dist_sq, hB, hC] at e
    have : x * m.re = 0 := by linear_combination -e / 4
    exact (mul_eq_zero.1 this).resolve_left hx.ne'
  have im0 : m.im = -R := by
    have e := dist_sq m 0
    rw [m1, re0] at e
    have : (m.im - R) * (m.im + R) = 0 := by simp at e; linear_combination -e
    rcases mul_eq_zero.1 this with h | h
    · exfalso
      have : m = A := Complex.ext (by simp [hA, re0]) (by simp [hA]; linarith)
      rw [this, sub_self, mul_zero, add_zero] at ht
      exact inside.ne (ht ▸ K.1)
    · linarith
  have hm : m = ⟨0, -R⟩ := Complex.ext re0 im0
  obtain ⟨t0, t1⟩ := between K.1 m1 (t := t) (by rw [← ht]; exact inside)
  -- `|BM|² = (R - d)²`
  have bm : dist B m ^ 2 = (R - d) ^ 2 := by
    rw [dist_sq, hm, hB]; simp only; linear_combination hx2 - hd
  -- the incentre is on the segment `A M`, at the distance `|BM|` from `M`
  have ire : i.re = 0 := by rw [ht, hm]; simp [hA]
  have iim : i.im = R - 2 * R * t := by rw [ht, hm]; simp [hA]; ring
  have im : (i.im + R) ^ 2 = (R - d) ^ 2 := by
    rw [← bm, M.left, dist_sq, hm, ire]; simp
  have pos : 0 < i.im + R := by rw [iim]; nlinarith
  have iJ : i = ⟨0, -d⟩ := by
    refine Complex.ext ire ?_
    have := (sq_eq_sq₀ pos.le (by linarith)).1 im
    simp only; linarith
  -- the distance of `J` from the line `B C` is `r`
  have hr' : r' = r := by
    rw [← hi.2.1, lineDist_eq T.rot.ne, iJ]
    have e1 : dist B C = 2 * x := by
      refine (sq_eq_sq₀ dist_nonneg (by positivity)).1 ?_
      rw [dist_sq, hB, hC]; simp only; ring
    have e2 : det B C ⟨0, -d⟩ = -(2 * x * r) := by simp [det, hB, hC]; ring
    rw [e1, e2, abs_neg, abs_of_pos (by positivity)]; field_simp
  rw [← iJ, ← hr']; exact hi

/-- Step 5: the line at the height `-d - r` meets the circle in two points. -/
lemma height {d : ℝ} (hr : 0 < r) (h : 2 * r ≤ R) (hd : d ^ 2 = R ^ 2 - 2 * R * r) :
    ∃ x, 0 < x ∧ x ^ 2 = R ^ 2 - (d + r) ^ 2 := by
  -- `(R - r)² > d²` and `R > r`, so `|d| < R - r`
  have h1 : |d| < R - r := abs_lt_of_sq_lt_sq (by rw [hd]; nlinarith [sq_pos_of_pos hr]) (by linarith)
  obtain ⟨h2, h3⟩ := abs_lt.1 h1
  have h4 : 0 < R ^ 2 - (d + r) ^ 2 := by
    rw [sq_sub_sq]; exact mul_pos (by linarith) (by linarith)
  exact ⟨√(R ^ 2 - (d + r) ^ 2), Real.sqrt_pos.2 h4, Real.sq_sqrt h4.le⟩

/-- `geo.shapes.radii.proof`. (a) The second point `m` of the line from `a` through the incentre `i`
on the circumcircle exists and is unique, and the two rows of equations hold for the incentre and for
the excentre `j` opposite `a`. (b) The pairs of radii. -/
theorem radii :
    (∀ (a b c o i j : ℂ) (R r s : ℝ), Triangle a b c → IsCircumcircle a b c o R →
      IsIncentre a b c i r → IsExcentre a b c j s →
      (∃! m, i ∈ line a m ∧ m ≠ a ∧ dist m o = R) ∧
      ∀ m, i ∈ line a m → m ≠ a → dist m o = R →
        (dist a i * dist i m = R ^ 2 - dist o i ^ 2 ∧ R ^ 2 - dist o i ^ 2 = 2 * R * r) ∧
        (dist a j * dist j m = dist o j ^ 2 - R ^ 2 ∧ dist o j ^ 2 - R ^ 2 = 2 * R * s)) ∧
    (∀ R r : ℝ, 0 < R → 0 < r →
      ((∃ a b c o i : ℂ, Triangle a b c ∧ IsCircumcircle a b c o R ∧ IsIncentre a b c i r) ↔
        2 * r ≤ R)) := by
  refine ⟨fun a b c o i j R r s T C hi hj => products T C hi hj, fun R r hR hr => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨a, b, c, o, i, T, C, hi⟩; exact necessary T C hi
  · have h0 : 0 ≤ R ^ 2 - 2 * R * r := by nlinarith
    have hd : √(R ^ 2 - 2 * R * r) ^ 2 = R ^ 2 - 2 * R * r := Real.sq_sqrt h0
    obtain ⟨x, hx, hx2⟩ := height hr h hd
    exact ⟨_, _, _, _, _, sufficient hr hR hd hx hx2⟩

/-- The remark of `geo.shapes.radii.proof`: the two triangles with `R = 8` and `r = 3`, and the ratios
`2 : 2 : 1` and `2 : 2 : 3` of their sides. -/
theorem eight_three :
    (IsCircumcircle ⟨0, 8⟩ ⟨√15, -7⟩ ⟨-√15, -7⟩ 0 8 ∧
      IsIncentre ⟨0, 8⟩ ⟨√15, -7⟩ ⟨-√15, -7⟩ ⟨0, -4⟩ 3 ∧
      dist (⟨0, 8⟩ : ℂ) ⟨√15, -7⟩ = 2 * (2 * √15) ∧ dist (⟨-√15, -7⟩ : ℂ) ⟨0, 8⟩ = 2 * (2 * √15) ∧
      dist (⟨√15, -7⟩ : ℂ) ⟨-√15, -7⟩ = 1 * (2 * √15)) ∧
    (IsCircumcircle ⟨0, 8⟩ ⟨3 * √7, 1⟩ ⟨-(3 * √7), 1⟩ 0 8 ∧
      IsIncentre ⟨0, 8⟩ ⟨3 * √7, 1⟩ ⟨-(3 * √7), 1⟩ ⟨0, 4⟩ 3 ∧
      dist (⟨0, 8⟩ : ℂ) ⟨3 * √7, 1⟩ = 2 * (2 * √7) ∧
      dist (⟨-(3 * √7), 1⟩ : ℂ) ⟨0, 8⟩ = 2 * (2 * √7) ∧
      dist (⟨3 * √7, 1⟩ : ℂ) ⟨-(3 * √7), 1⟩ = 3 * (2 * √7)) := by
  have h15 : √15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  have h7 : √7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have D : ∀ {z w : ℂ} {l : ℝ}, 0 ≤ l → (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 = l ^ 2 →
      dist z w = l := fun hl h => (sq_eq_sq₀ dist_nonneg hl).1 (by rw [dist_sq, h])
  have A := sufficient (R := 8) (r := 3) (d := 4) (x := √15) (by norm_num) (by norm_num)
    (by norm_num) (by positivity) (by rw [h15]; norm_num)
  have B := sufficient (R := 8) (r := 3) (d := -4) (x := 3 * √7) (by norm_num) (by norm_num)
    (by norm_num) (by positivity) (by rw [mul_pow, h7]; norm_num)
  norm_num at A B
  refine ⟨⟨A.2.1, A.2.2, ?_, ?_, ?_⟩, B.2.1, B.2.2, ?_, ?_, ?_⟩ <;>
    refine D (by positivity) ?_ <;> simp only
  · linear_combination -15 * h15
  · linear_combination -15 * h15
  · ring
  · linear_combination -7 * h7
  · linear_combination -7 * h7
  · ring

end Arche.Lessons.Next.N10Shapes.Radii
