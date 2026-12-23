import Arche.Lessons.Triangles.TriangleArea

noncomputable section
namespace Arche.Lessons.Triangles.ErdosMordell
open Complex ComplexConjugate
open Arche.Lessons.Triangles.Centres
  (line lineDist lineDist_eq det mem_line Triangle triangle_iff det_rot Equilateral)

/-- The inner product of the plane. -/
def dot (u v : ℂ) : ℝ := u.re * v.re + u.im * v.im

lemma dist_sq (x y : ℂ) : dist x y ^ 2 = dot (x - y) (x - y) := by
  rw [dist_eq, ← normSq_eq_norm_sq, normSq_apply, dot]

/-! ### Step 1. A distance and two heights -/

/-- The distances of `X = A + s(B-A) + t(C-A)` from the two sides at `A`. -/
lemma heights {A B C : ℂ} (tri : Triangle A B C) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist C A * lineDist (A + s * (B - A) + t * (C - A)) C A = s * |det A B C| ∧
    dist A B * lineDist (A + s * (B - A) + t * (C - A)) A B = t * |det A B C| := by
  have hb := dist_pos.mpr tri.rot.rot.ne
  have hc := dist_pos.mpr tri.ne
  rw [lineDist_eq tri.rot.rot.ne, lineDist_eq tri.ne, mul_div_cancel₀ _ hb.ne',
    mul_div_cancel₀ _ hc.ne']
  constructor
  · rw [show det C A (A + s * (B - A) + t * (C - A)) = s * det A B C by simp [det]; ring,
      abs_mul, abs_of_nonneg hs]
  · rw [show det A B (A + s * (B - A) + t * (C - A)) = t * det A B C by simp [det]; ring,
      abs_mul, abs_of_nonneg ht]

/-- Step 1. The component of `X - A` perpendicular to `BC`, times `|BC|`, is the sum of the two
products, and the other component is measured by the inner product with `C - B`. -/
lemma compare {A B C : ℂ} (tri : Triangle A B C) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    let X := A + s * (B - A) + t * (C - A)
    dist C A * lineDist X C A + dist A B * lineDist X A B ≤ dist B C * dist X A ∧
    (dist B C * dist X A = dist C A * lineDist X C A + dist A B * lineDist X A B ↔
      dot (X - A) (C - B) = 0) := by
  intro X
  obtain ⟨h1, h2⟩ := heights tri hs ht
  change _ * lineDist X C A = _ at h1
  change _ * lineDist X A B = _ at h2
  rw [h1, h2, ← add_mul]
  have pythagoras : (dist B C * dist X A)^2 =
      ((s + t) * |det A B C|)^2 + dot (X - A) (C - B)^2 := by
    rw [mul_pow, mul_pow, sq_abs, dist_sq, dist_sq]
    simp [X, dot, det]; ring
  have l : 0 ≤ dist B C * dist X A := by positivity
  have r : 0 ≤ (s + t) * |det A B C| := by positivity
  refine ⟨abs_le_of_sq_le_sq' (by rw [pythagoras]; nlinarith [sq_nonneg (dot (X - A) (C - B))]) l
    |>.2, fun e => ?_, fun e => ?_⟩
  · rw [e] at pythagoras
    exact pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
  · rw [e] at pythagoras
    exact (sq_eq_sq₀ l r).mp (by linarith)

/-! ### Step 2. The mirror image in the bisector -/

/-- The unit number `w` for which `z ↦ A + w * conj (z - A)` is the reflection in the bisector. -/
def turn (A B C : ℂ) : ℂ := (B - A) * (C - A) / ((dist A B * dist C A : ℝ) : ℂ)

def mirror (A B C z : ℂ) : ℂ := A + turn A B C * conj (z - A)

lemma mul_conj_dist (x y : ℂ) : (y - x) * conj (y - x) = ((dist x y ^ 2 : ℝ) : ℂ) := by
  rw [mul_conj, dist_comm, dist_eq, normSq_eq_norm_sq]

/-- The mirror image exchanges the directions of the two sides at `A`. -/
lemma mirror_eq {A B C : ℂ} (tri : Triangle A B C) (s t : ℝ) :
    mirror A B C (A + s * (B - A) + t * (C - A)) =
      A + (t * (dist C A / dist A B) : ℝ) * (B - A) + (s * (dist A B / dist C A) : ℝ) * (C - A) := by
  have hb : (dist C A : ℂ) ≠ 0 := by exact_mod_cast (dist_pos.mpr tri.rot.rot.ne).ne'
  have hc : (dist A B : ℂ) ≠ 0 := by exact_mod_cast (dist_pos.mpr tri.ne).ne'
  have u := mul_conj_dist A B
  have v := mul_conj_dist A C
  rw [dist_comm A C] at v
  have e : A + s * (B - A) + t * (C - A) - A = s * (B - A) + t * (C - A) := by ring
  rw [mirror, turn, e, map_add, map_mul, map_mul, conj_ofReal, conj_ofReal]
  push_cast at u v ⊢
  field_simp
  linear_combination (s * (C - A)) * u + (t * (B - A)) * v

/-- It is the reflection in the bisector: it fixes the points `A + k(b(B-A) + c(C-A))`, and
`b(B-A)`, `c(C-A)` have the same length. -/
lemma mirror_axis {A B C : ℂ} (tri : Triangle A B C) (k : ℝ) :
    let z := A + (k * dist C A : ℝ) * (B - A) + (k * dist A B : ℝ) * (C - A)
    mirror A B C z = z := by
  intro z
  have hb := (dist_pos.mpr tri.rot.rot.ne).ne'
  have hc := (dist_pos.mpr tri.ne).ne'
  have h1 : k * dist A B * (dist C A / dist A B) = k * dist C A := by field_simp
  have h2 : k * dist C A * (dist A B / dist C A) = k * dist A B := by field_simp
  simp only [z]
  rw [mirror_eq tri, h1, h2]

lemma mirror_dist {A B C : ℂ} (tri : Triangle A B C) (z : ℂ) :
    dist (mirror A B C z) A = dist z A := by
  have hb := (dist_pos.mpr tri.rot.rot.ne)
  have hc := (dist_pos.mpr tri.ne)
  have w : ‖turn A B C‖ = 1 := by
    rw [turn, norm_div, norm_mul, norm_real, Real.norm_of_nonneg (by positivity), ← dist_eq,
      ← dist_eq, dist_comm B A, div_self (by positivity)]
  rw [dist_eq, mirror, add_sub_cancel_left, norm_mul, w, one_mul, norm_conj, dist_eq]

/-- Step 2. The useful inequality at the vertex `A`, with its case of equality. -/
lemma vertex {A B C : ℂ} (tri : Triangle A B C) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {P : ℂ}
    (hP : P = A + s * (B - A) + t * (C - A)) :
    dist A B * lineDist P C A + dist C A * lineDist P A B ≤ dist B C * dist P A ∧
    (dist B C * dist P A = dist A B * lineDist P C A + dist C A * lineDist P A B ↔
      dot (mirror A B C P - A) (C - B) = 0) := by
  have hb := (dist_pos.mpr tri.rot.rot.ne)
  have hc := (dist_pos.mpr tri.ne)
  have m := mirror_eq tri s t
  rw [← hP] at m
  have hs' : 0 ≤ s * (dist A B / dist C A) := by positivity
  have ht' : 0 ≤ t * (dist C A / dist A B) := by positivity
  obtain ⟨h1, h2⟩ := heights tri hs ht
  obtain ⟨k1, k2⟩ := heights tri ht' hs'
  have c := compare tri ht' hs'
  rw [← hP] at h1 h2
  simp only [← m] at k1 k2 c
  -- The two distances are exchanged.
  have e1 : lineDist (mirror A B C P) C A = lineDist P A B := by
    apply mul_left_cancel₀ hb.ne'
    rw [k1]
    apply mul_left_cancel₀ hc.ne'
    field_simp
    linear_combination -h2
  have e2 : lineDist (mirror A B C P) A B = lineDist P C A := by
    apply mul_left_cancel₀ hc.ne'
    rw [k2]
    apply mul_left_cancel₀ hb.ne'
    field_simp
    linear_combination -h1
  rw [e1, e2, mirror_dist tri] at c
  rwa [add_comm (dist A B * _)]

/-! ### Step 3. The sum of the three inequalities -/

lemma sum_three {a b c x y z p q r : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h1 : c * y + b * z ≤ a * p) (h2 : a * z + c * x ≤ b * q) (h3 : b * x + a * y ≤ c * r) :
    2 * (x + y + z) ≤ p + q + r ∧
    (p + q + r = 2 * (x + y + z) → a * p = c * y + b * z ∧ b * q = a * z + c * x ∧
      c * r = b * x + a * y ∧ (x = 0 ∨ b = c) ∧ (y = 0 ∨ c = a) ∧ (z = 0 ∨ a = b)) := by
  -- `λ + 1/λ ≥ 2`, with equality only for `λ = 1`.
  have two {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 ≤ w) :
      0 ≤ w * (u / v + v / u - 2) ∧ (w * (u / v + v / u - 2) = 0 → w = 0 ∨ v = u) := by
    have e : u / v + v / u - 2 = (v - u)^2 / (u * v) := by field_simp; ring
    rw [e]
    refine ⟨by positivity, fun h => (mul_eq_zero.mp h).imp id fun h => ?_⟩
    rw [div_eq_zero_iff, or_iff_left (by positivity), sq_eq_zero_iff] at h
    exact sub_eq_zero.mp h
  have g1 : (c * y + b * z) / a ≤ p := by rw [div_le_iff₀ ha]; linarith
  have g2 : (a * z + c * x) / b ≤ q := by rw [div_le_iff₀ hb]; linarith
  have g3 : (b * x + a * y) / c ≤ r := by rw [div_le_iff₀ hc]; linarith
  have split : (c * y + b * z) / a + (a * z + c * x) / b + (b * x + a * y) / c =
      x * (c / b + b / c - 2) + y * (a / c + c / a - 2) + z * (b / a + a / b - 2) +
        2 * (x + y + z) := by
    ring
  have t1 := two hc hb hx
  have t2 := two ha hc hy
  have t3 := two hb ha hz
  refine ⟨by linarith [t1.1, t2.1, t3.1], fun e => ?_⟩
  have e1 : (c * y + b * z) / a = p := by linarith [t1.1, t2.1, t3.1]
  have e2 : (a * z + c * x) / b = q := by linarith [t1.1, t2.1, t3.1]
  have e3 : (b * x + a * y) / c = r := by linarith [t1.1, t2.1, t3.1]
  exact ⟨by rw [← e1, mul_div_cancel₀ _ ha.ne'], by rw [← e2, mul_div_cancel₀ _ hb.ne'],
    by rw [← e3, mul_div_cancel₀ _ hc.ne'], t1.2 (by linarith [t1.1, t2.1, t3.1]),
    t2.2 (by linarith [t1.1, t2.1, t3.1]), t3.2 (by linarith [t1.1, t2.1, t3.1])⟩

/-! ### Step 4. The cases of equality -/

/-- At a vertex the inequality is strict: the altitude is not equal to both sides. -/
lemma at_vertex {A B C : ℂ} (tri : Triangle A B C) :
    dist A B + dist C A ≠ 2 * lineDist A B C := by
  intro e
  have ha := dist_pos.mpr tri.rot.ne
  have hx : lineDist A B C * dist B C = |det A B C| := by
    rw [lineDist_eq tri.rot.ne, div_mul_cancel₀ _ ha.ne', det_rot]
  have x0 : 0 ≤ lineDist A B C := Metric.infDist_nonneg
  have sq : (lineDist A B C * dist B C)^2 = det A B C ^ 2 := by rw [hx, sq_abs]
  have p1 : (dist A B * dist B C)^2 = (lineDist A B C * dist B C)^2 + dot (A - B) (B - C)^2 := by
    rw [sq, mul_pow, dist_sq, dist_sq]; simp [dot, det]; ring
  have p2 : (dist C A * dist B C)^2 = (lineDist A B C * dist B C)^2 + dot (C - A) (B - C)^2 := by
    rw [sq, mul_pow, dist_sq, dist_sq]; simp [dot, det]; ring
  have l1 : lineDist A B C ≤ dist A B := le_of_mul_le_mul_right
    (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (dot (A - B) (B - C))]) (by positivity)).2 ha
  have l2 : lineDist A B C ≤ dist C A := le_of_mul_le_mul_right
    (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (dot (C - A) (B - C))]) (by positivity)).2 ha
  have e1 : dist A B = lineDist A B C := by linarith
  have e2 : dist C A = lineDist A B C := by linarith
  rw [e1] at p1
  rw [e2] at p2
  have d1 : dot (A - B) (B - C) = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
  have d2 : dot (C - A) (B - C) = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
  have : dist B C ^ 2 = 0 := by
    rw [dist_sq]; simp only [dot, sub_re, sub_im] at *; linear_combination -d1 - d2
  exact ha.ne' (pow_eq_zero_iff two_ne_zero |>.mp this)

/-- For `b = c` the altitude from `A` is the bisector: if the mirror image of `P` is on the
altitude, then `P` is on the bisector. -/
lemma on_bisector {A B C : ℂ} (tri : Triangle A B C) (e : dist C A = dist A B) (s t : ℝ) :
    dot (mirror A B C (A + s * (B - A) + t * (C - A)) - A) (C - B) = 0 ↔ s = t := by
  have hc := (dist_pos.mpr tri.ne).ne'
  have ha := (dist_pos.mpr tri.rot.ne).ne'
  rw [mirror_eq tri, e, div_self hc, mul_one, mul_one]
  have q : dist C A ^ 2 = dist A B ^ 2 := by rw [e]
  rw [dist_sq, dist_sq] at q
  have k : 2 * dot (A + t * (B - A) + s * (C - A) - A) (C - B) = (s - t) * dist B C ^ 2 := by
    rw [dist_sq]; simp [dot] at q ⊢; linear_combination (s + t) * q
  constructor
  · intro h
    rw [h, mul_zero] at k
    exact sub_eq_zero.mp ((mul_eq_zero.mp k.symm).resolve_right (pow_ne_zero 2 ha))
  · intro h
    rw [h, sub_self, zero_mul] at k
    rw [h]; linarith

/-- In an equilateral triangle the mean of the vertices has equal distances from them. -/
lemma centre {A B C : ℂ} (h : Equilateral A B C) :
    dist ((A + B + C) / 3) A = dist ((A + B + C) / 3) B ∧
    dist ((A + B + C) / 3) B = dist ((A + B + C) / 3) C := by
  obtain ⟨h1, h2⟩ := h
  have q1 : dist A B ^ 2 = dist B C ^ 2 := by rw [h1]
  have q2 : dist B C ^ 2 = dist C A ^ 2 := by rw [h2]
  have d (x : ℂ) : dist ((A + B + C) / 3) x ^ 2 =
      (dot (A + B + C) (A + B + C) - 6 * dot (A + B + C) x + 9 * dot x x) / 9 := by
    rw [dist_sq]; simp [dot]; ring
  constructor <;> apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp <;> rw [d, d] <;>
    rw [dist_sq, dist_sq] at q1 q2 <;> simp [dot] at q1 q2 ⊢
  · linear_combination -3 * q2
  · linear_combination 3 * q1 + 3 * q2

/-- geo.triangles.erdos-mordell.proof. The inequality for all points of the closed triangle and
its case of equality. -/
theorem erdos_mordell (A B C P : ℂ) (tri : Triangle A B C) (hP : P ∈ convexHull ℝ {A, B, C}) :
    2 * (lineDist P B C + lineDist P C A + lineDist P A B) ≤ dist P A + dist P B + dist P C ∧
    (dist P A + dist P B + dist P C = 2 * (lineDist P B C + lineDist P C A + lineDist P A B) ↔
      Equilateral A B C ∧ P = (A + B + C) / 3) := by
  -- `P` is a mean of the vertices.
  obtain ⟨u, v, w, hu, hv, hw, one, rfl⟩ : ∃ u v w : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u + v + w = 1 ∧
      P = u * A + v * B + w * C := by
    rw [TriangleArea.hull] at hP
    obtain ⟨_, ⟨z, ⟨h1, h2, h3⟩, rfl⟩, rfl⟩ := hP
    exact ⟨1 - z.re - z.im, z.re, z.im, by linarith, h1, h2, by ring, by
      simp [TriangleArea.lin]; ring⟩
  have oneC : (u + v + w : ℂ) = 1 := by exact_mod_cast one
  set P : ℂ := u * A + v * B + w * C with hPdef
  have pA : P = A + v * (B - A) + w * (C - A) := by linear_combination A * oneC
  have pB : P = B + w * (C - B) + u * (A - B) := by linear_combination B * oneC
  have pC : P = C + u * (A - C) + v * (B - C) := by linear_combination C * oneC
  have ha := dist_pos.mpr tri.rot.ne
  have hb := dist_pos.mpr tri.rot.rot.ne
  have hc := dist_pos.mpr tri.ne
  have S := abs_pos.mpr (triangle_iff.mp tri)
  obtain ⟨i1, j1⟩ := vertex tri hv hw pA
  obtain ⟨i2, j2⟩ := vertex tri.rot hw hu pB
  obtain ⟨i3, j3⟩ := vertex tri.rot.rot hu hv pC
  have hy := (heights tri hv hw).1
  have hz := (heights tri hv hw).2
  have hx := (heights tri.rot hw hu).2
  rw [← pA] at hy hz
  rw [← pB, det_rot] at hx
  obtain ⟨ineq, eq⟩ := sum_three ha hb hc (Metric.infDist_nonneg (x := P) (s := line B C))
    (Metric.infDist_nonneg (x := P) (s := line C A))
    (Metric.infDist_nonneg (x := P) (s := line A B)) i1 i2 i3
  refine ⟨ineq, fun e => ?_, ?_⟩
  · obtain ⟨e1, e2, e3, f1, f2, f3⟩ := eq e
    -- `P` is not a vertex.
    have z1 : lineDist P B C = 0 → u = 0 := fun h => by
      rw [h, mul_zero] at hx; exact (mul_eq_zero.mp hx.symm).resolve_right S.ne'
    have z2 : lineDist P C A = 0 → v = 0 := fun h => by
      rw [h, mul_zero] at hy; exact (mul_eq_zero.mp hy.symm).resolve_right S.ne'
    have z3 : lineDist P A B = 0 → w = 0 := fun h => by
      rw [h, mul_zero] at hz; exact (mul_eq_zero.mp hz.symm).resolve_right S.ne'
    have self {X Y : ℂ} : lineDist X X Y = 0 ∧ lineDist X Y X = 0 :=
      ⟨Metric.infDist_zero_of_mem ⟨0, by simp⟩, Metric.infDist_zero_of_mem ⟨1, by simp⟩⟩
    have nA : ¬ (v = 0 ∧ w = 0) := by
      rintro ⟨h1, h2⟩
      have : P = A := by rw [pA, h1, h2]; simp
      rw [this, self.1, self.2, dist_self, dist_comm A C] at e
      exact at_vertex tri (by linarith)
    have nB : ¬ (w = 0 ∧ u = 0) := by
      rintro ⟨h1, h2⟩
      have : P = B := by rw [pB, h1, h2]; simp
      rw [this, self.1, self.2, dist_self, dist_comm B A] at e
      exact at_vertex tri.rot (by linarith)
    have nC : ¬ (u = 0 ∧ v = 0) := by
      rintro ⟨h1, h2⟩
      have : P = C := by rw [pC, h1, h2]; simp
      rw [this, self.1, self.2, dist_self, dist_comm C B] at e
      exact at_vertex tri.rot.rot (by linarith)
    -- So two of the three equalities hold.
    have E : dist A B = dist B C ∧ dist B C = dist C A := by
      rcases f1 with f1 | f1 <;> rcases f2 with f2 | f2 <;> rcases f3 with f3 | f3
      · exact absurd ⟨z1 f1, z2 f2⟩ nC
      · exact absurd ⟨z1 f1, z2 f2⟩ nC
      · exact absurd ⟨z3 f3, z1 f1⟩ nB
      · exact ⟨f2, f3⟩
      · exact absurd ⟨z2 f2, z3 f3⟩ nA
      · exact ⟨by rw [f3, f1], f3⟩
      · exact ⟨f2, by rw [← f2, f1]⟩
      · exact ⟨f2, f3⟩
    refine ⟨E, ?_⟩
    have vw : v = w := (on_bisector tri (by rw [E.1, E.2]) v w).mp (by rw [← pA]; exact j1.mp e1)
    have wu : w = u := (on_bisector tri.rot E.1 w u).mp (by rw [← pB]; exact j2.mp e2)
    have : u = 1/3 := by linarith
    rw [hPdef, vw, wu, this]; push_cast; ring
  · rintro ⟨⟨E1, E2⟩, hc'⟩
    -- The weights of the centre are all `1/3`; take `P` with these weights.
    have cA : P = A + (1/3 : ℝ) * (B - A) + (1/3 : ℝ) * (C - A) := by rw [hc']; push_cast; ring
    have cB : P = B + (1/3 : ℝ) * (C - B) + (1/3 : ℝ) * (A - B) := by rw [hc']; push_cast; ring
    have cC : P = C + (1/3 : ℝ) * (A - C) + (1/3 : ℝ) * (B - C) := by rw [hc']; push_cast; ring
    have e1 := j1.mpr (by rw [cA, on_bisector tri (by rw [E1, E2])])
    have e2 := j2.mpr (by rw [cB, on_bisector tri.rot E1])
    have e3 := j3.mpr (by rw [cC, on_bisector tri.rot.rot E2])
    rw [← E2, ← E1, ← mul_add] at e1
    rw [← E2, ← E1, ← mul_add] at e2
    rw [← E2, ← E1, ← mul_add] at e3
    have r1 := mul_left_cancel₀ hc.ne' e1
    have r2 := mul_left_cancel₀ hc.ne' e2
    have r3 := mul_left_cancel₀ hc.ne' e3
    linarith

end Arche.Lessons.Triangles.ErdosMordell
