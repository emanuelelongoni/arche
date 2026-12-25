import Arche.Lessons.Triangles.SteinerLehmusFactor
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
namespace Arche.Lessons.Triangles.ExteriorBisectors
open EuclideanGeometry RealInnerProductSpace
open Arche.Lessons.Triangles.SteinerLehmus (diagonal equal_angles inner_lt ne_left rotate)
open Arche.Lessons.Triangles.SteinerLehmusFactor (square Q factor)
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The bisector of the exterior angle at `A` meets the line `BC` in `D`: the vector `D - A` makes
equal angles with the side `AB` and with the extension of `CA` beyond `A`, on which the point
`A + (A - C)` lies. By `other_side` the condition is the same for the opposite vector `A - D`, so it
says that `D` is on the bisecting line, on either side of `A`. (`D = A` is impossible in a triangle,
because `A` is not on the line `BC`.) -/
def ExtendsTo (A B C D : V) : Prop := D ∈ line[ℝ, B, C] ∧ ∠ B A D = ∠ D A (A + (A - C))

/-- The exterior bisector is orthogonal to the interior one, whose direction is `diagonal A B C`. -/
lemma equal_iff_orthogonal {A B C : V} (tri : ¬ Collinear ℝ {A, B, C}) (D : V) :
    ∠ B A D = ∠ D A (A + (A - C)) ↔ ⟪diagonal A B C, D - A⟫ = 0 := by
  obtain ⟨hc, hb⟩ := ne_left tri
  have e : A + (A - C) - A = -(C - A) := by abel
  unfold EuclideanGeometry.angle
  rw [vsub_eq_sub, vsub_eq_sub, vsub_eq_sub, e, equal_angles hc (by rwa [norm_neg]), norm_neg,
    inner_neg_left, diagonal, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  constructor <;> intro h <;> linear_combination h

/-- The condition of equal angles holds for `D` and for its reflection in `A` together. -/
lemma other_side {A B C : V} (tri : ¬ Collinear ℝ {A, B, C}) (D : V) :
    ∠ B A D = ∠ D A (A + (A - C)) ↔
      ∠ B A (A + (A - D)) = ∠ (A + (A - D)) A (A + (A - C)) := by
  rw [equal_iff_orthogonal tri, equal_iff_orthogonal tri,
    show A + (A - D) - A = -(D - A) by abel, inner_neg_right, neg_eq_zero]

/-- The two vectors from `A` are not opposite. -/
lemma neg_lt_inner {A B C : V} (tri : ¬ Collinear ℝ {A, B, C}) :
    0 < ‖B - A‖ * ‖C - A‖ + ⟪B - A, C - A⟫ := by
  have t : ¬ Collinear ℝ {A, B, A + (A - C)} := by
    intro h
    apply tri
    rw [collinear_iff_of_mem (p₀ := A) (by simp)] at h ⊢
    obtain ⟨v, h⟩ := h
    obtain ⟨r, hr⟩ := h B (by simp)
    obtain ⟨s, hs⟩ := h (A + (A - C)) (by simp)
    refine ⟨v, ?_⟩
    rintro p (rfl | rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨r, hr⟩
    · refine ⟨-s, ?_⟩
      rw [vadd_eq_add] at hs ⊢
      rw [add_comm (s • v)] at hs
      rw [neg_smul, ← add_left_cancel hs]
      abel
  have := inner_lt t
  rw [show A + (A - C) - A = -(C - A) by abel, norm_neg, inner_neg_right] at this
  linarith

/-- The vector from `A` to `(bB - cC)/(b - c)`: the sum of `b(B - A)` and `-c(C - A)`, divided. -/
lemma vector (A B C : V) {b c : ℝ} (h : b - c ≠ 0) :
    (b / (b - c)) • B + (-c / (b - c)) • C - A = (b - c)⁻¹ • (b • (B - A) + -c • (C - A)) := by
  match_scalars <;> field_simp
  ring

/-- For `b ≠ c` the exterior bisector at `A` meets the line `BC` exactly in `(bB - cC)/(b - c)`. -/
lemma extendsTo_iff {A B C : V} (tri : ¬ Collinear ℝ {A, B, C}) (ne : dist C A ≠ dist A B)
    (D : V) : ExtendsTo A B C D ↔
      D = (dist C A / (dist C A - dist A B)) • B + (-dist A B / (dist C A - dist A B)) • C := by
  have g := neg_lt_inner tri
  have s := sub_ne_zero.mpr ne
  rw [← dist_eq_norm, ← dist_eq_norm, dist_comm B A] at g
  have key (x y : ℝ) (h : x + y = 1) : ∠ B A (x • B + y • C) =
      ∠ (x • B + y • C) A (A + (A - C)) ↔ x * dist A B + y * dist C A = 0 := by
    have e : x • B + y • C - A = x • (B - A) + y • (C - A) := by
      obtain rfl : x = 1 - y := by linarith
      module
    rw [equal_iff_orthogonal tri, e, diagonal, inner_add_left, inner_add_right, inner_add_right]
    simp only [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [real_inner_comm (B - A) (C - A), ← dist_eq_norm, ← dist_eq_norm, dist_comm B A]
    rw [show ∀ b c r : ℝ, x * (b * c^2) + y * (b * r) + (x * (c * r) + y * (c * b^2)) =
      (x * c + y * b) * (c * b + r) by intros; ring, mul_eq_zero, or_iff_left g.ne']
  constructor
  · rintro ⟨m, a⟩
    obtain ⟨t, rfl⟩ := (mem_affineSpan_pair_iff_exists_lineMap_eq).mp m
    have l : AffineMap.lineMap B C t = (1 - t) • B + t • C := AffineMap.lineMap_apply_module _ _ _
    rw [l] at a ⊢
    have k := (key _ _ (by ring)).mp a
    congr 2
    · rw [eq_div_iff s]; linear_combination -k
    · rw [eq_div_iff s]; linear_combination k
  · rintro rfl
    have h : dist C A / (dist C A - dist A B) + -dist A B / (dist C A - dist A B) = 1 := by
      field_simp; ring
    refine ⟨?_, (key _ _ h).mpr (by ring)⟩
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨-dist A B / (dist C A - dist A B), ?_⟩
    rw [AffineMap.lineMap_apply_module, ← eq_sub_of_add_eq h]

/-- The square of the length of the exterior bisector at `A`, for every triangle with `b ≠ c`. -/
theorem length_sq {A B C D : V} (tri : ¬ Collinear ℝ {A, B, C}) (ne : dist C A ≠ dist A B)
    (h : ExtendsTo A B C D) : dist A D ^ 2 =
      dist C A * dist A B * (dist B C ^ 2 - (dist C A - dist A B)^2) /
        (dist C A - dist A B)^2 := by
  have s := sub_ne_zero.mpr ne
  have cosine : dist B C ^ 2 = dist C A ^ 2 - 2 * ⟪C - A, B - A⟫ + dist A B ^ 2 := by
    rw [dist_comm B C, dist_comm A B, dist_eq_norm, dist_eq_norm, dist_eq_norm,
      ← norm_sub_sq_real]
    congr 2; abel
  rw [(extendsTo_iff tri ne D).mp h, dist_comm A, dist_eq_norm, vector A B C s, norm_smul,
    mul_pow, norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm, ← dist_eq_norm, ← dist_eq_norm, dist_comm B A, cosine]
  simp only [Real.norm_eq_abs, sq_abs]
  field_simp
  ring

/-- The remark in geo.triangles.steiner-lehmus.proof-by-factoring-the-difference: with `-c` in the
place of `c` its two formulas are those for the exterior bisectors. -/
theorem exterior_identity {A B C D E : V} (tri : ¬ Collinear ℝ {A, B, C})
    (hac : dist B C ≠ dist A B) (hbc : dist C A ≠ dist A B)
    (hD : ExtendsTo A B C D) (hE : ExtendsTo B C A E) :
    dist A D ^ 2 = square (dist B C) (dist C A) (-dist A B) ∧
    dist B E ^ 2 = square (dist C A) (dist B C) (-dist A B) ∧
    dist A D ^ 2 - dist B E ^ 2 = (dist C A - dist B C) *
      (-dist A B * (dist B C + dist C A + -dist A B) * Q (dist B C) (dist C A) (-dist A B) /
        ((dist B C + -dist A B)^2 * (dist C A + -dist A B)^2)) := by
  have h1 : dist A D ^ 2 = square (dist B C) (dist C A) (-dist A B) := by
    rw [length_sq tri hbc hD, square]; ring
  have h2 : dist B E ^ 2 = square (dist C A) (dist B C) (-dist A B) := by
    rw [length_sq (rotate tri) hac.symm hE, square,
      show (dist A B - dist B C)^2 = (dist B C + -dist A B)^2 by ring]
    ring
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  exact factor (by rwa [← sub_eq_add_neg, sub_ne_zero]) (by rwa [← sub_eq_add_neg, sub_ne_zero])

/-! ### The triangle -/

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The side `a`. -/
def side : ℝ := 19 + √41

/-- The coordinates of the vertex `B`. -/
def x : ℝ := (1849 - 19 * √41) / 50
def y : ℝ := √(1600 - x^2)

def A : Plane := !₂[0, 0]
def B : Plane := !₂[x, y]
def C : Plane := !₂[50, 0]

lemma root : √41 ^ 2 = 41 := Real.sq_sqrt (by norm_num)
lemma root_gt : 6.4 < √41 := Real.lt_sqrt_of_sq_lt (by norm_num)
lemma root_lt : √41 < 6.41 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

lemma y_arg : 0 < 1600 - x^2 := by
  have := root_gt
  have := root_lt
  have h1 : 0 < x := by unfold x; linarith
  have h2 : x < 40 := by unfold x; linarith
  nlinarith

lemma y_sq : y^2 = 1600 - x^2 := Real.sq_sqrt y_arg.le
lemma y_pos : 0 < y := Real.sqrt_pos.mpr y_arg

lemma dist_eq {p q r : ℝ} {u v : ℝ} {s : ℝ} (hs : 0 ≤ s)
    (h : (p - r)^2 + (q - u)^2 = s^2) (_ : v = s) : dist (!₂[p, q] : Plane) !₂[r, u] = v := by
  subst v
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [h, Real.sqrt_sq hs]

lemma a_eq : dist B C = side := by
  have := root_gt
  refine dist_eq (s := side) (by unfold side; positivity) ?_ rfl
  have := y_sq
  have e : 100 * x = 4100 - side^2 := by unfold x side; linear_combination root
  linear_combination this - e

lemma b_eq : dist C A = 50 := dist_eq (s := 50) (by norm_num) (by norm_num) rfl

lemma c_eq : dist A B = 40 :=
  dist_eq (s := 40) (by norm_num) (by linear_combination y_sq) rfl

lemma triangle : ¬ Collinear ℝ {A, B, C} := by
  intro h
  rw [collinear_iff_of_mem (p₀ := A) (by simp)] at h
  obtain ⟨v, h⟩ := h
  obtain ⟨r, hr⟩ := h B (by simp)
  obtain ⟨s, hs⟩ := h C (by simp)
  have r1 := congrArg (fun p : Plane => p 1) hr
  have s0 := congrArg (fun p : Plane => p 0) hs
  have s1 := congrArg (fun p : Plane => p 1) hs
  simp [A, B, C] at r1 s0 s1
  have := y_pos
  rcases s1 with s1 | s1
  · simp [s1] at s0
  · simp [s1] at r1; linarith

/-- The three sides are different. -/
lemma different : side ≠ 50 ∧ side ≠ 40 ∧ (50 : ℝ) ≠ 40 := by
  have := root_lt
  refine ⟨?_, ?_, by norm_num⟩ <;> unfold side <;> intro h <;> linarith

/-- The two squares of lengths. -/
lemma square_AD {D : Plane} (h : ExtendsTo A B C D) : dist A D ^ 2 = 40 * (151 + 19 * √41) := by
  rw [length_sq triangle (by rw [b_eq, c_eq]; norm_num) h, a_eq, b_eq, c_eq, side]
  linear_combination 20 * root

lemma square_BE {E : Plane} (h : ExtendsTo B C A E) : dist B E ^ 2 = 40 * (151 + 19 * √41) := by
  have ne := different.2.1
  rw [length_sq (rotate triangle) (by rw [a_eq, c_eq]; exact ne.symm) h, a_eq, b_eq, c_eq,
    div_eq_iff (pow_ne_zero 2 (sub_ne_zero.mpr ne.symm))]
  have e1 : (40 - side)^2 = 482 - 42 * √41 := by unfold side; linear_combination root
  have e2 : side * (50^2 - (40 - side)^2) = 40064 + 2816 * √41 := by
    rw [e1]; unfold side; linear_combination 42 * root
  have e3 : 40 * (151 + 19 * √41) * (482 - 42 * √41) = 40 * (40064 + 2816 * √41) := by
    linear_combination -31920 * root
  rw [e1, e3, ← e2, e1]
  ring

/-- Where the numbers come from: the factor `Q` with `-c` in the place of `c`, for `b = 50` and
`c = 40`, and its zero. -/
theorem origin (a : ℝ) : Q a 50 (-40) = 50 * (a^2 - 38 * a + 320) ∧ Q side 50 (-40) = 0 := by
  have h (a : ℝ) : Q a 50 (-40) = 50 * (a^2 - 38 * a + 320) := by unfold Q; ring
  refine ⟨h a, ?_⟩
  rw [h, side]; linear_combination 50 * root

/-- geo.triangles.false-exterior-bisectors.witness. The triangle: its sides, the two points, which
exist and are unique, and the common square of the lengths. -/
theorem witness : ¬ Collinear ℝ {A, B, C} ∧
    dist B C = 19 + √41 ∧ dist C A = 50 ∧ dist A B = 40 ∧
    dist B C ≠ dist C A ∧ dist B C ≠ dist A B ∧ dist C A ≠ dist A B ∧
    (∃! D, ExtendsTo A B C D) ∧ (∃! E, ExtendsTo B C A E) ∧
    ∀ D E, ExtendsTo A B C D → ExtendsTo B C A E →
      dist A D ^ 2 = 40 * (151 + 19 * √41) ∧ dist B E ^ 2 = 40 * (151 + 19 * √41) ∧
      dist A D = dist B E := by
  obtain ⟨n1, n2, n3⟩ := different
  rw [← a_eq, ← b_eq] at n1
  rw [← a_eq, ← c_eq] at n2
  rw [← b_eq, ← c_eq] at n3
  refine ⟨triangle, a_eq, b_eq, c_eq, n1, n2, n3,
    ⟨_, (extendsTo_iff triangle n3 _).mpr rfl, fun X h => (extendsTo_iff triangle n3 X).mp h⟩,
    ⟨_, (extendsTo_iff (rotate triangle) n2.symm _).mpr rfl,
      fun X h => (extendsTo_iff (rotate triangle) n2.symm X).mp h⟩, fun D E hD hE => ?_⟩
  refine ⟨square_AD hD, square_BE hE, ?_⟩
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ((square_AD hD).trans (square_BE hE).symm)

/-- The claim geo.triangles.false-exterior-bisectors is false. -/
theorem refuted : ¬ ∀ A B C D E : Plane, ¬ Collinear ℝ {A, B, C} →
    dist B C ≠ dist A B → dist C A ≠ dist A B → ExtendsTo A B C D → ExtendsTo B C A E →
    dist A D = dist B E → dist B C = dist C A := by
  intro claim
  obtain ⟨t, -, -, -, n1, n2, n3, ⟨D, hD, -⟩, ⟨E, hE, -⟩, h⟩ := witness
  exact n1 (claim A B C D E t n2 n3 hD hE (h D E hD hE).2.2)

end Arche.Lessons.Triangles.ExteriorBisectors
