import Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis3.Flags
import Arche.Lessons.Polytopes.DehnCube

/-! Putting a lid on the corner, Euclid XI.21. Keep both orientations of each side
of the cut polygon. Summing over the edge exchange groups angles by triangles,
while summing over the facet exchange groups them by corners. Both totals are
doubled. We derive the polygon angle formula by a fan within the cut plane. -/

namespace Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis3.CornerAngles
noncomputable section
open Set Function
open Arche.Lessons.Polytopes
open Arche.Lessons.Polytopes.Shared Faces Sections TwoDescriptions
open Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis3.Shared
open Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1
open Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Geometry Exchanges Paths
open InnerProductGeometry
open scoped Real RealInnerProductSpace

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

section Rays
omit [FiniteDimensional ℝ W]

open NormedSpace
open scoped NNReal

variable {a b c : W}

def Indep (a b : W) : Prop :=
  ∀ r s : ℝ, r • a + s • b = 0 → r = 0 ∧ s = 0

def Spatial (a b c : W) : Prop :=
  ∀ r s t : ℝ, r • a + s • b + t • c = 0 → r = 0 ∧ s = 0 ∧ t = 0

theorem Indep.left (h : Indep a b) : a ≠ 0 := by
  intro e
  exact one_ne_zero (h 1 0 (by simp [e])).1

theorem Indep.right (h : Indep a b) : b ≠ 0 := by
  intro e
  exact one_ne_zero (h 0 1 (by simp [e])).2

theorem Indep.less (h : Indep a b) : angle a b < π := by
  refine lt_of_le_of_ne (angle_le_pi _ _) fun eq => ?_
  obtain ⟨_, k, _, rfl⟩ := angle_eq_pi_iff.mp eq
  exact one_ne_zero (h (-k) 1 (by module)).2

theorem Spatial.indep (h : Spatial a b c) : Indep a b := by
  intro r s e
  obtain ⟨x, y, _⟩ := h r s 0 (by simpa using e)
  exact ⟨x, y⟩

theorem Spatial.third (h : Spatial a b c) : c ≠ 0 := by
  intro e
  exact one_ne_zero (h 0 0 1 (by simp [e])).2.2

theorem Spatial.unit (h : Spatial a b c) :
    Spatial (normalize a) (normalize b) (normalize c) := by
  intro r s t eq
  simp only [NormedSpace.normalize, smul_smul] at eq
  obtain ⟨x, y, z⟩ := h _ _ _ eq
  exact ⟨(mul_eq_zero.mp x).resolve_right (inv_ne_zero (norm_ne_zero_iff.mpr h.indep.left)),
    (mul_eq_zero.mp y).resolve_right (inv_ne_zero (norm_ne_zero_iff.mpr h.indep.right)),
    (mul_eq_zero.mp z).resolve_right (inv_ne_zero (norm_ne_zero_iff.mpr h.third))⟩

/-- The perpendicular component of a unit vector has length sin of the angle. -/
theorem proj_length (ha : ‖a‖ = 1) (hc : ‖c‖ = 1) :
    ‖a - Real.cos (angle a c) • c‖ = Real.sin (angle a c) := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (sin_angle_nonneg a c), ← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  simp only [real_inner_comm a c, real_inner_self_eq_norm_sq, ha, hc, inner_eq_cos_angle_of_norm_eq_one ha hc]
  nlinarith [Real.sin_sq_add_cos_sq (angle a c)]

/-- Strict Cauchy–Schwarz for the two perpendicular components: antipodal
unit directions would give a linear dependence of the original rays. -/
theorem projected (h : Spatial a b c) (x y : ℝ) :
    -⟪a - x • c, b - y • c⟫ < ‖a - x • c‖ * ‖b - y • c‖ := by
  have n : b - y • c ≠ 0 := by
    intro e
    exact one_ne_zero (h 0 1 (-y) (by rw [sub_eq_zero.mp e]; module)).2.1
  rw [← inner_neg_left, ← norm_neg (a - x • c), inner_lt_norm_mul_iff_real]
  intro eq
  rw [norm_neg] at eq
  let r := ‖b - y • c‖
  let s := ‖a - x • c‖
  have rel : (-r) • a + (-s) • b + (r * x + s * y) • c = 0 := calc
    _ = r • (-(a - x • c)) - s • (b - y • c) := by module
    _ = 0 := sub_eq_zero.mpr eq
  exact (norm_ne_zero_iff.mpr n) (neg_eq_zero.mp (h _ _ _ rel).1)

theorem unit_three (h : Spatial a b c) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    angle a b < angle a c + angle c b := by
  rcases le_or_gt π (angle a c + angle c b) with big | small
  · exact h.indep.less.trans_le big
  apply (Real.strictAntiOn_cos.lt_iff_gt
    ⟨add_nonneg (angle_nonneg a c) (angle_nonneg c b), small.le⟩
    ⟨angle_nonneg a b, angle_le_pi a b⟩).mp
  have e := projected h (Real.cos (angle a c)) (Real.cos (angle b c))
  rw [proj_length ha hc, proj_length hb hc] at e
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm b c, inner_eq_cos_angle_of_norm_eq_one ha hc,
    inner_eq_cos_angle_of_norm_eq_one hb hc, real_inner_self_eq_norm_sq, hc] at e
  rw [Real.cos_add, angle_comm c b, ← inner_eq_cos_angle_of_norm_eq_one ha hb]
  linarith

/-- Step 1. The middle ray is transverse to the plane of the outer two. -/
theorem three_rays (h : Spatial a b c) : angle a b < angle a c + angle c b := by
  simpa only [angle_normalize_left, angle_normalize_right] using
    unit_three h.unit (norm_normalize_eq_one_iff.mpr h.indep.left)
      (norm_normalize_eq_one_iff.mpr h.indep.right) (norm_normalize_eq_one_iff.mpr h.third)

end Rays

section Cone

open scoped NNReal
section
omit [FiniteDimensional ℝ W]

variable {x y z l r : W}

/-- A direction between the bounding rays, including the rays themselves. -/
def Inside (l x r : W) : Prop :=
  ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a • l + b • r = x

theorem Inside.split (h : Inside l x r) (ne : x ≠ 0) :
    angle l r = angle l x + angle x r := by
  apply (angle_eq_angle_add_angle_iff ne).mpr
  obtain ⟨a, b, ha, hb, e⟩ := h
  exact Or.inr (Submodule.mem_span_pair.mpr ⟨⟨a,ha⟩, ⟨b,hb⟩, e⟩)

/-- Compare the two slopes without dividing by the possibly zero second coordinate. -/
theorem ordered_rays {a b c d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hc : 0 ≤ c)
    (ord : b * c ≤ a * d) (e : a • l + b • r = x) (f : c • l + d • r = y) :
    Inside l x y ∨ Inside l y x := by
  rcases hd.eq_or_lt with h | h
  · right
    exact ⟨c, 0, hc, le_rfl, by simpa [← h] using f⟩
  · left
    refine ⟨a - b * c / d, b / d, sub_nonneg.mpr ((div_le_iff₀ h).mpr ord), div_nonneg hb hd, ?_⟩
    rw [← f, smul_add, ← smul_assoc, ← smul_assoc, smul_eq_mul, smul_eq_mul,
      div_mul_cancel₀ _ h.ne', ← add_assoc, ← add_smul, div_mul_eq_mul_div, sub_add_cancel]
    exact e

theorem angle_diff (hx : Inside l x r) (hy : Inside l y r) (nx : x ≠ 0) (ny : y ≠ 0) :
    angle x y = |angle l x - angle l y| := by
  obtain ⟨a,b,ha,hb,e⟩ := hx
  obtain ⟨c,d,hc,hd,f⟩ := hy
  have cmp : Inside l x y ∨ Inside l y x := by
    rcases le_total (b*c) (a*d) with le | le
    · exact ordered_rays hb hd hc le e f
    · exact (ordered_rays hd hb ha (by nlinarith) f e).symm
  rcases cmp with h | h
  · rw [h.split nx, sub_add_cancel_left, abs_neg, abs_of_nonneg (angle_nonneg _ _)]
  · rw [h.split ny, add_sub_cancel_left, abs_of_nonneg (angle_nonneg _ _), angle_comm x y]

end

variable {x y z l r : W}

/-- Two independent directions of a plane span it. -/
theorem plane_coords {Q : Set W} (two : dim Q = 2)
    (hx : x ∈ vectorSpan ℝ Q) (hy : y ∈ vectorSpan ℝ Q) (hz : z ∈ vectorSpan ℝ Q)
    (ind : Indep x y) : ∃ a b : ℝ, a • x + b • y = z := by
  have li : LinearIndependent ℝ ![x,y] := by
    refine linearIndependent_fin2.mpr ⟨ind.right, fun t eq => ?_⟩
    change t • y = x at eq
    exact one_ne_zero (ind 1 (-t) (by rw [← eq]; module)).1
  have size := finrank_span_eq_card li
  rw [Matrix.range_cons_cons_empty, Fintype.card_fin] at size
  have eq : Submodule.span ℝ {x,y} = vectorSpan ℝ Q := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) (size.trans two.symm)
    exact insert_subset hx (singleton_subset_iff.mpr hy)
  rw [← eq] at hz
  exact Submodule.mem_span_pair.mp hz

omit [FiniteDimensional ℝ W] in
/-- Seen from p, the ray towards x is between the rays towards its neighbours.
The sign of the scale is fixed by a strict support at p. -/
theorem reverse_cone {p : W} (h : Inside (l - x) (p - x) (r - x))
    (u : W →ₗ[ℝ] ℝ) (dx : u x < u p) (dl : u l < u p) (dr : u r < u p) :
    Inside (l - p) (x - p) (r - p) := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  have rel : a • (l - p) + b • (r - p) = (a + b - 1) • (x - p) := by
    calc
      _ = a • (l - x) + b • (r - x) + (a+b) • (x-p) := by module
      _ = _ := by rw [e]; module
  have pos : 0 < a+b-1 := by
    have ne : a+b ≠ 0 := by
      intro z
      have : p = x := sub_eq_zero.mp (by simpa [show a = 0 by linarith, show b = 0 by linarith]
        using e.symm)
      exact dx.ne (congrArg u this.symm)
    have val := congrArg u rel
    simp only [map_add, map_sub, map_smul, smul_eq_mul] at val
    have low : (a+b-1) * (u x - u p) < 0 := by
      rw [← val]
      rcases ha.eq_or_lt with z | pos
      · rw [← z, zero_mul, zero_add]
        exact mul_neg_of_pos_of_neg (hb.lt_of_ne (by intro eq; exact ne (by linarith)))
          (sub_neg.mpr dr)
      · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg pos (sub_neg.mpr dl))
          (mul_nonpos_of_nonneg_of_nonpos hb (sub_nonpos.mpr dr.le))
    by_contra! hle
    exact low.not_ge (mul_nonneg_of_nonpos_of_nonpos hle (sub_nonpos.mpr dx.le))
  refine ⟨(a+b-1)⁻¹*a, (a+b-1)⁻¹*b, by positivity, by positivity, ?_⟩
  rw [mul_smul, mul_smul, ← smul_add, rel, inv_smul_smul₀ pos.ne']

end Cone

section Polygon

/-- Index the polygon by both orientations of each side. B goes to the
other end, C to the other side at the same end. A support along a side
takes its maximum at exactly its two ends among the vertices. -/
structure Boundary (I W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] where
  B : I → I
  C : I → I
  b2 : Involutive B
  c2 : Involutive C
  w : I → W
  wc : ∀ i, w (C i) = w i
  step : ∀ i, w (B i) ≠ w i
  fork : ∀ i, w (B (C i)) ≠ w (B i)
  same : ∀ i j, w j = w i → j = i ∨ j = C i
  Q : Set W
  poly : IsPolytope Q
  two : dim Q = 2
  vertex : ∀ i, w i ∈ Q.extremePoints ℝ
  support : ∀ i, ∃ d : W →ₗ[ℝ] ℝ, d (w (B i)) = d (w i) ∧
    ∀ j, w j ≠ w i → w j ≠ w (B i) → d (w j) < d (w i)

namespace Boundary

variable {I : Type*} (D : Boundary I W)
attribute [local simp] wc

def dir (i : I) := D.w (D.B i) - D.w i
def base (i : I) := angle (D.dir i) (D.dir (D.C i))
def atPoint (p : W) (i : I) := angle (D.dir i) (p - D.w i)
def tip (p : W) (i : I) := angle (D.w i - p) (D.w (D.B i) - p)

omit [FiniteDimensional ℝ W] in
theorem cn (i : I) : D.C i ≠ i := fun e => D.fork i (congrArg (D.w ∘ D.B) e)

omit [FiniteDimensional ℝ W] in
theorem other_ne (i : I) : D.w (D.B (D.C i)) ≠ D.w i := by
  simpa only [D.wc] using D.step (D.C i)

omit [FiniteDimensional ℝ W] in
theorem walls_at (i : I) :
    ∃ d : W →ₗ[ℝ] ℝ, d (D.dir i) = 0 ∧ d (D.dir (D.C i)) < 0 ∧
      ∀ j, d (D.w j - D.w i) ≤ 0 := by
  obtain ⟨d, eq, low⟩ := D.support i
  refine ⟨d, by rw [dir, map_sub, eq, sub_self], ?_, fun j => ?_⟩
  · rw [dir, D.wc, map_sub]
    exact sub_neg.mpr (low _ (D.other_ne i) (D.fork i))
  · rw [map_sub, sub_nonpos]
    by_cases h : D.w j = D.w i
    · exact (congrArg d h).le
    by_cases k : D.w j = D.w (D.B i)
    · exact ((congrArg d k).trans eq).le
    exact (low j h k).le

omit [FiniteDimensional ℝ W] in
theorem rays (i : I) : Indep (D.dir i) (D.dir (D.C i)) := by
  obtain ⟨d, z, neg, -⟩ := D.walls_at i
  intro r s e
  have v := congrArg d e
  simp only [map_add, map_smul, smul_eq_mul, z, mul_zero, zero_add, map_zero] at v
  have se := (mul_eq_zero.mp v).resolve_right neg.ne
  rw [se, zero_smul, add_zero] at e
  exact ⟨(smul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr (D.step i)), se⟩

omit [FiniteDimensional ℝ W] in
theorem vec_mem (i j : I) : D.w i - D.w j ∈ vectorSpan ℝ D.Q :=
  vsub_mem_vectorSpan ℝ (D.vertex i).1 (D.vertex j).1

/-- All the other vertices are in the angle formed by the two sides. -/
theorem inside (i j : I) : Inside (D.dir i) (D.w j - D.w i) (D.dir (D.C i)) := by
  obtain ⟨a,b,e⟩ := plane_coords D.two (D.vec_mem (D.B i) i) (D.vec_mem (D.B (D.C i)) (D.C i))
    (D.vec_mem j i) (D.rays i)
  change a • D.dir i + b • D.dir (D.C i) = D.w j - D.w i at e
  refine ⟨a,b,?_,?_,e⟩
  · obtain ⟨d, z, neg, low⟩ := D.walls_at (D.C i)
    rw [D.c2] at neg
    have le := low j
    rw [D.wc, ← e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, z, mul_zero, add_zero] at le
    exact nonneg_of_mul_nonpos_left le neg
  · obtain ⟨d, z, neg, low⟩ := D.walls_at i
    have le := low j
    rw [← e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, z, mul_zero, zero_add] at le
    exact nonneg_of_mul_nonpos_left le neg

theorem expose (o : I) :
    ∃ u : W →ₗ[ℝ] ℝ, ∀ j, D.w j ≠ D.w o → u (D.w j) < u (D.w o) := by
  obtain ⟨-, u, eq⟩ := singleton_face D.poly (D.vertex o)
  have m : D.w o ∈ ({D.w o} : Set W) := rfl
  rw [eq] at m
  refine ⟨u, fun j n => lt_of_not_ge fun le => n ?_⟩
  exact eq.symm.subset ⟨(D.vertex j).1, fun t ht => (m.2 t ht).trans le⟩

omit [FiniteDimensional ℝ W] in
theorem triangle (p : W) (i : I) :
    D.atPoint p i + D.atPoint p (D.B i) + D.tip p i = π := by
  have t := EuclideanGeometry.angle_add_angle_add_angle_eq_pi p (D.step i)
  simp only [EuclideanGeometry.angle, vsub_eq_sub] at t
  unfold atPoint dir tip
  rw [D.b2]
  linarith [angle_comm (D.w (D.B i) - D.w i) (p - D.w i),
    angle_comm (D.w i - D.w (D.B i)) (p - D.w (D.B i)),
    angle_comm (D.w i - p) (D.w (D.B i) - p)]

end Boundary

end Polygon

section Fan

namespace Boundary

variable {I : Type*} (D : Boundary I W) (o i : I)

/-- Angle at the pole o, measured from its first side. -/
def coord (j : I) := angle (D.dir o) (D.w j - D.w o)

omit [FiniteDimensional ℝ W] in
theorem firstCoord : D.coord o (D.B o) = 0 := angle_self (D.rays o).left

omit [FiniteDimensional ℝ W] in
theorem lastCoord : D.coord o (D.B (D.C o)) = D.base o := by
  unfold base coord dir
  rw [D.wc]

theorem within {j : I} (n : D.w j ≠ D.w o) :
    0 ≤ D.coord o j ∧ D.coord o j ≤ D.base o := by
  refine ⟨angle_nonneg _ _, ?_⟩
  unfold base coord
  rw [(D.inside o j).split (sub_ne_zero.mpr n)]
  exact le_add_of_nonneg_right (angle_nonneg _ _)

theorem diff {j k : I} (n : D.w j ≠ D.w o) (m : D.w k ≠ D.w o) :
    angle (D.w j - D.w o) (D.w k - D.w o) = |D.coord o j - D.coord o k| :=
  angle_diff (D.inside o j) (D.inside o k) (sub_ne_zero.mpr n) (sub_ne_zero.mpr m)

/-- From the pole, distinct ends of a nonincident side have distinct directions.
The support of this side fixes the scale. -/
theorem apart (n : D.w i ≠ D.w o) (m : D.w (D.B i) ≠ D.w o) :
    D.coord o i ≠ D.coord o (D.B i) := by
  intro e
  have z := D.diff o n m
  rw [e, sub_self, abs_zero] at z
  obtain ⟨-, r, -, eq⟩ := angle_eq_zero_iff.mp z
  obtain ⟨d, hi, low⟩ := D.support i
  have pos := sub_pos.mpr (low o n.symm m.symm)
  have he := congrArg d eq
  rw [map_sub, map_smul, map_sub, smul_eq_mul, hi] at he
  have one : r = 1 := mul_right_cancel₀ pos.ne' (he.symm.trans (one_mul _).symm)
  rw [one, one_smul] at eq
  exact D.step i (sub_left_inj.mp eq)

/-- At a corner not adjacent to the pole, one neighbour has smaller angular
coordinate and one larger. This is the order needed for telescoping. -/
theorem straddle (n : D.w i ≠ D.w o) (m : D.w (D.B i) ≠ D.w o)
    (k : D.w (D.B (D.C i)) ≠ D.w o) :
    (D.coord o (D.B i) < D.coord o i ∧ D.coord o i < D.coord o (D.B (D.C i))) ∨
    (D.coord o (D.B (D.C i)) < D.coord o i ∧ D.coord o i < D.coord o (D.B i)) := by
  obtain ⟨u, high⟩ := D.expose o
  have cone := D.inside i o
  unfold dir at cone
  rw [D.wc] at cone
  have mid := (reverse_cone cone u (high _ n) (high _ m) (high _ k)).split (sub_ne_zero.mpr n)
  rw [D.diff o m k, D.diff o m n, D.diff o n k] at mid
  have ne := D.apart o i n m
  have ne' := D.apart o (D.C i) (by rwa [D.wc]) k
  have cc : D.coord o (D.C i) = D.coord o i := by unfold coord; rw [D.wc]
  rw [cc] at ne'
  generalize D.coord o i = x, D.coord o (D.B i) = y, D.coord o (D.B (D.C i)) = z at *
  rcases ne.lt_or_gt with a | a <;> rcases ne'.lt_or_gt with b | b
  · rw [abs_of_pos (sub_pos.mpr a), abs_of_neg (sub_neg.mpr b)] at mid
    rcases le_total y z with le | le
    · rw [abs_of_nonpos (sub_nonpos.mpr le)] at mid; linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr le)] at mid; linarith
  · exact .inr ⟨b,a⟩
  · exact .inl ⟨a,b⟩
  · rw [abs_of_neg (sub_neg.mpr a), abs_of_pos (sub_pos.mpr b)] at mid
    rcases le_total y z with le | le
    · rw [abs_of_nonpos (sub_nonpos.mpr le)] at mid; linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr le)] at mid; linarith

end Boundary

end Fan

section Charges

namespace Boundary

variable {I : Type*} (D : Boundary I W) (o i : I)

open Classical

/-- Split the angle at the pole of each fan triangle as the difference of its two
coordinates. On the two incident sides transfer the coordinate back to the pole. -/
def charge :=
  if D.w i = D.w o then D.coord o (D.B i)
  else if D.w (D.B i) = D.w o then -D.coord o i
  else if D.coord o i < D.coord o (D.B i) then -D.coord o i else D.coord o i

def fan :=
  if D.w i = D.w o then 0 else D.atPoint (D.w o) i

def part := D.fan o i + D.charge o i

def remove := if D.w i = D.w o then π else 0

omit [FiniteDimensional ℝ W] in
theorem cc : D.coord o (D.C i) = D.coord o i := by unfold coord; rw [D.wc]

omit [FiniteDimensional ℝ W] in
theorem anchor (z : D.w i = D.w o) : D.charge o i + D.charge o (D.C i) = D.base i := by
  simp only [charge, D.wc, z, ite_true]
  rcases D.same o i z with rfl | rfl
  · rw [D.firstCoord, D.lastCoord, zero_add]
  · rw [D.c2, D.lastCoord, D.firstCoord, add_zero, base, base, D.c2, angle_comm]

theorem neighbour (m : D.w (D.B i) = D.w o) : D.charge o i + D.charge o (D.C i) = 0 := by
  have n : D.w i ≠ D.w o := fun e => D.step i (m.trans e.symm)
  have k : D.w (D.B (D.C i)) ≠ D.w o := fun e => D.fork i (e.trans m.symm)
  simp only [charge, D.wc, ite_eq_right n, ite_eq_left m, ite_eq_right k, D.cc]
  have opt : D.coord o i = 0 ∨ D.coord o i = D.base o := by
    rcases D.same o (D.B i) m with h | h
    · left
      have s : i = D.B o := (D.b2 i).symm.trans (congrArg D.B h)
      rw [s, D.firstCoord]
    · right
      have s : i = D.B (D.C o) := (D.b2 i).symm.trans (congrArg D.B h)
      rw [s, D.lastCoord]
  rcases opt with e | e
  · simp [e]
  · rw [e, ite_eq_right (D.within o k).2.not_gt, neg_add_cancel]

theorem cancel (n : D.w i ≠ D.w o) : D.charge o i + D.charge o (D.C i) = 0 := by
  by_cases m : D.w (D.B i) = D.w o
  · exact D.neighbour o i m
  by_cases k : D.w (D.B (D.C i)) = D.w o
  · simpa only [D.c2 i, add_comm] using D.neighbour o (D.C i) k
  simp only [charge, D.wc, ite_eq_right n, ite_eq_right m, ite_eq_right k, D.cc]
  rcases D.straddle o i n m k with ⟨le,lt⟩ | ⟨le,lt⟩
  · rw [ite_eq_right le.not_gt, ite_eq_left lt, add_neg_cancel]
  · rw [ite_eq_left lt, ite_eq_right le.not_gt, neg_add_cancel]

/-- At each corner the two fan angles reassemble the polygon angle. -/
theorem corner (i : I) : D.part o i + D.part o (D.C i) = D.base i := by
  unfold part fan
  rw [D.wc]
  by_cases m : D.w i = D.w o
  · rw [ite_eq_left m, ite_eq_left m, zero_add, zero_add, D.anchor o i m]
  rw [ite_eq_right m, ite_eq_right m, base, (D.inside i o).split (sub_ne_zero.mpr (Ne.symm m))]
  simp only [atPoint, D.wc]
  linarith [D.cancel o i m, angle_comm (D.w o - D.w i) (D.dir (D.C i))]

end Boundary

end Charges

section Total

namespace Boundary

variable {I : Type*} (D : Boundary I W) (o i : I)

open Classical

omit [FiniteDimensional ℝ W] in
theorem incident (z : D.w i = D.w o) :
    D.part o i + D.part o (D.B i) = π - (D.remove o i + D.remove o (D.B i)) := by
  have n : D.w (D.B i) ≠ D.w o := fun e => D.step i (e.trans z.symm)
  simp only [part, fan, remove, charge, D.b2 i, ite_eq_left z, ite_eq_right n]
  have zero : D.atPoint (D.w o) (D.B i) = 0 := by
    unfold atPoint dir
    rw [D.b2 i, ← z, angle_self (sub_ne_zero.mpr (D.step i).symm)]
  rw [zero]
  ring

theorem side : D.part o i + D.part o (D.B i) = π - (D.remove o i + D.remove o (D.B i)) := by
  by_cases n : D.w i = D.w o
  · exact D.incident o i n
  by_cases m : D.w (D.B i) = D.w o
  · simpa only [D.b2 i, add_comm] using D.incident o (D.B i) m
  have t := D.triangle (D.w o) i
  rw [tip, D.diff o n m] at t
  simp only [part, fan, remove, charge, D.b2 i, ite_eq_right n, ite_eq_right m]
  rcases (D.apart o i n m).lt_or_gt with le | le
  · rw [ite_eq_left le, ite_eq_right le.not_gt]
    rw [abs_of_neg (sub_neg.mpr le)] at t
    linarith
  · rw [ite_eq_right le.not_gt, ite_eq_left le]
    rw [abs_of_pos (sub_pos.mpr le)] at t
    linarith

variable [Fintype I]

omit [FiniteDimensional ℝ W] in
theorem count_pole : ∑ i, D.remove o i = 2 * π := by
  have f (i) : D.remove o i = (if i = o then π else 0) + (if i = D.C o then π else 0) := by
    by_cases h : D.w i = D.w o
    · rcases D.same o i h with rfl | rfl
      · simp [remove, (D.cn i).symm]
      · simp [remove, D.wc, D.cn]
    have n : i ≠ o := fun e => h (congrArg D.w e)
    have m : i ≠ D.C o := fun e => h ((congrArg D.w e).trans (D.wc o))
    simp [remove, h, n, m]
  simp_rw [f]
  rw [Finset.sum_add_distrib]
  simp [two_mul]

omit [FiniteDimensional ℝ W] in
theorem over_pairs {f : I → I} (inv : Involutive f) (g : I → ℝ) :
    (∑ i, (g i + g (f i))) = 2 * ∑ i, g i := by
  rw [Finset.sum_add_distrib, two_mul]
  exact congrArg ((∑ i, g i) + ·) (Equiv.sum_comp (inv.toPerm f) g)

include o in
/-- Every corner is counted twice. The fan based at o omits the two sides at o,
each with two orientations. Thus the usual (n−2)π sum appears here doubled. -/
theorem angle_sum : (∑ i, D.base i) = (∑ _ : I, π) - 4 * π := by
  have f := congrArg (fun g : I → ℝ => ∑ i, g i) (funext (D.corner o))
  have g := congrArg (fun g : I → ℝ => ∑ i, g i) (funext (D.side o))
  rw [over_pairs D.c2] at f
  rw [over_pairs D.b2, Finset.sum_sub_distrib, over_pairs D.b2, D.count_pole] at g
  linarith

omit [FiniteDimensional ℝ W] [Fintype I] in
/-- The cut plane supplies a linear form vanishing on both side directions
and nonzero on the third ray. This is precisely where separation is strict. -/
theorem comparison (v : W) (u : W →ₗ[ℝ] ℝ) (r : ℝ) (high : r < u v)
    (level : ∀ i, u (D.w i) = r) :
    D.base i < D.atPoint v i + D.atPoint v (D.C i) := by
  have sp : Spatial (D.dir i) (D.dir (D.C i)) (v - D.w i) := by
    intro a b c e
    have z (j) : u (D.dir j) = 0 := by rw [dir, map_sub, level, level, sub_self]
    have eq := congrArg u e
    simp only [map_add, map_smul, smul_eq_mul, z, mul_zero, zero_add, map_zero,
      map_sub, level] at eq
    have hc := (mul_eq_zero.mp eq).resolve_right (sub_ne_zero.mpr high.ne')
    rw [hc, zero_smul, add_zero] at e
    exact ⟨(D.rays i a b e).1, (D.rays i a b e).2, hc⟩
  unfold base atPoint
  rw [D.wc, angle_comm (D.dir (D.C i))]
  exact three_rays sp

include o in
theorem pyramid (v : W) (u : W →ₗ[ℝ] ℝ) (r : ℝ) (high : r < u v)
    (level : ∀ i, u (D.w i) = r) : (∑ i, D.tip v i) < 4 * π := by
  have small : (∑ i, D.base i) < ∑ i, (D.atPoint v i + D.atPoint v (D.C i)) :=
    Finset.sum_lt_sum (fun i _ => (D.comparison i v u r high level).le)
      ⟨o, Finset.mem_univ _, D.comparison o v u r high level⟩
  rw [D.angle_sum o, over_pairs D.c2] at small
  have t := congrArg (fun g : I → ℝ => ∑ i, g i) (funext (D.triangle v))
  rw [Finset.sum_add_distrib, over_pairs D.b2] at t
  linarith

end Boundary

end Total

section Lid

variable {P : Solid W} {v : Vertex P}

abbrev Inc (v : Vertex P) := {x : Flag P // x.v = v}
abbrev AtFacet (v : Vertex P) := ↥(through v)

namespace Inc

def B (i : Inc v) : Inc v := ⟨b P i.val, i.property⟩
def C (i : Inc v) : Inc v := ⟨c P i.val, i.property⟩

theorem b2 : Involutive (B (v := v)) := fun i => Subtype.ext ((b P).twice i.val)
theorem c2 : Involutive (C (v := v)) := fun i => Subtype.ext ((c P).twice i.val)

omit [FiniteDimensional ℝ W] in
theorem at_edge (i : Inc v) : v.val ∈ i.val.e.val :=
  (congrArg (fun w : Vertex P => w.val ∈ i.val.e.val) i.property).mp i.val.ve

def face (i : Inc v) : AtFacet v := ⟨i.val.f, i.val.ef (at_edge i)⟩

omit [FiniteDimensional ℝ W] in
theorem forEdge (i : Inc v) : i.val.e.val ∈ rankAt P.body v.val 1 :=
  ⟨i.val.e.property.1, at_edge i, i.val.e.property.2⟩

omit [FiniteDimensional ℝ W] in
theorem forFacet (i : Inc v) : i.val.f.val ∈ rankAt P.body v.val 2 :=
  ⟨i.val.f.property.1, i.val.ef (at_edge i), i.val.f.property.2⟩

theorem changed (i : Inc v) : (B i).val.e ≠ i.val.e :=
  fun e => (b P).move _ (Geometry.Flag.ext rfl e rfl)

theorem switched (i : Inc v) : (C i).val.f ≠ i.val.f :=
  fun e => (c P).move _ (Geometry.Flag.ext rfl rfl e)

theorem eq_face (i j : Inc v) (eq : face j = face i) : j = i ∨ j = B i :=
  (by_b i.val j.val (j.property.trans i.property.symm) (congrArg Subtype.val eq)).imp
    Subtype.ext Subtype.ext

theorem eq_edge (i j : Inc v) (eq : j.val.e = i.val.e) : j = i ∨ j = C i :=
  (by_c i.val j.val (j.property.trans i.property.symm) eq).imp Subtype.ext Subtype.ext

theorem onto : Surjective (face (v := v)) := by
  intro F
  obtain ⟨x, e, f⟩ := choose_vf v F.val F.property
  exact ⟨⟨x,e⟩, Subtype.ext f⟩

theorem exists_inc (v : Vertex P) : Nonempty (Inc v) := by
  obtain ⟨x, h⟩ := onto_v v
  exact ⟨⟨x,h⟩⟩

end Inc

structure Lid (v : Vertex P) where
  u : W →ₗ[ℝ] ℝ
  r : ℝ
  hi : r < u v.val
  lo : ∀ w ∈ P.body.extremePoints ℝ, w ≠ v.val → u w < r

namespace Lid
open Inc

theorem exists_lid (v : Vertex P) : Nonempty (Lid v) := by
  obtain ⟨_,u,r,_,hi,lo⟩ := Flags.exists_plane P.poly P.three v.property
  exact ⟨⟨u,r,hi,lo⟩⟩

variable (L : Lid v)

def H := {x | L.u x = L.r}

theorem fig : Figure P.body v.val L.H :=
  Flags.every_plane P.poly P.three v.property ⟨L.u,L.r,rfl,L.hi,L.lo⟩

def w (i : Inc v) : W := (L.fig.corners.1 (forEdge i)).choose

theorem vertex (i : Inc v) : L.w i ∈ (P.body ∩ L.H).extremePoints ℝ :=
  (L.fig.corners.1 (forEdge i)).choose_spec.1

theorem corner (i : Inc v) : i.val.e.val ∩ L.H = {L.w i} :=
  (L.fig.corners.1 (forEdge i)).choose_spec.2

theorem edge (i : Inc v) : L.w i ∈ i.val.e.val :=
  ((L.corner i).symm.subset (mem_singleton _)).1

theorem level (i : Inc v) : L.u (L.w i) = L.r := (L.vertex i).1.2

theorem neq (i : Inc v) : L.w i ≠ v.val :=
  fun e => L.hi.ne ((L.level i).symm.trans (congrArg L.u e))

theorem equal (i j : Inc v) (e : L.w j = L.w i) : j.val.e = i.val.e := by
  apply Subtype.ext
  exact L.fig.corners.2.1 (forEdge j) (forEdge i)
    ((L.corner j).trans ((congrArg singleton e).trans (L.corner i).symm))

theorem step (i : Inc v) : L.w (B i) ≠ L.w i := fun e => changed i (L.equal i _ e)

theorem wc (i : Inc v) : L.w (C i) = L.w i :=
  singleton_injective ((L.corner (C i)).symm.trans (L.corner i))

theorem on_side (i : Inc v) : L.w i ∈ i.val.f.val ∩ L.H := ⟨i.val.ef (L.edge i), L.level i⟩

theorem segment_eq (i : Inc v) :
    i.val.f.val ∩ L.H = segment ℝ (L.w i) (L.w (B i)) := by
  have side := L.fig.sides.1 (forFacet i)
  apply eq_segment (face_polytope L.fig.poly side.1) side.2.le _ _ (L.step i).symm
  · rw [face_vertices side.1]
    exact ⟨L.vertex i, L.on_side i⟩
  · rw [face_vertices side.1]
    exact ⟨L.vertex (B i), L.on_side (B i)⟩

theorem fork (i : Inc v) : L.w (B (C i)) ≠ L.w (B i) := by
  intro e
  apply switched i
  apply Subtype.ext
  apply L.fig.sides.2.1 (forFacet (C i)) (forFacet i)
  change (C i).val.f.val ∩ L.H = i.val.f.val ∩ L.H
  rw [L.segment_eq, L.segment_eq, L.wc, e]

theorem support (i : Inc v) :
    ∃ d : W →ₗ[ℝ] ℝ, d (L.w (B i)) = d (L.w i) ∧
      ∀ j, L.w j ≠ L.w i → L.w j ≠ L.w (B i) → d (L.w j) < d (L.w i) := by
  obtain ⟨-, d, eq⟩ := (L.fig.sides.1 (forFacet i)).1
  have mx := (eq.subset (L.on_side i)).2
  have my := (eq.subset (L.on_side (B i))).2
  refine ⟨d, le_antisymm (mx _ (L.vertex _).1) (my _ (L.vertex _).1), fun j n m =>
    lt_of_le_of_ne (mx _ (L.vertex _).1) fun tie => ?_⟩
  have here : L.w j ∈ i.val.f.val ∩ L.H := eq.symm.subset
    ⟨(L.vertex j).1, fun t ht => (mx t ht).trans tie.ge⟩
  have sub := (L.fig.incidence _ (forEdge j) _ (forFacet i)).mp
    (by rw [L.corner]; exact singleton_subset_iff.mpr here)
  let k : Inc v := ⟨⟨v,j.val.e,i.val.f,at_edge j,sub⟩,rfl⟩
  have wk : L.w j = L.w k := singleton_injective ((L.corner j).symm.trans (L.corner k))
  rcases eq_face i k rfl with e | e
  · exact n (wk.trans (congrArg L.w e))
  · exact m (wk.trans (congrArg L.w e))

def boundary : Boundary (Inc v) W where
  B := B
  C := C
  b2 := b2
  c2 := c2
  w := L.w
  wc := L.wc
  step := L.step
  fork := L.fork
  same i j e := eq_edge i j (L.equal i j e)
  Q := P.body ∩ L.H
  poly := L.fig.poly
  two := L.fig.two
  vertex := L.vertex
  support := L.support

end Lid

end Lid

section Apex

variable {P : Solid W} {v : Vertex P}

open Inc

/-- The other endpoint of the original edge, independent of any cut. -/
def endpoint (i : Inc v) : W :=
  (DehnSommerville.edge_ends P.poly v.property
    (show i.val.e.val ∈ edgesAt P.body v.val from
      ⟨i.val.e.property.1, i.val.e.property.2, at_edge i⟩)).choose

theorem endpoints (i : Inc v) :
    endpoint i ∈ P.body.extremePoints ℝ ∧ endpoint i ≠ v.val ∧
      i.val.e.val = segment ℝ v.val (endpoint i) :=
  (DehnSommerville.edge_ends P.poly v.property
    (show i.val.e.val ∈ edgesAt P.body v.val from
      ⟨i.val.e.property.1, i.val.e.property.2, at_edge i⟩)).choose_spec

def opening (i : Inc v) := angle (endpoint i - v.val) (endpoint (B i) - v.val)

/-- At v in the polygon F there are two incident edges. Use the rays to their
other endpoints in either order. -/
def alpha (F : AtFacet v) := opening (Inc.onto F).choose

theorem alpha_eq (i : Inc v) : alpha (face i) = opening i := by
  unfold alpha
  rcases eq_face i _ (Inc.onto (face i)).choose_spec with h | h
  · rw [h]
  · rw [h, opening, b2 i, angle_comm]; rfl

theorem Lid.ray (L : Lid v) (i : Inc v) :
    ∃ t : ℝ, 0 < t ∧ L.w i - v.val = t • (endpoint i - v.val) := by
  have m := L.edge i
  rw [(endpoints i).2.2] at m
  obtain ⟨a,t,_,ht,s,e⟩ := m
  have eq : L.w i - v.val = t • (endpoint i - v.val) := by
    rw [← e, show a = 1 - t by linarith]
    module
  refine ⟨t, ht.lt_of_ne (fun z => L.neq i (sub_eq_zero.mp ?_)), eq⟩
  rw [← z, zero_smul] at eq
  exact eq

theorem Lid.top (L : Lid v) (i : Inc v) : L.boundary.tip v.val i = alpha (face i) := by
  obtain ⟨a, ha, e⟩ := L.ray i
  obtain ⟨b, hb, f⟩ := L.ray (B i)
  change angle (L.w i - v.val) (L.w (B i) - v.val) = _
  rw [alpha_eq, opening, e, f, angle_smul_left_of_pos _ _ ha, angle_smul_right_of_pos _ _ hb]

/-- Every facet at v contributes exactly two orientations of a base side. -/
theorem twice_sum (v : Vertex P) [Fintype (Inc v)] [Fintype (AtFacet v)] :
    (∑ i : Inc v, alpha (face i)) = 2 * ∑ F : AtFacet v, alpha F := by
  classical
  rw [← Fintype.sum_fiberwise face, Finset.mul_sum]
  refine Finset.sum_congr rfl fun F _ => ?_
  obtain ⟨i,rfl⟩ := Inc.onto F
  have card : Nat.card {j : Inc v // face j = face i} = 2 := by
    let x : {j : Inc v // face j = face i} := ⟨i,rfl⟩
    let y : {j : Inc v // face j = face i} := ⟨B i,rfl⟩
    refine Nat.card_eq_two_iff.mpr ⟨x, y, fun e => changed i ?_, eq_univ_of_forall ?_⟩
    · exact congrArg (fun z : {j : Inc v // face j = face i} => z.val.val.e) e.symm
    · intro z
      exact mem_insert_iff.mpr ((eq_face i _ z.property).imp Subtype.ext Subtype.ext)
  calc
    _ = ∑ _ : {j : Inc v // face j = face i}, alpha (face i) :=
      Finset.sum_congr rfl (fun z _ => congrArg alpha z.property)
    _ = _ := by simp [← Nat.card_eq_fintype_card, card]

/-- Euclid XI.21. Apply the polygon calculation to the real section, with the
two involutions induced by the edge and facet exchanges of the solid. -/
theorem bound (v : Vertex P) [Fintype (AtFacet v)] :
    (∑ F : AtFacet v, alpha F) < 2 * π := by
  let := Fintype.ofFinite (Inc v)
  obtain ⟨L⟩ := Lid.exists_lid v
  obtain ⟨o⟩ := exists_inc v
  have h := L.boundary.pyramid o v.val L.u L.r L.hi L.level
  simp_rw [L.top] at h
  rw [twice_sum] at h
  linarith

end Apex

section Squares

variable {P : Solid W} {v : Vertex P}

open Inc

/-- The closed parallelogram based at p with side vectors x and y. -/
def patch (p x y : W) : Set W :=
  {z | ∃ a ∈ Icc (0:ℝ) 1, ∃ b ∈ Icc (0:ℝ) 1, z = p + a • x + b • y}

def SquareAt (p : W) (S : Set W) : Prop :=
  ∃ x y : W, x ≠ 0 ∧ ‖x‖ = ‖y‖ ∧ ⟪x,y⟫ = 0 ∧ S = patch p x y

omit [FiniteDimensional ℝ W] in
theorem patch_swap (p x y : W) : patch p x y = patch p y x := by
  ext z
  constructor <;> rintro ⟨a, ha, b, hb, rfl⟩ <;> exact ⟨b,hb,a,ha,by abel⟩

omit [FiniteDimensional ℝ W] in
theorem patch_edge {p x y : W} (ortho : ⟪x,y⟫ = 0) (ny : y ≠ 0) :
    IsFace (patch p x y) (segment ℝ p (p + x)) := by
  have v0 : p ∈ patch p x y := ⟨0,left_mem_Icc.mpr zero_le_one,
    0,left_mem_Icc.mpr zero_le_one,by simp⟩
  let d := -(innerₗ W y)
  have form (a b : ℝ) : d (p + a • x + b • y) = d p - b * ‖y‖ ^ 2 := by
    simp [d, inner_add_right, real_inner_smul_right, real_inner_comm x y,
      ortho]
    ring
  refine ⟨⟨p,left_mem_segment _ _ _⟩, d, ?_⟩
  rw [segment_eq_image', add_sub_cancel_left]
  ext z
  constructor
  · rintro ⟨a,ha,rfl⟩
    refine ⟨⟨a,ha,0,left_mem_Icc.mpr zero_le_one,by simp⟩, ?_⟩
    rintro _ ⟨b,hb,c,hc,rfl⟩
    rw [form]
    have e := form a 0
    simp only [zero_smul, add_zero, zero_mul, sub_zero] at e
    rw [e]
    exact sub_le_self _ (mul_nonneg hc.1 (sq_nonneg _))
  · rintro ⟨⟨a,ha,b,hb,rfl⟩,top⟩
    have le := top _ v0
    rw [form] at le
    have bz : b = 0 := by
      by_contra n
      linarith [mul_pos (hb.1.lt_of_ne (Ne.symm n)) (sq_pos_of_pos (norm_pos_iff.mpr ny))]
    exact ⟨a,ha,by simp [bz]⟩

/-- A side of the polygon F picks out one of its two oriented flags at v. -/
theorem find_side (F : AtFacet v) {x : W} (nx : x ≠ 0)
    (side : IsFace F.val.val (segment ℝ v.val (v.val + x))) :
    ∃ i : Inc v, face i = F ∧ endpoint i - v.val = x := by
  have n : v.val ≠ v.val + x := fun e => nx (by simpa using e.symm)
  obtain ⟨he, sub⟩ := (face_iff P.poly F.val.property.1 _).mp side
  let e : Edge P := ⟨_,he,Shared2.dim_segment n⟩
  let i : Inc v := ⟨⟨v,e,F.val,left_mem_segment ℝ _ _,sub⟩,rfl⟩
  have ends := endpoints i
  have adj : Adj P.body v.val (endpoint i) :=
    ⟨ends.2.1.symm, by rw [← ends.2.2]; exact i.val.e.property.1⟩
  have eq := Shared2.edge_inj ends.1 adj (show Adj P.body v.val (v.val + x) from ⟨n,he⟩)
    ends.2.2.symm
  exact ⟨i,rfl,by rw [eq, add_sub_cancel_left]⟩

theorem square_right (F : AtFacet v) (sq : SquareAt v.val F.val.val) : alpha F = π/2 := by
  obtain ⟨x,y,nx,len,ortho,e⟩ := sq
  have ny := norm_ne_zero_iff.mp (len ▸ norm_ne_zero_iff.mpr nx : ‖y‖ ≠ 0)
  obtain ⟨i, fi, dx⟩ := find_side F nx (by rw [e]; exact patch_edge ortho ny)
  obtain ⟨j, fj, dy⟩ := find_side F ny (by
    rw [e, patch_swap]
    exact patch_edge ((real_inner_comm x y).trans ortho) nx)
  have n : j ≠ i := by
    rintro rfl
    have xy := dx.symm.trans dy
    rw [← xy, real_inner_self_eq_norm_sq] at ortho
    exact (sq_pos_of_pos (norm_pos_iff.mpr nx)).ne' ortho
  have eq := (eq_face i j (fj.trans fi.symm)).resolve_left n
  rw [← fi, alpha_eq, opening, ← eq, dx, dy]
  exact (inner_eq_zero_iff_angle_eq_pi_div_two x y).mp ortho

/-- Four square facets cannot meet. -/
theorem max_three (v : Vertex P) :
    Nat.card {F : AtFacet v // SquareAt v.val F.val.val} ≤ 3 := by
  classical
  let := Fintype.ofFinite (AtFacet v)
  let T := Finset.univ.filter (fun F : AtFacet v => SquareAt v.val F.val.val)
  have card : Nat.card {F : AtFacet v // SquareAt v.val F.val.val} = T.card := by
    simp [Nat.card_eq_fintype_card, Fintype.card_subtype, T]
  rw [card]
  have low : (T.card : ℝ) * (π/2) ≤ ∑ F : AtFacet v, alpha F := calc
    _ = ∑ _ ∈ T, π/2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ F ∈ T, alpha F :=
      Finset.sum_congr rfl fun F h => (square_right F (Finset.mem_filter.mp h).2).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
      angle_nonneg _ _
  by_contra! h
  have four : (4 : ℝ) ≤ T.card := by exact_mod_cast (show 4 ≤ T.card by omega)
  nlinarith [bound v, Real.pi_pos]

omit [FiniteDimensional ℝ W] in
theorem square_dim {p : W} {S : Set W} (sq : SquareAt p S) : dim S = 2 := by
  obtain ⟨x,y,nx,e,ortho,rfl⟩ := sq
  have ny := norm_ne_zero_iff.mp (e ▸ norm_ne_zero_iff.mpr nx : ‖y‖ ≠ 0)
  have lin : LinearIndependent ℝ ![x,y] := by
    refine linearIndependent_fin2.mpr ⟨ny, fun r h => ?_⟩
    change r • y = x at h
    have z := congrArg (innerₗ W x) h
    rw [innerₗ_apply_apply, innerₗ_apply_apply, real_inner_smul_right, ortho, mul_zero,
      real_inner_self_eq_norm_sq] at z
    exact (sq_pos_of_pos (norm_pos_iff.mpr nx)).ne z
  have size := finrank_span_eq_card lin
  rw [Matrix.range_cons_cons_empty, Fintype.card_fin] at size
  have l0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have r1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hp : p ∈ patch p x y := ⟨0,l0,0,l0,by simp⟩
  have hx : p + x ∈ patch p x y := ⟨1,r1,0,l0,by simp⟩
  have hy : p + y ∈ patch p x y := ⟨0,l0,1,r1,by simp⟩
  have eq : vectorSpan ℝ (patch p x y) = Submodule.span ℝ {x,y} := by
    apply le_antisymm
    · rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨z,⟨a,_,b,_,rfl⟩,t,⟨c,_,d,_,rfl⟩,rfl⟩
      exact Submodule.mem_span_pair.mpr ⟨a-c,b-d,by simp only [vsub_eq_sub]; module⟩
    · apply Submodule.span_le.mpr
      refine insert_subset ?_ (singleton_subset_iff.mpr ?_)
      · change x ∈ vectorSpan ℝ (patch p x y)
        simpa only [vsub_eq_sub, add_sub_cancel_left] using vsub_mem_vectorSpan ℝ hx hp
      · change y ∈ vectorSpan ℝ (patch p x y)
        simpa only [vsub_eq_sub, add_sub_cancel_left] using vsub_mem_vectorSpan ℝ hy hp
  rw [dim,eq,size]

end Squares

section Panels

open Module

namespace Example

open DehnAngle (Space)
open DehnCube (cube co co_apply cube_polytope)

/-- The three coordinate directions in the ordinary unit cube. -/
def axis (i : Fin 3) : Space := EuclideanSpace.single i 1

theorem ev (i j : Fin 3) : axis i j = if j = i then 1 else 0 := by simp [axis]

theorem unit (i : Fin 3) : ‖axis i‖ = 1 := by simp [axis]

theorem zero : (0 : Space) ∈ cube 1 := fun _ => ⟨le_rfl, zero_le_one⟩

theorem axes (i : Fin 3) : axis i ∈ cube 1 := by
  intro j
  rw [ev]
  split <;> norm_num

theorem three : dim (cube 1) = 3 := by
  have full : vectorSpan ℝ (cube 1) = ⊤ := by
    refine eq_top_iff.mpr fun x _ => ?_
    have m (i) : axis i ∈ vectorSpan ℝ (cube 1) := by
      simpa only [vsub_eq_sub, sub_zero] using vsub_mem_vectorSpan ℝ (axes i) zero
    have e : x = x 0 • axis 0 + x 1 • axis 1 + x 2 • axis 2 := by
      ext i
      fin_cases i <;> simp [axis]
    rw [e]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (m 0))
      (Submodule.smul_mem _ _ (m 1))) (Submodule.smul_mem _ _ (m 2))
  rw [dim, full, finrank_top, finrank_euclideanSpace_fin]

theorem origin : (0 : Space) ∈ (cube 1).extremePoints ℝ := by
  have h : IsFace (cube 1) {0} := by
    refine ⟨singleton_nonempty _, -(co 0 + co 1 + co 2), ?_⟩
    ext x
    simp only [mem_singleton_iff, mem_ofPred_eq, LinearMap.neg_apply, LinearMap.add_apply, co_apply]
    constructor
    · rintro rfl
      refine ⟨zero, fun y hy => ?_⟩
      simp only [PiLp.zero_apply]
      linarith [(hy 0).1, (hy 1).1, (hy 2).1]
    · rintro ⟨hx, top⟩
      have le := top _ zero
      simp only [PiLp.zero_apply] at le
      ext i
      fin_cases i <;> simp only [PiLp.zero_apply] <;> norm_num <;>
        linarith [(hx 0).1, (hx 1).1, (hx 2).1]
  obtain ⟨x, hx, e⟩ := (face_dim_zero (cube_polytope 1) _).mp ⟨h,dim_singleton _⟩
  rwa [singleton_injective e]

def panel (i : Fin 3) := {x : Space | x ∈ cube 1 ∧ x i = 0}

theorem flat (i : Fin 3) : IsFace (cube 1) (panel i) := by
  refine ⟨⟨0, zero, rfl⟩, -co i, ?_⟩
  ext x
  constructor
  · rintro ⟨hx,eq⟩
    exact ⟨hx,fun y hy => neg_le_neg ((show x i = 0 from eq).le.trans (hy i).1)⟩
  · rintro ⟨hx,top⟩
    exact ⟨hx,le_antisymm (neg_le_neg_iff.mp (top _ zero)) (hx i).1⟩

theorem isSquare (i : Fin 3) : SquareAt 0 (panel i) := by
  obtain ⟨j,k,ji,ki,jk,cases⟩ :
      ∃ j k : Fin 3, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧ ∀ l, l = i ∨ l = j ∨ l = k := by
    fin_cases i <;> decide
  refine ⟨axis j,axis k,norm_ne_zero_iff.mp (by rw [unit]; exact one_ne_zero),
    (unit j).trans (unit k).symm, ?_, ?_⟩
  · simp [axis, EuclideanSpace.inner_single_left, jk]
  ext x
  constructor
  · rintro ⟨hx, eq⟩
    refine ⟨x j,hx j,x k,hx k,?_⟩
    ext l
    rcases cases l with rfl | rfl | rfl <;> simp [axis,eq,ji.symm,ki.symm,jk,jk.symm]
  · rintro ⟨a,ha,b,hb,rfl⟩
    constructor
    · intro l
      rcases cases l with rfl | rfl | rfl <;>
        simp [axis,ji.symm,ki.symm,jk,jk.symm, ha.1,ha.2,hb.1,hb.2]
    · simp [axis,ji.symm,ki.symm]

def solid : Solid Space := ⟨cube 1, cube_polytope 1, three⟩
def vertex : Vertex solid := ⟨0,origin⟩
def square (i : Fin 3) : AtFacet vertex :=
  ⟨⟨panel i, flat i, square_dim (isSquare i)⟩, zero, rfl⟩

theorem distinct : Injective square := by
  intro i j e
  by_contra n
  have eq : panel i = panel j := congrArg (fun F : AtFacet vertex => F.val.val) e
  have m : axis i ∈ panel j := ⟨axes i, by rw [ev, ite_eq_right (Ne.symm n)]⟩
  have z : axis i i = 0 := (eq.symm.subset m).2
  simp [ev] at z

theorem three_squares :
    Nat.card {F : AtFacet vertex // SquareAt vertex.val F.val.val} = 3 := by
  let f : Fin 3 → {F : AtFacet vertex // SquareAt vertex.val F.val.val} :=
    fun i => ⟨square i, isSquare i⟩
  have inj : Injective f := fun _ _ e => distinct (congrArg Subtype.val e)
  refine le_antisymm (max_three vertex) ?_
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f inj

end Example

/-- The angular defect at every vertex is strictly positive.
Three squares can occur (at the origin in the unit cube), four cannot. -/
theorem certificate (P : Solid W) (v : Vertex P) :
    (let _ := Fintype.ofFinite (AtFacet v)
     (∑ F : AtFacet v, alpha F) < 2 * π) ∧
    Nat.card {F : AtFacet v // SquareAt v.val F.val.val} ≤ 3 ∧
    ∃ (R : Solid (EuclideanSpace ℝ (Fin 3))) (w : Vertex R),
      Nat.card {F : AtFacet w // SquareAt w.val F.val.val} = 3 := by
  refine ⟨?_, max_three v, Example.solid, Example.vertex, Example.three_squares⟩
  let := Fintype.ofFinite (AtFacet v)
  exact bound v

end Panels

end
end Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis3.CornerAngles
