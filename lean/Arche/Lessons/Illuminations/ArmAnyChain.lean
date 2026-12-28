import Arche.Lessons.GeoCauchy.ArmRemove
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-! The arm lemma for an arbitrary second chain (geo.cauchy.arm-any-chain), and Cauchy's arm lemma
as a special case (geo.cauchy.arm.proof-extend-two-sides).

The first polygon `p 0, …, p (n-1)` is convex in the sphere of `ℝ³`; the second chain consists of
unit vectors of any real inner product space `F`. The proof extends the sides `p (n-1) p 0` and `p 2 p 1`
until they meet in a point `N`. The indices are smaller by one than those of the atom. -/

open InnerProductGeometry Real
open scoped RealInnerProductSpace
namespace Arche.Lessons.Illuminations.ArmAnyChain
open GeoCauchy.Shared GeoCauchy.Polygon GeoCauchy.ArmRemove

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-! ### Angles on the unit sphere of `F` -/

/-- The orthogonal projection to the complement of the unit vector `x`; `proj` for any space. -/
def projF (x p : F) : F := p - ⟪x, p⟫ • x

/-- The angle at `x` between the great arcs from `x` to `p` and to `q`; `ang` for any space. -/
def angF (x p q : F) : ℝ := angle (projF x p) (projF x q)

/-- In `ℝ³` this is the angle used for polygons. -/
lemma angF_eq (x p q : E) : angF x p q = ang x p q := rfl

lemma inner_projF {x : F} (h : ‖x‖ = 1) (p q : F) :
    ⟪projF x p, projF x q⟫ = ⟪p, q⟫ - ⟪x, p⟫ * ⟪x, q⟫ := by
  have e : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h, one_pow]
  simp only [projF, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, e,
    real_inner_comm x p]
  ring

/-- The law of cosines, in every dimension. -/
lemma cosinesF {x : F} (h : ‖x‖ = 1) (p q : F) :
    ⟪p, q⟫ = ⟪x, p⟫ * ⟪x, q⟫ + ‖projF x p‖ * ‖projF x q‖ * cos (angF x p q) := by
  have := inner_projF h p q
  rw [← cos_angle_mul_norm_mul_norm] at this
  unfold angF; linarith

lemma cos_angle_unit {x y : F} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : cos (angle x y) = ⟪x, y⟫ := by
  rw [← cos_angle_mul_norm_mul_norm x y, hx, hy]; ring

lemma norm_projF {x p : F} (h : ‖x‖ = 1) (hp : ‖p‖ = 1) : ‖projF x p‖ = √(1 - ⟪x, p⟫ ^ 2) := by
  rw [← sqrt_sq (norm_nonneg (projF x p)), ← real_inner_self_eq_norm_sq, inner_projF h,
    real_inner_self_eq_norm_sq, hp]
  congr 1; ring

/-- `projF x` of `d x - c y`: the direction is opposite to that of `y`. -/
lemma projF_left {x : F} (h : ‖x‖ = 1) (y : F) (c d : ℝ) :
    projF x (d • x - c • y) = (-c) • projF x y := by
  have e : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h, one_pow]
  simp only [projF, inner_sub_right, real_inner_smul_right, e]; module

/-- `projF y` of `d x - c y`: the direction is that of `x`. -/
lemma projF_right {y : F} (h : ‖y‖ = 1) (x : F) (c d : ℝ) :
    projF y (d • x - c • y) = d • projF y x := by
  have e : ⟪y, y⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h, one_pow]
  simp only [projF, inner_sub_right, real_inner_smul_right, e]; module

/-- Beyond `x`, on the great circle from `y` to `x`, the angle is the supplementary one. -/
lemma angF_left {x : F} (h : ‖x‖ = 1) (y z : F) {c : ℝ} (d : ℝ) (hc : 0 < c) :
    angF x z (d • x - c • y) = π - angF x y z := by
  unfold angF
  rw [projF_left h, angle_smul_right_of_neg _ _ (neg_neg_of_pos hc), angle_neg_right, angle_comm]

/-- On the arc beyond `x` the angle at `y` does not change. -/
lemma angF_right {y : F} (h : ‖y‖ = 1) (x z : F) (c : ℝ) {d : ℝ} (hd : 0 < d) :
    angF y z (d • x - c • y) = angF y z x := by
  unfold angF
  rw [projF_right h, angle_smul_right_of_pos _ _ hd]

lemma le_iff_cos {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] (v w : F) (v' w' : G) :
    angle v w ≤ angle v' w' ↔ cos (angle v' w') ≤ cos (angle v w) :=
  (strictAntiOn_cos.le_iff_ge ⟨angle_nonneg _ _, angle_le_pi _ _⟩
    ⟨angle_nonneg _ _, angle_le_pi _ _⟩).symm

/-- geo.cauchy.arm-any-chain.proof, Step 1. Two sides are fixed; the third side is a strictly
increasing function of the angle between them. The two triangles may lie in different spaces, and
`hp`, `hq` say that the two sides are neither `0` nor `π`. -/
lemma hingeF {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] {x p q : F} {x' p' q' : G}
    (hx : ‖x‖ = 1) (up : ‖p‖ = 1) (uq : ‖q‖ = 1) (hx' : ‖x'‖ = 1) (up' : ‖p'‖ = 1) (uq' : ‖q'‖ = 1)
    (hp : projF x p ≠ 0) (hq : projF x q ≠ 0) (ep : ⟪x, p⟫ = ⟪x', p'⟫) (eq : ⟪x, q⟫ = ⟪x', q'⟫) :
    (angle p q ≤ angle p' q' ↔ angF x p q ≤ angF x' p' q') ∧
    (angle p' q' ≤ angle p q ↔ angF x' p' q' ≤ angF x p q) := by
  have np : ‖projF x' p'‖ = ‖projF x p‖ := by rw [norm_projF hx up, norm_projF hx' up', ep]
  have nq : ‖projF x' q'‖ = ‖projF x q‖ := by rw [norm_projF hx uq, norm_projF hx' uq', eq]
  have pos := mul_pos (norm_pos_iff.mpr hp) (norm_pos_iff.mpr hq)
  constructor <;>
  · unfold angF
    rw [le_iff_cos, le_iff_cos, cos_angle_unit up uq, cos_angle_unit up' uq', cosinesF hx p q,
      cosinesF hx' p' q', np, nq, ← ep, ← eq, add_le_add_iff_left, mul_le_mul_iff_right₀ pos]
    rfl

/-! ### The point `N` -/

/-- The linear relation between four vectors of `ℝ³`. -/
lemma four (x y z w : E) :
    det y z w • x - det x z w • y + det x y w • z - det x y z • w = 0 := by
  ext i; fin_cases i <;> simp [det_eq] <;> ring

/-- geo.cauchy.arm-any-chain.proof, Step 2. The extended sides meet. The atom finds `c` and `d` by
comparing determinants; here the relation between the four vectors `a, p, q, b` gives them
at once. -/
lemma meet {a p q b : E} (h1 : 0 < det p q b) (h2 : 0 < det a p q) (h3 : 0 < det a p b)
    (h4 : 0 < det a q b) : ∃ (N : E) (l m c d : ℝ), ‖N‖ = 1 ∧ 0 < l ∧ 0 < m ∧ 0 < c ∧ 0 < d ∧
      N = l • a - m • b ∧ N = d • p - c • q := by
  obtain ⟨M, hM⟩ : ∃ M, M = det p q b • a - det a p q • b := ⟨_, rfl⟩
  have hM' : M = det a q b • p - det a p b • q := by
    rw [hM, ← sub_eq_zero, ← four a p q b]; module
  have M0 : M ≠ 0 := by
    rintro rfl
    have : det (det p q b • a - det a p q • b) q b = det p q b * det a q b := by
      simp only [det_eq, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [← hM] at this
    have z : det 0 q b = 0 := by simp [det_eq]
    rw [z] at this
    exact (mul_pos h1 h4).ne this
  have r : 0 < ‖M‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr M0)
  refine ⟨‖M‖⁻¹ • M, _, _, _, _, norm_smul_inv_norm M0, mul_pos r h1, mul_pos r h2, mul_pos r h3,
    mul_pos r h4, ?_, ?_⟩
  · rw [mul_smul, mul_smul, ← smul_sub, ← hM]
  · rw [mul_smul, mul_smul, ← smul_sub, ← hM']

/-- geo.cauchy.arm-any-chain.proof, Step 3. The point `a` lies on the arc from `N` to `b`. -/
lemma arc {N a b : E} (hb : b ≠ 0) {l m : ℝ} (hl : 0 < l) (hm : 0 < m) (e : N = l • a - m • b) :
    angle N b = angle N a + angle a b := by
  have := angle_eq_angle_add_add_angle_add N (smul_ne_zero hm.ne' hb)
  rw [show N + m • b = l • a by rw [e]; module, angle_smul_right_of_pos _ _ hm,
    angle_smul_right_of_pos _ _ hl, angle_smul_right_of_pos _ _ hl, angle_smul_left_of_pos _ _ hm,
    angle_comm b a] at this
  exact this

/-- The list `N, p 2, p 3, …` -/
def cut {V : Type*} (N : V) (p : ℕ → V) (i : ℕ) : V := if i = 0 then N else p (i + 1)

/-- geo.cauchy.arm-any-chain.proof, Step 4. The list `N, p 2, …, p (n-1)` is convex. -/
lemma cut_convex {n : ℕ} (hn : 3 ≤ n) {p : ℕ → E} (C : Convex (n + 1) p) {N : E} (hN : ‖N‖ = 1)
    {l m c d : ℝ} (hl : 0 < l) (hd : 0 < d) (e1 : N = l • p 0 - m • p n)
    (e2 : N = d • p 1 - c • p 2) : Convex n (cut N p) := by
  have A (k : ℕ) (h : 2 < k) (hk : k ≤ n) : 0 < det N (p 2) (p k) := by
    have : det N (p 2) (p k) = d * det (p 1) (p 2) (p k) := by
      rw [e2]; simp only [det_eq, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this]; exact mul_pos hd (C.pos _ _ _ (by omega) h (by omega))
  have B (j : ℕ) (h : 2 ≤ j) (hj : j < n) : 0 < det N (p j) (p n) := by
    have : det N (p j) (p n) = l * det (p 0) (p j) (p n) := by
      rw [e1]; simp only [det_eq, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this]; exact mul_pos hl (C.pos _ _ _ (by omega) hj (by omega))
  have D (j k : ℕ) (h : 2 ≤ j) (jk : j < k) (hk : k ≤ n) : 0 < det N (p j) (p k) := by
    rcases h.eq_or_lt with rfl | h
    · exact A k jk hk
    rcases hk.eq_or_lt with rfl | hk
    · exact B j h.le jk
    have key : det (p 2) (p k) (p n) * det N (p j) (p k) =
        det (p j) (p k) (p n) * det N (p 2) (p k) + det (p 2) (p j) (p k) * det N (p k) (p n) := by
      simp only [det_eq]; ring
    have := add_pos (mul_pos (C.pos j k n jk hk (by omega)) (A k (by omega) hk.le))
      (mul_pos (C.pos 2 j k h jk (by omega)) (B k (by omega) hk))
    rw [← key] at this
    exact pos_of_mul_pos_right this (C.pos 2 k n (by omega) hk (by omega)).le
  refine ⟨hn, fun i hi => ?_, fun i j k ij jk hk => ?_⟩
  · unfold cut; split_ifs
    exacts [hN, C.unit _ (by omega)]
  · unfold cut
    rw [ite_eq_right (by omega : j ≠ 0), ite_eq_right (by omega : k ≠ 0)]
    split_ifs
    exacts [D _ _ (by omega) (by omega) (by omega), C.pos _ _ _ (by omega) (by omega) (by omega)]

/-! ### The induction -/

lemma proj_ne {x p q : E} (d : 0 < det x p q) : projF x p ≠ 0 ∧ projF x q ≠ 0 := by
  rw [← det_proj] at d; exact ne_zero_of_det d.ne'

/-- The claim for polygons with `n` corners and second chains in `F`. -/
def Claim (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] (n : ℕ) : Prop :=
  ∀ (p : ℕ → E) (p' : ℕ → F), Convex n p → (∀ i < n, ‖p' i‖ = 1) →
  (∀ i, i + 1 < n → dist' (p i) (p (i + 1)) = angle (p' i) (p' (i + 1))) →
  (∀ i, 0 < i → i + 1 < n → corner n p i ≤ angF (p' i) (p' (i + 1)) (p' (i - 1))) →
  dist' (p 0) (p (n - 1)) ≤ angle (p' 0) (p' (n - 1)) ∧
  (dist' (p 0) (p (n - 1)) = angle (p' 0) (p' (n - 1)) →
    ∀ i, 0 < i → i + 1 < n → corner n p i = angF (p' i) (p' (i + 1)) (p' (i - 1)))

lemma inner_of_side {x y : E} {x' y' : F} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hx' : ‖x'‖ = 1)
    (hy' : ‖y'‖ = 1) (h : dist' x y = angle x' y') : ⟪x, y⟫ = ⟪x', y'⟫ := by
  rw [← cos_dist hx hy, ← cos_angle_unit hx' hy', h]

/-- The claim for `n = 3` is Step 1. -/
lemma three : Claim F 3 := by
  intro p p' C u' s a
  have u := C.unit
  have m : corner 3 p 1 = angF (p 1) (p 2) (p 0) := corner_mid p one_pos (by norm_num)
  have nz := proj_ne (show 0 < det (p 1) (p 2) (p 0) by
    rw [← det_cycle]; exact C.pos 0 1 2 (by norm_num) (by norm_num) (by norm_num))
  have e0 := inner_of_side (u 0 (by norm_num)) (u 1 (by norm_num)) (u' 0 (by norm_num))
    (u' 1 (by norm_num)) (s 0 (by norm_num))
  have e1 := inner_of_side (u 1 (by norm_num)) (u 2 (by norm_num)) (u' 1 (by norm_num))
    (u' 2 (by norm_num)) (s 1 (by norm_num))
  rw [real_inner_comm, real_inner_comm (p' 1)] at e0
  have H := hingeF (u 1 (by norm_num)) (u 2 (by norm_num)) (u 0 (by norm_num)) (u' 1 (by norm_num))
    (u' 2 (by norm_num)) (u' 0 (by norm_num)) nz.1 nz.2 e1 e0
  rw [← m, angle_comm (p 2), angle_comm (p' 2)] at H
  refine ⟨H.1.mpr (a 1 one_pos (by norm_num)), fun e i i0 hi => ?_⟩
  obtain rfl : i = 1 := by omega
  exact le_antisymm (a 1 one_pos (by norm_num)) (H.2.mp e.ge)

/-- The angles of the list `N, p 2, p 3, …` are those of `p`; at `p 2` this holds because `N` lies
on the extension of the side from `p 2` to `p 1`. -/
lemma cut_ang {p : ℕ → F} (h : ‖p 2‖ = 1) (c : ℝ) {d : ℝ} (hd : 0 < d) {i : ℕ} (i0 : 0 < i) :
    angF (cut (d • p 1 - c • p 2) p i) (cut (d • p 1 - c • p 2) p (i + 1))
      (cut (d • p 1 - c • p 2) p (i - 1)) = angF (p (i + 1)) (p (i + 1 + 1)) (p i) := by
  unfold cut
  rw [ite_eq_right i0.ne', ite_eq_right (by omega : i + 1 ≠ 0)]
  split_ifs with h1
  · obtain rfl : i = 1 := by omega
    exact angF_right h _ _ c hd
  · rw [Nat.sub_add_cancel i0]

/-- geo.cauchy.arm-any-chain.proof, Steps 5 and 6: from `n` corners to `n + 1`. -/
lemma step {n : ℕ} (hn : 3 ≤ n) (ih : Claim F n) : Claim F (n + 1) := by
  intro p p' C u' s a
  have u := C.unit
  obtain ⟨N, l, m, c, d, hN, hl, hm, hc, hd, e1, e2⟩ := meet
    (C.pos 1 2 n (by omega) (by omega) (by omega)) (C.pos 0 1 2 (by omega) (by omega) (by omega))
    (C.pos 0 1 n (by omega) (by omega) (by omega)) (C.pos 0 2 n (by omega) (by omega) (by omega))
  have u0 := u 0 (by omega)
  have u1 := u 1 (by omega)
  have u2 := u 2 (by omega)
  have u0' := u' 0 (by omega)
  have u1' := u' 1 (by omega)
  have u2' := u' 2 (by omega)
  have i01 : ⟪p 1, p 0⟫ = ⟪p' 1, p' 0⟫ := by
    rw [real_inner_comm, inner_of_side u0 u1 u0' u1' (s 0 (by omega)), real_inner_comm]
  have i12 : ⟪p 1, p 2⟫ = ⟪p' 1, p' 2⟫ := inner_of_side u1 u2 u1' u2' (s 1 (by omega))
  -- Step 3
  have old : dist' N (p n) = dist' N (p 0) + dist' (p 0) (p n) :=
    arc (by rintro z; have := u n (by omega); simp [z] at this) hl hm e1
  -- Step 4
  have CN := cut_convex hn C hN hl hd e1 e2
  -- Step 5: the point `N'`, its length and its distances from `p' 1` and `p' 2`
  obtain ⟨N', e2'⟩ : ∃ N', N' = d • p' 1 - c • p' 2 := ⟨_, rfl⟩
  have hN' : ‖N'‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← hN, e2, e2', norm_sub_sq_real, norm_sub_sq_real]
    simp only [norm_smul, real_inner_smul_left, real_inner_smul_right, u1, u2, u1', u2', i12]
  have n1 : ⟪p 1, N⟫ = ⟪p' 1, N'⟫ := by
    simp only [e2, e2', inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, u1, u1',
      i12]
  have n2 : ⟪N, p 2⟫ = ⟪N', p' 2⟫ := by
    simp only [e2, e2', inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, u2, u2',
      i12]
  -- the triangles `p 0, p 1, N` and `p' 0, p' 1, N'`
  have m1 : corner (n + 1) p 1 = angF (p 1) (p 2) (p 0) := corner_mid p one_pos (by omega)
  have nz := proj_ne (show 0 < det (p 1) (p 2) (p 0) by
    rw [← det_cycle]; exact C.pos 0 1 2 (by omega) (by omega) (by omega))
  have nzN : projF (p 1) N ≠ 0 := by
    rw [e2, projF_left u1]; exact smul_ne_zero (neg_ne_zero.mpr hc.ne') nz.1
  obtain ⟨H', H⟩ := hingeF u1 u0 hN u1' u0' hN' nz.2 nzN i01 n1
  have b : angF (p 1) (p 0) N = π - corner (n + 1) p 1 := by rw [e2, angF_left u1 _ _ d hc, m1]
  have b' : angF (p' 1) (p' 0) N' = π - angF (p' 1) (p' 2) (p' 0) := by
    rw [e2', angF_left u1' _ _ d hc]
  rw [b, b', sub_le_sub_iff_left, angle_comm (p' 0), angle_comm (p 0)] at H H'
  have a1 : corner (n + 1) p 1 ≤ angF (p' 1) (p' 2) (p' 0) := a 1 one_pos (by omega)
  have near : angle N' (p' 0) ≤ dist' N (p 0) := H.mpr a1
  -- the chains `N, p 2, …` and `N', p' 2, …`
  have ang1 (i : ℕ) (i0 : 0 < i) (hi : i + 1 < n) :
      corner n (cut N p) i = corner (n + 1) p (i + 1) := by
    rw [corner_mid _ i0 hi, corner_mid p (by omega) (by omega), e2]
    exact cut_ang u2 c hd i0
  have ang2 (i : ℕ) (i0 : 0 < i) :
      angF (cut N' p' i) (cut N' p' (i + 1)) (cut N' p' (i - 1)) =
        angF (p' (i + 1)) (p' (i + 1 + 1)) (p' i) := by
    rw [e2']; exact cut_ang u2' c hd i0
  have far := ih (cut N p) (cut N' p') CN
    (fun i hi => by
      unfold cut; split_ifs
      exacts [hN', u' _ (by omega)])
    (fun i hi => by
      unfold cut
      rw [ite_eq_right (by omega : i + 1 ≠ 0), ite_eq_right (by omega : i + 1 ≠ 0)]
      split_ifs with h
      · subst h
        unfold dist' angle
        rw [hN, hN', u2, u2', n2]
      · exact s (i + 1) (by omega))
    (fun i i0 hi => by
      rw [ang1 i i0 hi, ang2 i i0]
      exact a (i + 1) (by omega) (by omega))
  have end1 : cut N p (n - 1) = p n := by
    unfold cut; rw [ite_eq_right (by omega), Nat.sub_add_cancel (by omega)]
  have end2 : cut N' p' (n - 1) = p' n := by
    unfold cut; rw [ite_eq_right (by omega), Nat.sub_add_cancel (by omega)]
  rw [end1, end2, show cut N p 0 = N from rfl, show cut N' p' 0 = N' from rfl] at far
  -- Step 6: the triangle inequality
  have tri : angle N' (p' n) ≤ angle N' (p' 0) + angle (p' 0) (p' n) :=
    angle_le_angle_add_angle _ _ _
  rw [add_tsub_cancel_right]
  refine ⟨by linarith [far.1], fun e i i0 hi => ?_⟩
  rcases (show i = 1 ∨ 1 < i by omega) with rfl | i1
  · exact le_antisymm a1 (H'.mp (show dist' N (p 0) ≤ angle N' (p' 0) by linarith [far.1]))
  · have := far.2 (by linarith [far.1]) (i - 1) (by omega) (by omega)
    rwa [ang1 _ (by omega) (by omega), ang2 _ (by omega), Nat.sub_add_cancel i0] at this

/-- geo.cauchy.arm-any-chain: the arm lemma for an arbitrary second chain. The polygon
`p 0, …, p (n-1)` is convex; the points `p' i` are unit vectors in any real inner product space,
with the same sides except the last one, and with angles that are not smaller. Then the distance
between the ends is not smaller, and if it is equal, all the angles are equal. The proof is
geo.cauchy.arm-any-chain.proof, by induction on `n`. -/
theorem arm_any_chain (n : ℕ) (p : ℕ → E) (p' : ℕ → F) (C : Convex n p)
    (u' : ∀ i < n, ‖p' i‖ = 1)
    (s : ∀ i, i + 1 < n → dist' (p i) (p (i + 1)) = angle (p' i) (p' (i + 1)))
    (a : ∀ i, 0 < i → i + 1 < n → corner n p i ≤ angF (p' i) (p' (i + 1)) (p' (i - 1))) :
    dist' (p 0) (p (n - 1)) ≤ angle (p' 0) (p' (n - 1)) ∧
    (dist' (p 0) (p (n - 1)) = angle (p' 0) (p' (n - 1)) →
      ∀ i, 0 < i → i + 1 < n → corner n p i = angF (p' i) (p' (i + 1)) (p' (i - 1))) := by
  have claim : Claim F n := by
    have h := C.three
    clear a s u' C
    induction n, h using Nat.le_induction with
    | base => exact three
    | succ n hn ih => exact step hn ih
  exact claim p p' C u' s a

/-- geo.cauchy.arm.proof-extend-two-sides: Cauchy's arm lemma (geo.cauchy.arm). The second convex
polygon is a chain in `ℝ³`; of its convexity only the unit length of its corners is used. -/
theorem arm (n : ℕ) (p p' : ℕ → E) (c : Convex n p) (c' : Convex n p')
    (s : ∀ i, i + 1 < n → dist' (p i) (p (i + 1)) = dist' (p' i) (p' (i + 1)))
    (a : ∀ i, 0 < i → i + 1 < n → corner n p i ≤ corner n p' i) :
    dist' (p 0) (p (n - 1)) ≤ dist' (p' 0) (p' (n - 1)) ∧
    (dist' (p 0) (p (n - 1)) = dist' (p' 0) (p' (n - 1)) →
      ∀ i, 0 < i → i + 1 < n → corner n p i = corner n p' i) := by
  have e (i : ℕ) (i0 : 0 < i) (hi : i + 1 < n) :
      corner n p' i = angF (p' i) (p' (i + 1)) (p' (i - 1)) := corner_mid p' i0 hi
  have H := arm_any_chain n p p' c c'.unit s fun i i0 hi => (a i i0 hi).trans_eq (e i i0 hi)
  exact ⟨H.1, fun h i i0 hi => (H.2 h i i0 hi).trans (e i i0 hi).symm⟩

end
end Arche.Lessons.Illuminations.ArmAnyChain
