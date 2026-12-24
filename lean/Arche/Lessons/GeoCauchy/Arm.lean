import Arche.Lessons.GeoCauchy.ArmRemove
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-! The arm lemma, Steps 3 to 6: open the last joint until the polygon becomes flat. -/

open InnerProductGeometry Real
open scoped RealInnerProductSpace
namespace Arche.Lessons.GeoCauchy.Arm
open Shared Polygon ArmRemove

noncomputable section

/-! ### Step 3: opening the last joint -/

/-- The point `q(α + δ)`, where `α` is the angle at `x` from `P` to `C`: the point `P` is turned
around `x` by `δ`, away from `C`. -/
def opened (x P C : E) (δ : ℝ) : E :=
  ⟪x, P⟫ • x + (sin (ang x P C + δ) / sin (ang x P C)) • proj x P
    - (‖proj x P‖ * sin δ / (sin (ang x P C) * ‖proj x C‖)) • proj x C

variable {x P C : E}

lemma proj_ne {p q : E} (d : 0 < det x p q) : proj x p ≠ 0 ∧ proj x q ≠ 0 := by
  rw [← det_proj] at d; exact ne_zero_of_det d.ne'

lemma opened_zero (d : 0 < det x P C) (h : ‖x‖ = 1) : opened x P C 0 = P := by
  have := sin_pos_of_pos_of_lt_pi (ang_mem h d).1 (ang_mem h d).2
  simp [opened, div_self this.ne', proj]

lemma opened_inner (h : ‖x‖ = 1) (δ : ℝ) : ⟪x, opened x P C δ⟫ = ⟪x, P⟫ := by
  have e : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h, one_pow]
  simp only [opened, inner_sub_right, inner_add_right, real_inner_smul_right, orth h, e]; ring

lemma opened_proj (h : ‖x‖ = 1) (δ : ℝ) : proj x (opened x P C δ) =
    (sin (ang x P C + δ) / sin (ang x P C)) • proj x P
    - (‖proj x P‖ * sin δ / (sin (ang x P C) * ‖proj x C‖)) • proj x C := by
  unfold proj
  rw [opened_inner h]
  unfold opened proj
  abel

lemma opened_continuous : Continuous (opened x P C) := by
  unfold opened; fun_prop

/-- Seen from `x`, the turn from `q` to a point `W` between `P` and `C` is larger by `δ` than the
turn from `P` to `W`. -/
lemma opened_turn (h : ‖x‖ = 1) (d : 0 < det x P C) {W : E} (d1 : 0 < det x P W)
    (δ : ℝ) :
    det x (opened x P C δ) W = ‖proj x P‖ * ‖proj x W‖ * sin (ang x P W + δ) ∧
    ⟪proj x (opened x P C δ), proj x W⟫ = ‖proj x P‖ * ‖proj x W‖ * cos (ang x P W + δ) := by
  have s0 := sin_pos_of_pos_of_lt_pi (ang_mem h d).1 (ang_mem h d).2
  have nz := proj_ne d
  have c0 := norm_ne_zero_iff.mpr nz.2
  have dW : det x (proj x P) (proj x W) = ‖proj x P‖ * ‖proj x W‖ * sin (ang x P W) :=
    det_sin h (orth h _) (orth h _) (by rw [det_proj]; exact d1.le)
  have iW : ⟪proj x P, proj x W⟫ = ‖proj x P‖ * ‖proj x W‖ * cos (ang x P W) := cos_len _ _
  have T := turn h nz.1 (orth h P) (orth h W) (orth h C) (by rw [det_proj]; exact d1.le)
    (by rw [det_proj]; exact d.le)
  have dC : det x (proj x C) (proj x W) =
      -(‖proj x W‖ * ‖proj x C‖ * sin (ang x P C - ang x P W)) := by
    rw [det_swap', T.1]; rfl
  have iC : ⟪proj x C, proj x W⟫ = ‖proj x W‖ * ‖proj x C‖ * cos (ang x P C - ang x P W) := by
    rw [real_inner_comm, T.2]; rfl
  rw [← det_proj, opened_proj h]
  constructor
  · have lin (a b : ℝ) (v w z : E) : det x (a • v - b • w) z = a * det x v z - b * det x w z := by
      simp only [det_eq, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [lin, dW, dC, sin_sub, sin_add, sin_add]
    field_simp
    have := sin_sq_add_cos_sq (ang x P C)
    ring_nf
  · rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, iW, iC, cos_sub, sin_add,
      cos_add]
    field_simp
    ring_nf

lemma opened_norm_proj (h : ‖x‖ = 1) (d : 0 < det x P C) (δ : ℝ) :
    ‖proj x (opened x P C δ)‖ = ‖proj x P‖ := by
  have s0 := sin_pos_of_pos_of_lt_pi (ang_mem h d).1 (ang_mem h d).2
  have nz := proj_ne d
  have c0 := norm_ne_zero_iff.mpr nz.2
  have i := cos_len (proj x P) (proj x C)
  change _ = _ * _ * cos (ang x P C) at i
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), opened_proj h, norm_sub_sq_real, norm_smul,
    norm_smul, real_inner_smul_left, real_inner_smul_right, i, sin_add, mul_pow, mul_pow,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  have a := sin_sq_add_cos_sq (ang x P C)
  have b := sin_sq_add_cos_sq δ
  generalize sin (ang x P C) = S at *
  generalize cos (ang x P C) = K at *
  field_simp
  linear_combination ‖proj x P‖ ^ 2 * (-sin δ ^ 2) * a + ‖proj x P‖ ^ 2 * S ^ 2 * b

lemma opened_unit (h : ‖x‖ = 1) (hP : ‖P‖ = 1) (d : 0 < det x P C) (δ : ℝ) :
    ‖opened x P C δ‖ = 1 := by
  have a := inner_proj h (opened x P C δ) (opened x P C δ)
  have b := inner_proj h P P
  simp only [real_inner_self_eq_norm_sq, opened_norm_proj h d, opened_inner h, hP] at a b
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one]; linarith

/-- The angle at `x` between `q` and a point `W` between `P` and `C`. -/
lemma opened_ang (h : ‖x‖ = 1) (d : 0 < det x P C) {W : E} (d1 : 0 < det x P W)
    {δ : ℝ} (h0 : 0 ≤ δ) (h1 : ang x P W + δ ≤ π) :
    ang x (opened x P C δ) W = ang x P W + δ := by
  have T := (opened_turn h d d1 δ).2
  rw [cos_len, opened_norm_proj h d] at T
  have nz := proj_ne d1
  exact injOn_cos ⟨angle_nonneg _ _, angle_le_pi _ _⟩ ⟨by linarith [(ang_mem h d1).1], h1⟩
    (mul_left_cancel₀ (mul_ne_zero (norm_ne_zero_iff.mpr nz.1) (norm_ne_zero_iff.mpr nz.2)) T)

/-- The angle from `P` to `W` is at most that from `P` to `C`. -/
lemma between (h : ‖x‖ = 1) (d : 0 < det x P C) {W : E} (d1 : 0 < det x P W)
    (d2 : 0 ≤ det x W C) : ang x P W ≤ ang x P C := by
  have nz := proj_ne d
  have T := (turn h nz.1 (orth h P) (orth h W) (orth h C) (by rw [det_proj]; exact d1.le)
    (by rw [det_proj]; exact d.le)).1
  have w0 := (proj_ne d1).2
  by_contra! n
  have s : sin (ang x P C - ang x P W) < 0 :=
    sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [(ang_mem h d).1, (ang_mem h d1).2])
  have := mul_neg_of_pos_of_neg (mul_pos (norm_pos_iff.mpr w0) (norm_pos_iff.mpr nz.2)) s
  rw [det_proj] at T
  unfold ang at *; linarith

/-! ### Step 5: the first moment at which convexity is lost -/

/-- `q` is a combination of `u`, `v` if the determinant is zero, and the signs of the coefficients. -/
lemma combine {u v w q : E} (D : 0 < det u v w) (z : det u v q = 0) (h1 : 0 < det u w q)
    (h2 : 0 < det v w q) : ∃ a b : ℝ, 0 < a ∧ b < 0 ∧ q = a • u + b • v := by
  have cr : det u v w • q = det q v w • u + det u q w • v + det u v q • w := by
    ext i; fin_cases i <;> simp [det_eq] <;> ring
  rw [z, zero_smul, add_zero] at cr
  refine ⟨det q v w / det u v w, det u q w / det u v w, div_pos ?_ D, div_neg_of_neg_of_pos ?_ D, ?_⟩
  · rwa [det_cycle]
  · rw [det_swap']; linarith
  · rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← smul_add, ← cr, smul_smul,
      inv_mul_cancel₀ D.ne', one_smul]

/-- `u` lies on the arc from `v` to `q`, so the lengths add up. -/
lemma arc_add {u v q : E} (q0 : q ≠ 0) {a b : ℝ} (ha : 0 < a) (hb : b < 0)
    (e : q = a • u + b • v) : dist' v q = dist' v u + dist' u q := by
  have s : (-b) • v + q = a • u := by rw [e, neg_smul]; abel
  have := angle_eq_angle_add_add_angle_add ((-b) • v) q0
  rw [s, angle_smul_left_of_pos _ _ (neg_pos.mpr hb), angle_smul_left_of_pos _ _ (neg_pos.mpr hb),
    angle_smul_right_of_pos _ _ ha, angle_smul_right_of_pos _ _ ha, angle_comm q u] at this
  exact this

/-- At the first moment `q` at which a determinant vanishes, it is the determinant of the first two
points, and the polygon without the first point is still convex. The points are `p 0, …, p (m+1)`,
and `q` comes after them. -/
lemma flat {m : ℕ} {p : ℕ → E} (c : Convex (m + 2) p) {q : E} (hq : ‖q‖ = 1)
    (nn : ∀ i j, i < j → j < m + 2 → 0 ≤ det (p i) (p j) q)
    (last : ∀ i ≤ m, 0 < det (p i) (p (m + 1)) q)
    (some : ∃ i j, i < j ∧ j < m + 2 ∧ det (p i) (p j) q = 0) :
    1 ≤ m ∧ det (p 0) (p 1) q = 0 ∧ ∀ i j, 0 < i → i < j → j < m + 2 → 0 < det (p i) (p j) q := by
  have hn : ‖-q‖ = 1 := by rwa [norm_neg]
  let w (j : ℕ) := proj (-q) (p j)
  let ψ (j : ℕ) := angle (w (m + 1)) (w j)
  have dd (i j : ℕ) : det (-q) (w j) (w i) = det (p i) (p j) q := by
    unfold w; rw [det_proj, det_neg]; simp only [det_eq]; ring
  have b0 : w (m + 1) ≠ 0 := (ne_zero_of_det (dd 0 (m + 1) ▸ (last 0 (by omega)).ne')).1
  have wz (i : ℕ) (hi : i ≤ m) : w i ≠ 0 := (ne_zero_of_det (dd i (m + 1) ▸ (last i hi).ne')).2
  have pm (i : ℕ) (hi : i ≤ m) : 0 < ψ i ∧ ψ i < π :=
    angle_pos_of_det hn (orth hn _) (orth hn _) (dd i (m + 1) ▸ last i hi)
  have T (i j : ℕ) (hi : i ≤ m) (hj : j ≤ m) :
      det (p i) (p j) q = ‖w j‖ * ‖w i‖ * sin (ψ i - ψ j) := by
    rw [← dd]
    exact (turn hn b0 (orth hn _) (orth hn _) (orth hn _) (dd j (m + 1) ▸ (last j hj).le)
      (dd i (m + 1) ▸ (last i hi).le)).1
  have wp (i j : ℕ) (hi : i ≤ m) (hj : j ≤ m) : 0 < ‖w j‖ * ‖w i‖ :=
    mul_pos (norm_pos_iff.mpr (wz j hj)) (norm_pos_iff.mpr (wz i hi))
  -- the turns decrease
  have anti (i j : ℕ) (ij : i < j) (hj : j ≤ m) : ψ j ≤ ψ i := by
    by_contra! n
    have s : sin (ψ i - ψ j) < 0 := sin_neg_of_neg_of_neg_pi_lt (by linarith)
      (by linarith [(pm i (by omega)).1, (pm j hj).2])
    have := mul_neg_of_pos_of_neg (wp i j (by omega) hj) s
    linarith [T i j (by omega) hj, nn i j ij (by omega)]
  have same (i j : ℕ) (hi : i ≤ m) (hj : j ≤ m) (z : det (p i) (p j) q = 0) : ψ i = ψ j := by
    rw [T i j hi hj] at z
    have s := (mul_eq_zero.mp z).resolve_left (wp i j hi hj).ne'
    have := (sin_eq_zero_iff_of_lt_of_lt (by linarith [(pm i hi).1, (pm j hj).2])
      (by linarith [(pm i hi).2, (pm j hj).1])).mp s
    linarith
  -- a zero occurs for two neighbours, and these are the first two points
  have first (i j : ℕ) (ij : i < j) (hj : j < m + 2) (z : det (p i) (p j) q = 0) :
      i = 0 ∧ 1 ≤ m ∧ det (p 0) (p 1) q = 0 := by
    have jm : j ≤ m := by
      by_contra n
      obtain rfl : j = m + 1 := by omega
      exact (last i (by omega)).ne' z
    have e : ψ i = ψ (i + 1) := by
      apply le_antisymm _ (anti i (i + 1) (by omega) (by omega))
      rw [same i j (by omega) jm z]
      rcases (show i + 1 = j ∨ i + 1 < j by omega) with h | h
      · rw [h]
      · exact anti _ _ h jm
    have z' : det (p i) (p (i + 1)) q = 0 := by
      rw [T _ _ (by omega) (by omega), e, sub_self, sin_zero, mul_zero]
    obtain ⟨a, b, ha, hb, eq⟩ := combine (c.pos i (i + 1) (m + 1) (by omega) (by omega) (by omega))
      z' (last i (by omega)) (last (i + 1) (by omega))
    have i0 : i = 0 := by
      by_contra i0
      have h := nn 0 i (by omega) (by omega)
      have f : det (p 0) (p i) q = b * det (p 0) (p i) (p (i + 1)) := by
        rw [eq]; simp only [det_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [f] at h
      have := mul_neg_of_neg_of_pos hb (c.pos 0 i (i + 1) (by omega) (by omega) (by omega))
      linarith
    subst i0
    exact ⟨rfl, by omega, z'⟩
  obtain ⟨i, j, ij, hj, z⟩ := some
  have f := first i j ij hj z
  refine ⟨f.2.1, f.2.2, fun i j i0 ij hj => (nn i j ij hj).lt_of_ne fun z => ?_⟩
  exact i0.ne' (first i j ij hj z.symm).1

/-! ### The proof -/

/-- The polygon in which the last point is replaced by `q`. -/
def last (m : ℕ) (p : ℕ → E) (q : E) (i : ℕ) : E := if i = m + 2 then q else p i

set_option maxHeartbeats 800000 in
/-- Steps 3 to 6: all angles are different. The polygons have `m + 3 ≥ 4` corners. -/
lemma opening {m : ℕ} (hm : 1 ≤ m) (ih : ArmLemma (m + 2)) {p p' : ℕ → E} (c : Convex (m + 3) p)
    (c' : Convex (m + 3) p')
    (s : ∀ i, i + 1 < m + 3 → dist' (p i) (p (i + 1)) = dist' (p' i) (p' (i + 1)))
    (a : ∀ i, 0 < i → i + 1 < m + 3 → corner (m + 3) p i < corner (m + 3) p' i) :
    dist' (p 0) (p (m + 2)) < dist' (p' 0) (p' (m + 2)) := by
  have u := c.unit
  have hx := u (m + 1) (by omega)
  have α := corner_mid (n := m + 3) p (show 0 < m + 1 by omega) (by omega)
  simp only [add_tsub_cancel_right] at α
  have d : 0 < det (p (m + 1)) (p (m + 2)) (p m) := by
    rw [← det_cycle]; exact c.pos _ _ _ (by omega) (by omega) (by omega)
  have d1 (i : ℕ) (hi : i ≤ m) : 0 < det (p (m + 1)) (p (m + 2)) (p i) := by
    rw [← det_cycle]; exact c.pos _ _ _ (by omega) (by omega) (by omega)
  have d2 (i : ℕ) (hi : i ≤ m) : 0 ≤ det (p (m + 1)) (p i) (p m) := by
    rcases hi.eq_or_lt with rfl | h
    · apply le_of_eq; simp only [det_eq]; ring
    · rw [← det_cycle, ← det_cycle]
      have := c.pos i m (m + 1) h (by omega) (by omega)
      rw [det_cycle, det_cycle] at this
      rw [det_cycle, det_cycle]
      exact this.le
  obtain ⟨q, hq⟩ : ∃ q, q = opened (p (m + 1)) (p (m + 2)) (p m) := ⟨_, rfl⟩
  let Δ := corner (m + 3) p' (m + 1) - corner (m + 3) p (m + 1)
  have Δ0 : 0 < Δ := sub_pos.mpr (a _ (by omega) (by omega))
  have top : ∀ δ ≤ Δ, ang (p (m + 1)) (p (m + 2)) (p m) + δ < π := by
    intro δ h
    have := (corner_mem c' (show m + 1 < m + 3 by omega)).2
    rw [← α]; linarith
  have small (i : ℕ) (hi : i ≤ m) := between hx d (d1 i hi) (d2 i hi)
  have qu (δ : ℝ) : ‖q δ‖ = 1 := hq ▸ opened_unit hx (u _ (by omega)) d δ
  have qside (δ : ℝ) : dist' (p (m + 1)) (q δ) = dist' (p (m + 1)) (p (m + 2)) :=
    (dist_eq hx (qu δ) hx (u _ (by omega))).mpr (hq ▸ opened_inner hx δ)
  -- Step 3: the distance from the first point increases
  have grow (δ : ℝ) (h0 : 0 < δ) (h1 : δ ≤ Δ) : dist' (p 0) (p (m + 2)) < dist' (p 0) (q δ) := by
    have := (hinge hx (u _ (by omega)) (u 0 (by omega)) hx (qu δ) (u 0 (by omega)) (d1 0 (by omega))
      (qside δ).symm rfl).2 (by
        rw [hq, opened_ang hx d (d1 0 (by omega)) h0.le
          (by linarith [top δ h1, small 0 (by omega)])]
        linarith)
    rwa [dist_comm', dist_comm' _ (q δ)]
  -- the determinants with the last but one point stay positive
  have lastpos (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ Δ) (i : ℕ) (hi : i ≤ m) :
      0 < det (p i) (p (m + 1)) (q δ) := by
    rw [hq, det_cycle, (opened_turn hx d (d1 i hi) δ).1]
    have nz := proj_ne (d1 i hi)
    exact mul_pos (mul_pos (norm_pos_iff.mpr nz.1) (norm_pos_iff.mpr nz.2))
      (sin_pos_of_pos_of_lt_pi (by linarith [(ang_mem hx (d1 i hi)).1])
        (by linarith [top δ h1, small i hi]))
  have old (δ : ℝ) (i : ℕ) (h : i < m + 2) : last m p (q δ) i = p i := by
    unfold last; rw [ite_eq_right h.ne]
  have new (δ : ℝ) : last m p (q δ) (m + 2) = q δ := by unfold last; rw [ite_eq_left rfl]
  have side (δ : ℝ) (i : ℕ) (hi : i + 1 < m + 3) :
      dist' (last m p (q δ) i) (last m p (q δ) (i + 1)) = dist' (p' i) (p' (i + 1)) := by
    rw [← s i hi, old δ i (by omega)]
    rcases (show i + 1 < m + 2 ∨ i = m + 1 by omega) with h | rfl
    · rw [old δ _ h]
    · rw [new, qside]
  have angles (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ Δ) (i : ℕ) (i0 : 0 < i) (hi : i + 1 < m + 3) :
      corner (m + 3) (last m p (q δ)) i = corner (m + 3) p i + if i = m + 1 then δ else 0 := by
    rw [corner_mid _ i0 hi, corner_mid _ i0 hi, old δ i (by omega), old δ (i - 1) (by omega)]
    split_ifs with h
    · subst h
      rw [new, add_tsub_cancel_right, hq]
      exact opened_ang hx d (d1 m le_rfl) h0 (top δ h1).le
    · rw [old δ _ (by omega), add_zero]
  by_cases good : ∀ i j, i < j → j < m + 2 → 0 < det (p i) (p j) (q Δ)
  · -- Step 4: the opened polygon is convex, and one angle agrees
    have cq : Convex (m + 3) (last m p (q Δ)) := by
      refine ⟨by omega, fun i hi => ?_, fun i j k ij jk hk => ?_⟩
      · unfold last; split_ifs; exacts [qu Δ, u i hi]
      · rw [old _ i (by omega), old _ j (by omega)]
        rcases (show k < m + 2 ∨ k = m + 2 by omega) with h | rfl
        · rw [old _ k h]; exact c.pos i j k ij jk hk
        · rw [new]; exact good i j ij jk
    have A := angles Δ Δ0.le le_rfl
    have := (equalAngle (n := m + 3) (by omega) ih cq c' (side Δ) (fun i i0 hi => by
        rw [A i i0 hi]
        split_ifs with h
        · subst h; unfold Δ; linarith
        · linarith [a i i0 hi]) (i := m + 1) (by omega) (by omega)
        (by rw [A _ (by omega) (by omega), ite_eq_left rfl]; unfold Δ; ring)).1
    simp only [show m + 3 - 1 = m + 2 by omega, new, old Δ 0 (by omega)] at this
    exact (grow Δ Δ0 le_rfl).trans_le this
  · -- Step 5: the least opening for which a determinant is not positive
    push Not at good
    have cont (i j : ℕ) : Continuous fun δ => det (p i) (p j) (q δ) := by
      have hc : Continuous q := hq ▸ opened_continuous
      simp only [det_eq]; fun_prop
    let S : Set ℝ := Set.Icc 0 Δ ∩ ⋃ i ∈ Set.Iio (m + 2), ⋃ j ∈ Set.Iio (m + 2),
      {δ | i < j ∧ det (p i) (p j) (q δ) ≤ 0}
    have cS : IsCompact S := by
      apply isCompact_Icc.inter_right
      apply (Set.finite_Iio _).isClosed_biUnion; intro i _
      apply (Set.finite_Iio _).isClosed_biUnion; intro j _
      by_cases h : i < j
      · simpa [h] using isClosed_le (cont i j) continuous_const
      · simp [h]
    have mem (δ : ℝ) : δ ∈ S ↔ (0 ≤ δ ∧ δ ≤ Δ) ∧ ∃ i j, i < j ∧ j < m + 2 ∧
        det (p i) (p j) (q δ) ≤ 0 := by
      simp only [S, Set.mem_inter_iff, Set.mem_Icc, Set.mem_iUnion, Set.mem_Iio, Set.mem_ofPred_eq,
        exists_prop]
      constructor
      · rintro ⟨h, i, _, j, hj, ij, l⟩; exact ⟨h, i, j, ij, hj, l⟩
      · rintro ⟨h, i, j, ij, hj, l⟩; exact ⟨h, i, by omega, j, hj, ij, l⟩
    obtain ⟨i, j, ij, hj, l⟩ := good
    obtain ⟨δ, δS, least⟩ := cS.exists_isLeast ⟨Δ, (mem Δ).mpr ⟨⟨Δ0.le, le_rfl⟩, i, j, ij, hj, l⟩⟩
    obtain ⟨⟨h0, h1⟩, i, j, ij, hj, l⟩ := (mem δ).mp δS
    have start (i j : ℕ) (ij : i < j) (hj : j < m + 2) : 0 < det (p i) (p j) (q 0) := by
      rw [hq, opened_zero d hx]; exact c.pos i j _ ij hj (by omega)
    have δ0 : 0 < δ := h0.lt_of_ne (by rintro rfl; exact absurd l (not_le.mpr (start i j ij hj)))
    have nn (i j : ℕ) (ij : i < j) (hj : j < m + 2) : 0 ≤ det (p i) (p j) (q δ) := by
      by_contra! neg
      obtain ⟨t, ht, z⟩ := intermediate_value_Icc' h0 (cont i j).continuousOn
        (show (0 : ℝ) ∈ _ from ⟨neg.le, (start i j ij hj).le⟩)
      have : δ ≤ t := least ((mem t).mpr ⟨⟨ht.1, ht.2.trans h1⟩, i, j, ij, hj, z.le⟩)
      obtain rfl : t = δ := le_antisymm ht.2 this
      exact neg.ne z
    have c1 : Convex (m + 2) p := sub c (f := id) (by omega) (fun _ _ h _ => h) (fun i hi => by simp; omega)
    obtain ⟨-, z, pos⟩ := flat c1 (qu δ) nn (lastpos δ h0 h1) ⟨i, j, ij, hj, le_antisymm l (nn i j ij hj)⟩
    obtain ⟨A, B, hA, hB, e⟩ := combine (c.pos 0 1 (m + 1) (by omega) (by omega) (by omega)) z
      (lastpos δ h0 h1 0 (by omega)) (lastpos δ h0 h1 1 hm)
    have len : dist' (p 1) (q δ) = dist' (p 1) (p 0) + dist' (p 0) (q δ) :=
      arc_add (by rintro z; have := qu δ; rw [z, norm_zero] at this; exact zero_ne_one this) hA hB e
    -- Step 6: the lemma for the polygons without the first point
    have cq : Convex (m + 2) fun i => last m p (q δ) (i + 1) := by
      refine ⟨by omega, fun i hi => ?_, fun i j k ij jk hk => ?_⟩
      · unfold last; split_ifs; exacts [qu δ, u _ (by omega)]
      · rw [old _ (i + 1) (by omega), old _ (j + 1) (by omega)]
        rcases (show k + 1 < m + 2 ∨ k = m + 1 by omega) with h | rfl
        · rw [old _ _ h]; exact c.pos _ _ _ (by omega) (by omega) (by omega)
        · rw [new]; exact pos _ _ (by omega) (by omega) (by omega)
    have cp' : Convex (m + 2) fun i => p' (i + 1) :=
      sub c' (by omega) (fun _ _ _ _ => by omega) (fun _ _ => by omega)
    have tail (r : ℕ → E) (i : ℕ) (i0 : 0 < i) (hi : i + 1 < m + 2) :
        corner (m + 2) (fun i => r (i + 1)) i = corner (m + 3) r (i + 1) := by
      rw [corner_mid _ i0 hi, corner_mid _ (by omega) (by omega), Nat.sub_add_cancel i0,
        add_tsub_cancel_right]
    have := (ih _ _ cq cp' (fun i hi => side δ (i + 1) (by omega)) (fun i i0 hi => by
        rw [tail _ i i0 hi, tail _ i i0 hi, angles δ h0 h1 _ (by omega) (by omega)]
        split_ifs with h
        · rw [h]; unfold Δ at h1; linarith
        · linarith [a (i + 1) (by omega) (by omega)])).1
    simp only [show m + 2 - 1 + 1 = m + 2 by omega, new, old δ (0 + 1) (by omega), zero_add] at this
    have tri : dist' (p' 1) (p' (m + 2)) ≤ dist' (p' 1) (p' 0) + dist' (p' 0) (p' (m + 2)) :=
      InnerProductGeometry.angle_le_angle_add_angle _ _ _
    have s0 := s 0 (by omega)
    rw [dist_comm', dist_comm' (p' 0)] at s0
    simp only [zero_add] at s0
    linarith [grow δ δ0 h1]

/-- geo.cauchy.arm.proof. Induction on the number of corners. Step 1 is the law of cosines, Step 2
removes a corner with equal angles, and Steps 3 to 6 open the last joint. -/
theorem arm (n : ℕ) (p p' : ℕ → E) (c : Convex n p) (c' : Convex n p')
    (s : ∀ i, i + 1 < n → dist' (p i) (p (i + 1)) = dist' (p' i) (p' (i + 1)))
    (a : ∀ i, 0 < i → i + 1 < n → corner n p i ≤ corner n p' i) :
    dist' (p 0) (p (n - 1)) ≤ dist' (p' 0) (p' (n - 1)) ∧
    (dist' (p 0) (p (n - 1)) = dist' (p' 0) (p' (n - 1)) →
      ∀ i, 0 < i → i + 1 < n → corner n p i = corner n p' i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' c.three
  suffices ArmLemma (m + 3) from this p p' c c' s a
  clear a s c c' p p'
  induction m with
  | zero => exact three
  | succ m ih =>
    intro p p' c c' s a
    by_cases h : ∃ i, 0 < i ∧ i + 1 < m + 1 + 3 ∧ corner (m + 1 + 3) p i = corner (m + 1 + 3) p' i
    · obtain ⟨i, i0, hi, e⟩ := h
      exact equalAngle (by omega) ih c c' s a i0 hi e
    · push Not at h
      have := opening (m := m + 1) (by omega) ih c c' s fun i i0 hi => (a i i0 hi).lt_of_ne (h i i0 hi)
      exact ⟨this.le, fun e => absurd e this.ne⟩
end
end Arche.Lessons.GeoCauchy.Arm
