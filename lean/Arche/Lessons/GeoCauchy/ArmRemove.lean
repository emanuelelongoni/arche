import Arche.Lessons.GeoCauchy.Polygon

/-! The arm lemma, Steps 1 and 2: the law of cosines, and removing a corner with equal angles. -/

open InnerProductGeometry Real
open scoped RealInnerProductSpace
namespace Arche.Lessons.GeoCauchy.ArmRemove
open Shared Polygon

/-! ### The law of cosines -/

lemma cosines {x : E} (h : ‖x‖ = 1) (p q : E) :
    ⟪p, q⟫ = ⟪x, p⟫ * ⟪x, q⟫ + ‖proj x p‖ * ‖proj x q‖ * cos (ang x p q) := by
  have := inner_proj h p q
  rw [cos_len] at this
  unfold ang; linarith

lemma cos_dist {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : cos (dist' x y) = ⟪x, y⟫ := by
  rw [cos_len x y, hx, hy, dist']; ring

lemma dist_lt {x y x' y' : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hx' : ‖x'‖ = 1) (hy' : ‖y'‖ = 1)
    (h : ⟪x', y'⟫ < ⟪x, y⟫) : dist' x y < dist' x' y' := by
  rw [← cos_dist hx hy, ← cos_dist hx' hy'] at h
  by_contra! n
  exact absurd (cos_le_cos_of_nonneg_of_le_pi (angle_nonneg _ _) (angle_le_pi _ _) n) (not_le.mpr h)

lemma dist_eq {x y x' y' : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hx' : ‖x'‖ = 1) (hy' : ‖y'‖ = 1) :
    dist' x y = dist' x' y' ↔ ⟪x, y⟫ = ⟪x', y'⟫ := by
  rw [← cos_dist hx hy, ← cos_dist hx' hy']
  exact ⟨congrArg _, fun h => injOn_cos ⟨angle_nonneg _ _, angle_le_pi _ _⟩
    ⟨angle_nonneg _ _, angle_le_pi _ _⟩ h⟩

lemma norm_proj_sq {x p : E} (h : ‖x‖ = 1) (hp : ‖p‖ = 1) :
    ‖proj x p‖ = √(1 - ⟪x, p⟫ ^ 2) := by
  rw [← sqrt_sq (norm_nonneg (proj x p)), ← real_inner_self_eq_norm_sq, inner_proj h,
    real_inner_self_eq_norm_sq, hp]
  congr 1; ring

/-- Two sides and the angle between them determine the third side, which grows with the angle. -/
lemma hinge {x p q x' p' q' : E} (hx : ‖x‖ = 1) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hx' : ‖x'‖ = 1)
    (hp' : ‖p'‖ = 1) (hq' : ‖q'‖ = 1) (d : 0 < det x p q) (ep : dist' x p = dist' x' p')
    (eq : dist' x q = dist' x' q') :
    (ang x p q = ang x' p' q' → dist' p q = dist' p' q') ∧
    (ang x p q < ang x' p' q' → dist' p q < dist' p' q') := by
  rw [dist_eq hx hp hx' hp'] at ep
  rw [dist_eq hx hq hx' hq'] at eq
  have np : ‖proj x p‖ = ‖proj x' p'‖ := by rw [norm_proj_sq hx hp, norm_proj_sq hx' hp', ep]
  have nq : ‖proj x q‖ = ‖proj x' q'‖ := by rw [norm_proj_sq hx hq, norm_proj_sq hx' hq', eq]
  have c := cosines hx p q
  have c' := cosines hx' p' q'
  rw [← ep, ← eq, ← np, ← nq] at c'
  constructor
  · intro h
    rw [dist_eq hp hq hp' hq', c, c', h]
  · intro h
    apply dist_lt hp hq hp' hq'
    rw [c, c']
    rw [← det_proj] at d
    have z := ne_zero_of_det d.ne'
    have := mul_pos (norm_pos_iff.mpr z.1) (norm_pos_iff.mpr z.2)
    have := cos_lt_cos_of_nonneg_of_le_pi (angle_nonneg (proj x p) (proj x q)) (angle_le_pi _ _) h
    unfold ang at *; nlinarith

/-- The three sides determine the angles. -/
lemma ang_congr {x p q x' p' q' : E} (hx : ‖x‖ = 1) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hx' : ‖x'‖ = 1)
    (hp' : ‖p'‖ = 1) (hq' : ‖q'‖ = 1) (ep : dist' x p = dist' x' p')
    (eq : dist' x q = dist' x' q') (e : dist' p q = dist' p' q') : ang x p q = ang x' p' q' := by
  rw [dist_eq hx hp hx' hp'] at ep
  rw [dist_eq hx hq hx' hq'] at eq
  rw [dist_eq hp hq hp' hq'] at e
  unfold ang angle
  rw [inner_proj hx, inner_proj hx', norm_proj_sq hx hp, norm_proj_sq hx' hp', norm_proj_sq hx hq,
    norm_proj_sq hx' hq', ep, eq, e]

lemma dist_comm' (x y : E) : dist' x y = dist' y x := angle_comm _ _

/-! ### The statement -/

/-- The arm lemma for polygons with `n` corners. -/
def ArmLemma (n : ℕ) : Prop := ∀ p p' : ℕ → E, Convex n p → Convex n p' →
  (∀ i, i + 1 < n → dist' (p i) (p (i + 1)) = dist' (p' i) (p' (i + 1))) →
  (∀ i, 0 < i → i + 1 < n → corner n p i ≤ corner n p' i) →
  dist' (p 0) (p (n - 1)) ≤ dist' (p' 0) (p' (n - 1)) ∧
  (dist' (p 0) (p (n - 1)) = dist' (p' 0) (p' (n - 1)) →
    ∀ i, 0 < i → i + 1 < n → corner n p i = corner n p' i)

lemma corner_mid {n i : ℕ} (p : ℕ → E) (h0 : 0 < i) (h : i + 1 < n) :
    corner n p i = ang (p i) (p (i + 1)) (p (i - 1)) := by
  simp [corner, nxt, prv, h.ne, h0.ne']

/-- Step 1. The lemma holds for three points. -/
lemma three : ArmLemma 3 := by
  intro p p' c c' s a
  have u := c.unit; have u' := c'.unit
  have m (q : ℕ → E) : corner 3 q 1 = ang (q 1) (q 2) (q 0) := corner_mid q one_pos (by norm_num)
  have d : 0 < det (p 1) (p 2) (p 0) := by
    rw [← det_cycle]; exact c.pos 0 1 2 (by norm_num) (by norm_num) (by norm_num)
  have H := hinge (u 1 (by norm_num)) (u 2 (by norm_num)) (u 0 (by norm_num)) (u' 1 (by norm_num))
    (u' 2 (by norm_num)) (u' 0 (by norm_num)) d (s 1 (by norm_num))
    (by rw [dist_comm', s 0 (by norm_num), dist_comm'])
  rw [← m, ← m, dist_comm' (p 2), dist_comm' (p' 2)] at H
  rcases (a 1 one_pos (by norm_num)).eq_or_lt with e | l
  · refine ⟨(H.1 e).le, fun _ i i0 hi => ?_⟩
    obtain rfl : i = 1 := by omega
    exact e
  · exact ⟨(H.2 l).le, fun h => absurd h (H.2 l).ne⟩

/-- Step 2. If one of the angles agrees, remove its corner. -/
lemma equalAngle {n : ℕ} (hn : 4 ≤ n) (ih : ArmLemma (n - 1)) {p p' : ℕ → E} (c : Convex n p)
    (c' : Convex n p') (s : ∀ i, i + 1 < n → dist' (p i) (p (i + 1)) = dist' (p' i) (p' (i + 1)))
    (a : ∀ i, 0 < i → i + 1 < n → corner n p i ≤ corner n p' i)
    {i : ℕ} (i0 : 0 < i) (hi : i + 1 < n) (e : corner n p i = corner n p' i) :
    dist' (p 0) (p (n - 1)) ≤ dist' (p' 0) (p' (n - 1)) ∧
    (dist' (p 0) (p (n - 1)) = dist' (p' 0) (p' (n - 1)) →
      ∀ i, 0 < i → i + 1 < n → corner n p i = corner n p' i) := by
  have u := c.unit; have u' := c'.unit
  have s1 : dist' (p i) (p (i - 1)) = dist' (p' i) (p' (i - 1)) := by
    have := s (i - 1) (by omega)
    rw [Nat.sub_add_cancel i0] at this
    rw [dist_comm', this, dist_comm']
  -- the triangles agree
  have third : dist' (p (i + 1)) (p (i - 1)) = dist' (p' (i + 1)) (p' (i - 1)) :=
    (hinge (u i (by omega)) (u _ hi) (u (i - 1) (by omega)) (u' i (by omega)) (u' _ hi)
      (u' (i - 1) (by omega)) (by rw [← det_cycle]; exact c.pos _ _ _ (by omega) (by omega) hi)
      (s i hi) s1).1 (by rwa [corner_mid p i0 hi, corner_mid p' i0 hi] at e)
  have t1 : ang (p (i + 1)) (p (i - 1)) (p i) = ang (p' (i + 1)) (p' (i - 1)) (p' i) :=
    ang_congr (u _ hi) (u _ (by omega)) (u _ (by omega)) (u' _ hi) (u' _ (by omega))
      (u' _ (by omega)) third (by rw [dist_comm', s i hi, dist_comm']) (by rw [dist_comm', s1, dist_comm'])
  have t2 : ang (p (i - 1)) (p i) (p (i + 1)) = ang (p' (i - 1)) (p' i) (p' (i + 1)) :=
    ang_congr (u _ (by omega)) (u _ (by omega)) (u _ hi) (u' _ (by omega)) (u' _ (by omega))
      (u' _ hi) (by rw [dist_comm', s1, dist_comm']) (by rw [dist_comm', third, dist_comm']) (s i hi)
  -- the shorter polygons
  have short (q : ℕ → E) (d : Convex n q) : Convex (n - 1) fun t => q (skip i t) :=
    sub d (by omega) (fun a b ab hb => by unfold skip; split_ifs <;> omega)
      (fun a ha => by unfold skip; split_ifs <;> omega)
  -- the change of the angles is the same for both
  have change (j : ℕ) (j0 : 0 < j) (hj : j + 1 < n - 1) : ∃ δ,
      corner (n - 1) (fun t => p (skip i t)) j = corner n p (skip i j) - δ ∧
      corner (n - 1) (fun t => p' (skip i t)) j = corner n p' (skip i j) - δ := by
    have nx : nxt n i = i + 1 := by unfold nxt; split_ifs <;> omega
    have pr : prv n i = i - 1 := by unfold prv; split_ifs <;> omega
    by_cases h1 : j = i
    · have e : skip i j = nxt n i := by rw [nx]; unfold skip; split_ifs <;> omega
      refine ⟨_, by rw [corner_next c hn (by omega) (by omega) e, e], ?_⟩
      rw [corner_next c' hn (by omega) (by omega) e, e, nx, pr, t1]
    by_cases h2 : j + 1 = i
    · have e : skip i j = prv n i := by rw [pr]; unfold skip; split_ifs <;> omega
      refine ⟨_, by rw [corner_prev c hn (by omega) (by omega) e, e], ?_⟩
      rw [corner_prev c' hn (by omega) (by omega) e, e, nx, pr, t2]
    · have f (q : ℕ → E) : corner (n - 1) (fun t => q (skip i t)) j = corner n q (skip i j) - 0 := by
        rw [corner_mid _ j0 hj, corner_mid q (by unfold skip; split_ifs <;> omega)
          (by unfold skip; split_ifs <;> omega), sub_zero]
        congr 2 <;> unfold skip <;> split_ifs <;> omega
      exact ⟨0, f p, f p'⟩
  have mid (j : ℕ) (j0 : 0 < j) (hj : j + 1 < n - 1) : 0 < skip i j ∧ skip i j + 1 < n := by
    unfold skip; split_ifs <;> omega
  have main := ih _ _ (short p c) (short p' c') (fun j hj => by
      by_cases h : j + 1 = i
      · rw [show skip i j = i - 1 by unfold skip; split_ifs <;> omega,
          show skip i (j + 1) = i + 1 by unfold skip; split_ifs <;> omega, dist_comm', third,
          dist_comm']
      · have := s (skip i j) (by unfold skip; split_ifs <;> omega)
        rwa [show skip i j + 1 = skip i (j + 1) by unfold skip; split_ifs <;> omega] at this)
    (fun j j0 hj => by
      obtain ⟨δ, e1, e2⟩ := change j j0 hj
      rw [e1, e2]
      linarith [a _ (mid j j0 hj).1 (mid j j0 hj).2])
  simp only [show skip i 0 = 0 by unfold skip; split_ifs; omega,
    show skip i (n - 1 - 1) = n - 1 by unfold skip; split_ifs <;> omega] at main
  refine ⟨main.1, fun h k k0 hk => ?_⟩
  by_cases ki : k = i
  · rw [ki, e]
  · let j := if k < i then k else k - 1
    have ej : skip i j = k := by unfold skip j; split_ifs <;> omega
    have j0 : 0 < j := by unfold j; split_ifs <;> omega
    have hj : j + 1 < n - 1 := by unfold j; split_ifs <;> omega
    obtain ⟨δ, e1, e2⟩ := change j j0 hj
    have := main.2 h j j0 hj
    rw [e1, e2, ej] at this
    linarith
end Arche.Lessons.GeoCauchy.ArmRemove
