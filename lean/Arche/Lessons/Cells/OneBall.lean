import Arche.Lessons.Cells.CubeSphere
import Arche.Lessons.Cells.Skeleton

/-! `top.cells.whitehead.proof`, steps 1 and 2: the case of one ball. -/

set_option autoImplicit false

namespace Arche.Lessons.Cells.OneBall
open Set Metric Topology ContinuousMap CubeSphere Skeleton
open Arche.Lessons.Cells.Complex
open scoped unitInterval
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-- Clamp a real number to the unit interval. -/
noncomputable def cl : C(ℝ, I) := ⟨projIcc 0 1 zero_le_one, continuous_projIcc⟩
lemma cl_zero {t : ℝ} (h : t ≤ 0) : cl t = 0 := projIcc_of_le_left zero_le_one h
lemma cl_one {t : ℝ} (h : 1 ≤ t) : cl t = 1 := projIcc_of_right_le zero_le_one h
lemma cl_coe (t : I) : cl t.1 = t := projIcc_val zero_le_one t

/-- `k_τ(z) = (1-τ)z + τs`. -/
def pull (s : D n) : C(I × D n, D n) where
  toFun p := ⟨(1 - p.1.1) • p.2.1 + p.1.1 • s.1, (convex_closedBall (0 : E n) 1) p.2.2 s.2
    (sub_nonneg.mpr p.1.2.2) p.1.2.1 (by ring)⟩
  continuous_toFun := by fun_prop

lemma pull_zero (s z : D n) : pull s (0, z) = z := Subtype.ext (by simp [pull])
lemma pull_one (s z : D n) : pull s (1, z) = s := Subtype.ext (by simp [pull])
lemma pull_self (s : D n) (t : I) : pull s (t, s) = s := Subtype.ext (by
  change (1 - t.1) • s.1 + t.1 • s.1 = s.1
  rw [← add_smul]; simp)

/-- A map of the ball is homotopic to a constant map with `s` fixed. -/
lemma contract (a : C(D n, X)) (s : D n) : a.HomotopicRel (.const _ (a s)) {s} := by
  refine ⟨⟨⟨a.comp (pull s), fun z => ?_, fun z => ?_⟩, ?_⟩⟩
  · exact congrArg a (pull_zero s z)
  · exact congrArg a (pull_one s z)
  · rintro t z rfl
    exact congrArg a (pull_self z t)

/-- Step 1, one map: go along the other three sides of the square `(τ, t) ↦ a(k_τ(z), t)`. -/
lemma three_sides (s : D n) (a : C(D n × I, Y)) : ∃ e : C(D n × I, Y),
    a.HomotopicRel e {p | p.2 = 0 ∨ p.2 = 1} ∧
      ∀ p, e p = a (pull s (cl (min (3 * p.2.1) (3 - 3 * p.2.1)), p.1), cl (3 * p.2.1 - 1)) := by
  let m : C(I, I) := ⟨fun t => cl (min (3 * t.1) (3 - 3 * t.1)), by fun_prop⟩
  let r : C(I, I) := ⟨fun t => cl (3 * t.1 - 1), by fun_prop⟩
  let sq : C(I × (D n × I), D n × I) :=
    ⟨fun q => (pull s (q.1 * m q.2.2, q.2.1), cl ((1 - q.1.1) * q.2.2.1 + q.1.1 * (r q.2.2).1)), by fun_prop⟩
  have s0 : ∀ p, sq (0, p) = p := fun p => by
    refine Prod.ext ?_ ?_
    · change pull s (0 * _, p.1) = _
      rw [zero_mul, pull_zero]
    · change cl ((1 - (0:ℝ)) * p.2.1 + 0 * _) = _
      rw [zero_mul, add_zero, sub_zero, one_mul, cl_coe]
  refine ⟨⟨fun p => a (sq (1, p)), by fun_prop⟩, ⟨⟨⟨a.comp sq, fun p => congrArg a (s0 p), fun p => rfl⟩,
    ?_⟩⟩, fun p => ?_⟩
  · rintro t ⟨z, u⟩ hu
    refine congrArg a (Prod.ext ?_ ?_)
    · change pull s (t * m u, z) = z
      have : m u = 0 := by
        rcases hu with rfl | rfl
        · exact cl_zero (by simp)
        · exact cl_zero (by norm_num)
      rw [this, mul_zero, pull_zero]
    · change cl ((1 - t.1) * u.1 + t.1 * (r u).1) = u
      have : r u = u := by
        rcases hu with rfl | rfl
        · exact cl_zero (by norm_num)
        · exact cl_one (by norm_num)
      rw [this, show (1 - t.1) * u.1 + t.1 * u.1 = u.1 by ring, cl_coe]
  · refine congrArg a (Prod.ext ?_ ?_)
    · change pull s (1 * m p.2, p.1) = _
      rw [one_mul]; rfl
    · change cl ((1 - (1:ℝ)) * p.2.1 + 1 * (r p.2).1) = _
      rw [sub_self, zero_mul, zero_add, one_mul, cl_coe]; rfl

/-- Step 1. -/
theorem same_ends (s : D n) (a b : C(D n × I, Y)) (h0 : ∀ z, a (z, 0) = b (z, 0))
    (h1 : ∀ z, a (z, 1) = b (z, 1)) (hs : ∀ t, a (s, t) = b (s, t)) :
    a.HomotopicRel b {p | p.2 = 0 ∨ p.2 = 1} := by
  obtain ⟨e, he, e1⟩ := three_sides s a
  obtain ⟨e', he', e1'⟩ := three_sides s b
  have : e = e' := by
    ext p
    rw [e1, e1']
    rcases le_total (3 * p.2.1) 1 with h | h
    · rw [cl_zero (show 3 * p.2.1 - 1 ≤ 0 by linarith), h0]
    · rcases le_total 2 (3 * p.2.1) with h' | h'
      · rw [cl_one (show 1 ≤ 3 * p.2.1 - 1 by linarith), h1]
      · rw [cl_one (le_min h (by linarith)), pull_one, hs]
  subst this
  -- the two homotopies fix the same points
  have he'' : e.HomotopicRel b {p | p.2 = 0 ∨ p.2 = 1} := he'.symm
  exact he.trans he''

/-- Glue a homotopy on the side to the constant one at the ends. -/
lemma side_and_ends {T : Type*} [TopologicalSpace T] (P : C(T, D n × I))
    (hP : ∀ z, ‖(P z).1.1‖ = 1 ∨ (P z).2 = 0 ∨ (P z).2 = 1) (F : C(D n × I, Y)) (M : C(I × (D n × I), Y))
    (he : ∀ (t : I) (p : D n × I), ‖p.1.1‖ = 1 → (p.2 = 0 ∨ p.2 = 1) → M (t, p) = F p) :
    ∃ b : C(I × T, Y), (∀ t z, ‖(P z).1.1‖ = 1 → b (t, z) = M (t, P z)) ∧
      ∀ t z, ((P z).2 = 0 ∨ (P z).2 = 1) → b (t, z) = F (P z) := by
  classical
  let b : I × T → Y := fun q => if ‖(P q.2).1.1‖ = 1 then M (q.1, P q.2) else F (P q.2)
  have b1 : ∀ t z, ‖(P z).1.1‖ = 1 → b (t, z) = M (t, P z) := fun t z h => ite_eq_left h
  have b2 : ∀ t z, ((P z).2 = 0 ∨ (P z).2 = 1) → b (t, z) = F (P z) := fun t z h => by
    by_cases h' : ‖(P z).1.1‖ = 1
    · rw [b1 t z h', he t _ h' h]
    · exact ite_eq_right h'
  refine ⟨⟨b, ?_⟩, b1, b2⟩
  clear_value b
  have c1 : ContinuousOn b {q | ‖(P q.2).1.1‖ = 1} :=
    (M.continuous.comp (continuous_fst.prodMk (P.continuous.comp continuous_snd))).continuousOn.congr
      fun q hq => b1 q.1 q.2 hq
  have c2 : ContinuousOn b {q | (P q.2).2 = 0 ∨ (P q.2).2 = 1} :=
    (F.continuous.comp (P.continuous.comp continuous_snd)).continuousOn.congr
      fun q hq => b2 q.1 q.2 hq
  rw [← continuousOn_univ]
  convert c1.union_of_isClosed c2 (isClosed_eq (by fun_prop) continuous_const)
    ((isClosed_eq (by fun_prop) continuous_const).union (isClosed_eq (by fun_prop) continuous_const))
  exact (eq_univ_of_forall fun q => hP q.2).symm

/-- The set `D^n×{0,1} ∪ S^(n-1)×[0,1]` is the border of the ball `D^n×[0,1]`, so homotopies extend from it. -/
theorem fill_cylinder (F : C(D n × I, Y)) (M : C(I × (D n × I), Y))
    (h0 : ∀ p : D n × I, ‖p.1.1‖ = 1 → M (0, p) = F p)
    (he : ∀ (t : I) (p : D n × I), ‖p.1.1‖ = 1 → (p.2 = 0 ∨ p.2 = 1) → M (t, p) = F p) :
    ∃ G : C(D n × I, Y), (∀ p, (p.2 = 0 ∨ p.2 = 1) → G p = F p) ∧
      ∀ p, ‖p.1.1‖ = 1 → G p = M (1, p) := by
  obtain ⟨θ, hθ⟩ := cylinder_ball n
  let P : C(S (n + 1), D n × I) := ⟨fun z => θ.symm z.1, by fun_prop⟩
  have hP : ∀ z, ‖(P z).1.1‖ = 1 ∨ (P z).2 = 0 ∨ (P z).2 = 1 := fun z =>
    (hθ (P z)).mp ((congrArg (fun a : D (n + 1) => ‖a.1‖) (θ.apply_symm_apply z.1)).trans z.2)
  obtain ⟨b, b1, b2⟩ := side_and_ends P hP F M he
  obtain ⟨G, G1, G2⟩ := fill_ball (F.comp ⟨θ.symm, θ.symm.continuous⟩)
    (⟨fun q => b (q.2, q.1), by fun_prop⟩ : C(S (n + 1) × I, Y)).curry (fun z => by
      change b (0, z) = F (P z)
      rcases hP z with h | h
      · rw [b1 0 z h, h0 _ h]
      · exact b2 0 z h)
  have on : ∀ p (h : ‖(θ p).1‖ = 1), G (θ p) 1 = b (1, ⟨θ p, h⟩) := fun p h =>
    congrArg (fun γ : C(I, Y) => γ 1) (G1 ⟨θ p, h⟩)
  have back : ∀ p (h : ‖(θ p).1‖ = 1), P ⟨θ p, h⟩ = p := fun p h => θ.symm_apply_apply p
  refine ⟨⟨fun p => G (θ p) 1, by fun_prop⟩, fun p hp => ?_, fun p hp => ?_⟩
  · have h := (hθ p).mpr (.inr hp)
    refine (on p h).trans ((b2 1 _ ?_).trans ?_) <;> rw [back p h]
    exact hp
  · have h := (hθ p).mpr (.inl hp)
    refine (on p h).trans ((b1 1 _ ?_).trans ?_) <;> rw [back p h]
    exact hp

/-- The two hemispheres. -/
noncomputable def hemi (up : Bool) : C(D n, S (n + 1)) where
  toFun z :=
    have h : ‖lift z.1 ((if up then 1 else -1) * √(1 - ‖z.1‖ ^ 2))‖ = 1 := by
      have r0 : 0 ≤ 1 - ‖z.1‖ ^ 2 := by nlinarith [D_le z, norm_nonneg z.1]
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [lift_norm, mul_pow, Real.sq_sqrt r0]
      split_ifs <;> ring
    ⟨⟨_, mem_closedBall_zero_iff.mpr h.le⟩, h⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact lift_continuous.comp (f := fun z : D n =>
      (z.1, (if up then (1:ℝ) else -1) * √(1 - ‖z.1‖ ^ 2))) (by fun_prop)

lemma hemi_border (z : D n) (h : ‖z.1‖ = 1) : hemi true z = hemi false z := by
  apply Subtype.ext; apply Subtype.ext
  change lift _ _ = lift _ _
  simp [h]

/-- The map `a ∪ b` on the sphere. -/
theorem union_map (a b : C(D n, Y)) (h : ∀ z : D n, ‖z.1‖ = 1 → a z = b z) :
    ∃ c : C(S (n + 1), Y), (∀ z, c (hemi true z) = a z) ∧ ∀ z, c (hemi false z) = b z := by
  classical
  have hl : ∀ v : S (n + 1), ‖low v.1.1‖ ^ 2 + (v.1.1 (Fin.last n)) ^ 2 = 1 := fun v => by
    rw [← lift_norm, lift_low, v.2, one_pow]
  have hl1 : ∀ v : S (n + 1), low v.1.1 ∈ closedBall (0 : E n) 1 := fun v => by
    rw [mem_closedBall_zero_iff]
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by nlinarith [hl v, sq_nonneg (v.1.1 (Fin.last n))])
  let L : S (n + 1) → D n := fun v => ⟨low v.1.1, hl1 v⟩
  have cL : Continuous L := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fun_prop
  have cont : Continuous fun v : S (n + 1) => if 0 ≤ v.1.1 (Fin.last n) then a (L v) else b (L v) := by
    refine continuous_if_le continuous_const (by fun_prop) (a.continuous.comp cL).continuousOn
      (b.continuous.comp cL).continuousOn fun v hv => ?_
    refine h _ ?_
    have := hl v
    rw [← hv] at this
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by change ‖low v.1.1‖ ^ 2 = _; linarith)
  have hL : ∀ up z, L (hemi up z) = z := fun up z => by
    apply Subtype.ext
    ext i
    simp [L, hemi, lift, low]
  have hlast : ∀ up (z : D n), (hemi up z).1.1 (Fin.last n) =
      (if up then 1 else -1) * √(1 - ‖z.1‖ ^ 2) := fun up z => by simp [hemi, lift]
  refine ⟨⟨_, cont⟩, fun z => ?_, fun z => ?_⟩
  · refine (ite_eq_left ?_).trans (congrArg a (hL _ z))
    rw [hlast]; simp
  · by_cases hz : ‖z.1‖ = 1
    · refine (ite_eq_left ?_).trans ((congrArg a (hL _ z)).trans (h z hz))
      rw [hlast]; simp [hz]
    · refine (ite_eq_right ?_).trans (congrArg b (hL _ z))
      have : ‖z.1‖ < 1 := (D_le z).lt_of_ne hz
      have : 0 < 1 - ‖z.1‖ ^ 2 := by nlinarith [norm_nonneg z.1]
      have := Real.sqrt_pos.mpr this
      rw [hlast]
      simp only [Bool.false_eq_true, ite_false, neg_one_mul, not_le, Left.neg_neg_iff]
      exact this

variable {f : C(X, Y)} (hf : WeakEquiv f)
include hf

/-- Step 2, the first filling `w₁`, for `n = k + 1`. -/
theorem first_filling {k : ℕ} (s : S (k + 1)) (v : C(D (k + 1), Y)) (u : C(S (k + 1), X))
    (h : ∀ z, v z.1 = f (u z)) : ∃ w : C(D (k + 1), X), ∀ z, w z.1 = u z := by
  rcases k with _ | k
  · -- two points
    let e : ℝ → E 1 := fun r => EuclideanSpace.single 0 r
    have ne : ∀ r, ‖e r‖ = |r| := fun r => by simp [e]
    let p : S 1 := ⟨⟨e 1, by simp [ne]⟩, by simp [ne]⟩
    let m : S 1 := ⟨⟨e (-1), by simp [ne]⟩, by simp [ne]⟩
    have two : ∀ z : S 1, z = p ∨ z = m := fun z => by
      have hz := z.2
      have ez : z.1.1 = e (z.1.1 0) := by
        ext i; fin_cases i; simp [e]
      rw [ez, ne] at hz
      rcases (abs_eq zero_le_one).mp hz with h | h
      · left; apply Subtype.ext; apply Subtype.ext; rw [ez, h]
      · right; apply Subtype.ext; apply Subtype.ext; rw [ez, h]
    have jY : Joined (f (u m)) (f (u p)) := by
      rw [← h, ← h]
      exact ⟨⟨⟨fun t => v (pull p.1 (t, m.1)), by fun_prop⟩, congrArg v (pull_zero _ _),
        congrArg v (pull_one _ _)⟩⟩
    obtain ⟨γ⟩ := hf.joined jY
    refine ⟨⟨fun z => γ (cl ((z.1 0 + 1) / 2)), by fun_prop⟩, fun z => ?_⟩
    rcases two z with rfl | rfl
    · refine (congrArg γ (cl_one ?_)).trans γ.target
      simp [p, e]
    · refine (congrArg γ (cl_zero ?_)).trans γ.source
      simp [m, e]
  · -- the class of `u` is trivial
    obtain ⟨H⟩ := hf.sphere_inj k.succ_ne_zero s u ⟨⟨⟨⟨fun q => v (pull s.1 (q.1, q.2.1)), by fun_prop⟩,
      fun z => (congrArg v (pull_zero _ _)).trans (h z),
      fun z => (congrArg v (pull_one _ _)).trans (h s)⟩, by
        rintro t z rfl
        exact (congrArg v (pull_self _ _)).trans (h z)⟩⟩
    obtain ⟨G, G1, _⟩ := fill_ball (.const (D (k + 2)) (u s))
      (⟨fun q => H.symm (q.2, q.1), by fun_prop⟩ : C(S (k + 2) × I, X)).curry
      (fun z => H.symm.map_zero_left z)
    exact ⟨⟨fun z => G z 1, by fun_prop⟩, fun z =>
      (congrArg (fun γ : C(I, X) => γ 1) (G1 z)).trans (H.symm.map_one_left z)⟩

/-- Step 2: part (a) for a ball and its border. -/
theorem ball_case (v : C(D n, Y)) (u : C(S n, X)) (h : ∀ z, v z.1 = f (u z)) :
    ∃ w : C(D n, X), (∀ z, w z.1 = u z) ∧ ∃ G : C(D n, C(I, Y)), (∀ z, G z 0 = v z) ∧
      (∀ z, G z 1 = f (w z)) ∧ ∀ z : D n, ‖z.1‖ = 1 → ∀ t, G z t = v z := by
  rcases n with _ | k
  · have : Subsingleton (D 0) := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
    have ns : ∀ z : D 0, ‖z.1‖ ≠ 1 := fun z => by simp [Subsingleton.elim z.1 0]
    let o : D 0 := ⟨0, by simp⟩
    obtain ⟨x, ⟨γ⟩⟩ := hf.near (v o)
    exact ⟨.const _ x, fun z => absurd z.2 (ns _), .const _ γ.symm.toContinuousMap,
      fun z => γ.symm.source.trans (congrArg v (Subsingleton.elim _ _)),
      fun z => γ.symm.target, fun z hz => absurd hz (ns z)⟩
  · let s : S (k + 1) := ⟨⟨EuclideanSpace.single 0 1, by simp⟩, by simp⟩
    obtain ⟨w₁, hw₁⟩ := first_filling hf s v u h
    -- the sphere `v ∪ f w₁` comes from `X`
    obtain ⟨θ, θ1, θ2⟩ := union_map v (f.comp w₁) fun z hz => (h ⟨z, hz⟩).trans
      (congrArg f (hw₁ ⟨z, hz⟩).symm)
    obtain ⟨c, cs, ⟨H⟩⟩ := hf.sphere_surj k.succ_ne_zero (hemi true s.1) (u s) θ ((θ1 _).trans (h s))
    let c₁ : C(D (k + 1), X) := c.comp (hemi true)
    let c₂ : C(D (k + 1), X) := c.comp (hemi false)
    have hs : hemi true s.1 = hemi false s.1 := hemi_border _ s.2
    have c₂s : c₂ s.1 = u s := by change c (hemi false s.1) = _; rw [← hs, cs]
    have w₁s : w₁ s.1 = u s := hw₁ s
    -- correct `c` on the lower half
    obtain ⟨J⟩ : c₂.HomotopicRel w₁ {s.1} := by
      have a := contract c₂ s.1
      have b := contract w₁ s.1
      rw [c₂s] at a
      rw [w₁s] at b
      exact a.trans b.symm
    obtain ⟨L, L1, L2⟩ := fill_ball c₁ (⟨fun q => J (q.2, q.1.1), by fun_prop⟩ : C(S (k + 1) × I, X)).curry
      (fun z => (J.map_zero_left z.1).trans (congrArg c (hemi_border _ z.2)).symm)
    have L1' : ∀ (z : D (k + 1)), ‖z.1‖ = 1 → ∀ t, L z t = J (t, z) := fun z hz t =>
      congrArg (fun γ : C(I, X) => γ t) (L1 ⟨z, hz⟩)
    let w : C(D (k + 1), X) := ⟨fun z => L z 1, by fun_prop⟩
    have ww : ∀ z : D (k + 1), ‖z.1‖ = 1 → w z = w₁ z := fun z hz =>
      (L1' z hz 1).trans (J.map_one_left z)
    -- the homotopy `G` on the two halves
    let A₁ : (f.comp c₁).Homotopy (f.comp w) := ⟨⟨fun q => f (L q.2 q.1), by fun_prop⟩,
      fun z => congrArg f (L2 z), fun z => rfl⟩
    let A₂ : (f.comp c₂).Homotopy (f.comp w₁) := ⟨⟨fun q => f (J q), by fun_prop⟩,
      fun z => congrArg f (J.map_zero_left z), fun z => congrArg f (J.map_one_left z)⟩
    let B₁ : (f.comp c₁).Homotopy v := ⟨⟨fun q => H (q.1, hemi true q.2), by fun_prop⟩,
      fun z => H.map_zero_left _, fun z => (H.map_one_left _).trans (θ1 z)⟩
    let B₂ : (f.comp c₂).Homotopy (f.comp w₁) := ⟨⟨fun q => H (q.1, hemi false q.2), by fun_prop⟩,
      fun z => H.map_zero_left _, fun z => (H.map_one_left _).trans (θ2 z)⟩
    let G₁ := A₁.symm.trans B₁
    let G₂ := A₂.symm.trans B₂
    have agree : ∀ t (z : D (k + 1)), ‖z.1‖ = 1 → G₂ (t, z) = G₁ (t, z) := fun t z hz => by
      rw [ContinuousMap.Homotopy.trans_apply, ContinuousMap.Homotopy.trans_apply]
      split_ifs
      · exact congrArg f (L1' z hz _).symm
      · exact congrArg (fun a => H (_, a)) (hemi_border z hz).symm
    have fixed : ∀ t, G₂ (t, s.1) = f (w₁ s.1) := fun t => by
      rw [ContinuousMap.Homotopy.trans_apply, w₁s]
      split_ifs
      · exact congrArg f ((J.prop' _ s.1 rfl).trans c₂s)
      · refine (congrArg (fun a => H (_, a)) hs.symm).trans ((H.prop' _ _ rfl).trans ?_)
        exact congrArg f cs
    -- make it constant on the lower half
    obtain ⟨M⟩ := same_ends s.1 (⟨fun p => G₂ (p.2, p.1), by fun_prop⟩ : C(D (k + 1) × I, Y))
      ⟨fun p => f (w₁ p.1), by fun_prop⟩ (fun z => G₂.map_zero_left z) (fun z => G₂.map_one_left z) fixed
    obtain ⟨G, g1, g2⟩ := fill_cylinder (⟨fun p => G₁ (p.2, p.1), by fun_prop⟩ : C(D (k + 1) × I, Y))
      M.toContinuousMap (fun p hp => (M.map_zero_left p).trans (agree _ _ hp))
      (fun t p hp h => (M.prop' t p h).trans (agree _ _ hp))
    refine ⟨w, fun z => (ww z.1 z.2).trans (hw₁ z),
      (⟨fun p => G (p.1, σ p.2), by fun_prop⟩ : C(D (k + 1) × I, Y)).curry, fun z => ?_, fun z => ?_,
      fun z hz t => ?_⟩
    · change G (z, σ 0) = _
      rw [unitInterval.symm_zero, g1 _ (.inr rfl)]
      exact G₁.map_one_left z
    · change G (z, σ 1) = _
      rw [unitInterval.symm_one, g1 _ (.inl rfl)]
      exact G₁.map_zero_left z
    · change G (z, σ t) = _
      rw [g2 (z, σ t) hz]
      refine (M.map_one_left _).trans ?_
      change f (w₁ z) = _
      rw [hw₁ ⟨z, hz⟩, ← h ⟨z, hz⟩]
end Arche.Lessons.Cells.OneBall
