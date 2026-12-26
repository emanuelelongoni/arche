import Arche.Lessons.Next.N10Circles.FourthCircle
import Arche.Lessons.Next.N10Circles.SixBalls

/-! geo.circles.eg-six-balls: around three balls of the curvatures `1, 1, 12` there is a ring with
the curvatures `24, 19, 9, 4, 9, 19`, and it is forced by its first ball. -/

noncomputable section
namespace Arche.Lessons.Next.N10Circles.EgSixBalls

open Module SharedC SixBalls
open scoped RealInnerProductSpace

/-! ### The circles in the plane of the centres -/

section Plane
open Complex CircleInversion.Shared

lemma norm_eq {z : ℂ} {r : ℝ} (hr : 0 ≤ r) (h : z.re ^ 2 + z.im ^ 2 = r ^ 2) : ‖z‖ = r := by
  rw [← pow_left_inj₀ (norm_nonneg _) hr two_ne_zero, ← normSq_eq_norm_sq, normSq_apply, ← h]; ring

/-- The three vectors of the plane section: circles with the centres `1, -1, 5i/12`. -/
lemma three_circles : FourthCircle.Three (CircleInversion.Shared.vec 1 1)
    (CircleInversion.Shared.vec (-1) 1) (CircleInversion.Shared.vec ⟨0, 5 / 12⟩ (1 / 12)) := by
  have f (a b : ℂ) {s t d : ℝ} (hs : 0 < s) (ht : 0 < t) (hd : d = s + t)
      (h : (a - b).re ^ 2 + (a - b).im ^ 2 = d ^ 2) :
      CircleInversion.Shared.form (CircleInversion.Shared.vec a s)
        (CircleInversion.Shared.vec b t) = -1 := by
    rw [CircleInversion.Touching.form_vec a b hs.ne' ht.ne',
      norm_eq (by rw [hd]; positivity) h, hd]
    field_simp; ring
  exact ⟨FourthCircle.form_symm_B, vec_oriented _ (by norm_num), vec_oriented _ (by norm_num),
    vec_oriented _ (by norm_num), f _ _ (by norm_num) (by norm_num) rfl (by norm_num),
    f _ _ (by norm_num) (by norm_num) rfl (by norm_num),
    f _ _ (by norm_num) (by norm_num) rfl (by norm_num)⟩

/-- By geo.circles.fourth-circle two circles touch the three, with the curvatures
`14 + 10` and `14 - 10`. -/
lemma planar {k : ℝ} (hk : k = 24 ∨ k = 4) : ∃ w : ℂ, ‖w - 1‖ = 1 / k + 1 ∧ ‖w - -1‖ = 1 / k + 1 ∧
    ‖w - ⟨0, 5 / 12⟩‖ = 1 / k + 1 / 12 := by
  have h3 := three_circles
  have c1 := K_vec 1 (s := 1) one_pos
  have c2 := K_vec (-1) (s := 1) one_pos
  have c3 := K_vec ⟨0, 5 / 12⟩ (s := 1 / 12) (by norm_num)
  have ne1 : (1 : ℂ) ≠ -1 := by norm_num
  have data : FourthCircle.Data (circle 1 1) (circle (-1) 1) (circle ⟨0, 5 / 12⟩ (1 / 12))
      ((0 : ℂ) : Plane) ((⟨1 / 13, 5 / 13⟩ : ℂ) : Plane) ((⟨-1 / 13, 5 / 13⟩ : ℂ) : Plane) := by
    have T {u v : E} (hu : Oriented u) (hv : Oriented v) (hne : K u ≠ K v)
        (h : CircleInversion.Shared.form u v = -1) := (FourthCircle.touch_iff_form hu hv hne).mpr (.inr h)
    have m {a z : ℂ} {r : ℝ} (hr : 0 ≤ r) (h : (z - a).re ^ 2 + (z - a).im ^ 2 = r ^ 2) :
        ((z : ℂ) : Plane) ∈ circle a r := (mem_circle_coe _ _ _).mpr (norm_eq hr h)
    refine ⟨.inl ⟨_, _, one_pos, rfl⟩, .inl ⟨_, _, one_pos, rfl⟩, .inl ⟨_, _, by norm_num, rfl⟩,
      ?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [← c1, ← c2]
      refine T h3.h11 h3.h22 ?_ h3.h12
      rw [c1, c2]; exact fun e => ne1 (circle_inj one_pos one_pos e).1
    · rw [← c1, ← c3]
      refine T h3.h11 h3.h33 ?_ h3.h13
      rw [c1, c3]; intro e; have := (circle_inj one_pos (by norm_num) e).2; norm_num at this
    · rw [← c2, ← c3]
      refine T h3.h22 h3.h33 ?_ h3.h23
      rw [c2, c3]; intro e; have := (circle_inj one_pos (by norm_num) e).2; norm_num at this
    iterate 6 exact m (by norm_num) (by norm_num)
    all_goals
      rw [Ne, OnePoint.coe_eq_coe, Complex.ext_iff]; norm_num
  obtain ⟨⟨d, hd⟩, all⟩ := (FourthCircle.fourth_circle data).2 _ _ _ h3 c1 c2 c3
  have cur := (all d hd).2.2.2.2
  have pr := FourthCircle.products h3 hd
  -- a vector with the curvature `k` and the three products
  have found : ∃ u : E, u.1 = k ∧ Oriented u ∧
      CircleInversion.Shared.form u (CircleInversion.Shared.vec 1 1) = -1 ∧
      CircleInversion.Shared.form u (CircleInversion.Shared.vec (-1) 1) = -1 ∧
      CircleInversion.Shared.form u (CircleInversion.Shared.vec ⟨0, 5 / 12⟩ (1 / 12)) = -1 := by
    have sq : √((1 : ℝ) * 1 + 1 * 12 + 12 * 1) = 5 := by
      rw [show (1 : ℝ) * 1 + 1 * 12 + 12 * 1 = 5 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    have k1 : (CircleInversion.Shared.vec 1 1).1 = 1 := by simp [CircleInversion.Shared.vec]
    have k2 : (CircleInversion.Shared.vec (-1) 1).1 = 1 := by simp [CircleInversion.Shared.vec]
    have k3 : (CircleInversion.Shared.vec ⟨0, 5 / 12⟩ (1 / 12)).1 = 12 := by
      simp [CircleInversion.Shared.vec]
    rw [k1, k2, k3, sq] at cur
    have mem : k ∈ ({(1 : ℝ) + 1 + 12 + 2 * 5, 1 + 1 + 12 - 2 * 5} : Set ℝ) := by
      rcases hk with rfl | rfl
      · left; norm_num
      · right; norm_num
    rw [← cur] at mem
    rcases mem with e | e
    · exact ⟨_, e.symm, FourthCircle.uPlus_oriented h3 hd, (pr 2 0).1, (pr 2 0).2.1, (pr 2 0).2.2.1⟩
    · refine ⟨_, e.symm, FourthCircle.uMinus_oriented h3 hd, ?_⟩
      rw [FourthCircle.uMinus_eq]
      exact ⟨(pr (-2) 0).1, (pr (-2) 0).2.1, (pr (-2) 0).2.2.1⟩
  obtain ⟨u, uk, uo, u1, u2, u3⟩ := found
  have kp : 0 < k := by rcases hk with rfl | rfl <;> norm_num
  have uv := vec_of_pos uo (by rw [uk]; exact kp.ne')
  rw [uk] at uv
  have ip : 0 < 1 / k := by positivity
  have dist_of {b : ℂ} {t : ℝ} (ht : 0 < t)
      (h : CircleInversion.Shared.form u (CircleInversion.Shared.vec b t) = -1) :
      ‖(1 / k : ℝ) • u.2.1 - b‖ = 1 / k + t := by
    rw [← uv, CircleInversion.Touching.form_vec _ _ ip.ne' ht.ne', div_eq_iff (by positivity)] at h
    rw [← pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero]
    linarith
  exact ⟨_, dist_of one_pos u1, dist_of one_pos u2, dist_of (by norm_num) u3⟩

end Plane

/-! ### The plane of the centres in space -/

/-- An orthonormal frame at the point `m`, with `e, f` in the plane of the centres. -/
structure Frame (A B C : Ball) (m e f ν : R3) : Prop where
  ee : ⟪e, e⟫ = 1
  ff : ⟪f, f⟫ = 1
  ef : ⟪e, f⟫ = 0
  νν : ⟪ν, ν⟫ = 1
  νe : ⟪ν, e⟫ = 0
  νf : ⟪ν, f⟫ = 0
  hA : A.c = m + e
  hB : B.c = m - e
  hC : C.c = m + (5 / 12 : ℝ) • f

/-- A unit vector orthogonal to two given vectors. -/
lemma exists_normal (e f : R3) : ∃ ν : R3, ⟪ν, ν⟫ = 1 ∧ ⟪ν, e⟫ = 0 ∧ ⟪ν, f⟫ = 0 := by
  have lt : finrank ℝ (ℝ × ℝ) < finrank ℝ R3 := by simp
  have := LinearMap.ker_ne_bot_of_finrank_lt (f := (innerₛₗ ℝ e).prod (innerₛₗ ℝ f)) lt
  obtain ⟨x, hx, h0⟩ := (Submodule.ne_bot_iff _).mp this
  rw [LinearMap.mem_ker] at hx
  have h1 : ⟪e, x⟫ = 0 := congrArg Prod.fst hx
  have h2 : ⟪f, x⟫ = 0 := congrArg Prod.snd hx
  have n0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  refine ⟨‖x‖⁻¹ • x, ?_, ?_, ?_⟩
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
  · rw [real_inner_smul_left, real_inner_comm, h1, mul_zero]
  · rw [real_inner_smul_left, real_inner_comm, h2, mul_zero]

lemma exists_frame {A B C : Ball} (h : Three A B C) (ha : A.r = 1) (hb : B.r = 1)
    (hc : C.r = 1 / 12) : ∃ m e f ν, Frame A B C m e f ν := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [Touches, dist_eq_norm] at h1 h2 h3
  rw [ha, hb] at h1; rw [ha, hc] at h2; rw [hb, hc] at h3
  obtain ⟨m, hm⟩ : ∃ m, m = (1 / 2 : ℝ) • (A.c + B.c) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = (1 / 2 : ℝ) • (A.c - B.c) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = C.c - m := ⟨_, rfl⟩
  have eA : A.c = m + e := by rw [hm, he]; module
  have eB : B.c = m - e := by rw [hm, he]; module
  have eC : C.c = m + g := by rw [hg]; abel
  have ee : ⟪e, e⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, he, norm_smul, h1]; norm_num
  have a := congrArg (· ^ 2) h2
  have b := congrArg (· ^ 2) h3
  rw [eA, eC, show m + e - (m + g) = e - g by abel, norm_sub_sq_real,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ee] at a
  rw [eB, eC, show m - e - (m + g) = -(e + g) by abel, norm_neg, norm_add_sq_real,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ee] at b
  have eg : ⟪e, g⟫ = 0 := by linarith
  have gg : ⟪g, g⟫ = 25 / 144 := by rw [eg] at a; linarith
  obtain ⟨ν, νν, νe, νf⟩ := exists_normal e ((12 / 5 : ℝ) • g)
  refine ⟨m, e, (12 / 5 : ℝ) • g, ν, ee, ?_, ?_, νν, νe, νf, eA, eB, ?_⟩
  · rw [real_inner_smul_left, real_inner_smul_right, gg]; norm_num
  · rw [real_inner_smul_right, eg, mul_zero]
  · rw [eC]; module

/-- The plane of the centres as a copy of the complex plane. -/
def emb (m e f : R3) (z : ℂ) : R3 := m + z.re • e + z.im • f

variable {A B C : Ball} {m e f ν : R3}

lemma dist_emb (h : Frame A B C m e f ν) (z w : ℂ) : dist (emb m e f z) (emb m e f w) = ‖z - w‖ := by
  rw [← pow_left_inj₀ dist_nonneg (norm_nonneg _) two_ne_zero, dist_eq_norm,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← real_inner_self_eq_norm_sq]
  rw [show emb m e f z - emb m e f w = (z - w).re • e + (z - w).im • f by
    simp only [emb, Complex.sub_re, Complex.sub_im]; module]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h.ee,
    h.ff, h.ef, real_inner_comm e f]
  ring

lemma emb_centres (h : Frame A B C m e f ν) :
    A.c = emb m e f 1 ∧ B.c = emb m e f (-1) ∧ C.c = emb m e f ⟨0, 5 / 12⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [h.hA]; simp [emb]
  · rw [h.hB]; simp [emb, sub_eq_add_neg]
  · rw [h.hC]; simp [emb]

/-- A ball touches `A`, `B` and `C`. -/
def Around (A B C S : Ball) : Prop := Touches S A ∧ Touches S B ∧ Touches S C

/-- The two balls with their centres in the plane, of the curvatures 24 and 4. -/
lemma planar_ball (h : Frame A B C m e f ν) (ha : A.r = 1) (hb : B.r = 1) (hc : C.r = 1 / 12)
    {k : ℝ} (hk : k = 24 ∨ k = 4) :
    ∃ P : Ball, P.r = 1 / k ∧ Around A B C P ∧ ∃ z, P.c = emb m e f z := by
  have kp : 0 < k := by rcases hk with rfl | rfl <;> norm_num
  obtain ⟨w, w1, w2, w3⟩ := planar hk
  obtain ⟨eA, eB, eC⟩ := emb_centres h
  refine ⟨⟨emb m e f w, 1 / k, by positivity⟩, rfl, ⟨?_, ?_, ?_⟩, w, rfl⟩
  · rw [Touches, eA, dist_emb h, ha]; exact w1
  · rw [Touches, eB, dist_emb h, hb]; exact w2
  · rw [Touches, eC, dist_emb h, hc]; exact w3

/-- The points of the plane, described by the three centres. -/
lemma mem_span_iff (h : Frame A B C m e f ν) (x : R3) :
    x ∈ affineSpan ℝ {A.c, B.c, C.c} ↔ ∃ z, x = emb m e f z := by
  constructor
  · intro hx
    refine affineSpan_induction (p := fun x => ∃ z, x = emb m e f z) hx ?_ ?_
    · obtain ⟨eA, eB, eC⟩ := emb_centres h
      rintro _ (rfl | rfl | rfl)
      · exact ⟨_, eA⟩
      · exact ⟨_, eB⟩
      · exact ⟨_, eC⟩
    · rintro c _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ ⟨d, rfl⟩
      refine ⟨⟨c * (a.re - b.re) + d.re, c * (a.im - b.im) + d.im⟩, ?_⟩
      simp only [emb, vsub_eq_sub, vadd_eq_add]; module
  · rintro ⟨z, rfl⟩
    have a : A.c ∈ affineSpan ℝ {A.c, B.c, C.c} := subset_affineSpan ℝ _ (by simp)
    have b : B.c ∈ affineSpan ℝ {A.c, B.c, C.c} := subset_affineSpan ℝ _ (by simp)
    have c : C.c ∈ affineSpan ℝ {A.c, B.c, C.c} := subset_affineSpan ℝ _ (by simp)
    have s1 := AffineSubspace.smul_vsub_vadd_mem _ (z.re / 2 - 1 / 2 + 6 / 5 * z.im) a b a
    have s2 := AffineSubspace.smul_vsub_vadd_mem _ (12 / 5 * z.im) c a s1
    convert s2 using 1
    simp only [emb, vsub_eq_sub, vadd_eq_add, h.hA, h.hB, h.hC]; module

/-! ### The reflection in the plane of the centres -/

/-- The vector of the plane of the centres. -/
def N (m ν : R3) : F := (0, ν, 2 * ⟪ν, m⟫)

lemma form_N (S : Ball) : form (N m ν) (vec S) = (⟪ν, S.c⟫ - ⟪ν, m⟫) / S.r := by
  rw [form_eq]
  simp only [N, vec, real_inner_smul_right]; ring

lemma form_NN (h : Frame A B C m e f ν) : form (N m ν) (N m ν) = 1 := by
  rw [form_eq]; simp only [N, h.νν]; ring

/-- The vectors of balls with their centres in the plane are orthogonal to `N`. -/
lemma form_N_emb (h : Frame A B C m e f ν) {S : Ball} {z : ℂ} (hS : S.c = emb m e f z) :
    form (N m ν) (vec S) = 0 := by
  rw [form_N, hS, emb, inner_add_right, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, h.νe, h.νf]; simp

lemma N_mem (h : Frame A B C m e f ν) : N m ν ∈ Wt A B C ∧ form (N m ν) (n A B C) = 0 := by
  obtain ⟨eA, eB, eC⟩ := emb_centres h
  have a := form_N_emb h eA
  have b := form_N_emb h eB
  have c := form_N_emb h eC
  exact ⟨mem_W.mpr ⟨a, b, c⟩, by rw [n, map_add, map_add, a, b, c]; norm_num⟩

/-- The reflection `x ↦ x - 2 ⟨x, N⟩ N`. It does not change the first entry. -/
def ρ (m ν : R3) (x : F) : F := x - (2 * form x (N m ν)) • N m ν

lemma ρ_fst (x : F) : (ρ m ν x).1 = x.1 := by simp [ρ, N]

lemma form_ρ (h : Frame A B C m e f ν) (x y : F) : form (ρ m ν x) (ρ m ν y) = form x y := by
  simp only [ρ, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    form_NN h, form_comm (N m ν) y]
  ring

lemma ρ_mem (h : Frame A B C m e f ν) {x : F} (hx : x ∈ Wt A B C) : ρ m ν x ∈ Wt A B C :=
  Submodule.sub_mem _ hx (Submodule.smul_mem _ _ (N_mem h).1)

lemma n_fst (ha : A.r = 1) (hb : B.r = 1) (hc : C.r = 1 / 12) : (n A B C).1 = 14 := by
  change 1 / A.r + 1 / B.r + 1 / C.r = 14
  rw [ha, hb, hc]; norm_num

/-- What is fixed from now on: the three balls, a frame, and the ball of curvature 24 with its
centre in the plane. -/
structure Setup (A B C : Ball) (m e f ν : R3) (P : Ball) : Prop where
  three : Three A B C
  frame : Frame A B C m e f ν
  ha : A.r = 1
  hb : B.r = 1
  hc : C.r = 1 / 12
  hP : P.r = 1 / 24
  around : Around A B C P
  plane : ∃ z, P.c = emb m e f z

variable {P : Ball}

/-- The vector `t₀` of the ball `P`. -/
lemma t0_facts (s : Setup A B C m e f ν P) :
    vec P - n A B C ∈ Wt A B C ∧ form (vec P - n A B C) (vec P - n A B C) = 4 ∧
      form (vec P - n A B C) (N m ν) = 0 ∧ (vec P - n A B C).1 = 10 := by
  obtain ⟨a, b, c⟩ := s.around
  obtain ⟨z, hz⟩ := s.plane
  obtain ⟨t1, t2⟩ := t_mem s.three a b c
  refine ⟨t1, t2, ?_, ?_⟩
  · rw [form_comm, map_sub, form_N_emb s.frame hz, (N_mem s.frame).2, sub_zero]
  · change 1 / P.r - (n A B C).1 = 10
    rw [n_fst s.ha s.hb s.hc, s.hP]; norm_num

/-- Every ball around the three has the vector `n + a t₀ + b N`. -/
lemma expand (s : Setup A B C m e f ν P) {x : F} (hx : x ∈ Wt A B C) :
    ∃ a b : ℝ, x = a • (vec P - n A B C) + b • N m ν ∧ form x x = 4 * a ^ 2 + b ^ 2 ∧
      x.1 = 10 * a ∧ form x (N m ν) = b ∧ form (vec P - n A B C) x = 4 * a := by
  obtain ⟨t1, t2, t3, t4⟩ := t0_facts s
  obtain ⟨a, b, rfl⟩ := coordinates s.three t1 (N_mem s.frame).1 hx (by rw [t2]; norm_num)
    (by rw [form_NN s.frame]; norm_num) t3
  refine ⟨a, b, rfl, ?_, ?_, ?_, ?_⟩
  · simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, t2, t3,
      form_comm (N m ν) (vec P - n A B C), form_NN s.frame]; ring
  · rw [Prod.fst_add, Prod.smul_fst, Prod.smul_fst, t4]; simp [N]; ring
  · simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, t3,
      form_NN s.frame]; ring
  · rw [map_add, map_smul, map_smul, t2, t3, smul_eq_mul, smul_eq_mul]; ring

/-- A ball of curvature 24 around the three is `P`, so its centre is in the plane. -/
lemma eq_P (s : Setup A B C m e f ν P) {S : Ball} (hS : Around A B C S) (hr : S.r = 1 / 24) :
    S = P := by
  obtain ⟨m1, l1⟩ := t_mem s.three hS.1 hS.2.1 hS.2.2
  obtain ⟨a, b, e1, e2, e3, -, -⟩ := expand s m1
  have x : (vec S - n A B C).1 = 10 := by
    change 1 / S.r - (n A B C).1 = 10
    rw [n_fst s.ha s.hb s.hc, hr]; norm_num
  have ha : a = 1 := by linarith
  have hb : b = 0 := by rw [l1, ha] at e2; nlinarith
  rw [ha, hb, one_smul, zero_smul, add_zero] at e1
  exact vec_injective (sub_left_injective e1)

/-- A ball around the three with its centre in the plane has the curvature 24 or 4, and it is
determined by this. -/
lemma in_plane (s : Setup A B C m e f ν P) {S Q : Ball} (hS : Around A B C S)
    (hz : ∃ z, S.c = emb m e f z) (hQ : Around A B C Q) (hz' : ∃ z, Q.c = emb m e f z)
    (hr : Q.r = 1 / 4) : S = P ∨ S = Q := by
  have sign {S : Ball} (hS : Around A B C S) (hz : ∃ z, S.c = emb m e f z) :
      ∃ a : ℝ, (a = 1 ∨ a = -1) ∧ vec S - n A B C = a • (vec P - n A B C) := by
    obtain ⟨m1, l1⟩ := t_mem s.three hS.1 hS.2.1 hS.2.2
    obtain ⟨a, b, e1, e2, -, e4, -⟩ := expand s m1
    obtain ⟨z, hz⟩ := hz
    have hb : b = 0 := by
      rw [← e4, form_comm, map_sub, form_N_emb s.frame hz, (N_mem s.frame).2, sub_zero]
    rw [l1, hb] at e2
    exact ⟨a, mul_self_eq_one_iff.mp (by linarith), by rw [e1, hb, zero_smul, add_zero]⟩
  obtain ⟨a, ha, e1⟩ := sign hS hz
  obtain ⟨b, hb, e2⟩ := sign hQ hz'
  have b' : b = -1 := by
    refine hb.resolve_left fun h => ?_
    rw [h, one_smul] at e2
    have := congrArg Ball.r (vec_injective (sub_left_injective e2))
    rw [hr, s.hP] at this; norm_num at this
  rcases ha with rfl | rfl
  · left; rw [one_smul] at e1; exact vec_injective (sub_left_injective e1)
  · right; rw [← b', ← e2] at e1; exact vec_injective (sub_left_injective e1)

/-! ### The other four balls -/

/-- The curvatures are forced. -/
lemma forced (s : Setup A B C m e f ν P) {S : ℕ → Ball} (hS : Ring A B C S)
    (hr : (S 0).r = 1 / 24) : (S 1).r = 1 / 19 ∧ (S 2).r = 1 / 9 ∧ (S 3).r = 1 / 4 ∧
      (S 4).r = 1 / 9 ∧ (S 5).r = 1 / 19 := by
  have h0 : S 0 = P := eq_P s (hS.around 0 (by norm_num)) hr
  have T0 : t A B C S 0 = vec P - n A B C := by rw [t, h0]
  obtain ⟨p1, p2, p3, p4⟩ := t0_facts s
  rw [← T0] at p1 p2 p3 p4
  obtain ⟨a0, b0, c0⟩ := hS.around 0 (by norm_num)
  obtain ⟨a1, b1, c1⟩ := hS.around 1 (by norm_num)
  have nx : Sixty (t A B C S 0) (t A B C S 1) :=
    t_next s.three a0 b0 c0 a1 b1 c1 (hS.chain 0 (by norm_num))
  have m1 : t A B C S 1 ∈ Wt A B C := (t_mem s.three a1 b1 c1).1
  -- `t₀ = t₁ + t₅`
  have t5 : t A B C S 5 = t A B C S 0 - t A B C S 1 := by
    rw [turn s.three hS (j := 3) (by norm_num), three_steps s.three hS (j := 1) (by norm_num),
      three_steps s.three hS (j := 0) (by norm_num)]; abel
  -- the reflection leaves `t₀` in place and exchanges `t₁` and `t₅`
  have fix : ρ m ν (t A B C S 0) = t A B C S 0 := by rw [ρ, p3]; simp
  have nx' : Sixty (t A B C S 0) (ρ m ν (t A B C S 1)) := by
    refine ⟨nx.1, by rw [form_ρ s.frame]; exact nx.2.1, ?_⟩
    nth_rw 1 [← fix]
    rw [form_ρ s.frame]; exact nx.2.2
  have moved : t A B C S 1 ≠ ρ m ν (t A B C S 1) := by
    intro h
    obtain ⟨a, b, -, e2, -, e4, e5⟩ := expand s m1
    have hb : b = 0 := by
      rw [ρ, eq_comm, sub_eq_self, smul_eq_zero] at h
      rcases h with h | h
      · rw [← e4]; linarith
      · have := form_NN s.frame
        rw [h, map_zero] at this; norm_num at this
    rw [← T0, nx.2.2] at e5
    rw [nx.2.1, hb] at e2
    rw [show a = 1 / 2 by linarith] at e2
    norm_num at e2
  have ex : t A B C S 5 = ρ m ν (t A B C S 1) := by
    have := two_sides s.three p1 m1 (ρ_mem s.frame m1) nx nx' moved
    rw [t5, ← this]; abel
  have x5 : (t A B C S 5).1 = (t A B C S 1).1 := by rw [ex, ρ_fst]
  have x0 : (t A B C S 0).1 = (t A B C S 1).1 + (t A B C S 5).1 := by
    rw [t5, Prod.fst_sub]; ring
  have cur (j : ℕ) : (t A B C S j).1 = 1 / (S j).r - 14 := by
    change 1 / (S j).r - (n A B C).1 = _
    rw [n_fst s.ha s.hb s.hc]
  -- opposite balls have the sum 28
  obtain ⟨-, o0, o1, o2⟩ := six_balls s.three hS
  have sum : 2 * (1 / A.r + 1 / B.r + 1 / C.r) = 28 := by rw [s.ha, s.hb, s.hc]; norm_num
  rw [sum] at o0 o1 o2
  rw [p4, cur 1, cur 5] at x0
  rw [cur 1, cur 5] at x5
  have inv {j : ℕ} {k : ℝ} (h : 1 / (S j).r = k) : (S j).r = 1 / k := by
    rw [← h, one_div_one_div]
  refine ⟨inv ?_, inv ?_, inv ?_, inv ?_, inv ?_⟩
  · linarith
  · linarith
  · rw [hr] at o0; norm_num at o0 ⊢; linarith
  · linarith
  · linarith

/-- A vector of length one with a positive first entry belongs to a ball. -/
lemma ball_of_vec {u : F} (h : form u u = 1) (hk : 0 < u.1) : ∃ S : Ball, vec S = u := by
  refine ⟨⟨(1 / u.1) • u.2.1, 1 / u.1, by positivity⟩, ?_⟩
  have k0 := hk.ne'
  rw [form_eq, real_inner_self_eq_norm_sq] at h
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [vec]
  · simp [vec, smul_smul, k0]
  · simp only [vec, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    field_simp; linarith

/-- The vectors `t j` of a ring that starts with `x` and `y`: each one is between its
neighbours. -/
def turnSeq (x y : F) : ℕ → F
  | 0 => x
  | 1 => y
  | j + 2 => turnSeq x y (j + 1) - turnSeq x y j

/-- The ring exists. -/
lemma ring_exists (s : Setup A B C m e f ν P) : ∃ S, Ring A B C S ∧ (S 0).r = 1 / 24 := by
  obtain ⟨p1, p2, p3, p4⟩ := t0_facts s
  set x := vec P - n A B C with hx
  -- the vector with the length 2 and the angle 60 degrees on one side of `t₀`
  set y : F := (1 / 2 : ℝ) • x + √3 • N m ν with hy
  have s3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have ym : y ∈ Wt A B C :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ p1) (Submodule.smul_mem _ _ (N_mem s.frame).1)
  have xy : form x y = 2 := by
    rw [hy, map_add, map_smul, map_smul, p2, p3]; norm_num
  have yy : form y y = 4 := by
    simp only [hy, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, p2,
      p3, form_comm (N m ν) x, form_NN s.frame]
    linear_combination s3
  have y1 : y.1 = 5 := by
    rw [hy, Prod.fst_add, Prod.smul_fst, Prod.smul_fst, p4]; simp [N]; norm_num
  let T := turnSeq x y
  -- the products along the sequence
  have pr : ∀ j, T j ∈ Wt A B C ∧ T (j + 1) ∈ Wt A B C ∧ form (T j) (T j) = 4 ∧
      form (T (j + 1)) (T (j + 1)) = 4 ∧ form (T j) (T (j + 1)) = 2 := by
    intro j
    induction j with
    | zero => exact ⟨p1, ym, p2, yy, xy⟩
    | succ j ih =>
      obtain ⟨a, b, c, d, g⟩ := ih
      have e : T (j + 1 + 1) = T (j + 1) - T j := rfl
      refine ⟨b, e ▸ Submodule.sub_mem _ b a, d, ?_, ?_⟩
      · simp only [e, map_sub, LinearMap.sub_apply, c, d, g, form_comm (T (j + 1)) (T j)]; norm_num
      · rw [e, map_sub, d, form_comm, g]; norm_num
  -- the first entries are `10, 5, -5, -10, -5, 5`, again and again
  have en : ∀ j, ((T j).1 = 10 ∧ (T (j + 1)).1 = 5) ∨ ((T j).1 = 5 ∧ (T (j + 1)).1 = -5) ∨
      ((T j).1 = -5 ∧ (T (j + 1)).1 = -10) ∨ ((T j).1 = -10 ∧ (T (j + 1)).1 = -5) ∨
      ((T j).1 = -5 ∧ (T (j + 1)).1 = 5) ∨ ((T j).1 = 5 ∧ (T (j + 1)).1 = 10) := by
    intro j
    induction j with
    | zero => exact .inl ⟨p4, y1⟩
    | succ j ih =>
      have e : (T (j + 1 + 1)).1 = (T (j + 1)).1 - (T j).1 := rfl
      rw [e]
      rcases ih with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> norm_num
  obtain ⟨n1, n2, n3, nn⟩ := (tri s.three).sum
  have Wn {u : F} (hu : u ∈ Wt A B C) : form u (n A B C) = 0 := by
    obtain ⟨a, b, c⟩ := mem_W.mp hu
    rw [n, map_add, map_add, a, b, c]; norm_num
  have prod {u v : F} (hu : u ∈ Wt A B C) (hv : v ∈ Wt A B C) :
      form (n A B C + u) (n A B C + v) = form u v - 3 := by
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, Wn hu, form_comm _ v, Wn hv, n,
      nn]; ring
  -- all numbers are positive, so all vectors belong to balls
  have balls : ∀ j, ∃ S : Ball, vec S = n A B C + T j := by
    intro j
    refine ball_of_vec (by rw [prod (pr j).1 (pr j).1, (pr j).2.2.1]; norm_num) ?_
    rw [Prod.fst_add, n_fst s.ha s.hb s.hc]
    rcases en j with h | h | h | h | h | h <;> rw [h.1] <;> norm_num
  choose S hS using balls
  refine ⟨S, ⟨fun j _ => ?_, fun j _ => ?_, fun j hj _ => ?_⟩, ?_⟩
  · obtain ⟨a, b, c⟩ := mem_W.mp (pr j).1
    rw [touches_iff, touches_iff, touches_iff, hS, map_add, LinearMap.add_apply, LinearMap.add_apply,
      LinearMap.add_apply, a, b, c, n, n1, n2, n3]
    norm_num
  · rw [touches_iff, hS, hS, prod (pr j).1 (pr j).2.1, (pr j).2.2.2.2]; norm_num
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    intro h
    have h' := congrArg vec h
    rw [Nat.add_sub_cancel, hS, hS, add_right_inj] at h'
    have q := (pr (i + 1)).2.2.2.2
    rw [h', form_comm, (pr i).2.2.2.2] at q
    have r : form (T i) (T (i + 1 + 1)) = -2 := by
      rw [show T (i + 1 + 1) = T (i + 1) - T i from rfl, map_sub, (pr i).2.2.2.2, (pr i).2.2.1]
      norm_num
    rw [h', (pr i).2.2.1] at r; norm_num at r
  · have : S 0 = P := vec_injective (by rw [hS]; change n A B C + x = _; rw [hx]; abel)
    rw [this, s.hP]

/-- Three balls of this kind exist. -/
lemma balls_exist : ∃ A B C : Ball, Three A B C ∧ A.r = 1 ∧ B.r = 1 ∧ C.r = 1 / 12 := by
  have d (x y : R3) {r : ℝ} (hr : 0 ≤ r) (h : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2
      = r ^ 2) : dist x y = r := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_three, Real.dist_eq, Real.dist_eq, Real.dist_eq, sq_abs,
      sq_abs, sq_abs, h, Real.sqrt_sq hr]
  refine ⟨⟨!₂[1, 0, 0], 1, one_pos⟩, ⟨!₂[-1, 0, 0], 1, one_pos⟩, ⟨!₂[0, 5 / 12, 0], 1 / 12,
    by norm_num⟩, ⟨?_, ?_, ?_⟩, rfl, rfl, rfl⟩ <;> refine d _ _ (by norm_num) ?_ <;> simp <;> norm_num

/-- geo.circles.eg-six-balls. Three balls with the radii `1, 1, 1/12` that touch each other exist.
For all such balls: exactly two balls with their centres in the plane of the three centres touch
all three, and they have the curvatures 24 and 4; a ball of curvature 24 that touches all three is
the first of them; in every ring that begins with the curvature 24 the curvatures are
`24, 19, 9, 4, 9, 19`; and such a ring exists. -/
theorem eg_six_balls :
    (∃ A B C : Ball, Three A B C ∧ A.r = 1 ∧ B.r = 1 ∧ C.r = 1 / 12) ∧
    ∀ A B C : Ball, Three A B C → A.r = 1 → B.r = 1 → C.r = 1 / 12 →
      (∃ P Q : Ball, 1 / P.r = 24 ∧ 1 / Q.r = 4 ∧
        (∀ S, Around A B C S ∧ S.c ∈ affineSpan ℝ {A.c, B.c, C.c} ↔ S = P ∨ S = Q) ∧
        ∀ S, Around A B C S → 1 / S.r = 24 → S = P) ∧
      (∀ S, Ring A B C S → 1 / (S 0).r = 24 → 1 / (S 1).r = 19 ∧ 1 / (S 2).r = 9 ∧
        1 / (S 3).r = 4 ∧ 1 / (S 4).r = 9 ∧ 1 / (S 5).r = 19 ∧ S 6 = S 0) ∧
      ∃ S, Ring A B C S ∧ 1 / (S 0).r = 24 := by
  refine ⟨balls_exist, fun A B C h ha hb hc => ?_⟩
  obtain ⟨m, e, f, ν, fr⟩ := exists_frame h ha hb hc
  obtain ⟨P, rP, aP, zP⟩ := planar_ball fr ha hb hc (.inl rfl)
  obtain ⟨Q, rQ, aQ, zQ⟩ := planar_ball fr ha hb hc (.inr rfl)
  have s : Setup A B C m e f ν P := ⟨h, fr, ha, hb, hc, rP, aP, zP⟩
  have flip {r k : ℝ} (h : 1 / r = k) : r = 1 / k := by rw [← h, one_div_one_div]
  refine ⟨⟨P, Q, by rw [rP]; norm_num, by rw [rQ]; norm_num, fun S => ⟨fun hS => ?_, ?_⟩,
    fun S hS hr => eq_P s hS (flip hr)⟩, fun S hS hr => ?_, ?_⟩
  · exact in_plane s hS.1 ((mem_span_iff fr _).mp hS.2) aQ zQ rQ
  · rintro (rfl | rfl)
    · exact ⟨aP, (mem_span_iff fr _).mpr zP⟩
    · exact ⟨aQ, (mem_span_iff fr _).mpr zQ⟩
  · obtain ⟨r1, r2, r3, r4, r5⟩ := forced s hS (flip hr)
    rw [r1, r2, r3, r4, r5]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, (six_balls h hS).1⟩
  · obtain ⟨S, hS, hr⟩ := ring_exists s
    exact ⟨S, hS, by rw [hr]; norm_num⟩

end Arche.Lessons.Next.N10Circles.EgSixBalls
end
