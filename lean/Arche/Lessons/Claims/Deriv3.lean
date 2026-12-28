import Mathlib

/-!
Certificates for claims of the inquiry "Two tracks in the snow" (batch Deriv3).
-/

namespace Arche.Lessons.Claims.Deriv3

open Polynomial

/-- `same-centre`. -/
theorem same_centre (p : ℂ[X]) (n : ℕ) (hn : 2 ≤ n) (hp : p.natDegree = n) :
    p.roots.card = n ∧ (derivative p).roots.card = n - 1 ∧
      p.roots.sum / (n : ℂ) = (derivative p).roots.sum / ((n - 1 : ℕ) : ℂ) := by
  have hp0 : p ≠ 0 := by
    rintro rfl; rw [natDegree_zero] at hp; omega
  have hd : (derivative p).natDegree = n - 1 := by
    rw [natDegree_derivative, hp]
  have hsp : p.Splits := IsAlgClosed.splits p
  have hsd : (derivative p).Splits := IsAlgClosed.splits _
  have c1 : p.roots.card = n := by
    rw [← hsp.natDegree_eq_card_roots, hp]
  have c2 : (derivative p).roots.card = n - 1 := by
    rw [← hsd.natDegree_eq_card_roots, hd]
  refine ⟨c1, c2, ?_⟩
  have h1 := hsp.nextCoeff_eq_neg_sum_roots_mul_leadingCoeff
  have h2 := hsd.nextCoeff_eq_neg_sum_roots_mul_leadingCoeff
  have n1 : p.nextCoeff = p.coeff (n - 1) := by
    rw [nextCoeff_of_natDegree_pos (by omega), hp]
  have n2 : (derivative p).nextCoeff = p.coeff (n - 1) * ((n - 1 : ℕ) : ℂ) := by
    rw [nextCoeff_of_natDegree_pos (by omega), hd, coeff_derivative]
    have e : n - 1 - 1 + 1 = n - 1 := by omega
    have e' : ((n - 1 - 1 : ℕ) : ℂ) + 1 = ((n - 1 : ℕ) : ℂ) := by
      exact_mod_cast congrArg (fun k : ℕ => (k : ℂ)) e
    rw [e, e']
  have l2 : (derivative p).leadingCoeff = p.leadingCoeff * (n : ℂ) := by
    unfold leadingCoeff
    rw [hd, hp, coeff_derivative]
    have e : n - 1 + 1 = n := by omega
    have e' : ((n - 1 : ℕ) : ℂ) + 1 = (n : ℂ) := by
      exact_mod_cast congrArg (fun k : ℕ => (k : ℂ)) e
    rw [e, e']
  have hn0 : (n : ℂ) ≠ 0 := by
    exact_mod_cast (show n ≠ 0 by omega)
  have hm0 : ((n - 1 : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (show n - 1 ≠ 0 by omega)
  have hl : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp0
  rw [n1] at h1
  rw [n2, l2, h1] at h2
  rw [div_eq_div_iff hn0 hm0]
  apply mul_left_cancel₀ hl
  linear_combination -h2

/-- `third-zero`. -/
theorem third_zero (k a b c : ℝ) (p : ℝ → ℝ) (hp : ∀ x, p x = k * (x - a) * (x - b) * (x - c))
    (m : ℝ) (hm : m = (a + b) / 2) :
    p m + deriv p m * (c - m) = 0 := by
  have e : p = fun x => k * (x - a) * (x - b) * (x - c) := funext hp
  have h : HasDerivAt p
      ((k * 1 * (m - b) + k * (m - a) * 1) * (m - c) + k * (m - a) * (m - b) * 1) m := by
    rw [e]
    exact ((((hasDerivAt_id m).sub_const a).const_mul k).mul
      ((hasDerivAt_id m).sub_const b)).mul ((hasDerivAt_id m).sub_const c)
  rw [h.deriv, hp, hm]
  ring

lemma constant_sign {g : ℝ → ℝ} (hg : Continuous g) (h0 : ∀ x, g x ≠ 0) {x : ℝ} (hx : 0 < g x) :
    ∀ y, 0 < g y := by
  intro y
  rcases lt_or_gt_of_ne (h0 y) with h | h
  · obtain ⟨z, hz⟩ := mem_range_of_exists_le_of_exists_ge hg ⟨y, h.le⟩ ⟨x, hx.le⟩
    exact absurd hz (h0 z)
  · exact h

/-- A function with positive second derivative and a nonzero slope is positive somewhere. -/
lemma somewhere_pos {g : ℝ → ℝ} (hg : Differentiable ℝ g) (_hg' : Differentiable ℝ (deriv g))
    (h2 : ∀ x, 0 < deriv (deriv g) x) (h1 : deriv g 0 ≠ 0) : ∃ x, 0 < g x := by
  have mono : StrictMono (deriv g) := strictMono_of_deriv_pos h2
  rcases lt_or_gt_of_ne h1 with h | h
  · set X : ℝ := (|g 0| + 1) / (-deriv g 0) with hX
    have hXpos : 0 < X := by
      apply div_pos (by positivity); linarith
    obtain ⟨c, hc, hs⟩ := exists_deriv_eq_slope g (show -X < 0 by linarith)
      hg.continuous.continuousOn hg.differentiableOn
    have hcd : deriv g c < deriv g 0 := mono hc.2
    rw [sub_neg_eq_add, zero_add, eq_div_iff hXpos.ne'] at hs
    have h3 : deriv g c * X ≤ deriv g 0 * X := mul_le_mul_of_nonneg_right hcd.le hXpos.le
    have h4 : (-deriv g 0) * X = |g 0| + 1 := by
      rw [hX, mul_div_cancel₀]; exact (neg_pos.mpr h).ne'
    exact ⟨-X, by linarith [neg_abs_le (g 0)]⟩
  · set X : ℝ := (|g 0| + 1) / (deriv g 0) with hX
    have hXpos : 0 < X := div_pos (by positivity) h
    obtain ⟨c, hc, hs⟩ := exists_deriv_eq_slope g hXpos
      hg.continuous.continuousOn hg.differentiableOn
    have hcd : deriv g 0 < deriv g c := mono hc.1
    rw [sub_zero, eq_div_iff hXpos.ne'] at hs
    have h3 : deriv g 0 * X ≤ deriv g c * X := mul_le_mul_of_nonneg_right hcd.le hXpos.le
    have h4 : deriv g 0 * X = |g 0| + 1 := by
      rw [hX, mul_div_cancel₀]; exact h.ne'
    exact ⟨X, by linarith [neg_abs_le (g 0)]⟩

/-- If none of `g`, `g'`, `g''` vanishes, then `g` and `g''` have the same sign. -/
lemma same_sign {g : ℝ → ℝ} (hg : Differentiable ℝ g) (hg' : Differentiable ℝ (deriv g))
    (hc : Continuous (deriv (deriv g))) (h0 : ∀ x, g x ≠ 0) (h1 : ∀ x, deriv g x ≠ 0)
    (h2 : ∀ x, deriv (deriv g) x ≠ 0) (x : ℝ) : 0 < g x * deriv (deriv g) x := by
  rcases lt_or_gt_of_ne (h2 0) with h | h
  · have d1 : deriv (-g) = -deriv g := by
      funext y; simp [deriv.neg]
    have d2 : deriv (deriv (-g)) = -deriv (deriv g) := by
      rw [d1]; funext y; simp [deriv.neg]
    have neg2 : ∀ y, 0 < -deriv (deriv g) y :=
      constant_sign (g := fun y => -deriv (deriv g) y) hc.neg
        (fun y => neg_ne_zero.mpr (h2 y)) (x := 0) (by linarith)
    obtain ⟨y, hy⟩ := somewhere_pos (g := -g) hg.neg (by rw [d1]; exact hg'.neg)
      (by intro z; rw [d2]; exact neg2 z) (by rw [d1]; simpa using h1 0)
    have negg : ∀ z, 0 < -g z :=
      constant_sign (g := fun z => -g z) hg.continuous.neg
        (fun z => neg_ne_zero.mpr (h0 z)) (x := y) (by simpa using hy)
    exact mul_pos_of_neg_of_neg (by linarith [negg x]) (by linarith [neg2 x])
  · have pos2 := constant_sign hc h2 h
    obtain ⟨y, hy⟩ := somewhere_pos hg hg' pos2 (h1 0)
    exact mul_pos (constant_sign hg.continuous h0 hy x) (pos2 x)

/-- `four-numbers`. -/
theorem four_numbers (f : ℝ → ℝ) (h0 : Differentiable ℝ f) (h1 : Differentiable ℝ (deriv f))
    (h2 : Differentiable ℝ (deriv (deriv f))) (h3 : Continuous (deriv (deriv (deriv f)))) :
    ∃ x, 0 ≤ f x * deriv f x * deriv (deriv f) x * deriv (deriv (deriv f)) x := by
  by_contra h
  push Not at h
  have z0 : ∀ x, f x ≠ 0 := fun x e => by have := h x; simp [e] at this
  have z1 : ∀ x, deriv f x ≠ 0 := fun x e => by have := h x; simp [e] at this
  have z2 : ∀ x, deriv (deriv f) x ≠ 0 := fun x e => by have := h x; simp [e] at this
  have z3 : ∀ x, deriv (deriv (deriv f)) x ≠ 0 := fun x e => by have := h x; simp [e] at this
  have a := same_sign h0 h1 h2.continuous z0 z1 z2 0
  have b := same_sign h1 h2 h3 z1 z2 z3 0
  have := mul_pos a b
  have := h 0
  nlinarith

/-- `calm`. -/
theorem calm (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (h : Filter.Tendsto (fun x => f x + deriv f x) Filter.atTop (nhds 0)) :
    Filter.Tendsto f Filter.atTop (nhds 0) := by
  have key : ∀ g : ℝ → ℝ, Differentiable ℝ g → ∀ ε x0 : ℝ, (∀ x, x0 ≤ x → g x + deriv g x ≤ ε) →
      ∀ x, x0 ≤ x → g x - ε ≤ Real.exp x0 * (g x0 - ε) * Real.exp (-x) := by
    intro g hg ε x0 hb x hx
    have hd : ∀ y, HasDerivAt (fun y => Real.exp y * (g y - ε))
        (Real.exp y * (g y - ε) + Real.exp y * deriv g y) y := fun y =>
      (Real.hasDerivAt_exp y).mul ((hg y).hasDerivAt.sub_const ε)
    have anti : AntitoneOn (fun y => Real.exp y * (g y - ε)) (Set.Ici x0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici x0)
      · exact (fun y _ => (hd y).continuousAt.continuousWithinAt)
      · exact (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
      · intro y hy
        rw [interior_Ici] at hy
        rw [(hd y).deriv]
        have := hb y (le_of_lt hy)
        have e : Real.exp y * (g y - ε) + Real.exp y * deriv g y
            = Real.exp y * (g y + deriv g y - ε) := by ring
        rw [e]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos y).le (by linarith)
    have := anti (Set.self_mem_Ici : x0 ∈ Set.Ici x0) (show x ∈ Set.Ici x0 from hx) hx
    simp only at this
    have h2 := mul_le_mul_of_nonneg_right this (Real.exp_pos (-x)).le
    have e : Real.exp x * (g x - ε) * Real.exp (-x) = g x - ε := by
      rw [Real.exp_neg]; field_simp
    rwa [e] at h2
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h' := (Metric.tendsto_atTop.mp h) (ε / 2) (by linarith)
  obtain ⟨x0, hx0⟩ := h'
  set C : ℝ := |Real.exp x0 * (f x0 - ε / 2)| + |Real.exp x0 * (-f x0 - ε / 2)| with hC
  have lim : Filter.Tendsto (fun x => C * Real.exp (-x)) Filter.atTop (nhds 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C
  obtain ⟨x1, hx1⟩ := (Metric.tendsto_atTop.mp lim) (ε / 2) (by linarith)
  refine ⟨max x0 x1, fun x hx => ?_⟩
  have hx0' : x0 ≤ x := le_trans (le_max_left _ _) hx
  have small : C * Real.exp (-x) < ε / 2 := by
    have := hx1 x (le_trans (le_max_right _ _) hx)
    rw [Real.dist_eq, sub_zero] at this
    exact lt_of_le_of_lt (le_abs_self _) this
  have bnd : ∀ y, x0 ≤ y → |f y + deriv f y| < ε / 2 := fun y hy => by
    have := hx0 y hy
    rwa [Real.dist_eq, sub_zero] at this
  have up := key f hf (ε / 2) x0 (fun y hy => ((abs_lt.mp (bnd y hy)).2).le) x hx0'
  have dn := key (fun y => -f y) hf.neg (ε / 2) x0 (fun y hy => by
    rw [deriv.fun_neg]; linarith [(abs_lt.mp (bnd y hy)).1]) x hx0'
  have c1 : Real.exp x0 * (f x0 - ε / 2) * Real.exp (-x) ≤ C * Real.exp (-x) := by
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    rw [hC]
    exact le_trans (le_abs_self _) (le_add_of_nonneg_right (abs_nonneg _))
  have c2 : Real.exp x0 * (-f x0 - ε / 2) * Real.exp (-x) ≤ C * Real.exp (-x) := by
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    rw [hC]
    exact le_trans (le_abs_self _) (le_add_of_nonneg_left (abs_nonneg _))
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor <;> linarith

/-- `too-fast`. -/
theorem too_fast : ¬ ∃ f : ℝ → ℝ, (∀ x, 0 < x → 0 < f x) ∧
    (∀ x, 0 < x → HasDerivAt f (f (f x)) x) := by
  rintro ⟨f, pos, hd⟩
  have mvt : ∀ a b : ℝ, 0 < a → a < b → ∃ c ∈ Set.Ioo a b, f (f c) * (b - a) = f b - f a := by
    intro a b ha hab
    obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope f (fun x => f (f x)) hab
      (fun x hx => (hd x (lt_of_lt_of_le ha hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => hd x (lt_trans ha hx.1))
    exact ⟨c, hc, by rw [hs, div_mul_cancel₀]; exact (sub_pos.mpr hab).ne'⟩
  have mono : ∀ a b : ℝ, 0 < a → a < b → f a < f b := by
    intro a b ha hab
    obtain ⟨c, hc, hs⟩ := mvt a b ha hab
    have hc0 : 0 < c := lt_trans ha hc.1
    have : 0 < f (f c) * (b - a) := mul_pos (pos _ (pos c hc0)) (sub_pos.mpr hab)
    linarith
  have mono' : ∀ a b : ℝ, 0 < a → a ≤ b → f a ≤ f b := by
    intro a b ha hab
    rcases hab.lt_or_eq with h | h
    · exact (mono a b ha h).le
    · rw [h]
  -- a slope bounded below gives linear growth
  have grow : ∀ a s : ℝ, 0 < a → (∀ x, a ≤ x → s ≤ f (f x)) → ∀ x, a ≤ x → f a + s * (x - a) ≤ f x := by
    intro a s ha hs x hx
    rcases hx.lt_or_eq with h | h
    · obtain ⟨c, hc, he⟩ := mvt a x ha h
      have := mul_le_mul_of_nonneg_right (hs c hc.1.le) (sub_pos.mpr h).le
      linarith
    · subst h; simp
  set s := f (f 1) with hs
  have spos : 0 < s := pos _ (pos 1 one_pos)
  have low : ∀ x, 1 ≤ x → f 1 + s * (x - 1) ≤ f x :=
    grow 1 s one_pos (fun x hx => mono' _ _ (pos 1 one_pos) (mono' 1 x one_pos hx))
  have unb : ∀ M : ℝ, ∃ X : ℝ, 1 ≤ X ∧ ∀ x, X ≤ x → M ≤ f x := by
    intro M
    refine ⟨max 1 (M / s + 1), le_max_left _ _, fun x hx => ?_⟩
    have h1 : 1 ≤ x := le_trans (le_max_left _ _) hx
    have h2 : M / s + 1 ≤ x := le_trans (le_max_right _ _) hx
    have h3 : M / s ≤ x - 1 := by linarith
    rw [div_le_iff₀ spos] at h3
    have := low x h1
    linarith [pos 1 one_pos]
  obtain ⟨Y, hY1, hY⟩ := unb 2
  have Ypos : 0 < Y := lt_of_lt_of_le one_pos hY1
  obtain ⟨X, hX1, hX⟩ := unb Y
  have Xpos : 0 < X := lt_of_lt_of_le one_pos hX1
  have two : ∀ x, X ≤ x → (2 : ℝ) ≤ f (f x) := fun x hx => hY _ (hX x hx)
  have lin := grow X 2 Xpos two
  set x := max X (2 * X + 2) with hx
  have xX : X ≤ x := le_max_left _ _
  have x2 : 2 * X + 2 ≤ x := le_max_right _ _
  have xpos : 0 < x := lt_of_lt_of_le Xpos xX
  have big : x + 1 < f x := by
    have := lin x xX
    linarith [pos X Xpos]
  have a1 : f (x + 1) < f (f x) := mono _ _ (by linarith) big
  obtain ⟨c, hc, he⟩ := mvt x (x + 1) xpos (by linarith)
  have a2 : f (f x) ≤ f (f c) := mono' _ _ (pos x xpos) (mono' x c xpos hc.1.le)
  rw [add_sub_cancel_left, mul_one] at he
  linarith [pos x xpos]

/-- `rear-is-shorter`. -/
theorem rear_is_shorter {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r f : ℝ → E) (l : ℝ) (hl : 0 < l) (hr : Differentiable ℝ r) (hf : Differentiable ℝ f)
    (hlen : ∀ t, ‖f t - r t‖ = l) (hmul : ∀ t, ∃ c : ℝ, deriv r t = c • (f t - r t)) (t : ℝ) :
    ‖deriv r t‖ ≤ ‖deriv f t‖ := by
  obtain ⟨c, hc⟩ := hmul t
  have h1 := (((hf t).hasDerivAt.sub (hr t).hasDerivAt).norm_sq)
  have h2 : HasDerivAt (fun s => ‖(f - r) s‖ ^ 2) 0 t := by
    have : (fun s => ‖(f - r) s‖ ^ 2) = fun _ => l ^ 2 := by
      funext s; simp [hlen s]
    rw [this]; exact hasDerivAt_const t (l ^ 2)
  have h3 := h1.unique h2
  have h4 : inner ℝ (f t - r t) (deriv f t - deriv r t) = 0 := by
    have : (2 : ℝ) * inner ℝ (f t - r t) (deriv f t - deriv r t) = 0 := h3
    linarith
  rw [inner_sub_right, sub_eq_zero] at h4
  have h5 : inner ℝ (f t - r t) (deriv r t) = c * l ^ 2 := by
    rw [hc, real_inner_smul_right, real_inner_self_eq_norm_sq, hlen]
  have h6 := abs_real_inner_le_norm (f t - r t) (deriv f t)
  rw [h4, h5, hlen, abs_mul, abs_of_nonneg (sq_nonneg l)] at h6
  have h7 : |c| * l ≤ ‖deriv f t‖ := by
    have : (|c| * l) * l ≤ ‖deriv f t‖ * l := by nlinarith
    exact le_of_mul_le_mul_right this hl
  rw [hc, norm_smul, hlen, Real.norm_eq_abs]
  exact h7

lemma exp_poly_bound : ∀ (d : ℕ) (p : ℝ[X]), p.natDegree ≤ d → ∀ S : Finset ℝ,
    (∀ x ∈ S, Real.exp x = p.eval x) → S.card ≤ d + 1 := by
  intro d
  induction d with
  | zero =>
    intro p hp S hS
    have hC : p = C (p.coeff 0) := eq_C_of_natDegree_le_zero hp
    apply Finset.card_le_one.mpr
    intro a ha b hb
    apply Real.exp_injective
    rw [hS a ha, hS b hb, hC]; simp
  | succ d ih =>
    intro p hp S hS
    have hq : (derivative p).natDegree ≤ d :=
      le_trans (natDegree_derivative_le p) (by omega)
    obtain ⟨k, hk⟩ : ∃ k, S.card = k := ⟨_, rfl⟩
    cases k with
    | zero => omega
    | succ m =>
      let e := S.orderEmbOfFin hk
      have rolle : ∀ i : Fin m, ∃ c ∈ Set.Ioo (e i.castSucc) (e i.succ),
          Real.exp c = (derivative p).eval c := by
        intro i
        have hlt : e i.castSucc < e i.succ := e.strictMono i.castSucc_lt_succ
        have hd : ∀ x, HasDerivAt (fun y => Real.exp y - p.eval y)
            (Real.exp x - (derivative p).eval x) x := fun x =>
          (Real.hasDerivAt_exp x).sub (p.hasDerivAt x)
        have z : ∀ j, Real.exp (e j) - p.eval (e j) = 0 := fun j => by
          rw [hS _ (S.orderEmbOfFin_mem hk j), sub_self]
        obtain ⟨c, hc, h0⟩ := exists_hasDerivAt_eq_zero hlt
          (fun x _ => (hd x).continuousAt.continuousWithinAt)
          (by rw [z, z]) (fun x _ => hd x)
        exact ⟨c, hc, sub_eq_zero.mp h0⟩
      choose c hc hce using rolle
      have cmono : StrictMono c := by
        intro i j hij
        have h1 : e i.succ ≤ e j.castSucc := e.monotone (by
          simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
          exact hij)
        exact lt_trans (hc i).2 (lt_of_le_of_lt h1 (hc j).1)
      have := ih (derivative p) hq (Finset.univ.image c) (by
        intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        exact hce i)
      rw [Finset.card_image_of_injective _ cmono.injective, Finset.card_univ,
        Fintype.card_fin] at this
      omega

lemma exp_poly_set (p : ℝ[X]) :
    {x : ℝ | Real.exp x = p.eval x}.Finite ∧
      {x : ℝ | Real.exp x = p.eval x}.ncard ≤ p.natDegree + 1 := by
  have fin : {x : ℝ | Real.exp x = p.eval x}.Finite := by
    by_contra hinf
    obtain ⟨S, hS, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (p.natDegree + 2)
    have := exp_poly_bound p.natDegree p le_rfl S (fun x hx => hS hx)
    omega
  refine ⟨fin, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ fin]
  exact exp_poly_bound p.natDegree p le_rfl _ (fun x hx => by simpa using hx)

/-- `exponential-and-polynomial`. -/
theorem exponential_and_polynomial :
    (∀ p : ℝ[X], {x : ℝ | Real.exp x = p.eval x}.Finite ∧
      {x : ℝ | Real.exp x = p.eval x}.ncard ≤ p.natDegree + 1) ∧
    (∀ (d : ℕ) (S : Finset ℝ), S.card = d + 1 →
      ∃ p : ℝ[X], p.natDegree ≤ d ∧ {x : ℝ | Real.exp x = p.eval x} = ↑S) := by
  refine ⟨exp_poly_set, fun d S hS => ?_⟩
  set p := Lagrange.interpolate S id Real.exp with hp
  have inj : Set.InjOn (id : ℝ → ℝ) S := Function.injective_id.injOn
  have hdeg : p.natDegree ≤ d := by
    have h := Lagrange.degree_interpolate_lt Real.exp inj
    rw [hS, ← hp] at h
    by_cases h0 : p = 0
    · simp [h0]
    · rw [degree_eq_natDegree h0] at h
      have : p.natDegree < d + 1 := by exact_mod_cast h
      omega
  have sub : (↑S : Set ℝ) ⊆ {x : ℝ | Real.exp x = p.eval x} := by
    intro x hx
    have := Lagrange.eval_interpolate_at_node Real.exp inj (Finset.mem_coe.mp hx)
    exact this.symm
  refine ⟨p, hdeg, (Set.eq_of_subset_of_ncard_le sub ?_ (exp_poly_set p).1).symm⟩
  rw [Set.ncard_coe_finset, hS]
  exact le_trans (exp_poly_set p).2 (by omega)

/-- The binomial coefficient `x (x - 1) ⋯ (x - k + 1) / k!` for a real `x`. -/
noncomputable def binom (x : ℝ) (k : ℕ) : ℝ := (descPochhammer ℝ k).eval x / k.factorial

lemma binom_succ_diff (x : ℝ) (k : ℕ) : binom (x + 1) (k + 1) - binom x (k + 1) = binom x k := by
  have h1 : (descPochhammer ℝ (k + 1)).eval (x + 1) = (x + 1) * (descPochhammer ℝ k).eval x := by
    rw [descPochhammer_succ_left]; simp [eval_comp]
  have h2 : (descPochhammer ℝ (k + 1)).eval x = (descPochhammer ℝ k).eval x * (x - k) := by
    rw [descPochhammer_succ_right]; simp
  unfold binom
  rw [h1, h2, Nat.factorial_succ]
  push_cast
  have : (k.factorial : ℝ) ≠ 0 := by positivity
  have : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

lemma binom_int (n : ℤ) (k : ℕ) : ∃ z : ℤ, binom (n : ℝ) k = z := by
  refine ⟨(Ring.choose n k : ℤ), ?_⟩
  have h := Ring.descPochhammer_eq_factorial_smul_choose n k
  have h' : (descPochhammer ℤ k).eval n = (k.factorial : ℤ) * Ring.choose n k := by
    rw [eval_eq_smeval, h, nsmul_eq_mul]
  have h'' : (descPochhammer ℝ k).eval (n : ℝ) = (k.factorial : ℝ) * ((Ring.choose n k : ℤ) : ℝ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) h'
    simp only [Int.cast_mul, Int.cast_natCast] at this
    rw [← this, ← descPochhammer_map (Int.castRingHom ℝ) k, eval_intCast_map]
    simp
  unfold binom
  rw [h'']
  have : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp

lemma newton : ∀ (d : ℕ) (p : ℝ[X]), p.natDegree ≤ d →
    (∀ j : ℕ, j ≤ d → ∃ z : ℤ, p.eval (j : ℝ) = z) →
    ∃ c : ℕ → ℤ, ∀ x : ℝ, p.eval x = ∑ k ∈ Finset.range (d + 1), (c k : ℝ) * binom x k := by
  intro d
  induction d with
  | zero =>
    intro p hp hz
    obtain ⟨z, hz0⟩ := hz 0 le_rfl
    refine ⟨fun _ => z, fun x => ?_⟩
    have hC : p = C (p.coeff 0) := eq_C_of_natDegree_le_zero hp
    have : p.eval x = z := by
      rw [← hz0, hC]; simp
    simp [this, binom]
  | succ d ih =>
    intro p hp hz
    set q : ℝ[X] := taylor 1 p - p with hq
    have qe : ∀ x, q.eval x = p.eval (x + 1) - p.eval x := fun x => by
      rw [hq, eval_sub, taylor_eval]
    have qdeg : q.natDegree ≤ d := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [hq, coeff_sub]
      rcases lt_or_ge p.natDegree N with h | h
      · rw [coeff_eq_zero_of_natDegree_lt h,
          coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_taylor]), sub_self]
      · have e : N = p.natDegree := by omega
        rw [e, coeff_taylor_natDegree, coeff_natDegree, sub_self]
    have qz : ∀ j : ℕ, j ≤ d → ∃ z : ℤ, q.eval (j : ℝ) = z := by
      intro j hj
      obtain ⟨a, ha⟩ := hz (j + 1) (by omega)
      obtain ⟨b, hb⟩ := hz j (by omega)
      refine ⟨a - b, ?_⟩
      rw [qe, Int.cast_sub, ← ha, ← hb]; push_cast; ring
    obtain ⟨c, hc⟩ := ih q qdeg qz
    obtain ⟨z0, hz0⟩ := hz 0 (Nat.zero_le _)
    let c' : ℕ → ℤ := fun k => Nat.casesOn k z0 c
    refine ⟨c', ?_⟩
    obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, ∀ x, F x = ∑ k ∈ Finset.range (d + 1 + 1), (Int.cast (c' k) : ℝ) * binom x k :=
      ⟨_, fun _ => rfl⟩
    have Fe : ∀ x, F x = (∑ k ∈ Finset.range (d + 1), (c k : ℝ) * binom x (k + 1)) + z0 := by
      intro x
      rw [hF, Finset.sum_range_succ']
      simp [c', binom]
    have Fd : ∀ x, F (x + 1) - F x = q.eval x := by
      intro x
      rw [Fe, Fe, hc, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [← mul_sub, binom_succ_diff]
    have F0 : F 0 = z0 := by
      rw [Fe]
      have : ∀ k, binom 0 (k + 1) = 0 := fun k => by
        simp [binom, descPochhammer_succ_left]
      simp [this]
    have nat : ∀ n : ℕ, p.eval (n : ℝ) = F n := by
      intro n
      induction n with
      | zero => rw [Nat.cast_zero, F0]; simpa using hz0
      | succ n ihn =>
        have a := qe n
        have b := Fd n
        push_cast
        linarith
    -- both sides are polynomials that agree at all natural numbers
    set P : ℝ[X] := ∑ k ∈ Finset.range (d + 1 + 1),
      C ((Int.cast (c' k) : ℝ) / k.factorial) * descPochhammer ℝ k with hP
    have PF : ∀ x, P.eval x = F x := by
      intro x
      rw [hF, hP, eval_finsetSum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [eval_mul, eval_C]
      unfold binom
      ring
    have pP : p = P := by
      apply eq_of_infinite_eval_eq
      refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ)))
      rintro _ ⟨n, rfl⟩
      show p.eval (n : ℝ) = P.eval (n : ℝ)
      rw [PF, nat]
    intro x
    rw [pP, PF, hF]

/-- `whole-polynomials`. -/
theorem whole_polynomials (p : ℝ[X]) (d : ℕ) (hd : p.natDegree = d)
    (hz : ∀ j : ℕ, j ≤ d → ∃ z : ℤ, p.eval (j : ℝ) = z) :
    (∃ c : ℕ → ℤ, ∀ x : ℝ, p.eval x = ∑ k ∈ Finset.range (d + 1), (c k : ℝ) * binom x k) ∧
      ∀ n : ℤ, ∃ z : ℤ, p.eval (n : ℝ) = z := by
  obtain ⟨c, hc⟩ := newton d p hd.le hz
  refine ⟨⟨c, hc⟩, fun n => ?_⟩
  choose b hb using fun k => binom_int n k
  refine ⟨∑ k ∈ Finset.range (d + 1), c k * b k, ?_⟩
  rw [hc]
  push_cast
  exact Finset.sum_congr rfl (fun k _ => by rw [hb])

lemma triangle_iff (u v : ℂ) (hv : v ≠ 0) :
    u ^ 2 + u * v + v ^ 2 = 0 ↔ ‖u‖ = ‖v‖ ∧ ‖v‖ = ‖u + v‖ := by
  constructor
  · intro h
    have h3 : u ^ 3 = v ^ 3 := by linear_combination (u - v) * h
    have n3 : ‖u‖ ^ 3 = ‖v‖ ^ 3 := by rw [← norm_pow, ← norm_pow, h3]
    have e1 : ‖u‖ = ‖v‖ := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) three_ne_zero).mp n3
    refine ⟨e1, ?_⟩
    have h2 : (u + v) ^ 2 = u * v := by linear_combination h
    have n2 : ‖u + v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← norm_pow, h2, norm_mul, e1, sq]
    exact ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp n2).symm
  · rintro ⟨h1, h2⟩
    set t := u / v with ht
    have hu : u = t * v := by rw [ht, div_mul_cancel₀ _ hv]
    have nv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have t1 : ‖t‖ = 1 := by rw [ht, norm_div, h1, div_self nv]
    have t2 : ‖t + 1‖ = 1 := by
      have : t + 1 = (u + v) / v := by rw [ht, add_div, div_self hv]
      rw [this, norm_div, ← h2, div_self nv]
    have m1 : t * (starRingEnd ℂ) t = 1 := by
      rw [Complex.mul_conj', t1]; simp
    have m2 : (t + 1) * (starRingEnd ℂ) (t + 1) = 1 := by
      rw [Complex.mul_conj', t2]; simp
    rw [map_add, map_one] at m2
    have key : t ^ 2 + t + 1 = 0 := by
      linear_combination t * m2 - (t + 1) * m1
    rw [hu]
    linear_combination v ^ 2 * key

/-- `equal-sides`. -/
theorem equal_sides (z₁ z₂ z₃ : ℂ) (_h12 : z₁ ≠ z₂) (h23 : z₂ ≠ z₃) (_h31 : z₃ ≠ z₁)
    (p : ℂ[X]) (hp : p = (X - C z₁) * (X - C z₂) * (X - C z₃)) :
    (∃ w, (derivative p).rootMultiplicity w = 2) ↔
      ‖z₁ - z₂‖ = ‖z₂ - z₃‖ ∧ ‖z₂ - z₃‖ = ‖z₃ - z₁‖ := by
  have tri : (z₁ - z₂) ^ 2 + (z₁ - z₂) * (z₂ - z₃) + (z₂ - z₃) ^ 2 = 0 ↔
      ‖z₁ - z₂‖ = ‖z₂ - z₃‖ ∧ ‖z₂ - z₃‖ = ‖z₃ - z₁‖ := by
    rw [triangle_iff _ _ (sub_ne_zero.mpr h23)]
    have : ‖z₁ - z₂ + (z₂ - z₃)‖ = ‖z₃ - z₁‖ := by
      rw [norm_sub_rev z₃ z₁]; congr 1; ring
    rw [this]
  rw [← tri]
  set s := z₁ + z₂ + z₃ with hs
  set q := z₁ * z₂ + z₂ * z₃ + z₃ * z₁ with hq
  have e3 : (z₁ - z₂) ^ 2 + (z₁ - z₂) * (z₂ - z₃) + (z₂ - z₃) ^ 2 = s ^ 2 - 3 * q := by
    rw [hs, hq]; ring
  rw [e3]
  have pe : p = X ^ 3 - C s * X ^ 2 + C q * X - C (z₁ * z₂ * z₃) := by
    rw [hp, hs, hq]; simp only [C_add, C_mul]; ring
  have de : derivative p = C 3 * X ^ 2 - C (2 * s) * X + C q := by
    rw [pe]
    simp only [derivative_sub, derivative_add, derivative_mul, derivative_C, derivative_X_pow,
      derivative_X, C_mul]
    push_cast
    ring
  have dd : derivative (derivative p) = C 6 * X - C (2 * s) := by
    rw [de]
    simp only [derivative_sub, derivative_add, derivative_mul, derivative_C, derivative_X_pow,
      derivative_X]
    have : (C (6 : ℂ)) = C 3 * C 2 := by rw [← C_mul]; norm_num
    rw [this]
    push_cast
    ring
  have d0 : derivative p ≠ 0 := by
    intro h
    have := congrArg (fun r : ℂ[X] => r.coeff 2) h
    simp [de, coeff_X_pow] at this
  constructor
  · rintro ⟨w, hw⟩
    have h1 : 1 < (derivative p).rootMultiplicity w := by omega
    rw [one_lt_rootMultiplicity_iff_isRoot d0] at h1
    obtain ⟨a, b⟩ := h1
    rw [IsRoot, dd] at b
    rw [IsRoot, de] at a
    simp only [eval_sub, eval_add, eval_mul, eval_C, eval_X, eval_pow] at a b
    have hw' : s = 3 * w := by linear_combination -b / 2
    rw [hw'] at a ⊢
    linear_combination (-3 : ℂ) * a
  · intro h
    refine ⟨s / 3, ?_⟩
    have hq' : q = s ^ 2 / 3 := by linear_combination -h / 3
    have de' : derivative p = C 3 * (X - C (s / 3)) ^ 2 := by
      rw [de, hq']
      have a1 : C (2 * s) = C 3 * C 2 * C (s / 3) := by
        rw [← C_mul, ← C_mul]; congr 1; ring
      have a2 : C (s ^ 2 / 3) = C 3 * C (s / 3) ^ 2 := by
        rw [← C_pow, ← C_mul]; congr 1; ring
      have a3 : (C (2 : ℂ) : ℂ[X]) = 2 := rfl
      rw [a1, a2, a3]
      ring
    rw [de', rootMultiplicity_mul (by rw [← de']; exact d0), rootMultiplicity_C,
      rootMultiplicity_X_sub_C_pow]

end Arche.Lessons.Claims.Deriv3
