import Mathlib
import Arche.Lessons.Loops.Lifting
import Arche.Lessons.Loops.GroupLaws
import Arche.Lessons.Loops.BasePoint
import Arche.Lessons.Loops.TopologicalGroup
import Arche.Lessons.Next.N4Turns.FollowRoots

/-!
`top.turns.two-nails.proof`, Steps 1 to 4. That roots can be followed in exactly one way is
`top.turns.follow-roots`, certified in `FollowRoots.lean`.
-/

open scoped unitInterval
open ComplexConjugate
noncomputable section
namespace Arche.Lessons.Next.N4Turns.TwoNails
open Arche.Lessons.Loops Lifting FollowRoots

/-! ### The loops -/

/-- The point `0` of the space `X`. -/
def O : X := ⟨0, by norm_num, by norm_num⟩

lemma circle_ne (z : Circle) : (z : ℂ) ≠ 2 := by
  intro h
  have := z.norm_coe
  rw [h] at this
  norm_num at this

/-- The loop `a(s) = 2 - 2e(s)`. -/
def a : Path O O where
  toFun s := ⟨2 - 2 * (e s : ℂ),
    fun h => (e s).coe_ne_zero (by linear_combination (-1 / 2) * h),
    fun h => circle_ne (e s) (by linear_combination (-1 / 2) * h)⟩
  continuous_toFun := by fun_prop
  source' := by simp [O]
  target' := by simp [O]

/-- The loop `b(s) = -2 + 2e(s)`. -/
def b : Path O O where
  toFun s := ⟨-2 + 2 * (e s : ℂ),
    fun h => circle_ne (e s) (by linear_combination (1 / 2) * h),
    fun h => (e s).coe_ne_zero (by linear_combination (1 / 2) * h)⟩
  continuous_toFun := by fun_prop
  source' := by simp [O]
  target' := by simp [O]

lemma a_apply (s : I) : (a s).1 = 2 - 2 * (e s : ℂ) := rfl
lemma b_apply (s : I) : (b s).1 = -2 + 2 * (e s : ℂ) := rfl

/-- The loop `γ = a · b · ā · b̄`. -/
def γ : Path O O := ((a.trans b).trans a.symm).trans b.symm

/-! ### Step 1 -/

/-- The plane without the one point `p`. -/
abbrev Without (p : ℂ) := {w : ℂ // w ≠ p}

/-- The inclusions of `X`. -/
def intoA : C(X, Without 2) := ⟨fun w => ⟨w.1, w.2.1⟩, by fun_prop⟩
def intoB : C(X, Without (-2)) := ⟨fun w => ⟨w.1, w.2.2⟩, by fun_prop⟩

/-- A loop at `0` in a disc around `-p` with radius `‖p‖`, `p ≠ 0`, is contracted by
`(1 - t) α(s)`: the disc is convex and does not contain `p`. -/
lemma contract {p : ℂ} (hp : p ≠ 0) {o : Without p} (ho : o.1 = 0) (α : Path o o)
    (h : ∀ s, (α s).1 ∈ Metric.closedBall (-p) ‖p‖) : α.Homotopic (Path.refl o) := by
  have zero : (0 : ℂ) ∈ Metric.closedBall (-p) ‖p‖ := by simp
  have out (w : ℂ) (hw : w ∈ Metric.closedBall (-p) ‖p‖) : w ≠ p := by
    rintro rfl
    rw [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add, ← two_mul, norm_mul] at hw
    have := norm_pos_iff.mpr hp
    norm_num at hw
    linarith
  refine ⟨{ toFun := fun x => ⟨(1 - x.1.val) • (α x.2).1, out _ ?_⟩
            continuous_toFun := by fun_prop
            map_zero_left := by intro s; apply Subtype.ext; simp
            map_one_left := by intro s; apply Subtype.ext; simp [ho]
            prop' := ?_ }⟩
  · have := (convex_closedBall (-p) ‖p‖) (h x.2) zero (sub_nonneg.mpr x.1.2.2) x.1.2.1 (by ring)
    simpa using this
  · intro t s hs
    apply Subtype.ext
    rcases hs with hs | hs
    · simp [hs, ho]
    · rw [Set.mem_singleton_iff] at hs
      simp [hs, ho]

variable {Y : Type*} [TopologicalSpace Y] {o : Y}

/-- If the second loop can be contracted, `γ` is `α · ᾱ` and then a constant loop. -/
lemma without_second {α β : Path o o} (h : β.Homotopic (Path.refl o)) :
    (((α.trans β).trans α.symm).trans β.symm).Homotopic (Path.refl o) := by
  have hs : β.symm.Homotopic (Path.refl o) := by simpa using h.symm₂
  have one : (α.trans β).Homotopic α := (GroupLaws.join (.refl α) h).trans (GroupLaws.pause α)
  exact ((GroupLaws.join (GroupLaws.join one (.refl _)) hs).trans (GroupLaws.pause _)).trans
    (GroupLaws.retrace α)

/-- If the first loop can be contracted, `β · β̄` is left. -/
lemma without_first {α β : Path o o} (h : α.Homotopic (Path.refl o)) :
    (((α.trans β).trans α.symm).trans β.symm).Homotopic (Path.refl o) := by
  have hs : α.symm.Homotopic (Path.refl o) := by simpa using h.symm₂
  have one : (α.trans β).Homotopic β :=
    (GroupLaws.join h (.refl β)).trans (GroupLaws.laws β β β β β).2.2.1
  exact (GroupLaws.join ((GroupLaws.join one hs).trans (GroupLaws.pause _)) (.refl _)).trans
    (GroupLaws.retrace β)

lemma step1 : (γ.map intoA.continuous).Homotopic (Path.refl _) ∧
    (γ.map intoB.continuous).Homotopic (Path.refl _) := by
  unfold γ
  simp only [Path.map_trans, ← Path.map_symm]
  constructor
  · refine without_second (contract (by norm_num) rfl _ fun s => ?_)
    change (b s).1 ∈ _
    rw [b_apply, Metric.mem_closedBall, dist_eq_norm,
      show -2 + 2 * (e s : ℂ) - -2 = 2 * (e s : ℂ) by ring, norm_mul, Circle.norm_coe, mul_one]
  · refine without_first (contract (by norm_num) rfl _ fun s => ?_)
    change (a s).1 ∈ _
    rw [a_apply, Metric.mem_closedBall, dist_eq_norm,
      show 2 - 2 * (e s : ℂ) - - -2 = -2 * (e s : ℂ) by ring, norm_mul, Circle.norm_coe, mul_one]

/-! ### Following a root along a path -/

/-- Along the path `p` in `X` the root that begins at `z` ends at `z'`. -/
def Leads {x y : X} (p : Path x y) (z z' : ℂ) : Prop :=
  ∃ Z : C(I, ℂ), Z 0 = z ∧ Z 1 = z' ∧ ∀ s, cub (Z s) = p s

lemma Leads.unique {x y : X} {p : Path x y} {z z₁ z₂ : ℂ} (h₁ : Leads p z z₁)
    (h₂ : Leads p z z₂) : z₁ = z₂ := by
  obtain ⟨Z, a0, a1, ha⟩ := h₁
  obtain ⟨W, b0, b1, hb⟩ := h₂
  have := follow_unique p.toContinuousMap Z.continuous W.continuous ha hb (a0.trans b0.symm)
  rw [← a1, ← b1, this]

lemma Leads.symm {x y : X} {p : Path x y} {z z' : ℂ} (h : Leads p z z') : Leads p.symm z' z := by
  obtain ⟨Z, h0, h1, h⟩ := h
  exact ⟨⟨fun s => Z (σ s), by fun_prop⟩, by simpa using h1, by simpa using h0, fun s => h (σ s)⟩

lemma Leads.trans {x y z : X} {p : Path x y} {q : Path y z} {u v w : ℂ} (h : Leads p u v)
    (k : Leads q v w) : Leads (p.trans q) u w := by
  obtain ⟨Z, h0, h1, h⟩ := h
  obtain ⟨W, k0, k1, k⟩ := k
  let P : Path u v := ⟨Z, h0, h1⟩
  let Q : Path v w := ⟨W, k0, k1⟩
  refine ⟨(P.trans Q).toContinuousMap, (P.trans Q).source, (P.trans Q).target, fun s => ?_⟩
  change cub ((P.trans Q) s) = _
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · exact h _
  · exact k _

/-- The square root of `3` as a complex number. -/
def r : ℂ := ((√3 : ℝ) : ℂ)
lemma r_sq : r ^ 2 = 3 := by
  unfold r; rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
lemma one_lt_r : 1 < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
lemma r_re : r.re = √3 := rfl
lemma r_ne : r ≠ 0 := by intro h; have := r_sq; rw [h] at this; norm_num at this

/-- For `w = 0` the roots are `0`, `√3` and `-√3`. -/
lemma roots_zero {z : ℂ} : cub z = 0 ↔ z = 0 ∨ z = r ∨ z = -r := by
  have : cub z = z * ((z - r) * (z + r)) := by unfold cub; linear_combination z * r_sq
  rw [this, mul_eq_zero, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

/-- Three different roots are all the roots. -/
lemma among {w x y z u : ℂ} (hx : cub x = w) (hy : cub y = w) (hz : cub z = w) (hu : cub u = w)
    (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x) : u = x ∨ u = y ∨ u = z := by
  unfold cub at *
  have q1 : x ^ 2 + x * y + y ^ 2 = 3 := mul_left_cancel₀ (sub_ne_zero.mpr hxy)
    (by linear_combination hx - hy)
  have q2 : y ^ 2 + y * z + z ^ 2 = 3 := mul_left_cancel₀ (sub_ne_zero.mpr hyz)
    (by linear_combination hy - hz)
  have q3 : x + y + z = 0 := mul_left_cancel₀ (sub_ne_zero.mpr hzx)
    (by linear_combination q2 - q1)
  have hz' : z = -x - y := by linear_combination q3
  have : (u - x) * ((u - y) * (u - z)) = 0 := by
    subst hz'
    linear_combination hu - hx + (x - u) * q1
  simpa [sub_eq_zero] using this

/-! ### Step 2 -/

/-- `a(1-s)` is the conjugate of `a(s)`. -/
lemma a_symm (s : I) : (a (σ s)).1 = conj (a s).1 := by
  rw [a_apply, a_apply, unitInterval.coe_symm_eq, esub, e1, one_div, Circle.coe_inv_eq_conj]
  rw [map_sub, map_mul, map_ofNat]

lemma cub_conj (z : ℂ) : cub (conj z) = conj (cub z) := by simp [cub, map_ofNat]

/-- On `a` the real part of `w` is not negative. -/
lemma a_re (s : I) : 0 ≤ (a s).1.re := by
  have h : ((e s : Circle) : ℂ).re ≤ 1 :=
    (Complex.re_le_norm _).trans (Circle.norm_coe _).le
  rw [a_apply]
  simp
  linarith

/-- On the line `Re z = 1` the real part of `z³ - 3z` is negative, so no root crosses this line. -/
lemma line {z : ℂ} (hz : z.re = 1) : (cub z).re < 0 := by
  have : (cub z).re = -2 - 3 * z.im ^ 2 := by
    simp [cub, pow_succ, hz]; ring
  rw [this]; nlinarith [sq_nonneg z.im]

lemma not_on_line {Z : C(I, ℂ)} (h : ∀ s, cub (Z s) = a s) (s : I) : (Z s).re ≠ 1 := fun h1 => by
  have := line h1
  rw [h] at this
  exact absurd (a_re s) (not_le.mpr this)

lemma stays_right {Z : C(I, ℂ)} (h : ∀ s, cub (Z s) = a s) (h0 : 1 < (Z 0).re) (s : I) :
    1 < (Z s).re := by
  by_contra hs
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge (f := fun s => (Z s).re) (c := 1)
    (by fun_prop) ⟨s, not_lt.mp hs⟩ ⟨0, h0.le⟩
  exact not_on_line h t ht

lemma stays_left {Z : C(I, ℂ)} (h : ∀ s, cub (Z s) = a s) (h0 : (Z 0).re < 1) (s : I) :
    (Z s).re < 1 := by
  by_contra hs
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge (f := fun s => (Z s).re) (c := 1)
    (by fun_prop) ⟨0, h0.le⟩ ⟨s, not_lt.mp hs⟩
  exact not_on_line h t ht

lemma below {x : ℝ} (hx : x ≤ 2) : x ^ 3 - 3 * x ≤ 2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg (x + 1))]

/-- There is exactly one real root for `w = 4`, and it is greater than `2`. -/
lemma one_real_root : ∃ x : ℝ, 2 < x ∧ x ^ 3 - 3 * x = 4 ∧ ∀ y : ℝ, y ^ 3 - 3 * y = 4 → y = x := by
  have big {y : ℝ} (hy : y ^ 3 - 3 * y = 4) : 2 < y := by
    by_contra h; linarith [below (not_lt.mp h)]
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc (a := (2 : ℝ)) (b := 3) (by norm_num)
    (f := fun x => x ^ 3 - 3 * x) (by fun_prop) (show (4 : ℝ) ∈ _ by norm_num)
  have mono {u v : ℝ} (hu : 1 ≤ u) (huv : u < v) : u ^ 3 - 3 * u < v ^ 3 - 3 * v := by
    nlinarith [mul_pos (sub_pos.mpr huv) (show 0 < u ^ 2 + u * v + v ^ 2 - 3 by nlinarith)]
  refine ⟨x, big hx, hx, fun y hy => ?_⟩
  have h1 : x ^ 3 - 3 * x = 4 := hx
  rcases lt_trichotomy y x with h | h | h
  · linarith [mono (by linarith [big hy]) h]
  · exact h
  · linarith [mono (by linarith [big hx]) h]

/-- The middle of the interval. -/
def half : I := ⟨1 / 2, by norm_num, by norm_num⟩
lemma a_half : (a half).1 = 4 := by
  have : e (1 / 2) = -1 := by unfold e; rw [show 1 / 2 * (2 * Real.pi) = Real.pi by ring, epi]
  rw [a_apply, show ((half : I) : ℝ) = 1 / 2 from rfl, this]
  norm_num

/-- Step 2. Along `a` the root `√3` returns, and `0` and `-√3` are exchanged. -/
theorem along_a : Leads a r r ∧ Leads a 0 (-r) ∧ Leads a (-r) 0 := by
  have begins {z₀ : ℂ} (h : cub z₀ = 0) : ∃ Z : C(I, ℂ), Z 0 = z₀ ∧ ∀ s, cub (Z s) = a s :=
    (follow_path a.toContinuousMap z₀ (h.trans (congrArg Subtype.val a.source).symm)).exists
  have ends {Z : C(I, ℂ)} (h : ∀ s, cub (Z s) = a s) : Z 1 = 0 ∨ Z 1 = r ∨ Z 1 = -r :=
    roots_zero.mp ((h 1).trans (congrArg Subtype.val a.target))
  have rr := one_lt_r
  -- the root that begins at `√3` returns to a root to the right of the line
  obtain ⟨x, x0, hx⟩ := begins (roots_zero.mpr (.inr (.inl rfl)))
  have x1 : x 1 = r := by
    have := stays_right hx (by rw [x0, r_re]; exact rr) 1
    rcases ends hx with h | h | h
    · rw [h] at this; norm_num at this
    · exact h
    · rw [h, Complex.neg_re, r_re] at this; linarith
  -- the roots that begin at `0` and at `-√3`
  obtain ⟨z, z0, hz⟩ := begins (roots_zero.mpr (.inl rfl))
  obtain ⟨y, y0, hy⟩ := begins (roots_zero.mpr (.inr (.inr rfl)))
  have zl := stays_left hz (by rw [z0]; norm_num)
  have yl := stays_left hy (by rw [y0, Complex.neg_re, r_re]; linarith)
  have apart (s : I) : z s ≠ y s := fun h => by
    have := follow_unique a.toContinuousMap z.continuous y.continuous hz hy h
    have := congrFun this 0
    rw [z0, y0] at this
    exact r_ne (neg_eq_zero.mp this.symm)
  -- half way: one real root `q`, and `c`, `conj c`
  obtain ⟨q, q2, hq, uq⟩ := one_real_root
  have cq : cub (q : ℂ) = 4 := by unfold cub; exact_mod_cast hq
  have hc : cub (z half) = 4 := (hz half).trans a_half
  have hcc : cub (conj (z half)) = 4 := by rw [cub_conj, hc]; exact map_ofNat _ 4
  have nonreal : conj (z half) ≠ z half := fun h => by
    obtain ⟨t, ht⟩ := Complex.conj_eq_iff_real.mp h
    have h4 := hc
    rw [ht] at h4
    have := uq t (by unfold cub at h4; exact_mod_cast h4)
    have l := zl half
    rw [ht, Complex.ofReal_re] at l
    linarith
  have yh : y half = conj (z half) := by
    have l := yl half
    have l' := zl half
    rcases among cq hc hcc ((hy half).trans a_half)
      (fun h => by rw [← h, Complex.ofReal_re] at l'; linarith) nonreal.symm
      (fun h => by
        have := congrArg Complex.re h
        rw [Complex.conj_re, Complex.ofReal_re] at this; linarith) with h | h | h
    · rw [h, Complex.ofReal_re] at l; linarith
    · exact absurd h.symm (apart half)
    · exact h
  -- `z(s)` and `conj (y(1-s))` agree for `s ≥ 1/2`, since they agree for `s = 1/2`
  let m : C(I, I) := ⟨fun u => ⟨(1 + u.val) / 2, by
    constructor <;> linarith [u.2.1, u.2.2]⟩, by fun_prop⟩
  have m0 : m 0 = half := by ext; simp [m, half]
  have m1 : m 1 = 1 := by ext; norm_num [m]
  have sh : σ half = half := by ext; norm_num [half]
  have second := follow_unique (a.toContinuousMap.comp m)
    (Z := fun u => z (m u)) (Z' := fun u => conj (y (σ (m u)))) (by fun_prop) (by fun_prop)
    (fun u => hz (m u))
    (fun u => by rw [cub_conj, hy, a_symm, Complex.conj_conj]; rfl) (p₀ := 0)
    (by rw [m0, sh, yh, Complex.conj_conj])
  have z1 : z 1 = -r := by
    have := congrFun second 1
    simp only [m1, unitInterval.symm_one, y0, map_neg] at this
    rw [this]; unfold r; rw [Complex.conj_ofReal]
  -- the root `y` ends at the place that is left
  have y1 : y 1 = 0 := by
    rcases ends hy with h | h | h
    · exact h
    · have := yl 1
      rw [h, r_re] at this; linarith
    · exact absurd (z1.trans h.symm) (apart 1)
  exact ⟨⟨x, x0, x1, hx⟩, ⟨z, z0, z1, hz⟩, ⟨y, y0, y1, hy⟩⟩

/-! ### Step 3 -/

/-- `b(s) = -a(s)`, and if `z` is a root for `w`, then `-z` is a root for `-w`. -/
lemma mirror {z z' : ℂ} (h : Leads a z z') : Leads b (-z) (-z') := by
  obtain ⟨Z, h0, h1, h⟩ := h
  refine ⟨-Z, by simp [h0], by simp [h1], fun s => ?_⟩
  have : cub ((-Z) s) = -cub (Z s) := by simp only [neg_apply, cub]; ring
  rw [this, h, a_apply, b_apply]; ring

/-- Along `b` the root `-√3` returns, and `0` and `√3` are exchanged. -/
theorem leads_b : Leads b (-r) (-r) ∧ Leads b 0 r ∧ Leads b r 0 := by
  obtain ⟨h1, h2, h3⟩ := along_a
  exact ⟨mirror h1, by simpa using mirror h2, by simpa using mirror h3⟩

/-- Along `γ` the root that begins at `√3` ends at `-√3`. -/
lemma leads_γ : Leads γ r (-r) :=
  ((along_a.1.trans leads_b.2.2).trans along_a.2.2.symm).trans leads_b.1.symm

/-- A continuous choice of a root for the constant loop is constant. -/
lemma side {Z : I → ℂ} (cZ : Continuous Z) (h : ∀ s, cub (Z s) = 0) (s t : I) : Z s = Z t :=
  congrFun (follow_unique (ContinuousMap.const I O) cZ continuous_const h (fun _ => h t) rfl) s

/-- The map of `follow_square` for a homotopy with fixed ends between loops at `0`: the first
coordinate is the place on the loop, the second one the time of the homotopy. -/
lemma film {α β : Path O O} (H : α.Homotopy β) {z₀ : ℂ} (h₀ : cub z₀ = 0) :
    ∃ Z : C(I × I, ℂ), Z (0, 0) = z₀ ∧ ∀ s t, cub (Z (s, t)) = H (t, s) := by
  obtain ⟨Z, ⟨h0, hZ⟩, -⟩ := follow_square ⟨fun p => H (p.2, p.1), by fun_prop⟩ z₀
    (h₀.trans (congrArg Subtype.val (H.source 0)).symm)
  exact ⟨Z, h0, fun s t => hZ (s, t)⟩

/-- `γ` is not homotopic to a constant loop. -/
theorem γ_not_trivial : ¬ γ.Homotopic (Path.refl O) := by
  rintro ⟨H⟩
  obtain ⟨Z, h0, hZ⟩ := film H (z₀ := r) (roots_zero.mpr (.inr (.inl rfl)))
  -- the three sides `s = 0`, `t = 1` and `s = 1`
  have s0 := side (Z := fun t => Z (0, t)) (by fun_prop)
    (fun t => (hZ 0 t).trans (congrArg Subtype.val (H.source t))) 0 1
  have t1 := side (Z := fun s => Z (s, 1)) (by fun_prop)
    (fun s => (hZ s 1).trans (congrArg Subtype.val (H.apply_one s))) 0 1
  have s1 := side (Z := fun t => Z (1, t)) (by fun_prop)
    (fun t => (hZ 1 t).trans (congrArg Subtype.val (H.target t))) 1 0
  have e1 : Z (1, 0) = r := (s0.trans (t1.trans s1)).symm.trans h0
  -- the side `t = 0` follows the root along `γ`
  have e2 : Leads γ r (Z (1, 0)) := ⟨⟨fun s => Z (s, 0), by fun_prop⟩, h0, rfl,
    fun s => (hZ s 0).trans (congrArg Subtype.val (H.apply_zero s))⟩
  have : r = -r := e1.symm.trans (e2.unique leads_γ)
  exact r_ne (self_eq_neg.mp this)

/-- If `α · β` and `β · α` are homotopic, `α · β · ᾱ · β̄` is homotopic to a constant loop. -/
lemma commutator {α β : Path o o} (h : (α.trans β).Homotopic (β.trans α)) :
    (((α.trans β).trans α.symm).trans β.symm).Homotopic (Path.refl o) := by
  have one : ((α.trans β).trans α.symm).Homotopic β :=
    (GroupLaws.join h (.refl _)).trans ((GroupLaws.assoc β α α.symm).trans
      ((GroupLaws.join (.refl β) (GroupLaws.retrace α)).trans (GroupLaws.pause β)))
  exact (GroupLaws.join one (.refl _)).trans (GroupLaws.retrace β)

/-- In a commutative fundamental group the order of two loops does not matter. -/
lemma loops_commute (h : ∀ x y : FundamentalGroup Y o, x * y = y * x) (α β : Path o o) :
    (α.trans β).Homotopic (β.trans α) := by
  have := h (FundamentalGroup.fromPath (.mk β)) (FundamentalGroup.fromPath (.mk α))
  exact Path.Homotopic.Quotient.eq.mp (congrArg FundamentalGroup.toPath this)

theorem not_commutative : ¬ ∀ x y : FundamentalGroup X O, x * y = y * x :=
  fun h => γ_not_trivial (commutator (loops_commute h a b))

/-! ### Step 4 -/

lemma pathConnected : PathConnectedSpace X := by
  have h := (Set.toFinite ({2, -2} : Set ℂ)).countable.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)
  have e : ({2, -2} : Set ℂ)ᶜ = {w | w ≠ 2 ∧ w ≠ -2} := by ext; simp
  rw [e] at h
  exact isPathConnected_iff_pathConnectedSpace.mp h

/-- The fundamental group at each point of a path connected topological group is commutative. -/
lemma group_commutes {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [PathConnectedSpace G] (g : G) (x y : FundamentalGroup G g) : x * y = y * x := by
  let T := BasePoint.transport (PathConnectedSpace.somePath g 1)
  apply T.injective
  rw [map_mul, map_mul]
  exact (TopologicalGroup.products G).1 _ _

/-- A homeomorphism takes no homotopy class of loops apart from another one. -/
lemma pull_back {G : Type*} [TopologicalSpace G] (h : Y ≃ₜ G) {α β : Path o o}
    (H : (α.map h.continuous).Homotopic (β.map h.continuous)) : α.Homotopic β := by
  obtain ⟨H⟩ := H
  refine ⟨{ toFun := fun x => h.symm (H x)
            continuous_toFun := by fun_prop
            map_zero_left := by simp
            map_one_left := by simp
            prop' := ?_ }⟩
  intro t s hs
  have := H.eq_fst t hs
  simp [this]

/-- Step 4. -/
theorem not_a_group (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    IsEmpty (X ≃ₜ G) := by
  refine ⟨fun h => γ_not_trivial (commutator (pull_back h ?_))⟩
  have := pathConnected
  have : PathConnectedSpace G := h.surjective.pathConnectedSpace h.continuous
  rw [Path.map_trans, Path.map_trans]
  exact loops_commute (group_commutes _) _ _

/-- `top.turns.two-nails.proof`. Let `X` be the plane without `2` and `-2`, with the loops
`a(s) = 2 - 2e(s)` and `b(s) = -2 + 2e(s)` at `0`, and let `γ = a · b · ā · b̄`.
(a) `γ` is homotopic to a constant loop in the plane without `2` and in the plane without `-2`.
(b) `γ` is not homotopic to a constant loop in `X`, and `π₁(X, 0)` is not commutative.
(c) `X` is not homeomorphic to a topological group. -/
theorem two_nails :
    ((γ.map intoA.continuous).Homotopic (Path.refl _) ∧
      (γ.map intoB.continuous).Homotopic (Path.refl _)) ∧
    (¬ γ.Homotopic (Path.refl O) ∧ ¬ ∀ x y : FundamentalGroup X O, x * y = y * x) ∧
    ∀ (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G], IsEmpty (X ≃ₜ G) :=
  ⟨step1, ⟨γ_not_trivial, not_commutative⟩, fun G => not_a_group G⟩

end Arche.Lessons.Next.N4Turns.TwoNails
