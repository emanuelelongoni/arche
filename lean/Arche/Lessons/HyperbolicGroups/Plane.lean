import Arche.Lessons.HyperbolicGroups.Boundary
import Arche.Lessons.Hyperbolic.Geodesics

/-!
`grp.hyperbolic.plane`: the upper half-plane is hyperbolic and its boundary is the circle.
The distance is the one of Mathlib; `metric` says that it is the infimum of the lengths of paths
of `geo.hyperbolic.half-plane`.
-/

namespace Arche.Lessons.HyperbolicGroups.Plane

open Arche.Lessons.HyperbolicGroups Boundary Filter Topology
open UpperHalfPlane (I)
open scoped UpperHalfPlane MatrixGroups

/-- The distance of `geo.hyperbolic.geodesics` is the distance used here. -/
lemma metric (z w : ℍ) : dist z w = Hyperbolic.HalfPlane.distance z w := by
  obtain ⟨_, h, e⟩ := Hyperbolic.Geodesics.formula z w
  apply Real.cosh_strictMonoOn.injOn dist_nonneg h
  rw [e, UpperHalfPlane.cosh_dist, Hyperbolic.Geodesics.rhs, Complex.dist_eq]

/-- `κ(z) = (z - i)/(z + i)`. -/
noncomputable def kap (z : ℍ) : ℂ := ((z : ℂ) - Complex.I) / (z + Complex.I)

lemma below (z : ℍ) : (z : ℂ) + Complex.I ≠ 0 := fun h => by
  have := congrArg Complex.im h
  simp at this
  linarith [z.im_pos]

lemma oneSub (z : ℍ) : 1 - ‖kap z‖ ^ 2 = 4 * z.im / ‖(z : ℂ) + Complex.I‖ ^ 2 := by
  have p : ‖(z : ℂ) + Complex.I‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (below z))
  rw [kap, norm_div, div_pow, eq_div_iff p, sub_mul, div_mul_cancel₀ _ p]
  simp only [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

lemma diff (z w : ℍ) : ‖kap z - kap w‖ =
    2 * ‖(z : ℂ) - w‖ / (‖(z : ℂ) + Complex.I‖ * ‖(w : ℂ) + Complex.I‖) := by
  have e : kap z - kap w = 2 * Complex.I * ((z : ℂ) - w) /
      (((z : ℂ) + Complex.I) * ((w : ℂ) + Complex.I)) := by
    rw [kap, kap, div_sub_div _ _ (below z) (below w)]
    congr 1
    ring
  rw [e]
  simp

lemma kap_lt (z : ℍ) : ‖kap z‖ < 1 := by
  have h : 0 < 1 - ‖kap z‖ ^ 2 := by
    rw [oneSub]
    have := norm_pos_iff.mpr (below z)
    have := z.im_pos
    positivity
  nlinarith [norm_nonneg (kap z)]

lemma kap_I : kap I = 0 := by simp [kap]

/-- `κ` is a bijection onto the open disc. -/
lemma kap_bij : Set.BijOn kap Set.univ {u | ‖u‖ < 1} := by
  refine ⟨fun z _ => kap_lt z, fun z _ w _ h => ?_, fun u hu => ?_⟩
  · have e := diff z w
    rw [h, sub_self, norm_zero, eq_comm, div_eq_zero_iff] at e
    rcases e with e | e
    · exact UpperHalfPlane.ext (sub_eq_zero.mp (norm_eq_zero.mp (by simpa using e)))
    · simp [below] at e
  · have hu : ‖u‖ < 1 := hu
    have ne : 1 - u ≠ 0 := fun h => by
      rw [← sub_eq_zero.mp h] at hu
      simp at hu
    have q : u.re * u.re + u.im * u.im < 1 := by
      rw [← Complex.normSq_apply, ← Complex.sq_norm]
      nlinarith [norm_nonneg u]
    have p : 0 < (Complex.I * (1 + u) / (1 - u)).im := by
      have n : 0 < Complex.normSq (1 - u) := Complex.normSq_pos.mpr ne
      rw [Complex.div_im, ← sub_div]
      refine div_pos ?_ n |>.trans_eq' ?_
      swap
      · rfl
      simp
      nlinarith
    refine ⟨⟨_, p⟩, trivial, ?_⟩
    have b := below ⟨_, p⟩
    change (Complex.I * (1 + u) / (1 - u) - Complex.I) / (Complex.I * (1 + u) / (1 - u) +
      Complex.I) = u
    change Complex.I * (1 + u) / (1 - u) + Complex.I ≠ 0 at b
    rw [div_eq_iff b]
    field_simp
    ring

/-- Step 1, the first formula of (a). -/
lemma sinh_formula (z w : ℍ) : Real.sinh (dist z w / 2) ^ 2 =
    ‖kap z - kap w‖ ^ 2 / ((1 - ‖kap z‖ ^ 2) * (1 - ‖kap w‖ ^ 2)) := by
  have c : 2 * Real.sinh (dist z w / 2) ^ 2 = Real.cosh (dist z w) - 1 := by
    have := Real.cosh_two_mul (dist z w / 2)
    rw [Real.cosh_sq, mul_div_cancel₀ _ two_ne_zero] at this
    linarith
  rw [metric, (Hyperbolic.Geodesics.formula z w).2.2, ← metric, Hyperbolic.Geodesics.rhs] at c
  have hz := norm_ne_zero_iff.mpr (below z)
  have hw := norm_ne_zero_iff.mpr (below w)
  have iz := z.im_pos.ne'
  have iw := w.im_pos.ne'
  rw [diff, oneSub, oneSub]
  rw [show Real.sinh (dist z w / 2) ^ 2 = ‖(z : ℂ) - w‖ ^ 2 / (2 * z.im * w.im) / 2 by linarith]
  field_simp
  norm_num

/-- The distance from the centre of the disc. -/
lemma exp_centre (z : ℍ) : Real.exp (dist z I) = (1 + ‖kap z‖) / (1 - ‖kap z‖) := by
  have h := kap_lt z
  have n := norm_nonneg (kap z)
  set r := ‖kap z‖
  have s := sinh_formula z I
  rw [kap_I] at s
  simp only [sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_one] at s
  have c : Real.cosh (dist z I) = 1 + 2 * (r ^ 2 / (1 - r ^ 2)) := by
    have := Real.cosh_two_mul (dist z I / 2)
    rw [Real.cosh_sq, mul_div_cancel₀ _ two_ne_zero, s] at this
    linarith
  have p : 0 < (1 + r) / (1 - r) := div_pos (by linarith) (by linarith)
  have g : 1 ≤ (1 + r) / (1 - r) := by rw [le_div_iff₀ (by linarith)]; linarith
  have e : dist z I = Real.log ((1 + r) / (1 - r)) := by
    apply Real.cosh_strictMonoOn.injOn dist_nonneg (Real.log_nonneg g)
    rw [c, Real.cosh_log p]
    have a : 1 - r ≠ 0 := by linarith
    have b : 1 + r ≠ 0 := by linarith
    rw [show 1 - r ^ 2 = (1 - r) * (1 + r) by ring]
    field_simp
    ring
  rw [e, Real.exp_log p]

/-- `4 sinh²(d/2) ≤ e^d ≤ 4 sinh²(d/2) + 2` for `d ≥ 0`. -/
lemma exp_bounds {d : ℝ} (h : 0 ≤ d) : 4 * Real.sinh (d / 2) ^ 2 ≤ Real.exp d ∧
    Real.exp d ≤ 4 * Real.sinh (d / 2) ^ 2 + 2 := by
  have e : 4 * Real.sinh (d / 2) ^ 2 = Real.exp d - 2 + Real.exp (-d) := by
    have a : Real.exp d = Real.exp (d / 2) ^ 2 := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    have b : Real.exp (-d) = Real.exp (-(d / 2)) ^ 2 := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    rw [Real.sinh_eq, a, b]
    have : Real.exp (d / 2) * Real.exp (-(d / 2)) = 1 := by rw [← Real.exp_add]; simp
    linear_combination -2 * this
  have a : Real.exp (-d) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have b := Real.exp_pos (-d)
  constructor <;> linarith

lemma exp_product (z w : ℍ) : Real.exp (-2 * gp z w I) = Real.exp (dist z w) *
    ((1 - ‖kap z‖) * (1 - ‖kap w‖) / ((1 + ‖kap z‖) * (1 + ‖kap w‖))) := by
  have a : 1 - ‖kap z‖ ≠ 0 := by linarith [kap_lt z]
  have b : 1 - ‖kap w‖ ≠ 0 := by linarith [kap_lt w]
  have c : 1 + ‖kap z‖ ≠ 0 := by positivity
  have d : 1 + ‖kap w‖ ≠ 0 := by positivity
  rw [gp, show -2 * ((dist z I + dist w I - dist z w) / 2) =
    dist z w - dist z I - dist w I by ring, Real.exp_sub, Real.exp_sub, exp_centre, exp_centre]
  field_simp

/-- Step 1: the two statements of (a). -/
theorem partA (z w : ℍ) :
    Real.sinh (dist z w / 2) ^ 2 =
      ‖kap z - kap w‖ ^ 2 / ((1 - ‖kap z‖ ^ 2) * (1 - ‖kap w‖ ^ 2)) ∧
    ‖kap z - kap w‖ ^ 2 / 4 ≤ Real.exp (-2 * gp z w I) ∧
    Real.exp (-2 * gp z w I) ≤
      4 * ‖kap z - kap w‖ ^ 2 + 2 * (1 - ‖kap z‖) * (1 - ‖kap w‖) := by
  have s := sinh_formula z w
  refine ⟨s, ?_⟩
  obtain ⟨lo, up⟩ := exp_bounds (dist_nonneg (x := z) (y := w))
  have a := kap_lt z
  have b := kap_lt w
  have c := norm_nonneg (kap z)
  have d := norm_nonneg (kap w)
  rw [exp_product]
  rw [s] at lo up
  set r := ‖kap z‖
  set t := ‖kap w‖
  set q := ‖kap z - kap w‖ ^ 2
  have hq : 0 ≤ q := sq_nonneg _
  have den : 1 ≤ (1 + r) * (1 + t) := by nlinarith
  have den' : (1 + r) * (1 + t) ≤ 4 := by nlinarith
  have f0 : 0 ≤ (1 - r) * (1 - t) / ((1 + r) * (1 + t)) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have cancel : 4 * (q / ((1 - r ^ 2) * (1 - t ^ 2))) *
      ((1 - r) * (1 - t) / ((1 + r) * (1 + t))) = 4 * q / ((1 + r) * (1 + t)) ^ 2 := by
    have h1 : 1 - r ≠ 0 := by linarith
    have h2 : 1 - t ≠ 0 := by linarith
    have h3 : 1 + r ≠ 0 := by linarith
    have h4 : 1 + t ≠ 0 := by linarith
    rw [show 1 - r ^ 2 = (1 - r) * (1 + r) by ring, show 1 - t ^ 2 = (1 - t) * (1 + t) by ring]
    field_simp
  constructor
  · refine le_trans ?_ (cancel.symm.le.trans (mul_le_mul_of_nonneg_right lo f0))
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (show ((1 + r) * (1 + t)) ^ 2 ≤ 16 by nlinarith) hq]
  · refine (mul_le_mul_of_nonneg_right up f0).trans ?_
    rw [add_mul, cancel]
    apply add_le_add
    · exact div_le_self (by linarith) (one_le_pow₀ den)
    · rw [mul_assoc 2]
      exact mul_le_mul_of_nonneg_left (div_le_self (mul_nonneg (by linarith) (by linarith)) den)
        (by norm_num)

/-- `μ(u,v) = max(|u - v|, √(ab))`. -/
noncomputable def mu (u v : ℂ) : ℝ := max ‖u - v‖ (√((1 - ‖u‖) * (1 - ‖v‖)))

lemma mu_comm (u v : ℂ) : mu u v = mu v u := by
  rw [mu, mu, norm_sub_rev, mul_comm (1 - ‖u‖)]

/-- Step 2: `μ/2 ≤ e^{-(z|w)} ≤ 3μ`. -/
lemma compare (z w : ℍ) : mu (kap z) (kap w) / 2 ≤ Real.exp (-gp z w I) ∧
    Real.exp (-gp z w I) ≤ 3 * mu (kap z) (kap w) := by
  obtain ⟨_, lo, up⟩ := partA z w
  have sq : Real.exp (-2 * gp z w I) = Real.exp (-gp z w I) ^ 2 := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have a : 0 < 1 - ‖kap z‖ := by linarith [kap_lt z]
  have b : 0 < 1 - ‖kap w‖ := by linarith [kap_lt w]
  have c := norm_nonneg (kap z)
  have d := norm_nonneg (kap w)
  have lo' : (1 - ‖kap z‖) * (1 - ‖kap w‖) / 4 ≤ Real.exp (-2 * gp z w I) := by
    rw [exp_product]
    have one : 1 ≤ Real.exp (dist z w) := Real.one_le_exp dist_nonneg
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) one)
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith [kap_lt z, kap_lt w]
  have s := Real.sq_sqrt (mul_pos a b).le
  have m1 : ‖kap z - kap w‖ ≤ mu (kap z) (kap w) := le_max_left _ _
  have m2 : √((1 - ‖kap z‖) * (1 - ‖kap w‖)) ≤ mu (kap z) (kap w) := le_max_right _ _
  have n1 := norm_nonneg (kap z - kap w)
  have n2 := Real.sqrt_nonneg ((1 - ‖kap z‖) * (1 - ‖kap w‖))
  rw [sq] at lo lo' up
  have e := Real.exp_pos (-gp z w I)
  constructor
  · rw [div_le_iff₀ two_pos]
    apply max_le
    · exact le_of_sq_le_sq (by nlinarith) (by positivity)
    · exact le_of_sq_le_sq (by nlinarith) (by positivity)
  · exact le_of_sq_le_sq (by nlinarith) (by linarith)

/-- Step 2: `μ(u,v) ≤ 2 max(μ(u,x), μ(x,v))` in the disc. -/
lemma mu_triangle {u v x : ℂ} (_ : ‖u‖ < 1) (hv : ‖v‖ < 1) (hx : ‖x‖ < 1) :
    mu u v ≤ 2 * max (mu u x) (mu x v) := by
  set nu := max (mu u x) (mu x v)
  have a1 : ‖u - x‖ ≤ nu := (le_max_left _ _).trans (le_max_left _ _)
  have a2 : √((1 - ‖u‖) * (1 - ‖x‖)) ≤ nu := (le_max_right _ _).trans (le_max_left _ _)
  have b1 : ‖x - v‖ ≤ nu := (le_max_left _ _).trans (le_max_right _ _)
  have b2 : √((1 - ‖x‖) * (1 - ‖v‖)) ≤ nu := (le_max_right _ _).trans (le_max_right _ _)
  have n0 : 0 ≤ nu := (norm_nonneg _).trans a1
  have t := norm_sub_le_norm_sub_add_norm_sub u x v
  have r1 := norm_sub_norm_le x u
  have r2 := norm_sub_norm_le x v
  rw [norm_sub_rev x u] at r1
  rw [Real.sqrt_le_iff] at a2 b2
  apply max_le (by linarith)
  rw [Real.sqrt_le_iff]
  refine ⟨by linarith, ?_⟩
  by_cases h1 : (1 - ‖u‖) / 2 ≤ 1 - ‖x‖
  · nlinarith [mul_le_mul_of_nonneg_right h1 (show 0 ≤ 1 - ‖v‖ by linarith)]
  by_cases h2 : (1 - ‖v‖) / 2 ≤ 1 - ‖x‖
  · nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 - ‖u‖ by linarith)]
  push Not at h1 h2
  have c1 : 1 - ‖u‖ ≤ 2 * nu := by linarith
  have c2 : 1 - ‖v‖ ≤ 2 * nu := by linarith
  calc _ ≤ (2 * nu) * (2 * nu) := mul_le_mul c1 c2 (by linarith) (by linarith)
    _ = _ := by ring

/-- Step 2: the inequality for the base point `i`. -/
lemma atCentre (z w y : ℍ) :
    min (gp z y I) (gp y w I) - Real.log 12 ≤ gp z w I := by
  have h : Real.exp (-gp z w I) ≤
      12 * max (Real.exp (-gp z y I)) (Real.exp (-gp y w I)) := by
    have t := mu_triangle (kap_lt z) (kap_lt w) (kap_lt y)
    have m : max (mu (kap z) (kap y)) (mu (kap y) (kap w)) ≤
        2 * max (Real.exp (-gp z y I)) (Real.exp (-gp y w I)) := by
      apply max_le
      · linarith [(compare z y).1, le_max_left (Real.exp (-gp z y I)) (Real.exp (-gp y w I))]
      · linarith [(compare y w).1, le_max_right (Real.exp (-gp z y I)) (Real.exp (-gp y w I))]
    linarith [(compare z w).2]
  rw [← Real.exp_monotone.map_max, ← Real.exp_log (show (0 : ℝ) < 12 by norm_num),
    ← Real.exp_add, Real.exp_le_exp, max_neg_neg] at h
  linarith

/-- Step 2, part (b), with the constant `log 12`. -/
theorem partB : Hyp ℍ (Real.log 12) := by
  refine ⟨Real.log_nonneg (by norm_num), fun x y z w => ?_⟩
  let g : SL(2, ℝ) := w.toSL2R⁻¹
  have hw : g • w = I := by
    change w.toSL2R⁻¹ • w = I
    rw [inv_smul_eq_iff, UpperHalfPlane.toSL2R_smul_I]
  have move (a b : ℍ) : gp (g • a) (g • b) I = gp a b w := by
    unfold gp
    rw [← hw, dist_smul, dist_smul, dist_smul]
  simpa only [move] using atCentre (g • x) (g • y) (g • z)

/-- Step 3: convergence to infinity is convergence to a point of the circle. -/
theorem infinity (z : ℕ → ℍ) : ToInfinity I z ↔
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ Tendsto (fun j => kap (z j)) atTop (𝓝 ζ) := by
  constructor
  · intro h
    have far (e : ℝ) (he : 0 < e) : ∃ n, ∀ i ≥ n, ∀ j ≥ n,
        Real.exp (-2 * gp (z i) (z j) I) < e := by
      obtain ⟨n, hn⟩ := h (-Real.log (e / 2) / 2)
      refine ⟨n, fun i hi j hj => ?_⟩
      have := hn i hi j hj
      calc _ ≤ Real.exp (Real.log (e / 2)) := Real.exp_le_exp.mpr (by linarith)
        _ = e / 2 := Real.exp_log (by linarith)
        _ < e := by linarith
    have cauchy : CauchySeq fun j => kap (z j) := by
      rw [Metric.cauchySeq_iff]
      intro e he
      obtain ⟨n, hn⟩ := far (e ^ 2 / 4) (by positivity)
      refine ⟨n, fun i hi j hj => ?_⟩
      have a := (partA (z i) (z j)).2.1
      have b := hn i hi j hj
      rw [Complex.dist_eq]
      exact lt_of_pow_lt_pow_left₀ 2 he.le (by linarith)
    obtain ⟨ζ, hζ⟩ := cauchySeq_tendsto_of_complete cauchy
    refine ⟨ζ, le_antisymm (le_of_tendsto hζ.norm (Eventually.of_forall fun j => (kap_lt _).le))
      ?_, hζ⟩
    apply le_of_forall_pos_lt_add
    intro e he
    have big : ∀ᶠ j in atTop, 1 - e / 2 ≤ ‖kap (z j)‖ := by
      obtain ⟨n, hn⟩ := far ((e / 4) ^ 2) (by positivity)
      filter_upwards [eventually_ge_atTop n] with j hj
      have b := hn j hj j hj
      have s : Real.exp (-2 * gp (z j) (z j) I) =
          ((1 - ‖kap (z j)‖) / (1 + ‖kap (z j)‖)) ^ 2 := by
        rw [exp_product, dist_self, Real.exp_zero, one_mul, div_pow]
        ring
      rw [s] at b
      have c := lt_of_pow_lt_pow_left₀ 2 (by positivity) b
      have n0 := norm_nonneg (kap (z j))
      have n1 := kap_lt (z j)
      rw [div_lt_iff₀ (by linarith)] at c
      nlinarith
    linarith [ge_of_tendsto hζ.norm big]
  · rintro ⟨ζ, h1, hζ⟩ r
    have lim : Tendsto (fun p : ℕ × ℕ => 4 * ‖kap (z p.1) - kap (z p.2)‖ ^ 2 +
        2 * (1 - ‖kap (z p.1)‖) * (1 - ‖kap (z p.2)‖)) (atTop ×ˢ atTop) (𝓝 0) := by
      have a := hζ.comp (tendsto_fst (f := atTop (α := ℕ)) (g := atTop (α := ℕ)))
      have b := hζ.comp (tendsto_snd (f := atTop (α := ℕ)) (g := atTop (α := ℕ)))
      have := (((a.sub b).norm.pow 2).const_mul 4).add
        (((a.norm.const_sub 1).const_mul 2).mul (b.norm.const_sub 1))
      simpa [h1] using this
    have ev := lim.eventually (gt_mem_nhds (Real.exp_pos (-2 * r)))
    rw [prod_atTop_atTop_eq] at ev
    obtain ⟨⟨m, n⟩, hn⟩ := eventually_atTop.mp ev
    refine ⟨max m n, fun i hi j hj => ?_⟩
    have := hn (i, j) ⟨(le_max_left _ _).trans hi, (le_max_right _ _).trans hj⟩
    have := Real.exp_lt_exp.mp ((partA (z i) (z j)).2.2.trans_lt this)
    linarith

/-- Step 3: equivalent sequences are those with the same limit. -/
lemma same_iff {z w : ℕ → ℍ} {ζ ξ : ℂ} (h1 : ‖ζ‖ = 1)
    (hz : Tendsto (fun j => kap (z j)) atTop (𝓝 ζ))
    (hw : Tendsto (fun j => kap (w j)) atTop (𝓝 ξ)) : Same I z w ↔ ζ = ξ := by
  constructor
  · intro h
    rw [← sub_eq_zero, ← norm_eq_zero]
    refine le_antisymm (le_of_forall_pos_le_add fun e he => ?_) (norm_nonneg _)
    obtain ⟨n, hn⟩ := h (-Real.log (e ^ 2 / 4) / 2)
    refine le_of_tendsto (hz.sub hw).norm ?_
    filter_upwards [eventually_ge_atTop n] with j hj
    have a := (partA (z j) (w j)).2.1
    have b : Real.exp (-2 * gp (z j) (w j) I) ≤ e ^ 2 / 4 :=
      calc _ ≤ Real.exp (Real.log (e ^ 2 / 4)) := Real.exp_le_exp.mpr (by linarith [hn j hj])
        _ = _ := Real.exp_log (by positivity)
    rw [zero_add]
    exact le_of_sq_le_sq (by linarith) he.le
  · rintro rfl r
    have lim : Tendsto (fun j => 4 * ‖kap (z j) - kap (w j)‖ ^ 2 +
        2 * (1 - ‖kap (z j)‖) * (1 - ‖kap (w j)‖)) atTop (𝓝 0) := by
      have := (((hz.sub hw).norm.pow 2).const_mul 4).add
        (((hz.norm.const_sub 1).const_mul 2).mul (hw.norm.const_sub 1))
      simpa [h1] using this
    obtain ⟨n, hn⟩ := eventually_atTop.mp (lim.eventually (gt_mem_nhds (Real.exp_pos (-2 * r))))
    refine ⟨n, fun j hj => ?_⟩
    have := Real.exp_lt_exp.mp ((partA (z j) (w j)).2.2.trans_lt (hn j hj))
    linarith

/-- Step 3: every point of the circle is a limit, for example of `(1 - 1/j)ζ`. -/
lemma every {ζ : ℂ} (h : ‖ζ‖ = 1) : ∃ z : ℕ → ℍ, Tendsto (fun j => kap (z j)) atTop (𝓝 ζ) := by
  have inside (j : ℕ) : ‖((1 - 1 / ((j : ℝ) + 1) : ℝ) : ℂ) * ζ‖ < 1 := by
    have p : 0 < 1 / ((j : ℝ) + 1) := by positivity
    have q : 1 / ((j : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [j.cast_nonneg (α := ℝ)]
    rw [norm_mul, h, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  choose z _ hz using fun j => kap_bij.2.2 (inside j)
  refine ⟨z, ?_⟩
  simp only [hz]
  have := (Complex.continuous_ofReal.tendsto _).comp
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1)
  simpa using this.mul_const ζ

/-- grp.hyperbolic.plane.proof -/
theorem plane :
    Set.BijOn kap Set.univ {u | ‖u‖ < 1} ∧
    (∀ z w : ℍ, Real.sinh (dist z w / 2) ^ 2 =
        ‖kap z - kap w‖ ^ 2 / ((1 - ‖kap z‖ ^ 2) * (1 - ‖kap w‖ ^ 2)) ∧
      ‖kap z - kap w‖ ^ 2 / 4 ≤ Real.exp (-2 * gp z w I) ∧
      Real.exp (-2 * gp z w I) ≤
        4 * ‖kap z - kap w‖ ^ 2 + 2 * (1 - ‖kap z‖) * (1 - ‖kap w‖)) ∧
    Hyp ℍ (Real.log 12) ∧
    (∀ (b : ℍ) (z : ℕ → ℍ), ToInfinity b z ↔
      ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ Tendsto (fun j => kap (z j)) atTop (𝓝 ζ)) ∧
    ∀ {δ : ℝ} (h : Hyp ℍ δ) (b : ℍ), ∃ f : Bdry h b → {ζ : ℂ // ‖ζ‖ = 1},
      Function.Bijective f ∧ ∀ z hz,
        Tendsto (fun j => kap (z j)) atTop (𝓝 (f (point h b z hz) : ℂ)) := by
  have inf (b : ℍ) (z : ℕ → ℍ) : ToInfinity b z ↔
      ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ Tendsto (fun j => kap (z j)) atTop (𝓝 ζ) :=
    ⟨fun h => (infinity z).mp (toInfinity_base b I h),
      fun h => toInfinity_base I b ((infinity z).mpr h)⟩
  refine ⟨kap_bij, partA, partB, inf, fun {δ} h b => ?_⟩
  choose lim circ conv using fun (z : ℕ → ℍ) (hz : ToInfinity b z) => (inf b z).mp hz
  have key (z w hz hw) : Same b z w ↔ lim z hz = lim w hw :=
    ⟨fun k => (same_iff (circ z hz) (conv z hz) (conv w hw)).mp (same_base b I k),
      fun k => same_base I b ((same_iff (circ z hz) (conv z hz) (conv w hw)).mpr k)⟩
  let f : Bdry h b → {ζ : ℂ // ‖ζ‖ = 1} := Quotient.lift
    (fun z : {x : ℕ → ℍ // ToInfinity b x} => ⟨lim z.1 z.2, circ z.1 z.2⟩)
    (fun z w k => Subtype.ext ((key z.1 w.1 z.2 w.2).mp k))
  refine ⟨f, ⟨fun p q e => ?_, fun ζ => ?_⟩, fun z hz => conv z hz⟩
  · obtain ⟨z, hz, rfl⟩ := point_surj h b p
    obtain ⟨w, hw, rfl⟩ := point_surj h b q
    exact (point_eq h b hz hw).mpr ((key z w hz hw).mpr (congrArg Subtype.val e))
  · obtain ⟨z, hz⟩ := every ζ.2
    have hi := (inf b z).mpr ⟨ζ, ζ.2, hz⟩
    exact ⟨point h b z hi, Subtype.ext (tendsto_nhds_unique (conv z hi) hz)⟩

end Arche.Lessons.HyperbolicGroups.Plane

