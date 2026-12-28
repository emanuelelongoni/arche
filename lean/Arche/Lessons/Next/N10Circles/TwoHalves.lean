import Arche.Lessons.CircleInversion.Arbelos
import Arche.Lessons.CircleInversion.Circles

/-! geo.circles.eg-two-halves: a chain of circles with the radii `1 / (n ^ 2 + 2)`. -/

noncomputable section
namespace Arche.Lessons.Next.N10Circles.TwoHalves

open Complex OnePoint
open Arche.Lessons.CircleInversion.Shared Arche.Lessons.CircleInversion.Touching
open Arche.Lessons.CircleInversion.Steiner Arche.Lessons.CircleInversion.Coaxal
open Arche.Lessons.CircleInversion.Arbelos

/-- The unit circle, and the circle around `-1/2`. -/
def U : Circ := (0, 1)
def L : Circ := (-1 / 2, 1 / 2)

/-- The chain of the example: it begins with the circle around `1/2`, each circle lies in the unit
disc and outside `L`, touches `U`, `L` and the circle before it, and is not the one before that;
the first step leads up. -/
structure Halves (P : ℕ → Circ) : Prop where
  zero : P 0 = (1 / 2, 1 / 2)
  radius : ∀ n ≥ 1, 0 < (P n).2
  touchU : ∀ n ≥ 1, Touch (P n).set U.set
  touchL : ∀ n ≥ 1, Touch (P n).set L.set
  touchP : ∀ n ≥ 1, Touch (P n).set (P (n - 1)).set
  insideU : ∀ n ≥ 1, (P n).disc ⊆ U.disc
  outsideL : ∀ n ≥ 1, Disjoint (P n).disc L.disc
  outsideP : ∀ n ≥ 1, Disjoint (P n).disc (P (n - 1)).disc
  up : 0 < (P 1).1.im
  new : ∀ n ≥ 1, P (n + 1) ≠ P (n - 1)

/-- The radii and the centres of the example. -/
def rad (n : ℕ) : ℝ := 1 / ((n : ℝ) ^ 2 + 2)
def cen (n : ℕ) : ℂ := (1 - (n : ℂ) ^ 2 + 2 * n * I) / ((n : ℂ) ^ 2 + 2)

lemma cen_eq (n : ℕ) :
    cen n = ((1 - (n : ℝ) ^ 2) / ((n : ℝ) ^ 2 + 2) : ℝ) + (2 * n / ((n : ℝ) ^ 2 + 2) : ℝ) * I := by
  rw [cen]; push_cast; ring

lemma cen_re (n : ℕ) : (cen n).re = (1 - (n : ℝ) ^ 2) / ((n : ℝ) ^ 2 + 2) := by
  rw [cen_eq]; simp only [add_re, ofReal_re, re_ofReal_mul, I_re]; ring
lemma cen_im (n : ℕ) : (cen n).im = 2 * n / ((n : ℝ) ^ 2 + 2) := by
  rw [cen_eq]; simp only [add_im, ofReal_im, im_ofReal_mul, I_im]; ring

lemma rad_pos (n : ℕ) : 0 < rad n := by rw [rad]; positivity

lemma norm_of {z : ℂ} {v : ℝ} (hv : 0 ≤ v) (h : z.re ^ 2 + z.im ^ 2 = v ^ 2) : ‖z‖ = v := by
  rw [← pow_left_inj₀ (norm_nonneg _) hv two_ne_zero, ← normSq_eq_norm_sq, normSq_apply]
  linarith

/-! ### A check without inversion -/

lemma dist_U (n : ℕ) : ‖cen n‖ = ((n : ℝ) ^ 2 + 1) / ((n : ℝ) ^ 2 + 2) := by
  refine norm_of (by positivity) ?_
  rw [cen_re, cen_im]; field_simp; ring

lemma dist_L (n : ℕ) : ‖cen n + 1 / 2‖ = ((n : ℝ) ^ 2 + 4) / (2 * ((n : ℝ) ^ 2 + 2)) := by
  refine norm_of (by positivity) ?_
  have h1 : (cen n + 1 / 2).re = (cen n).re + 1 / 2 := by simp
  have h2 : (cen n + 1 / 2).im = (cen n).im := by simp
  rw [h1, h2, cen_re, cen_im]; field_simp; ring

lemma dist_next (n : ℕ) : ‖cen (n + 1) - cen n‖ = rad n + rad (n + 1) := by
  refine norm_of (add_pos (rad_pos _) (rad_pos _)).le ?_
  rw [sub_re, sub_im, cen_re, cen_re, cen_im, cen_im, rad, rad]
  push_cast; field_simp; ring

lemma formula_halves : Halves fun n => (cen n, rad n) := by
  have hU (n : ℕ) := (inside_iff (cen n) 0 (rad_pos n) one_pos).mpr ⟨by
    rw [rad, div_lt_one (by positivity)]; nlinarith [sq_nonneg (n : ℝ)], by
    rw [sub_zero, dist_U, rad]; field_simp; ring⟩
  have hL (n : ℕ) := (outside_iff (cen n) (-1 / 2) (rad_pos n) (half_pos one_pos)).mpr (by
    rw [show cen n - -1 / 2 = cen n + 1 / 2 by ring, dist_L, rad]; field_simp; ring)
  have hP (n : ℕ) (hn : n ≥ 1) := (outside_iff (cen n) (cen (n - 1)) (rad_pos n)
    (rad_pos (n - 1))).mpr (by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [Nat.add_sub_cancel, dist_next, add_comm])
  refine ⟨?_, fun n _ => rad_pos n, fun n _ => (hU n).1, fun n _ => (hL n).1,
    fun n hn => (hP n hn).1, fun n _ => (hU n).2, fun n _ => (hL n).2, fun n hn => (hP n hn).2,
    ?_, fun n hn e => ?_⟩
  · simp [cen, rad]
  · simp only [cen_im]; norm_num
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have := congrArg Prod.snd e
    simp only [rad, Nat.add_sub_cancel] at this
    rw [div_eq_div_iff (by positivity) (by positivity)] at this
    push_cast at this
    have := m.cast_nonneg (α := ℝ)
    nlinarith

/-! ### The example is x.geo.inversion.arbelos in another scale -/

/-- The map `z ↦ (z + 1) / 2` on circles. -/
def small (b : Circ) : Circ := ((b.1 + 1) / 2, b.2 / 2)

lemma small_inj : Function.Injective small := by
  intro b b' h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [small] at h1 h2
  exact Prod.ext (by linear_combination 2 * h1) (by linarith)

lemma small_dist (x y : ℂ) : ‖(x + 1) / 2 - (y + 1) / 2‖ = ‖x - y‖ / 2 := by
  rw [show (x + 1) / 2 - (y + 1) / 2 = (x - y) / 2 by ring, norm_div]; simp

lemma small_outside {b b' : Circ} (h : 0 < b.2) (h' : 0 < b'.2)
    (t : Touch b.set b'.set ∧ Disjoint b.disc b'.disc) :
    Touch (small b).set (small b').set ∧ Disjoint (small b).disc (small b').disc := by
  refine (outside_iff _ _ (half_pos h) (half_pos h')).mpr ?_
  change ‖(b.1 + 1) / 2 - (b'.1 + 1) / 2‖ = _
  rw [small_dist, (outside_iff _ _ h h').mp t]; ring

lemma small_inside {b b' : Circ} (h : 0 < b.2) (h' : 0 < b'.2)
    (t : Touch b.set b'.set ∧ b.disc ⊆ b'.disc) :
    Touch (small b).set (small b').set ∧ (small b).disc ⊆ (small b').disc := by
  obtain ⟨t1, t2⟩ := (inside_iff _ _ h h').mp t
  refine (inside_iff _ _ (half_pos h) (half_pos h')).mpr ⟨by linarith, ?_⟩
  change ‖(b.1 + 1) / 2 - (b'.1 + 1) / 2‖ = _
  rw [small_dist, t2]; ring

lemma small_U : small U = bigK := by simp [small, U, bigK]
lemma small_L : small L = smallL (1 / 2) := by
  refine Prod.ext ?_ ?_ <;> norm_num [small, L, smallL]

lemma to_knife {P : ℕ → Circ} (h : Halves P) : Knife (1 / 2) fun n => small (P n) := by
  have pos (n : ℕ) : 0 < (P n).2 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [h.zero]; norm_num
    · exact h.radius n hn
  have a (n : ℕ) (hn : n ≥ 1) := small_inside (pos n) one_pos ⟨h.touchU n hn, h.insideU n hn⟩
  have b (n : ℕ) (hn : n ≥ 1) := small_outside (pos n) (half_pos one_pos : 0 < L.2)
    ⟨h.touchL n hn, h.outsideL n hn⟩
  have c (n : ℕ) (hn : n ≥ 1) := small_outside (pos n) (pos (n - 1))
    ⟨h.touchP n hn, h.outsideP n hn⟩
  rw [small_L] at b
  have a' := a
  simp only [show small U = bigK from small_U] at a'
  refine ⟨?_, fun n hn => half_pos (pos n), fun n hn => (a' n hn).1, fun n hn => (b n hn).1,
    fun n hn => (c n hn).1, fun n hn => (a' n hn).2, fun n hn => (b n hn).2,
    fun n hn => (c n hn).2, ?_, fun n hn e => h.new n hn (small_inj e)⟩
  · simp only [h.zero]
    refine Prod.ext ?_ ?_ <;> norm_num [small, first]
  · have := h.up
    have e : (small (P 1)).1 = ((1 / 2 : ℝ) : ℂ) * ((P 1).1 + 1) := by
      simp only [small]; push_cast; ring
    simp only [e, im_ofReal_mul, add_im, one_im]; linarith

/-- There is only one chain. The image of the small copy of `P n` is the circle of the stack with
the centre `3/2 + n i` and the radius `1/2`, and one goes back. -/
lemma only {P : ℕ → Circ} (h : Halves P) (n : ℕ) : P n = (cen n, rad n) := by
  have k := to_knife h
  have h0 : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hr : rho (1 / 2) = 1 / 2 := by norm_num [rho]
  have hc : (move 0 (small (P n))).1 = ((3 / 2 : ℝ) : ℂ) + (n : ℝ) * I := by
    apply Complex.ext
    · rw [(image_between h0 h1 k n).2]
      simp only [add_re, ofReal_re, re_ofReal_mul, I_re]; norm_num
    · rw [heights h0 h1 k n, hr]
      simp only [add_im, ofReal_im, im_ofReal_mul, I_im]; ring
  obtain ⟨t, -, e1, e2, e3⟩ := return_formula h0 h1 k n
  have hN : ‖(((3 / 2 : ℝ) : ℂ) + (n : ℝ) * I)‖ ^ 2 = 9 / 4 + (n : ℝ) ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_add_mul_I]; ring
  rw [hc] at e1 e3
  rw [hN, hr] at e3
  rw [hr] at e2
  have ht : t = 1 / ((n : ℝ) ^ 2 + 2) := by rw [e3]; congr 1; ring
  simp only [small] at e1 e2
  have hn : (n : ℂ) ^ 2 + 2 ≠ 0 := by
    have : ((n : ℝ) ^ 2 + 2 : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  refine Prod.ext ?_ ?_
  · have : (P n).1 = 2 * (t * (((3 / 2 : ℝ) : ℂ) + (n : ℝ) * I)) - 1 := by
      linear_combination 2 * e1
    rw [this, ht]
    simp only [cen]
    push_cast; field_simp; ring
  · rw [ht] at e2; simp only [rad]; linarith

/-! ### The inversion around `-1` -/

/-- The circles of the stack. -/
def stack (n : ℕ) : Set Plane := circle (-1 / 4 + n / 2 * I) (1 / 4)

lemma image_U : inv (-1) 1 '' U.set = line 1 (-1 / 2) := by
  have e : sigma (unitAt (-1)) (vec 0 1) = (0, 1, -1) := by
    apply E_ext <;> simp [sigma, form_eq, unitAt, vec, normSq_apply] <;> norm_num
  change inv (-1) 1 '' circle 0 1 = _
  rw [← K_vec _ one_pos, ← invVec_unitAt, image_K (unitAt_oriented _), e, K_line rfl]

lemma image_L : inv (-1) 1 '' L.set = line 1 0 := by
  have h : (0 : ℝ) < 1 / 2 := by norm_num
  have e : sigma (unitAt (-1)) (vec (-1 / 2) (1 / 2)) = (0, 1, 0) := by
    have r : ((-1 / 2 : ℂ)).re = -1 / 2 := by norm_num
    have i : ((-1 / 2 : ℂ)).im = 0 := by norm_num
    apply E_ext <;> simp [sigma, form_eq, unitAt, vec, normSq_apply] <;> norm_num [r, i]
  change inv (-1) 1 '' circle (-1 / 2) (1 / 2) = _
  rw [← K_vec _ h, ← invVec_unitAt, image_K (unitAt_oriented _), e, K_line rfl]
  simp

lemma image_stack (n : ℕ) : inv (-1) 1 '' stack n = circle (cen n) (rad n) := by
  have hb : (-1 / 4 + n / 2 * I - -1 : ℂ) = ((3 / 4 : ℝ) : ℂ) + (n / 2 : ℝ) * I := by
    push_cast; ring
  have hN : ‖(-1 / 4 + n / 2 * I - -1 : ℂ)‖ ^ 2 - (1 / 4) ^ 2 = ((n : ℝ) ^ 2 + 2) / 4 := by
    rw [hb, ← normSq_eq_norm_sq, normSq_add_mul_I]; ring
  have hpos : 0 < ((n : ℝ) ^ 2 + 2) / 4 := by positivity
  have hn : (n : ℂ) ^ 2 + 2 ≠ 0 := by
    have : ((n : ℝ) ^ 2 + 2 : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  rw [stack, CircleInversion.Circles.circle_image _ _ one_pos (by norm_num) (by
    intro e; rw [← e, sub_self] at hN; exact hpos.ne hN), hN, abs_of_pos hpos, hb]
  congr 1
  · simp only [cen]; push_cast; field_simp; ring
  · rw [rad]; field_simp

/-- geo.circles.eg-two-halves. -/
theorem two_halves :
    -- the chain exists, and it is the only one
    (∀ P : ℕ → Circ, Halves P ↔ ∀ n, P n = (cen n, rad n)) ∧
    ([rad 0, rad 1, rad 2, rad 3, rad 4, rad 5] = [1 / 2, 1 / 3, 1 / 6, 1 / 11, 1 / 18, 1 / 27] ∧
      ∀ n, (cen n).im = 2 * n * rad n) ∧
    -- the inversion around `-1`
    (Touch U.set L.set ∧ ((-1 : ℂ) : Plane) ∈ U.set ∧ ((-1 : ℂ) : Plane) ∈ L.set ∧
      inv (-1) 1 '' U.set = line 1 (-1 / 2) ∧ inv (-1) 1 '' L.set = line 1 0 ∧
      ∀ n, inv (-1) 1 '' stack n = circle (cen n) (rad n) ∧
        inv (-1) 1 '' circle (cen n) (rad n) = stack n ∧
        Touch (stack n) (line 1 (-1 / 2)) ∧ Touch (stack n) (line 1 0) ∧
        Touch (stack (n + 1)) (stack n)) ∧
    -- the check without inversion
    ∀ n : ℕ, (‖cen n‖ = ((n : ℝ) ^ 2 + 1) / ((n : ℝ) ^ 2 + 2) ∧ ‖cen n‖ = 1 - rad n) ∧
      (‖cen n + 1 / 2‖ = ((n : ℝ) ^ 2 + 4) / (2 * ((n : ℝ) ^ 2 + 2)) ∧
        ‖cen n + 1 / 2‖ = 1 / 2 + rad n) ∧
      ‖cen (n + 1) - cen n‖ = rad n + rad (n + 1) := by
  have inv2 := inv_involutive (-1) one_pos
  have back (n : ℕ) : inv (-1) 1 '' circle (cen n) (rad n) = stack n := by
    rw [← image_stack, Set.image_image]; simp [inv2 _]
  have F := formula_halves
  have t0 : Touch (circle (cen 0) (rad 0)) U.set ∧ Touch (circle (cen 0) (rad 0)) L.set := by
    refine ⟨((inside_iff (cen 0) 0 (rad_pos 0) one_pos).mpr ⟨?_, ?_⟩).1,
      ((outside_iff (cen 0) (-1 / 2) (rad_pos 0) (half_pos one_pos)).mpr ?_).1⟩
    · norm_num [rad]
    · rw [sub_zero, dist_U]; norm_num [rad]
    · rw [show cen 0 - -1 / 2 = cen 0 + 1 / 2 by ring, dist_L]; norm_num [rad]
  have tU (n : ℕ) : Touch (circle (cen n) (rad n)) U.set := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact t0.1
    · exact F.touchU n hn
  have tL (n : ℕ) : Touch (circle (cen n) (rad n)) L.set := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact t0.2
    · exact F.touchL n hn
  refine ⟨fun P => ⟨only, fun h => ?_⟩, ⟨by norm_num [rad], fun n => ?_⟩,
    ⟨?_, ?_, ?_, image_U, image_L, fun n => ⟨image_stack n, back n, ?_, ?_, ?_⟩⟩,
    fun n => ⟨⟨dist_U n, ?_⟩, ⟨dist_L n, ?_⟩, dist_next n⟩⟩
  · rw [show P = fun n => (cen n, rad n) from funext h]; exact F
  · rw [cen_im, rad]; ring
  · refine touch_symm ((inside_iff (-1 / 2) 0 (half_pos one_pos) one_pos).mpr ⟨by norm_num, ?_⟩).1
    rw [sub_zero]; norm_num
  · simp [U]
  · simp only [L, mem_circle_coe]; norm_num
  · rw [← back, ← image_U]; exact (touch_image inv2.bijective).mpr (tU n)
  · rw [← back, ← image_L]; exact (touch_image inv2.bijective).mpr (tL n)
  · rw [← back, ← back]; exact (touch_image inv2.bijective).mpr (F.touchP (n + 1) (by omega))
  · rw [dist_U, rad]; field_simp; ring
  · rw [dist_L, rad]; field_simp; ring

end Arche.Lessons.Next.N10Circles.TwoHalves
end
