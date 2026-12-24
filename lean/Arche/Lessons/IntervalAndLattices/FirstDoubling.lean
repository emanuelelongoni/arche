import Arche.Lessons.IntervalAndLattices.PeriodDoubling

open Set Filter Topology
noncomputable section
namespace Arche.Lessons.IntervalAndLattices.FirstDoubling

def f (a x : ℝ) : ℝ := a*x*(1-x)

lemma f_der (a x : ℝ) : HasDerivAt (f a) (a*(1-2*x)) x := by
  have h := ((hasDerivAt_id x).const_mul a).mul ((hasDerivAt_id x).const_sub 1)
  exact h.congr_deriv (by simp only [id]; ring)

lemma ff_der (a x : ℝ) : HasDerivAt (fun y => f a (f a y)) (a*(1-2*f a x)*(a*(1-2*x))) x :=
  (f_der a (f a x)).comp x (f_der a x)

/-- The fixed point different from `0`, and the derivative there. -/
theorem fixedPoint {a : ℝ} (ha : 1 < a) :
    (∀ x, x ≠ 0 → (f a x = x ↔ x = 1-1/a)) ∧ 1-1/a ≠ 0 ∧ deriv (f a) (1-1/a) = 2-a ∧
      (2-a = -1 ↔ a = 3) := by
  have a0 : a ≠ 0 := by positivity
  refine ⟨fun x hx => ?_,?_,?_,⟨fun h => by linarith,fun h => by linarith⟩⟩
  · constructor
    · intro h
      have : x*(a*(1-x)-1) = 0 := by unfold f at h; linarith
      have := (mul_eq_zero.mp this).resolve_left hx
      field_simp; linarith
    · rintro rfl; unfold f; field_simp; ring
  · have := (div_lt_one (by linarith)).mpr ha
    linarith
  · rw [(f_der _ _).deriv]; field_simp; ring

/-- The factorisation. -/
theorem factor (a x : ℝ) :
    f a (f a x) - x = -x*(a*x-a+1)*(a^2*x^2-a*(a+1)*x+a+1) := by unfold f; ring

/-- The two points of the orbit. -/
def xp (a : ℝ) : ℝ := (a+1+√((a+1)*(a-3)))/(2*a)
def xm (a : ℝ) : ℝ := (a+1-√((a+1)*(a-3)))/(2*a)

/-- The last factor has two different real zeros exactly if `a > 3`. -/
theorem zeros {a : ℝ} (ha : 1 < a) :
    ((∃ x y : ℝ, x ≠ y ∧ a^2*x^2-a*(a+1)*x+a+1 = 0 ∧ a^2*y^2-a*(a+1)*y+a+1 = 0) ↔ 3 < a) ∧
    (0 < a^2*(a+1)^2-4*a^2*(a+1) ↔ 3 < a) ∧
    (3 < a → ∀ x, a^2*x^2-a*(a+1)*x+a+1 = 0 ↔ x = xp a ∨ x = xm a) := by
  have a0 : a ≠ 0 := by positivity
  have root (h : 3 ≤ a) (x : ℝ) :
      a^2*x^2-a*(a+1)*x+a+1 = a^2*((x-xp a)*(x-xm a)) := by
    have s := Real.sq_sqrt (show 0 ≤ (a+1)*(a-3) from mul_nonneg (by linarith) (by linarith))
    unfold xp xm
    field_simp
    linear_combination s
  have disc : a^2*(a+1)^2-4*a^2*(a+1) = (a^2*(a+1))*(a-3) := by ring
  have zer (h : 3 < a) (x : ℝ) : a^2*x^2-a*(a+1)*x+a+1 = 0 ↔ x = xp a ∨ x = xm a := by
    rw [root h.le, mul_eq_zero, or_iff_right (by positivity), mul_eq_zero, sub_eq_zero, sub_eq_zero]
  refine ⟨⟨?_,fun h => ?_⟩,?_,zer⟩
  · rintro ⟨x,y,ne,hx,hy⟩
    by_contra h
    have q : (2*a^2*x-a*(a+1))^2 = (a^2*(a+1))*(a-3) := by linear_combination 4*a^2*hx
    have q' : (2*a^2*y-a*(a+1))^2 = (a^2*(a+1))*(a-3) := by linear_combination 4*a^2*hy
    have n : (a^2*(a+1))*(a-3) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    have e := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm (q ▸ n) (sq_nonneg _))
    have e' := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm (q' ▸ n) (sq_nonneg _))
    exact ne (mul_left_cancel₀ (show 2*a^2 ≠ 0 by positivity) (by linarith))
  · have s : 0 < √((a+1)*(a-3)) :=
      Real.sqrt_pos.mpr (mul_pos (by linarith) (by linarith))
    refine ⟨xp a,xm a,?_,(zer h _).mpr (.inl rfl),(zer h _).mpr (.inr rfl)⟩
    unfold xp xm
    intro e
    rw [div_left_inj₀ (by positivity)] at e
    linarith
  · rw [disc, mul_pos_iff_of_pos_left (by positivity), sub_pos]

/-- The fixed point is not a zero of the last factor; the two zeros form an orbit of period `2`
with the stated distance. -/
theorem orbit {a : ℝ} (h : 3 < a) :
    a^2*(1-1/a)^2-a*(a+1)*(1-1/a)+a+1 = 3-a ∧ f a (xp a) = xm a ∧ f a (xm a) = xp a ∧
    xm a < xp a ∧ f a (xp a) ≠ xp a ∧ f a (xm a) ≠ xm a ∧
    (∀ x, f a (f a x) = x ∧ f a x ≠ x ↔ x = xp a ∨ x = xm a) ∧
    xp a - xm a = 1/a*√((a+1)*(a-3)) := by
  have a0 : a ≠ 0 := by positivity
  have s0 : 0 < (a+1)*(a-3) := mul_pos (by linarith) (by linarith)
  have s := Real.sq_sqrt s0.le
  have sp := Real.sqrt_pos.mpr s0
  have dist : xp a - xm a = 1/a*√((a+1)*(a-3)) := by unfold xp xm; field_simp; ring
  have lt : xm a < xp a := by
    have : 0 < 1/a*√((a+1)*(a-3)) := by positivity
    linarith
  have h1 : f a (xp a) = xm a := by unfold f xp xm; field_simp; linear_combination -s
  have h2 : f a (xm a) = xp a := by unfold f xp xm; field_simp; linear_combination -s
  have n1 : f a (xp a) ≠ xp a := by rw [h1]; exact lt.ne
  have n2 : f a (xm a) ≠ xm a := by rw [h2]; exact lt.ne'
  refine ⟨by field_simp; ring,h1,h2,lt,n1,n2,fun x => ⟨fun ⟨p,n⟩ => ?_,?_⟩,dist⟩
  · have e := factor a x
    rw [p, sub_self] at e
    apply ((zeros (by linarith)).2.2 h x).mp
    refine (mul_eq_zero.mp e.symm).resolve_left fun z => n ?_
    rcases mul_eq_zero.mp z with z | z
    · obtain rfl : x = 0 := neg_eq_zero.mp z
      simp [f]
    · have : a*(1-x) = 1 := by linarith
      unfold f; linear_combination x*this
  · rintro (rfl | rfl)
    · exact ⟨by rw [h1,h2],n1⟩
    · exact ⟨by rw [h2,h1],n2⟩

/-- The derivative of the second iterate along the orbit, and where the orbit attracts. -/
theorem multiplier {a : ℝ} (h : 3 < a) :
    a*(1-2*xp a)*(a*(1-2*xm a)) = 4+2*a-a^2 ∧
    deriv (fun y => f a (f a y)) (xp a) = 4+2*a-a^2 ∧
    deriv (fun y => f a (f a y)) (xm a) = 4+2*a-a^2 ∧
    (|4+2*a-a^2| < 1 ↔ a < 1+√6) := by
  have a0 : a ≠ 0 := by positivity
  have s := Real.sq_sqrt (show 0 ≤ (a+1)*(a-3) from mul_nonneg (by linarith) (by linarith))
  have e : a*(1-2*xp a)*(a*(1-2*xm a)) = 4+2*a-a^2 := by
    unfold xp xm; field_simp; linear_combination -s
  obtain ⟨-,h1,h2,-⟩ := orbit h
  refine ⟨e,by rw [(ff_der _ _).deriv, h1, ← e]; ring,by rw [(ff_der _ _).deriv, h2, ← e],?_⟩
  have s6 := Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num)
  have p6 : 0 < √6 := by positivity
  rw [abs_lt]
  constructor
  · rintro ⟨l,-⟩
    by_contra k
    nlinarith
  · intro k
    exact ⟨by nlinarith,by nlinarith⟩

/-- The values at the two ends, the approximate value, and the passage through `-1`. -/
theorem ends : (4+2*3-3^2 : ℝ) = 1 ∧ 4+2*(1+√6)-(1+√6)^2 = -1 ∧ |1+√6-3.449| < 0.0005 ∧
    HasDerivAt (fun a : ℝ => 4+2*a-a^2) (-2*√6) (1+√6) := by
  have s6 := Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num)
  refine ⟨by norm_num,by linear_combination -s6,?_,?_⟩
  · have l : (2.449:ℝ) < √6 := by rw [Real.lt_sqrt] <;> norm_num
    have u : √6 < (2.4495:ℝ) := by rw [Real.sqrt_lt'] <;> norm_num
    rw [abs_lt]; constructor <;> linarith
  · have := (((hasDerivAt_id (1+√6)).const_mul 2).const_add 4).sub ((hasDerivAt_id (1+√6)).pow 2)
    exact this.congr_deriv (by simp only [id]; norm_num; ring)

/-- The family with the point `(3,2/3)` moved to the origin. -/
def F (q : ℝ × ℝ) : ℝ := f (3+q.1) (2/3+q.2) - 2/3

lemma F_axis : (fun x => F (0,x)) = fun x => -x-3*x^2 := by
  funext x; simp only [F, f]; ring

/-- The numbers of the theorem: `c = 18` and `λ' = -1`. -/
theorem numbers : F (0,0) = 0 ∧ deriv (fun x => F (0,x)) 0 = -1 ∧
    iteratedDeriv 2 (fun x => F (0,x)) 0 = -6 ∧ iteratedDeriv 3 (fun x => F (0,x)) 0 = 0 ∧
    1/2*(iteratedDeriv 2 (fun x => F (0,x)) 0)^2 + 1/3*iteratedDeriv 3 (fun x => F (0,x)) 0 = 18 ∧
    deriv (fun a : ℝ => 2-a) 3 = -1 := by
  have d1 : deriv (fun x : ℝ => -x-3*x^2) = fun x => -1-6*x := by
    funext x
    have := (hasDerivAt_id x).neg.sub (((hasDerivAt_id x).pow 2).const_mul 3)
    exact (this.congr_deriv (by simp only [id]; norm_num; ring)).deriv
  have d2 : deriv (fun x : ℝ => -1-6*x) = fun _ => -6 := by
    funext x
    exact (((hasDerivAt_id x).const_mul 6).const_sub (-1)).congr_deriv (by norm_num) |>.deriv
  have i2 : iteratedDeriv 2 (fun x => F (0,x)) = fun _ => -6 := by
    rw [F_axis, iteratedDeriv_succ, iteratedDeriv_one, d1, d2]
  have i3 : iteratedDeriv 3 (fun x => F (0,x)) 0 = 0 := by
    rw [iteratedDeriv_succ, i2]; simp
  refine ⟨by norm_num [F, f],by rw [F_axis, d1]; norm_num,by rw [i2],i3,
    by rw [i2, i3]; norm_num,?_⟩
  exact ((hasDerivAt_id (3:ℝ)).const_sub 2).deriv

/-- What the theorem on period doubling says here: for `a` slightly greater than `3` the fixed
point is no longer attracting and there is an attracting orbit of period `2`. -/
theorem applied : ∃ η > 0, ∀ a, 3 < a → a < 3+η → 1 < |deriv (f a) (1-1/a)| ∧
    ∃ x y, x < 1-1/a ∧ 1-1/a < y ∧ f a x = y ∧ f a y = x ∧
      deriv (fun z => f a (f a z)) x ∈ Ioo 0 1 ∧ deriv (fun z => f a (f a z)) y ∈ Ioo 0 1 := by
  obtain ⟨n1,n2,-,-,n5,-⟩ := numbers
  have sm : ContDiff ℝ 3 F := by unfold F f; fun_prop
  obtain ⟨η,hη,δ,hδ,p,fp,-,p0,main⟩ := PeriodDoubling.cert sm.contDiffAt n1 n2
  -- the fixed point is the known one
  let P : ℝ → ℝ := fun a => 1-1/(3+a)-2/3
  have Pc : ContinuousAt P 0 := by
    unfold P
    exact ((continuousAt_const.sub (continuousAt_const.div (continuousAt_const.add continuousAt_id)
      (show (3:ℝ)+0 ≠ 0 by norm_num))).sub continuousAt_const)
  have ab : ∀ t > 0, ∀ᶠ a in 𝓝 (0:ℝ), |a| < t := fun t ht => by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) ht] with a ha
    simpa using ha
  have Pp : ∀ᶠ a in 𝓝 (0:ℝ), p a = P a := by
    filter_upwards [ab η hη, ab 1 one_pos,
      Pc.abs.eventually (gt_mem_nhds (show |P 0| < δ by simp only [P]; norm_num; exact hδ))]
      with a h1 h2 h3
    refine ((fp a h1).2.2 _ h3 ?_).symm
    have : 3+a ≠ 0 := by have := abs_lt.mp h2; linarith
    simp only [F, f, P]; field_simp; ring
  have lin (a x : ℝ) : deriv (fun x => F (a,x)) x = (3+a)*(1-2*(2/3+x)) := by
    have := ((f_der (3+a) (2/3+x)).comp_const_add (2/3) x).sub_const (2/3)
    exact this.deriv
  let l : ℝ → ℝ := fun a => deriv (fun x => F (a,x)) (p a)
  have le : l =ᶠ[𝓝 0] fun a => -1-a := by
    filter_upwards [Pp, ab 1 one_pos] with a h h2
    have : 3+a ≠ 0 := by have := abs_lt.mp h2; linarith
    simp only [l, lin, h, P]; field_simp; ring
  have dl : deriv l 0 = -1 := by
    rw [le.deriv_eq]
    exact ((hasDerivAt_id (0:ℝ)).const_sub (-1)).deriv
  obtain ⟨η',hη',-,δ',-,-,xm,xp,-,-,all⟩ := main l 18 rfl n5.symm (by rw [dl]; norm_num) (by norm_num)
  obtain ⟨t,ht,ball⟩ := Metric.eventually_nhds_iff_ball.mp Pp
  refine ⟨min η' t,lt_min hη' ht,fun a h1 h2 => ?_⟩
  have aa : 3+(a-3) = a := by ring
  have pos : 0 < a-3 := by linarith
  have a1 : |a-3| < η' := by rw [abs_of_pos pos]; linarith [min_le_left η' t]
  have pa : p (a-3) = 1-1/a-2/3 := by
    have := ball (a-3) (by
      rw [mem_ball_zero_iff, Real.norm_of_nonneg pos.le]; linarith [min_le_right η' t])
    rw [this]; simp only [P, aa]
  obtain ⟨-,-,orb,-,-⟩ := all (a-3) pos.ne' a1
  obtain ⟨o1,o2,o3,o4,-,-,-,der⟩ := orb (by rw [dl]; linarith)
  rw [pa] at o1 o2
  simp only [F, aa] at o3 o4
  have dd (x : ℝ) : deriv (fun y => F (a-3,F (a-3,y))) x =
      deriv (fun z => f a (f a z)) (2/3+x) := by
    have e : (fun y => F (a-3,F (a-3,y))) = fun y => f a (f a (2/3+y)) - 2/3 := by
      funext y; simp only [F, aa]; rw [add_sub_cancel]
    rw [e, deriv_sub_const, deriv_comp_const_add (fun z => f a (f a z))]
  refine ⟨?_,2/3+xm (a-3),2/3+xp (a-3),by linarith,by linarith,by linarith,by linarith,?_,?_⟩
  · rw [(fixedPoint (by linarith)).2.2.1, abs_of_neg (by linarith)]; linarith
  · rw [← dd]; exact (der _ (.inl rfl)).1 (by norm_num)
  · rw [← dd]; exact (der _ (.inr rfl)).1 (by norm_num)

/-- `top.dynamics.eg-first-doubling`: all computations of the example. -/
theorem cert :
    (∀ a : ℝ, 1 < a → a ≤ 4 →
      (∀ x, x ≠ 0 → (f a x = x ↔ x = 1-1/a)) ∧ deriv (f a) (1-1/a) = 2-a ∧
      (∀ x, f a (f a x) - x = -x*(a*x-a+1)*(a^2*x^2-a*(a+1)*x+a+1)) ∧
      ((∃ x y : ℝ, x ≠ y ∧ a^2*x^2-a*(a+1)*x+a+1 = 0 ∧ a^2*y^2-a*(a+1)*y+a+1 = 0) ↔ 3 < a) ∧
      (3 < a → f a (xp a) = xm a ∧ f a (xm a) = xp a ∧ xm a < xp a ∧
        xp a - xm a = 1/a*√((a+1)*(a-3)) ∧
        (∀ x, f a (f a x) = x ∧ f a x ≠ x ↔ x = xp a ∨ x = xm a) ∧
        deriv (fun y => f a (f a y)) (xp a) = 4+2*a-a^2 ∧
        deriv (fun y => f a (f a y)) (xm a) = 4+2*a-a^2 ∧
        (|4+2*a-a^2| < 1 ↔ a < 1+√6))) ∧
    1/2*(iteratedDeriv 2 (fun x => F (0,x)) 0)^2 +
      1/3*iteratedDeriv 3 (fun x => F (0,x)) 0 = 18 ∧
    4+2*(1+√6)-(1+√6)^2 = -1 ∧ |1+√6-3.449| < 0.0005 :=
  ⟨fun a h1 _ => ⟨(fixedPoint h1).1,(fixedPoint h1).2.2.1,factor a,(zeros h1).1,fun h =>
      ⟨(orbit h).2.1,(orbit h).2.2.1,(orbit h).2.2.2.1,(orbit h).2.2.2.2.2.2.2,
        (orbit h).2.2.2.2.2.2.1,(multiplier h).2.1,(multiplier h).2.2.1,(multiplier h).2.2.2⟩⟩,
    numbers.2.2.2.2.1,ends.2.1,ends.2.2.1⟩
end Arche.Lessons.IntervalAndLattices.FirstDoubling
