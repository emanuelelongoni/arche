import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadShockTwoFilms1.Viscous
open Real Filter Topology Set MeasureTheory
noncomputable section

def w (e y : ℝ) := 1 / (1 + exp (y/(2*e)))
def u (e x t : ℝ) := w e (x-t/2)

variable {e : ℝ}

lemma down (he : 0 < e) : Tendsto (w e) atTop (𝓝 0) := by
  have h : Tendsto (fun y : ℝ => y/(2*e)) atTop atTop :=
    tendsto_id.atTop_div_const (by positivity)
  unfold w
  simpa [Function.comp_def,one_div] using
    tendsto_inv_atTop_zero.comp ((tendsto_const_nhds (x := (1:ℝ))).add_atTop (tendsto_exp_atTop.comp h))

lemma up (he : 0 < e) : Tendsto (w e) atBot (𝓝 1) := by
  have h : Tendsto (fun y : ℝ => y/(2*e)) atBot atBot :=
    tendsto_id.atBot_div_const (by positivity)
  unfold w
  simpa [Function.comp_def,one_div] using
    ((tendsto_exp_atBot.comp h).const_add 1).inv₀ (by norm_num)

lemma dw (he : 0 < e) (y : ℝ) :
    HasDerivAt (w e) (-(w e y)*(1-w e y)/(2*e)) y := by
  unfold w
  convert! (hasDerivAt_const y (1:ℝ)).div
    (((hasDerivAt_id' y).div_const (2*e)).exp.const_add 1) (by positivity) using 1
  field_simp
  ring

lemma ddw (he : 0 < e) (y : ℝ) :
    HasDerivAt (deriv (w e)) ((-(1/2)*deriv (w e) y + w e y * deriv (w e) y)/e) y := by
  have d := (dw he y).differentiableAt.hasDerivAt
  have h := ((d.neg.mul (d.const_sub 1)).div_const (2*e))
  simp only [Pi.mul_apply,Pi.neg_apply] at h
  rw [show (fun x => -(w e x)*(1-w e x)/(2*e)) = deriv (w e) from
    funext fun x => (dw he x).deriv.symm] at h
  convert! h using 1
  field_simp
  ring

lemma pde (he : 0 < e) (x t : ℝ) :
    deriv (u e x) t + u e x t * deriv (fun z => u e z t) x =
    e * deriv (deriv (fun z => u e z t)) x := by
  have dt0 : HasDerivAt (fun r : ℝ => x-r/2) (-(1/2)) t := ((hasDerivAt_id' t).div_const 2).const_sub x
  have dt := ((dw he (x-t/2)).differentiableAt.hasDerivAt.comp t (h := fun r => x-r/2) dt0).deriv
  have dx (z : ℝ) : deriv (fun r => u e r t) z = deriv (w e) (z-t/2) := by
    simpa [Function.comp_def,u] using ((dw he (z-t/2)).differentiableAt.hasDerivAt.comp z (h := fun r => r-t/2)
      ((hasDerivAt_id' z).sub_const (t/2))).deriv
  have dd := ((ddw he (x-t/2)).comp x (h := fun r => r-t/2) ((hasDerivAt_id' x).sub_const (t/2))).deriv
  change deriv (w e ∘ (fun r => x-r/2)) t + _ = _
  rw [dt,funext dx]
  change _ = e * deriv (deriv (w e) ∘ (fun r => r-t/2)) x
  rw [dd,u]
  field_simp

def Wave (e s : ℝ) (v : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 v ∧ Tendsto (deriv v) atBot (𝓝 0) ∧ Tendsto (deriv v) atTop (𝓝 0) ∧
    ∀ x, -s * deriv v x + v x * deriv v x = e * deriv (deriv v) x

def flux (e s : ℝ) (v : ℝ → ℝ) (x : ℝ) := -s*v x + (v x)^2/2 - e * deriv v x

lemma flux_limit {s a : ℝ} {v : ℝ → ℝ} (h : Wave e s v) {l : Filter ℝ} [l.NeBot]
    (hv : Tendsto v l (𝓝 a)) (hv' : Tendsto (deriv v) l (𝓝 0)) (x : ℝ) :
    flux e s v x = -s*a + a^2/2 := by
  have dz (y : ℝ) : HasDerivAt (flux e s v) 0 y := by
    have d := (h.1.differentiable (by norm_num) y).hasDerivAt
    have d2 := (h.1.differentiable_deriv_two y).hasDerivAt
    convert! ((d.const_mul (-s)).add ((d.pow 2).div_const 2)).sub (d2.const_mul e) using 1
    norm_num
    linarith [h.2.2.2 y]
  have heq : flux e s v = fun _ => flux e s v x := funext fun y =>
    is_const_of_deriv_eq_zero (fun z => (dz z).differentiableAt) (fun z => (dz z).deriv) y x
  have hl : Tendsto (flux e s v) l (𝓝 (-s*a + a^2/2)) := by
    unfold flux
    simpa using ((hv.const_mul (-s)).add ((hv.pow 2).div_const 2)).sub (hv'.const_mul e)
  rw [heq] at hl
  exact tendsto_nhds_unique tendsto_const_nhds hl

theorem m6 (he : 0 < e) :
    (∀ y, HasDerivAt (w e) (-(w e y)*(1-w e y)/(2*e)) y) ∧
    Tendsto (w e) atBot (𝓝 1) ∧ Tendsto (w e) atTop (𝓝 0) ∧
    (∀ x t, deriv (u e x) t + u e x t * deriv (fun z => u e z t) x =
      e * deriv (deriv (fun z => u e z t)) x) ∧
    ∀ s v, Wave e s v → Tendsto v atBot (𝓝 1) → Tendsto v atTop (𝓝 0) → s = 1/2 := by
  refine ⟨dw he,up he,down he,pde he,fun s v h h1 h0 => ?_⟩
  linarith [flux_limit h h1 h.2.1 0,flux_limit h h0 h.2.2.1 0]

def energy (v : ℝ → ℝ) (x : ℝ) := (v x)^3/6 - (v x)^2/4

lemma d_energy {v : ℝ → ℝ} (hd : Differentiable ℝ v)
    (eq : ∀ x, e * deriv v x = (v x)^2/2 - v x/2) (x : ℝ) :
    HasDerivAt (energy v) (e * (deriv v x)^2) x := by
  have d := (hd x).hasDerivAt
  convert! ((d.pow 3).div_const 6).sub ((d.pow 2).div_const 4) using 1
  norm_num
  linear_combination deriv v x * eq x

lemma e0 {v : ℝ → ℝ} {l : Filter ℝ} (h : Tendsto v l (𝓝 0)) :
    Tendsto (energy v) l (𝓝 0) := by
  unfold energy
  simpa using ((h.pow 3).div_const 6).sub ((h.pow 2).div_const 4)

lemma e1 {v : ℝ → ℝ} {l : Filter ℝ} (h : Tendsto v l (𝓝 1)) :
    Tendsto (energy v) l (𝓝 (-(1/12))) := by
  convert! ((h.pow 3).div_const 6).sub ((h.pow 2).div_const 4) using 2
  norm_num

theorem m7 (he : 0 < e) (s : ℝ) :
    ¬ ∃ v, Wave e s v ∧ Tendsto v atBot (𝓝 0) ∧ Tendsto v atTop (𝓝 1) := by
  rintro ⟨v,h,h0,h1⟩
  have sp : s = 1/2 := by
    linarith [flux_limit h h0 h.2.1 0,flux_limit h h1 h.2.2.1 0]
  have eq (x : ℝ) : e * deriv v x = (v x)^2/2 - v x/2 := by
    have z := flux_limit h h0 h.2.1 x
    rw [flux,sp] at z
    linarith
  have d := d_energy (h.1.differentiable (by norm_num)) eq
  have hm : Monotone (energy v) := monotone_of_deriv_nonneg
    (fun x => (d x).differentiableAt) (fun x => by rw [(d x).deriv]; positivity)
  have a : 0 ≤ energy v 0 := le_of_tendsto (e0 h0)
    (by filter_upwards [eventually_le_atBot (0:ℝ)] with x hx using hm hx)
  have b : energy v 0 ≤ -(1/12) := ge_of_tendsto (e1 h1)
    (by filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx using hm hx)
  linarith


theorem m8 (he : 0 < e) :
    e * (∫ y : ℝ, (deriv (w e) y)^2) = 1/12 := by
  have eq (x : ℝ) : e * deriv (w e) x = (w e x)^2/2 - w e x/2 := by
    rw [(dw he x).deriv]
    field_simp
    ring
  let D := fun x => e * (deriv (w e) x)^2
  let P := energy (w e)
  have h (x : ℝ) : HasDerivAt P (D x) x :=
    d_energy (fun y => (dw he y).differentiableAt) eq x
  have pos (x : ℝ) : 0 ≤ D x := mul_nonneg he.le (sq_nonneg _)
  have dr (x : ℝ) : HasDerivAt (fun y => -P (-y)) (D (-x)) x := by
    simpa [Function.comp_def] using! ((h (-x)).comp x (h := fun t => -t)
      (hasDerivAt_id' x).neg).neg
  have l : Tendsto (fun y => -P (-y)) atTop (𝓝 (1/12)) := by
    simpa [Function.comp_def, P] using ((e1 (up he)).comp tendsto_neg_atTop_atBot).neg
  have i : IntegrableOn D (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun x _ => h x) (fun x _ => pos x) (e0 (down he))
  have li : (∫ x in Ioi (0:ℝ), D (-x)) = 1/12 - -P (-0) :=
    integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _ => dr x) (fun x _ => pos (-x)) l
  rw [integral_comp_neg_Ioi,neg_zero] at li
  have j : IntegrableOn D (Iic 0) := by
    apply Integrable.of_integral_ne_zero
    rw [li]
    norm_num [P,energy,w]
  have all : Integrable D := by
    have c := j.union i
    rwa [Iic_union_Ioi,integrableOn_univ] at c
  rw [← integral_const_mul]
  change (∫ y, D y) = _
  rw [integral_of_hasDerivAt_of_tendsto h all (e1 (up he)) (e0 (down he))]
  ring
end
end Arche.Lessons.Astra.ClaimsDevAnaSpreadShockTwoFilms1.Viscous

