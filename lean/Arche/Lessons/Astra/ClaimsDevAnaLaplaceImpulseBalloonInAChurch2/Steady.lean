import Mathlib

open Real Set MeasureTheory Filter Topology
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaLaplaceImpulseBalloonInAChurch2.Steady

def Sol (b c w : ℝ) (x v : ℝ → ℝ) :=
  x 0 = 0 ∧ v 0 = w ∧ ∀ t ∈ Ici (0:ℝ),
    HasDerivWithinAt x (v t) (Ici 0) t ∧
    HasDerivWithinAt v (1-b*v t-c*x t) (Ici 0) t

def End (x k : ℝ → ℝ) (L : ℝ) :=
  (∀ t : ℝ, 0 ≤ t → x t = ∫ s in (0:ℝ)..t, k s) ∧
  (∫ s in Ioi (0:ℝ), k s) = L ∧ Tendsto x atTop (𝓝 L)

private lemma finish {b c w L : ℝ} (hb : 0 < b) (hc : 0 < c) (y k : ℝ → ℝ)
    (y0 : y 0 = 0) (k0 : k 0 = w)
    (dy : ∀ t, HasDerivAt y (k t) t) (dk : ∀ t, HasDerivAt k (1-b*k t-c*y t) t)
    (ki : IntegrableOn k (Ioi 0)) (yl : Tendsto y atTop (𝓝 L)) :
    Sol b c w y k ∧ ∀ x v, Sol b c w x v → End x k L := by
  refine ⟨⟨y0,k0,fun t _ => ⟨(dy t).hasDerivWithinAt,(dk t).hasDerivWithinAt⟩⟩,?_⟩
  rintro x v ⟨x0,v0,d⟩
  let E := fun t => (v t-k t)^2 + c*(x t-y t)^2
  have ed (t : ℝ) (ht : t ∈ Ici (0:ℝ)) :
      HasDerivWithinAt E (-2*b*(v t-k t)^2) (Ici 0) t := by
    convert! (((d t ht).2.sub (dk t).hasDerivWithinAt).pow 2).add
      ((((d t ht).1.sub (dy t).hasDerivWithinAt).pow 2).const_mul c) using 1
    norm_num
    ring
  have anti : AntitoneOn E (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun t ht => (ed t ht).continuousWithinAt
    · exact fun t ht => (ed t (interior_subset ht)).differentiableWithinAt.mono interior_subset
    · intro t ht
      rw [((ed t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  have same (t : ℝ) (ht : 0 ≤ t) : x t = y t := by
    have p := anti (show (0:ℝ) ∈ Ici 0 by simp) ht ht
    simp [E,v0,k0,x0,y0] at p
    by_contra ne
    nlinarith [sq_nonneg (v t-k t),mul_pos hc (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
  refine ⟨?_,?_,yl.congr' ?_⟩
  · intro t ht
    have ck : Continuous k := continuous_iff_continuousAt.mpr fun s => (dk s).continuousAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => dy s)
      (ck.intervalIntegrable _ _),y0,sub_zero,same t ht]
  · simpa [y0] using integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0)
      (fun t _ => dy t) ki yl
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht using (same t ht).symm

def k₁ (t : ℝ) := exp (-t) - exp (-2*t)
def k₂ (t : ℝ) := exp (-t)*sin (2*t)/2
def k₃ (t : ℝ) := exp (-4*t)

def y₁ (t : ℝ) := 1/2-exp (-t)+exp (-2*t)/2
def y₂ (t : ℝ) := 1/5-exp (-t)*(2*cos (2*t)+sin (2*t))/10
def y₃ (t : ℝ) := (1-exp (-4*t))/4

private lemma decay {b : ℝ} (hb : b < 0) : Tendsto (fun t => exp (b*t)) atTop (𝓝 0) :=
  tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hb)

private lemma one :
    Sol 3 2 0 y₁ k₁ ∧ ∀ x v, Sol 3 2 0 x v → End x k₁ (1/2) := by
  apply finish (by norm_num) (by norm_num) y₁ k₁ (by norm_num [y₁]) (by norm_num [k₁])
  · intro t
    convert! (((hasDerivAt_id' t).neg.exp.const_sub (1/2)).add
      (((hasDerivAt_id' t).const_mul (-2)).exp.div_const 2)) using 1
    simp [k₁]
    ring
  · intro t
    convert! ((hasDerivAt_id' t).neg.exp.sub ((hasDerivAt_id' t).const_mul (-2)).exp) using 1
    simp [k₁,y₁]
    ring
  · exact (integrableOn_exp_neg_Ioi 0).sub (integrableOn_exp_mul_Ioi (by norm_num : (-2:ℝ)<0) 0)
  · unfold y₁; simpa using ((tendsto_const_nhds (x := (1:ℝ)/2)).sub
      (decay (by norm_num : (-1:ℝ)<0))).add ((decay (by norm_num : (-2:ℝ)<0)).div_const 2)

private lemma two :
    Sol 2 5 0 y₂ k₂ ∧ ∀ x v, Sol 2 5 0 x v → End x k₂ (1/5) := by
  apply finish (by norm_num) (by norm_num) y₂ k₂ (by norm_num [y₂]) (by norm_num [k₂])
  · intro t
    have d := (hasDerivAt_id' t).const_mul 2
    convert! (((hasDerivAt_id' t).neg.exp.mul ((d.cos.const_mul 2).add d.sin)).div_const 10).const_sub
      (1/5) using 1
    simp [k₂]
    ring
  · intro t
    convert! ((hasDerivAt_id' t).neg.exp.mul ((hasDerivAt_id' t).const_mul 2).sin).div_const 2 using 1
    simp [k₂,y₂]
    ring
  · apply Integrable.div_const
    exact (integrableOn_exp_neg_Ioi 0).mul_bdd (c := 1) (by fun_prop)
      (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact abs_sin_le_one _)
  · have h : Tendsto (fun t : ℝ => exp (-t)*(2*cos (2*t)+sin (2*t))) atTop (𝓝 0) := by
      apply squeeze_zero_norm' (a := fun t : ℝ => exp (-t)*3)
      · filter_upwards with t
        rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le,Real.norm_eq_abs]
        apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
        exact abs_le.mpr ⟨by linarith [neg_one_le_cos (2*t),neg_one_le_sin (2*t)],
          by linarith [cos_le_one (2*t),sin_le_one (2*t)]⟩
      · simpa using (decay (by norm_num : (-1:ℝ)<0)).mul_const 3
    unfold y₂; simpa using (tendsto_const_nhds (x := (1:ℝ)/5)).sub (h.div_const 10)

def First (x : ℝ → ℝ) := x 0 = 0 ∧ ∀ t ∈ Ici (0:ℝ),
    HasDerivWithinAt x (1-4*x t) (Ici 0) t

private lemma three :
    First y₃ ∧ ∀ x, First x → End x k₃ (1/4) := by
  have d (t : ℝ) : HasDerivAt y₃ (k₃ t) t := by
    convert! ((((hasDerivAt_id' t).const_mul (-4)).exp.const_sub 1).div_const 4) using 1
    simp [k₃]
  have q (t : ℝ) : k₃ t = 1-4*y₃ t := by unfold k₃ y₃; ring
  have e : Sol 5 4 1 y₃ k₃ ∧ ∀ x v, Sol 5 4 1 x v → End x k₃ (1/4) := by
    apply finish (by norm_num) (by norm_num) y₃ k₃ (by norm_num [y₃]) (by norm_num [k₃]) d
    · intro t
      convert! ((hasDerivAt_id' t).const_mul (-4)).exp using 1
      simp [y₃,k₃]
      ring
    · exact integrableOn_exp_mul_Ioi (by norm_num : (-4:ℝ)<0) 0
    · unfold y₃
      simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub
        (decay (by norm_num : (-4:ℝ)<0))).div_const 4
  refine ⟨⟨e.1.1,fun t _ => by rw [← q]; exact (d t).hasDerivWithinAt⟩,?_⟩
  intro x hx
  refine e.2 x (fun t => 1-4*x t) ⟨hx.1,by simp [hx.1],?_⟩
  intro t ht
  refine ⟨hx.2 t ht,?_⟩
  convert! ((hx.2 t ht).const_mul 4).const_sub 1 using 1
  ring

theorem certificate :
    (Sol 3 2 0 y₁ k₁ ∧ ∀ x v, Sol 3 2 0 x v → End x k₁ (1/2)) ∧
    (Sol 2 5 0 y₂ k₂ ∧ ∀ x v, Sol 2 5 0 x v → End x k₂ (1/5)) ∧
    (First y₃ ∧ ∀ x, First x → End x k₃ (1/4)) ∧
    ∀ z : ℂ, (z^2+3*z+2 = 0 ↔ z = -1 ∨ z = -2) ∧
      (z^2+2*z+5 = 0 ↔ z = -1+2*Complex.I ∨ z = -1-2*Complex.I) ∧
      (z+4 = 0 ↔ z = -4) ∧
      (z^2+3*z+2 = 0 ∨ z^2+2*z+5 = 0 ∨ z+4 = 0 → z.re < 0) := by
  refine ⟨one,two,three,?_⟩
  intro z
  rw [show z^2+3*z+2 = (z- -1)*(z- -2) by ring,
    show z^2+2*z+5 = (z-(-1+2*Complex.I))*(z-(-1-2*Complex.I)) by
      linear_combination 4*Complex.I_sq,
    mul_eq_zero,mul_eq_zero,sub_eq_zero,sub_eq_zero,sub_eq_zero,sub_eq_zero,
    show z+4 = 0 ↔ z = -4 from eq_neg_iff_add_eq_zero.symm]
  refine ⟨Iff.rfl,Iff.rfl,Iff.rfl,?_⟩
  rintro ((rfl|rfl)|(rfl|rfl)|rfl) <;> norm_num

end Arche.Lessons.Astra.ClaimsDevAnaLaplaceImpulseBalloonInAChurch2.Steady
