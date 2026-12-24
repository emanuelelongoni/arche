import Arche.Lessons.Degree.Degree
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! top.degree.hairy-ball.proof-by-degree. -/

noncomputable section
open Set Metric Filter Topology Module
open scoped RealInnerProductSpace ContDiff
namespace Arche.Lessons.Degree.HairyBallDegree

abbrev V (m : ℕ) := EuclideanSpace ℝ (Fin (m+1))

/-- A continuous field of tangent vectors without zeros. -/
def Field (m : ℕ) (v : sphere (0 : V m) 1 → V m) : Prop :=
  Continuous v ∧ ∀ x, ⟪v x, x.val⟫ = 0 ∧ v x ≠ 0

section Odd
variable {m : ℕ}

/-- The other index of a pair `(0,1), (2,3), …`. -/
def partner (hm : Odd m) (i : Fin (m+1)) : Fin (m+1) :=
  if h : Even i.val then ⟨i.val+1, by obtain ⟨k,hk⟩ := hm; obtain ⟨j,hj⟩ := h; omega⟩
  else ⟨i.val-1, by omega⟩

lemma partner_even (hm : Odd m) (i : Fin (m+1)) : Even (partner hm i).val ↔ ¬ Even i.val := by
  unfold partner
  split_ifs with h
  · simp [h, Nat.even_add_one]
  · simp only [h, not_false_eq_true, iff_true]
    obtain ⟨k,hk⟩ := Nat.not_even_iff_odd.mp h
    exact ⟨k, by omega⟩

lemma partner_partner (hm : Odd m) (i : Fin (m+1)) : partner hm (partner hm i) = i := by
  have p := partner_even hm i
  apply Fin.ext
  by_cases h : Even i.val
  · rw [partner, dite_eq_right (by simpa [h] using p)]
    simp [partner, h]
  · rw [partner, dite_eq_left (p.mpr h)]
    have : 0 < i.val := Nat.pos_of_ne_zero fun e => h (by simp [e])
    simp only [partner, h, ↓reduceDIte]
    omega

def sg (i : Fin (m+1)) : ℝ := if Even i.val then -1 else 1

/-- The field `(-x₂, x₁, -x₄, x₃, …)`. -/
def turn (hm : Odd m) (x : V m) : V m := WithLp.toLp 2 fun i => sg i * x (partner hm i)

/-- top.degree.hairy-ball.proof-by-degree, step 1. -/
theorem turn_field (hm : Odd m) : Field m (fun x => turn hm x.val) := by
  let σ : Equiv.Perm (Fin (m+1)) := ⟨partner hm, partner hm, partner_partner hm, partner_partner hm⟩
  refine ⟨?_, fun x => ⟨?_, ?_⟩⟩
  · unfold turn; fun_prop
  · have a : ⟪turn hm x.val, x.val⟫ = ∑ i, sg i * x.val (partner hm i) * x.val i := by
      simp [PiLp.inner_apply, turn, mul_comm]
    have b := Equiv.sum_comp σ fun i => sg i * x.val (partner hm i) * x.val i
    have c (i) : sg (partner hm i) = - sg i := by
      unfold sg
      have := partner_even hm i
      by_cases h : Even i.val <;> simp_all
    have d : ∑ i, sg (σ i) * x.val (partner hm (σ i)) * x.val (σ i) =
        - ∑ i, sg i * x.val (partner hm i) * x.val i := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      change sg (partner hm i) * x.val (partner hm (partner hm i)) * x.val (partner hm i) = _
      rw [c, partner_partner]; ring
    rw [a]; linarith
  · intro z
    have n : ‖x.val‖ = 1 := by simp
    have : x.val = 0 := by
      ext i
      have := congrArg (fun y : V m => y (partner hm i)) z
      simp only [turn, partner_partner, PiLp.zero_apply] at this
      refine (mul_eq_zero.mp this).resolve_left ?_
      unfold sg; split_ifs <;> norm_num
    rw [this, norm_zero] at n
    exact zero_ne_one n
end Odd

section Even
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A field of unit vectors on the sphere, continued to the space by `r v(x)` at the point `rx`. -/
lemma radial (v : sphere (0:E) 1 → E) (cv : Continuous v) (hv : ∀ x, ⟪v x, x.val⟫ = 0 ∧ v x ≠ 0) :
    ∃ w : E → E, Continuous w ∧ ∀ x, ⟪w x, x⟫ = 0 ∧ ‖w x‖ = ‖x‖ := by
  classical
  have mem (x : E) (h : x ≠ 0) : ‖x‖⁻¹ • x ∈ sphere (0:E) 1 := by
    simp [norm_smul, h]
  let w : E → E := fun x => if h : x ≠ 0 then
    ‖x‖ • (‖v ⟨_,mem x h⟩‖⁻¹ • v ⟨_,mem x h⟩) else 0
  have nw (x) : ‖w x‖ = ‖x‖ := by
    by_cases h : x ≠ 0
    · have := norm_ne_zero_iff.mpr (hv ⟨_,mem x h⟩).2
      simp only [w, h, ↓reduceDIte, norm_smul, norm_norm, norm_inv, ne_eq, not_false_eq_true]
      rw [inv_mul_cancel₀ this, mul_one]
    · simp only [ne_eq, not_not] at h
      simp [w,h]
  refine ⟨w, ?_, fun x => ⟨?_,nw x⟩⟩
  · rw [continuous_iff_continuousAt]
    intro x
    by_cases h : x ≠ 0
    · have o : IsOpen {x : E | x ≠ 0} := isOpen_ne
      refine ContinuousOn.continuousAt ?_ (o.mem_nhds h)
      rw [continuousOn_iff_continuous_domRestrict]
      have cn : Continuous fun y : {x : E | x ≠ 0} => (⟨_,mem y.1 y.2⟩ : sphere (0:E) 1) :=
        Continuous.subtype_mk ((continuous_subtypeVal.norm.inv₀
          fun y => norm_ne_zero_iff.mpr y.2).smul continuous_subtypeVal) _
      have c : Continuous fun y : {x : E | x ≠ 0} =>
          ‖y.1‖ • (‖v ⟨_,mem y.1 y.2⟩‖⁻¹ • v ⟨_,mem y.1 y.2⟩) :=
        continuous_subtypeVal.norm.smul (((cv.comp cn).norm.inv₀
          fun y => norm_ne_zero_iff.mpr (hv _).2).smul (cv.comp cn))
      exact c.congr fun y => by
        have : y.1 ≠ 0 := y.2
        simp only [domRestrict_apply, w, dite_eq_left this]
    · simp only [ne_eq, not_not] at h
      subst h
      have z : w 0 = 0 := by simp [w]
      rw [ContinuousAt, z, tendsto_zero_iff_norm_tendsto_zero]
      simpa only [nw] using (continuous_norm (E := E)).tendsto' 0 0 norm_zero
  · by_cases h : x ≠ 0
    · have := (hv ⟨_,mem x h⟩).1
      simp only [inner_smul_right] at this
      have t := (mul_eq_zero.mp this).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr h))
      simp only [w, h, ↓reduceDIte, ne_eq, not_false_eq_true, real_inner_smul_left, t, mul_zero]
    · simp only [ne_eq, not_not] at h
      simp [w,h]

/-- top.degree.hairy-ball.proof-by-degree, step 2. Walking along half circles deforms the
identity into the opposite map, whose degree is the parity of the dimension of the space. -/
theorem even_dim [FiniteDimensional ℝ E] (v : sphere (0:E) 1 → E) (cv : Continuous v)
    (hv : ∀ x, ⟪v x, x.val⟫ = 0 ∧ v x ≠ 0) : Even (finrank ℝ E) := by
  obtain ⟨w,cw,hw⟩ := radial v cv hv
  let H := fun z : ℝ × E => Real.cos (Real.pi * z.1) • z.2 + Real.sin (Real.pi * z.1) • w z.2
  have cH : Continuous H := by unfold H; fun_prop
  have nH (t x) : ‖H (t,x)‖ = ‖x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp only [H]
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, real_inner_comm, (hw x).1,
      norm_smul, norm_smul, (hw x).2, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs]
    linear_combination ‖x‖^2 * Real.sin_sq_add_cos_sq (Real.pi * t)
  obtain ⟨deg,hdeg⟩ := Degree.degree E
  obtain ⟨reg,one,hom,_,_⟩ := hdeg (ball 0 1) isOpen_ball isBounded_ball
  have fr {x : E} (hx : x ∈ frontier (ball (0:E) 1)) : ‖x‖ = 1 := by
    rw [frontier_ball _ one_ne_zero] at hx
    simpa using hx
  have eq := hom H (fun _ => 0) cH.continuousOn continuousOn_const (fun t _ x hx => by
    rw [← norm_ne_zero_iff, nH, fr hx]; exact one_ne_zero) 0 (by simp) 1 (by simp)
  simp only [H, mul_zero, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero, mul_one,
    Real.cos_pi, Real.sin_pi, neg_smul] at eq
  rw [one 0 (mem_ball_self one_pos)] at eq
  have dt (x : E) : (fderiv ℝ (fun x : E => -x) x).det = (-1) ^ finrank ℝ E := by
    rw [fderiv_fun_neg, fderiv_fun_id]
    have := LinearMap.det_smul (-1:ℝ) (LinearMap.id : E →ₗ[ℝ] E)
    rw [LinearMap.det_id, mul_one] at this
    rw [← this]
    simp [ContinuousLinearMap.det]
  have r := (reg (fun x => -x) (fun x => -x) 0 contDiff_neg (fun _ _ => rfl)
    (fun x hx e => by have := fr hx; rw [neg_eq_zero.mp e, norm_zero] at this; exact zero_ne_one this)
    (fun x _ _ => by rw [dt]; exact pow_ne_zero _ (by norm_num))).2
  have s : {x ∈ ball (0:E) 1 | -x = 0} = {0} := by
    ext x; simp only [neg_eq_zero, mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun h => h.2, fun h => ⟨by simp [h],h⟩⟩
  rw [s, finsum_mem_singleton, dt] at r
  rw [r] at eq
  by_contra n
  rw [(Nat.not_even_iff_odd.mp n).neg_one_pow] at eq
  simp at eq
end Even

/-- top.degree.hairy-ball.proof-by-degree. The sphere of dimension `m` has a continuous field of
tangent vectors without zeros exactly if `m` is odd. -/
theorem hairy_ball (m : ℕ) (_hm : 1 ≤ m) :
    (∃ v : sphere (0 : V m) 1 → V m, Continuous v ∧ ∀ x, ⟪v x, x.val⟫ = 0 ∧ v x ≠ 0) ↔ Odd m := by
  constructor
  · rintro ⟨v,cv,hv⟩
    have := even_dim v cv hv
    rw [finrank_euclideanSpace, Fintype.card_fin, Nat.even_add_one, Nat.not_even_iff_odd] at this
    exact this
  · exact fun h => ⟨_,turn_field h⟩

end Arche.Lessons.Degree.HairyBallDegree
