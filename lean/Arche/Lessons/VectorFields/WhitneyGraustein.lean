import Arche.Lessons.VectorFields.RotationSum

/-! Closed regular curves up to regular homotopy (`top.intersections.whitney-graustein.proof`). -/

open Set Complex Filter MeasureTheory intervalIntegral
open scoped Real Topology ComplexConjugate
noncomputable section
namespace Arche.Lessons.VectorFields.WhitneyGraustein
open Rotation RotationSum

/-- A closed regular curve with the period `1`. -/
def ClosedRegular (γ : ℝ → ℂ) : Prop :=
  ContDiff ℝ 1 γ ∧ Function.Periodic γ 1 ∧ ∀ t, deriv γ t ≠ 0

/-- A regular homotopy: a family of closed regular curves such that `γ_u(t)` and `γ_u'(t)` are
continuous in `(u,t)`. -/
def RegularHomotopy (γ₀ γ₁ : ℝ → ℂ) : Prop :=
  ∃ Γ : ℝ → ℝ → ℂ, (∀ u ∈ Icc (0:ℝ) 1, ClosedRegular (Γ u)) ∧ Γ 0 = γ₀ ∧ Γ 1 = γ₁ ∧
    ContinuousOn (fun p : ℝ × ℝ => Γ p.1 p.2) (Icc 0 1 ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × ℝ => deriv (Γ p.1) p.2) (Icc 0 1 ×ˢ univ)

lemma ClosedRegular.hasDeriv {γ : ℝ → ℂ} (h : ClosedRegular γ) (t : ℝ) :
    HasDerivAt γ (deriv γ t) t := (h.1.differentiable (by norm_num) t).hasDerivAt

lemma ClosedRegular.cont {γ : ℝ → ℂ} (h : ClosedRegular γ) : Continuous (deriv γ) :=
  h.1.continuous_deriv (by norm_num)

lemma deriv_periodic {γ : ℝ → ℂ} (h : ClosedRegular γ) : Function.Periodic (deriv γ) 1 := by
  intro t
  rw [← deriv_comp_add_const, show (fun x => γ (x + 1)) = γ from funext h.2.1]

lemma regular_mk {γ γ' : ℝ → ℂ} (d : ∀ t, HasDerivAt γ (γ' t) t) (c : Continuous γ')
    (per : Function.Periodic γ 1) (nz : ∀ t, γ' t ≠ 0) : ClosedRegular γ := by
  have e : deriv γ = γ' := funext fun t => (d t).deriv
  exact ⟨contDiff_one_iff_deriv.mpr ⟨fun t => (d t).differentiableAt, e ▸ c⟩, per, e ▸ nz⟩

/-- A family with a jointly continuous derivative without zeros is a regular homotopy. -/
lemma homotopy_mk {Γ Γ' : ℝ → ℝ → ℂ} (d : ∀ u ∈ Icc (0:ℝ) 1, ∀ t, HasDerivAt (Γ u) (Γ' u t) t)
    (per : ∀ u ∈ Icc (0:ℝ) 1, Function.Periodic (Γ u) 1)
    (nz : ∀ u ∈ Icc (0:ℝ) 1, ∀ t, Γ' u t ≠ 0)
    (c : Continuous fun p : ℝ × ℝ => Γ p.1 p.2) (c' : Continuous fun p : ℝ × ℝ => Γ' p.1 p.2) :
    RegularHomotopy (Γ 0) (Γ 1) :=
  ⟨Γ, fun u hu => regular_mk (d u hu) (c'.comp (f := fun t => (u, t)) (by fun_prop)) (per u hu)
    (nz u hu), rfl, rfl, c.continuousOn, c'.continuousOn.congr fun p hp => (d p.1 hp.1 p.2).deriv⟩

lemma clip_mem (t : ℝ) : clip t ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma RegularHomotopy.symm {γ₀ γ₁ : ℝ → ℂ} : RegularHomotopy γ₀ γ₁ → RegularHomotopy γ₁ γ₀ := by
  rintro ⟨Γ, h, rfl, rfl, c, c'⟩
  have m {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : 1 - u ∈ Icc (0:ℝ) 1 :=
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  exact ⟨fun u => Γ (1 - u), fun u hu => h _ (m hu), by simp, by simp,
    c.comp (f := fun p : ℝ × ℝ => (1 - p.1, p.2)) (by fun_prop) (fun p hp => ⟨m hp.1, trivial⟩),
    c'.comp (f := fun p : ℝ × ℝ => (1 - p.1, p.2)) (by fun_prop) (fun p hp => ⟨m hp.1, trivial⟩)⟩

/-- Regular homotopies can be run through one after the other. -/
lemma RegularHomotopy.trans {γ₀ γ₁ γ₂ : ℝ → ℂ} :
    RegularHomotopy γ₀ γ₁ → RegularHomotopy γ₁ γ₂ → RegularHomotopy γ₀ γ₂ := by
  rintro ⟨A, hA, rfl, rfl, cA, cA'⟩ ⟨B, hB, eB, rfl, cB, cB'⟩
  have two (u : ℝ) : clip (2 * u) = 1 ∨ clip (2 * u - 1) = 0 := by
    rcases le_total (1 / 2) u with h | h
    · exact .inl (clip_high (by linarith))
    · exact .inr (clip_low (by linarith))
  let Γ (u t : ℝ) := A (clip (2 * u)) t + B (clip (2 * u - 1)) t - A 1 t
  let Γ' (u t : ℝ) := deriv (A (clip (2 * u))) t + deriv (B (clip (2 * u - 1))) t - deriv (A 1) t
  have o : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have H := homotopy_mk (Γ := Γ) (Γ' := Γ')
    (fun u _ t => (((hA _ (clip_mem _)).hasDeriv t).add ((hB _ (clip_mem _)).hasDeriv t)).sub
      ((hA 1 o).hasDeriv t))
    (fun u _ t => by simp only [Γ, (hA _ (clip_mem _)).2.1 t, (hB _ (clip_mem _)).2.1 t,
      (hA 1 o).2.1 t])
    (fun u _ t => by
      rcases two u with h | h
      · simpa [Γ', h] using (hB _ (clip_mem _)).2.2 t
      · simpa [Γ', h, eB] using (hA _ (clip_mem _)).2.2 t)
    (((cA.comp_continuous (f := fun p : ℝ × ℝ => (clip (2 * p.1), p.2)) (by fun_prop)
      (fun p => ⟨clip_mem _, trivial⟩)).add
      (cB.comp_continuous (f := fun p : ℝ × ℝ => (clip (2 * p.1 - 1), p.2)) (by fun_prop)
      (fun p => ⟨clip_mem _, trivial⟩))).sub ((hA 1 o).1.continuous.comp continuous_snd))
    (((cA'.comp_continuous (f := fun p : ℝ × ℝ => (clip (2 * p.1), p.2)) (by fun_prop)
      (fun p => ⟨clip_mem _, trivial⟩)).add
      (cB'.comp_continuous (f := fun p : ℝ × ℝ => (clip (2 * p.1 - 1), p.2)) (by fun_prop)
      (fun p => ⟨clip_mem _, trivial⟩))).sub ((hA 1 o).cont.comp continuous_snd))
  have e0 : Γ 0 = A 0 := by
    funext t; simp [Γ, clip_low (t := 0) le_rfl, clip_low (t := -1) (by norm_num), eB]
  have e1 : Γ 1 = B 1 := by
    funext t
    simp [Γ, clip_high (t := 2) (by norm_num), show (2:ℝ) - 1 = 1 by norm_num,
      clip_high (t := 1) le_rfl]
  rwa [e0, e1] at H

/-- *Step 1.* Regularly homotopic curves have the same rotation index. -/
lemma same_index {γ₀ γ₁ : ℝ → ℂ} :
    RegularHomotopy γ₀ γ₁ → rot (deriv γ₀) 0 1 = rot (deriv γ₁) 0 1 := by
  rintro ⟨Γ, h, rfl, rfl, _, c'⟩
  exact rot_homotopy (H := fun p : ℝ × ℝ => deriv (Γ p.1) p.2) zero_le_one
    (c'.mono (prod_mono Subset.rfl (subset_univ _))) (fun p hp => (h p.1 hp.1).2.2 p.2)
    (fun u hu => by simpa using (deriv_periodic (h u hu) 0).symm)

/-- A curve with the speed `1`, given by the angle `θ` of its tangent. -/
structure Angled (η : ℝ → ℂ) (θ : ℝ → ℝ) : Prop where
  cont : Continuous θ
  der : ∀ t, HasDerivAt η (exp (θ t * I)) t
  per : Function.Periodic η 1

namespace Angled
variable {η : ℝ → ℂ} {θ : ℝ → ℝ}

lemma regular (h : Angled η θ) : ClosedRegular η :=
  regular_mk h.der (by have := h.cont; fun_prop) h.per fun _ => Complex.exp_ne_zero _

lemma deriv_eq (h : Angled η θ) : deriv η = fun t => exp (θ t * I) :=
  funext fun t => (h.der t).deriv

/-- The angle grows by `2πm` in one period, where `m` is the rotation index. -/
lemma turn (h : Angled η θ) (t : ℝ) : θ (t + 1) = θ t + 2 * π * rot (deriv η) 0 1 := by
  have c := h.cont
  have k : θ (t + 1) - θ t = θ (0 + 1) - θ 0 :=
    constantTurns (f := fun t => θ (t + 1) - θ t) isPreconnected_univ (by fun_prop) (fun t _ => by
      have := deriv_periodic h.regular t
      rw [h.deriv_eq] at this
      exact expEq this) (mem_univ _) (mem_univ _)
  rw [h.deriv_eq, rot_eq (θ := θ) zero_le_one (fun _ _ => Complex.exp_ne_zero _)
    ⟨c.continuousOn, fun t _ => by rw [Complex.norm_exp_ofReal_mul_I]; simp⟩]
  field_simp
  rw [zero_add] at k
  linarith

end Angled

lemma homotopy_refl {γ : ℝ → ℂ} (h : ClosedRegular γ) : RegularHomotopy γ γ :=
  ⟨fun _ => γ, fun _ _ => h, rfl, rfl, (h.1.continuous.comp continuous_snd).continuousOn,
    (h.cont.comp continuous_snd).continuousOn⟩

/-- *Step 2.* The change of size that makes the length `1`. -/
lemma unit_length {γ : ℝ → ℂ} (h : ClosedRegular γ) : ∃ η, ClosedRegular η ∧ RegularHomotopy γ η ∧
    ∫ t in (0:ℝ)..1, ‖deriv η t‖ = 1 := by
  have cn : Continuous fun t => ‖deriv γ t‖ := h.cont.norm
  let l := ∫ t in (0:ℝ)..1, ‖deriv γ t‖
  have hl : 0 < l := integral_pos zero_lt_one cn.continuousOn (fun t _ => norm_nonneg _)
    ⟨0, ⟨le_rfl, zero_le_one⟩, norm_pos_iff.mpr (h.2.2 0)⟩
  have pos {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : 0 < (1 - u) + u * l⁻¹ := by
    rcases hu.1.eq_or_lt with e | e
    · rw [← e]; norm_num
    · have := mul_pos e (inv_pos.mpr hl); linarith [hu.2]
  have H := homotopy_mk (Γ := fun u t => (((1 - u) + u * l⁻¹ : ℝ) : ℂ) * γ t)
    (Γ' := fun u t => (((1 - u) + u * l⁻¹ : ℝ) : ℂ) * deriv γ t)
    (fun u _ t => (h.hasDeriv t).const_mul _) (fun u _ t => by simp only [h.2.1 t])
    (fun u hu t => mul_ne_zero (ofReal_ne_zero.mpr (pos hu).ne') (h.2.2 t))
    (Continuous.mul (by fun_prop) (h.1.continuous.comp continuous_snd))
    (Continuous.mul (by fun_prop) (h.cont.comp continuous_snd))
  have d (t : ℝ) := (h.hasDeriv t).const_mul ((l⁻¹ : ℝ) : ℂ)
  have nl : ((l⁻¹ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (inv_ne_zero hl.ne')
  refine ⟨fun t => ((l⁻¹ : ℝ) : ℂ) * γ t, regular_mk d (continuous_const.mul h.cont)
    (fun t => by simp only [h.2.1 t]) (fun t => mul_ne_zero nl (h.2.2 t)), ?_, ?_⟩
  · simpa using H
  · simp only [(d _).deriv, norm_mul, norm_real, intervalIntegral.integral_const_mul]
    rw [Real.norm_of_nonneg (inv_pos.mpr hl).le]
    exact inv_mul_cancel₀ hl.ne'

/-- *Step 2.* The parameter is changed to the length of the arc. -/
lemma unit_speed {γ : ℝ → ℂ} (h : ClosedRegular γ) (len : ∫ t in (0:ℝ)..1, ‖deriv γ t‖ = 1) :
    ∃ η θ, Angled η θ ∧ RegularHomotopy γ η := by
  have cn : Continuous fun t => ‖deriv γ t‖ := h.cont.norm
  have pn (t : ℝ) : 0 < ‖deriv γ t‖ := norm_pos_iff.mpr (h.2.2 t)
  have int (a b : ℝ) : IntervalIntegrable (fun t => ‖deriv γ t‖) volume a b := cn.intervalIntegrable a b
  let σ (t : ℝ) := ∫ x in (0:ℝ)..t, ‖deriv γ x‖
  have dσ (t : ℝ) : HasDerivAt σ ‖deriv γ t‖ t := integral_hasDerivAt_right (int 0 t)
    (cn.stronglyMeasurableAtFilter _ _) cn.continuousAt
  have cσ : Continuous σ := continuous_iff_continuousAt.mpr fun t => (dσ t).continuousAt
  have mono : StrictMono σ := strictMono_of_deriv_pos fun t => by rw [(dσ t).deriv]; exact pn t
  have σ1 (t : ℝ) : σ (t + 1) = σ t + 1 := by
    have p : Function.Periodic (fun t => ‖deriv γ t‖) 1 := fun t => by
      simp only [deriv_periodic h t]
    have := p.intervalIntegral_add_eq t 0
    simp only [σ]
    rw [← integral_add_adjacent_intervals (int 0 t) (int t (t + 1)), this, zero_add, len]
  have σn (n : ℤ) : σ n = n := by
    induction n with
    | zero => simp [σ]
    | succ k ih => push_cast at ih ⊢; rw [σ1, ih]
    | pred k ih =>
      have := σ1 (-k - 1)
      push_cast at ih ⊢
      rw [sub_add_cancel, ih] at this
      linarith
  have surj : Function.Surjective σ := fun y => by
    have := intermediate_value_Icc (show (⌊y⌋ : ℝ) ≤ (⌊y⌋ + 1 : ℤ) by push_cast; linarith)
      cσ.continuousOn
    rw [σn, σn] at this
    obtain ⟨x, _, hx⟩ := this ⟨Int.floor_le y, by push_cast; exact (Int.lt_floor_add_one y).le⟩
    exact ⟨x, hx⟩
  let e := mono.orderIsoOfSurjective σ surj
  let τ : ℝ → ℝ := e.symm
  have στ (y : ℝ) : σ (τ y) = y := e.apply_symm_apply y
  have cτ : Continuous τ := e.symm.continuous
  have dτ (y : ℝ) : HasDerivAt τ ‖deriv γ (τ y)‖⁻¹ y :=
    HasDerivAt.of_local_left_inverse cτ.continuousAt (dσ (τ y)) (pn _).ne' (Eventually.of_forall στ)
  have τ1 (y : ℝ) : τ (y + 1) = τ y + 1 := mono.injective (by rw [στ, σ1, στ])
  have cτ' : Continuous fun y => ‖deriv γ (τ y)‖⁻¹ := (cn.comp cτ).inv₀ fun y => (pn _).ne'
  have H := homotopy_mk (Γ := fun u t => γ ((1 - u) * t + u * τ t))
    (Γ' := fun u t => ((1 - u) * 1 + u * ‖deriv γ (τ t)‖⁻¹) • deriv γ ((1 - u) * t + u * τ t))
    (fun u _ t => HasDerivAt.scomp t (h.hasDeriv _)
      (((hasDerivAt_id t).const_mul (1 - u)).add ((dτ t).const_mul u)))
    (fun u _ t => by
      simp only [τ1]
      rw [← h.2.1 ((1 - u) * t + u * τ t)]; congr 1; ring)
    (fun u hu t => smul_ne_zero (ne_of_gt (by
      have k := inv_pos.mpr (pn (τ t))
      rcases hu.1.eq_or_lt with e | e
      · rw [← e]; norm_num
      · have := mul_pos e k; linarith [hu.2])) (h.2.2 _))
    (h.1.continuous.comp (by fun_prop))
    (Continuous.smul (Continuous.add (f := fun p : ℝ × ℝ => (1 - p.1) * 1) (by fun_prop) (continuous_fst.mul (cτ'.comp continuous_snd)))
      (h.cont.comp (by fun_prop)))
  simp only [sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add] at H
  have dη (t : ℝ) : HasDerivAt (fun t => γ (τ t)) (‖deriv γ (τ t)‖⁻¹ • deriv γ (τ t)) t :=
    HasDerivAt.scomp t (h.hasDeriv _) (dτ t)
  have unit (t : ℝ) : ‖‖deriv γ (τ t)‖⁻¹ • deriv γ (τ t)‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (pn _).ne']
  obtain ⟨θ, cθ, hθ⟩ := lineAngle (c := fun t => ‖deriv γ (τ t)‖⁻¹ • deriv γ (τ t))
    (cτ'.smul (h.cont.comp cτ)) (fun t => norm_pos_iff.mp (by rw [unit]; exact one_pos))
  refine ⟨fun t => γ (τ t), θ, ⟨cθ, fun t => ?_, fun t => by simp only [τ1, h.2.1 (τ t)]⟩, H⟩
  have := hθ t
  rw [unit, ofReal_one, one_mul] at this
  rw [← this]; exact dη t

/-- *Step 2.* The normal form: `γ(0) = 0`, speed `1`, the angle begins at `0`, and it is never
positive if the rotation index is `0`. -/
lemma normal_form {γ : ℝ → ℂ} (h : ClosedRegular γ) : ∃ η θ, Angled η θ ∧ RegularHomotopy γ η ∧
    η 0 = 0 ∧ θ 0 = 0 ∧ (rot (deriv γ) 0 1 = 0 → ∀ t, θ t ≤ 0) := by
  obtain ⟨γ₁, h₁, H₁, len⟩ := unit_length h
  obtain ⟨γ₂, θ, A, H₂⟩ := unit_speed h₁ len
  have H := H₁.trans H₂
  have c := A.cont
  -- the new starting point
  obtain ⟨t₀, ht⟩ : ∃ t₀, rot (deriv γ) 0 1 = 0 → ∀ t, θ t ≤ θ t₀ := by
    by_cases zero : rot (deriv γ) 0 1 = 0
    · have per : Function.Periodic θ 1 := fun t => by
        rw [A.turn, ← same_index H, zero]; ring
      obtain ⟨t₀, _, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
        c.continuousOn
      refine ⟨t₀, fun _ t => ?_⟩
      obtain ⟨y, hy, e⟩ := per.exists_mem_Ico₀ one_pos t
      rw [e]; exact hm (Ico_subset_Icc_self hy)
    · exact ⟨0, fun k => absurd k zero⟩
  have cγ : Continuous γ₂ := A.regular.1.continuous
  have H₃ := homotopy_mk (Γ := fun u t => γ₂ (t + u * t₀)) (Γ' := fun u t => exp (θ (t + u * t₀) * I))
    (fun u _ t => HasDerivAt.comp_add_const t _ (A.der _))
    (fun u _ t => by simp only [add_right_comm t 1, A.per (t + u * t₀)])
    (fun _ _ _ => Complex.exp_ne_zero _) (by fun_prop) (by fun_prop)
  let w : ℂ := exp ((-θ t₀ : ℝ) * I)
  have H₄ := homotopy_mk
    (Γ := fun u t => exp ((-(u * θ t₀) : ℝ) * I) * (γ₂ (t + t₀) - u * γ₂ t₀))
    (Γ' := fun u t => exp ((-(u * θ t₀) : ℝ) * I) * exp (θ (t + t₀) * I))
    (fun u _ t => ((HasDerivAt.comp_add_const t _ (A.der _)).sub_const _).const_mul _)
    (fun u _ t => by simp only [add_right_comm t 1, A.per (t + t₀)])
    (fun _ _ _ => mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)) (by fun_prop)
    (by fun_prop)
  simp only [zero_mul, add_zero, one_mul, neg_zero, ofReal_zero, Complex.exp_zero, sub_zero,
    ofReal_one] at H₃ H₄
  refine ⟨_, fun t => θ (t + t₀) - θ t₀, ⟨by fun_prop, fun t => ?_, fun t => ?_⟩,
    H.trans (H₃.trans H₄), by simp, by simp, fun k t => sub_nonpos.mpr (ht k _)⟩
  · have := ((HasDerivAt.comp_add_const t t₀ (A.der _)).sub_const (γ₂ t₀)).const_mul
      (exp ((-θ t₀ : ℝ) * I))
    convert this using 1
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  · simp only [add_right_comm t 1, A.per (t + t₀)]

/-- The mean value of a continuous unit vector that is not constant is shorter than `1`. -/
lemma mean_lt {θ : ℝ → ℝ} (c : Continuous θ) (nc : ∃ t ∈ Icc (0:ℝ) 1, θ t ≠ θ 0) :
    ‖∫ t in (0:ℝ)..1, exp (θ t * I)‖ < 1 := by
  set z := ∫ t in (0:ℝ)..1, exp (θ t * I) with hz
  have ce : Continuous fun t => exp (θ t * I) := by fun_prop
  rcases eq_or_ne z 0 with e | ne
  · rw [e]; simp
  let w : ℂ := conj z / ‖z‖
  have nw : ‖w‖ = 1 := by simp [w, ne]
  have wz : w * z = ‖z‖ := by
    have : (‖z‖ : ℂ) ≠ 0 := by simpa using ne
    simp only [w]
    rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; field_simp
  have cf : Continuous fun t => 1 - (w * exp (θ t * I)).re := by fun_prop
  have le (t : ℝ) : (w * exp (θ t * I)).re ≤ 1 := by
    have := Complex.re_le_norm (w * exp (θ t * I))
    rwa [norm_mul, nw, Complex.norm_exp_ofReal_mul_I, mul_one] at this
  have total : ∫ t in (0:ℝ)..1, (1 - (w * exp (θ t * I)).re) = 1 - ‖z‖ := by
    have cg : Continuous fun t => w * exp (θ t * I) := by fun_prop
    have re : ∫ t in (0:ℝ)..1, (w * exp (θ t * I)).re = (∫ t in (0:ℝ)..1, w * exp (θ t * I)).re :=
      Complex.reCLM.intervalIntegral_comp_comm (cg.intervalIntegrable 0 1)
    have cr : Continuous fun t => (w * exp (θ t * I)).re := Complex.continuous_re.comp cg
    rw [intervalIntegral.integral_sub (by simp) (cr.intervalIntegrable 0 1), re,
      intervalIntegral.integral_const_mul, ← hz, wz]
    simp
  suffices h : ∃ t ∈ Icc (0:ℝ) 1, 0 < 1 - (w * exp (θ t * I)).re by
    have := integral_pos zero_lt_one cf.continuousOn (fun t _ => sub_nonneg.mpr (le t)) h
    rw [total] at this; linarith
  by_contra! all
  -- the unit vector would be constant, hence also its angle
  have one (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : w * exp (θ t * I) = 1 := by
    have re : (w * exp (θ t * I)).re = 1 := le_antisymm (le t) (by linarith [all t ht])
    have n : ‖w * exp (θ t * I)‖ = 1 := by rw [norm_mul, nw, Complex.norm_exp_ofReal_mul_I, mul_one]
    have := Complex.sq_norm (w * exp (θ t * I))
    rw [Complex.normSq_apply, n, re] at this
    exact Complex.ext re (by simpa using this)
  obtain ⟨t, ht, ne'⟩ := nc
  have z0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have := constantTurns (f := fun t => θ t - θ 0) isPreconnected_Icc (by fun_prop) (fun t ht =>
    expEq (mul_left_cancel₀ (norm_pos_iff.mp (by rw [nw]; exact one_pos))
      ((one t ht).trans (one 0 z0).symm))) ht z0
  exact ne' (by simpa [sub_eq_zero] using this)

/-- *Step 3.* Two curves in normal form with the same rotation index are regularly homotopic. -/
lemma mix {η₀ η₁ : ℝ → ℂ} {θ₀ θ₁ : ℝ → ℝ} (A₀ : Angled η₀ θ₀) (A₁ : Angled η₁ θ₁)
    (z₀ : η₀ 0 = 0) (z₁ : η₁ 0 = 0) (a₀ : θ₀ 0 = 0) (a₁ : θ₁ 0 = 0) {m : ℤ}
    (m₀ : rot (deriv η₀) 0 1 = m) (m₁ : rot (deriv η₁) 0 1 = m)
    (n₀ : m = 0 → ∀ t, θ₀ t ≤ 0) (n₁ : m = 0 → ∀ t, θ₁ t ≤ 0) : RegularHomotopy η₀ η₁ := by
  have c₀ := A₀.cont
  have c₁ := A₁.cont
  let θ (u t : ℝ) := (1 - u) * θ₀ t + u * θ₁ t
  have cθ : Continuous fun p : ℝ × ℝ => θ p.1 p.2 := by unfold θ; fun_prop
  let f (u t : ℝ) := exp (θ u t * I)
  have cf : Continuous fun p : ℝ × ℝ => f p.1 p.2 := by unfold f; fun_prop
  let k (u : ℝ) := ∫ t in (0:ℝ)..1, f u t
  have ck : Continuous k := by
    unfold k
    exact continuous_parametric_intervalIntegral_of_continuous cf continuous_const
  have turn (u t : ℝ) : θ u (t + 1) = θ u t + 2 * π * m := by
    simp only [θ]; rw [A₀.turn, A₁.turn, m₀, m₁]; ring
  have pf (u : ℝ) : Function.Periodic (f u) 1 := fun t => by
    simp only [f, turn]
    push_cast
    rw [add_mul, Complex.exp_add, show 2 * (π : ℂ) * m * I = m * (2 * π * I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have cfu (u : ℝ) : Continuous (f u) := cf.comp (f := fun t => (u, t)) (by fun_prop)
  have ig (u a b : ℝ) : IntervalIntegrable (fun x => f u x - k u) volume a b :=
    ((cfu u).sub continuous_const).intervalIntegrable a b
  -- a closed curve is not straight
  have bent {η : ℝ → ℂ} {θ : ℝ → ℝ} (A : Angled η θ) (a : θ 0 = 0) :
      ∃ t ∈ Icc (0:ℝ) 1, θ t ≠ θ 0 := by
    by_contra! all
    have := integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun x _ => A.der x)
      ((by have := A.cont; fun_prop : Continuous fun t => exp (θ t * I)).intervalIntegrable 0 1)
    rw [integral_congr (g := fun _ => (1:ℂ)) (fun t ht => by
      rw [uIcc_of_le zero_le_one] at ht
      simp [all t ht, a])] at this
    have p := A.per 0
    rw [zero_add] at p
    simp [p] at this
  have notConst {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : ∃ t ∈ Icc (0:ℝ) 1, θ u t ≠ θ u 0 := by
    by_cases hm : m = 0
    · rcases hu.2.eq_or_lt with rfl | lt
      · obtain ⟨t, ht, h⟩ := bent A₁ a₁
        exact ⟨t, ht, by simpa [θ] using h⟩
      · obtain ⟨t, ht, h⟩ := bent A₀ a₀
        refine ⟨t, ht, ne_of_lt ?_⟩
        have neg : θ₀ t < 0 := lt_of_le_of_ne (n₀ hm t) (a₀ ▸ h)
        have h1 := mul_neg_of_pos_of_neg (sub_pos.mpr lt) neg
        have h2 := mul_nonpos_of_nonneg_of_nonpos hu.1 (n₁ hm t)
        simp only [θ, a₀, a₁]; linarith
    · refine ⟨1, ⟨zero_le_one, le_rfl⟩, fun e => ?_⟩
      have := turn u 0
      rw [zero_add, e] at this
      have h : 2 * π * (m : ℝ) = 0 := by linarith
      have : (2 * π) ≠ 0 := by positivity
      simp [hm] at h
  have H := homotopy_mk (Γ := fun u t => ∫ x in (0:ℝ)..t, (f u x - k u)) (Γ' := fun u t => f u t - k u)
    (fun u _ t => integral_hasDerivAt_right (ig u 0 t)
      (((cfu u).sub continuous_const).stronglyMeasurableAtFilter _ _)
      ((cfu u).sub continuous_const).continuousAt)
    (fun u _ t => by
      have p : Function.Periodic (fun x => f u x - k u) 1 := fun x => by simp only [pf u x]
      have z : ∫ x in (0:ℝ)..1, (f u x - k u) = 0 := by
        rw [intervalIntegral.integral_sub ((cfu u).intervalIntegrable 0 1) (by simp)]
        simp [k]
      have e := p.intervalIntegral_add_eq t 0
      rw [zero_add, z] at e
      simp only
      rw [← integral_add_adjacent_intervals (ig u 0 t) (ig u t (t + 1)), e, add_zero])
    (fun u hu t e => by
      have lt : ‖k u‖ < 1 := mean_lt (cθ.comp (f := fun t => (u, t)) (by fun_prop)) (notConst hu)
      rw [← sub_eq_zero.mp e] at lt
      simp only [f, Complex.norm_exp_ofReal_mul_I] at lt
      exact lt_irrefl _ lt)
    (continuous_parametric_intervalIntegral_of_continuous
      (f := fun (p : ℝ × ℝ) x => f p.1 x - k p.1) (s := fun p : ℝ × ℝ => p.2)
      ((cf.comp (f := fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.2)) (by fun_prop)).sub
        (ck.comp (f := fun q : (ℝ × ℝ) × ℝ => q.1.1) (by fun_prop))) continuous_snd)
    (cf.sub (ck.comp continuous_fst))
  -- the given curves for `u = 0` and `u = 1`
  have ends {η : ℝ → ℂ} {θ' : ℝ → ℝ} (A : Angled η θ') (z : η 0 = 0) {u : ℝ} (e : θ u = θ') :
      (fun t => ∫ x in (0:ℝ)..t, (f u x - k u)) = η := by
    have ef : f u = fun t => exp (θ' t * I) := by funext t; simp only [f, e]
    have i (t : ℝ) : ∫ x in (0:ℝ)..t, f u x = η t := by
      rw [ef, integral_eq_sub_of_hasDerivAt (fun x _ => A.der x) (ef ▸ (cfu u).intervalIntegrable 0 t),
        z, sub_zero]
    have k0 : k u = 0 := by
      have p := A.per 0
      rw [zero_add, z] at p
      exact (i 1).trans p
    funext t
    simp only [k0, sub_zero, i]
  rwa [ends A₀ z₀ (by funext t; simp [θ]), ends A₁ z₁ (by funext t; simp [θ])] at H

/-- *Step 4.* The circle run through `m` times. -/
lemma circle_index {m : ℤ} (hm : m ≠ 0) : ClosedRegular (fun t => exp (2 * π * I * m * t)) ∧
    rot (deriv fun t : ℝ => exp (2 * π * I * m * t)) 0 1 = m := by
  have nz : 2 * (π : ℂ) * I * m ≠ 0 :=
    mul_ne_zero Complex.two_pi_I_ne_zero (by exact_mod_cast hm)
  have d (t : ℝ) : HasDerivAt (fun t : ℝ => exp (2 * π * I * m * t))
      (2 * π * I * m * exp ((2 * π * m * t : ℝ) * I)) t := by
    have h := ((hasDerivAt_id (t : ℂ)).const_mul (2 * π * I * m)).cexp.comp_ofReal
    refine h.congr_deriv ?_
    rw [id, mul_one, mul_comm, show 2 * (π : ℂ) * I * m * t = ((2 * π * m * t : ℝ) : ℂ) * I by
      push_cast; ring]
  refine ⟨regular_mk d (by fun_prop) (fun t => ?_) (fun t => mul_ne_zero nz (Complex.exp_ne_zero _)), ?_⟩
  · push_cast
    rw [mul_add, mul_one, Complex.exp_add, show 2 * (π : ℂ) * I * m = m * (2 * π * I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · rw [funext fun t => (d t).deriv, rot_const_mul zero_le_one nz (by fun_prop)
      (fun _ _ => Complex.exp_ne_zero _), rot_exp zero_le_one]
    field_simp; ring

/-- The figure eight. -/
def eight (t : ℝ) : ℂ := Real.sin (2 * π * t) + Real.sin (4 * π * t) * I

/-- *Step 4.* The figure eight has the rotation index `0`: its derivative runs forwards and
backwards along the same path. -/
lemma eight_index : ClosedRegular eight ∧ rot (deriv eight) 0 1 = 0 := by
  let e' (t : ℝ) : ℂ := (Real.cos (2 * π * t) * (2 * π) : ℝ) +
    (Real.cos (4 * π * t) * (4 * π) : ℝ) * I
  have d (t : ℝ) : HasDerivAt eight (e' t) t := by
    have h1 := ((hasDerivAt_id t).const_mul (2 * π)).sin.ofReal_comp
    have h2 := (((hasDerivAt_id t).const_mul (4 * π)).sin.ofReal_comp).mul_const I
    refine (h1.add h2).congr_deriv ?_
    simp only [e', id, mul_one]
  have ce : Continuous e' := by unfold e'; fun_prop
  have dbl (t : ℝ) : Real.cos (4 * π * t) = 2 * Real.cos (2 * π * t) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; congr 1; ring
  have nz (t : ℝ) : e' t ≠ 0 := fun h => by
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    simp only [e', add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero,
      mul_one, zero_add, add_zero, sub_self, zero_re, zero_im] at hr hi
    have p : π ≠ 0 := Real.pi_ne_zero
    have hr : Real.cos (2 * π * t) = 0 := by simpa [p] using hr
    have hi : Real.cos (4 * π * t) = 0 := by simpa [p] using hi
    rw [dbl, hr] at hi; norm_num at hi
  have per (n : ℕ) (t : ℝ) : 2 * n * π * (t + 1) = 2 * n * π * t + n * (2 * π) := by ring
  refine ⟨regular_mk d ce (fun t => ?_) nz, ?_⟩
  · have h1 := per 1 t
    have h2 := per 2 t
    norm_num at h1 h2
    unfold eight
    rw [h1, h2, Real.sin_add_two_pi]
    have := Real.sin_add_nat_mul_two_pi (4 * π * t) 2
    norm_num at this
    rw [this]
  · rw [funext fun t => (d t).deriv]
    have back := rot_reverse (c := e') (φ := fun t => 1 - t) zero_le_one zero_le_one ce.continuousOn
      (fun t _ => nz t) (by fun_prop) (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      (by ring) (by ring)
    have same : rot (fun t => e' (1 - t)) 0 1 = rot e' 0 1 := rot_congr fun t _ => by
      have : Real.cos (2 * π * (1 - t)) = Real.cos (2 * π * t) := by
        rw [mul_sub, mul_one, Real.cos_two_pi_sub]
      simp only [e', dbl, this]
    linarith

/-- top.intersections.whitney-graustein.proof. Two closed regular curves are regularly homotopic if
and only if they have the same rotation index, which is an integer; for each integer `m` there is a
curve with this index, the circle run through `m` times or, for `m = 0`, a figure eight. -/
theorem whitneyGraustein :
    (∀ γ₀ γ₁, ClosedRegular γ₀ → ClosedRegular γ₁ →
      (RegularHomotopy γ₀ γ₁ ↔ rot (deriv γ₀) 0 1 = rot (deriv γ₁) 0 1)) ∧
    (∀ m : ℤ, ∃ γ, ClosedRegular γ ∧ rot (deriv γ) 0 1 = m) ∧
    (∀ m : ℤ, m ≠ 0 → ClosedRegular (fun t => exp (2 * π * I * m * t)) ∧
      rot (deriv fun t : ℝ => exp (2 * π * I * m * t)) 0 1 = m) ∧
    ClosedRegular eight ∧ rot (deriv eight) 0 1 = 0 := by
  refine ⟨fun γ₀ γ₁ h₀ h₁ => ⟨same_index, fun eq => ?_⟩, fun m => ?_, fun m hm => circle_index hm,
    eight_index⟩
  · obtain ⟨η₀, θ₀, A₀, H₀, z₀, a₀, n₀⟩ := normal_form h₀
    obtain ⟨η₁, θ₁, A₁, H₁, z₁, a₁, n₁⟩ := normal_form h₁
    obtain ⟨m, hm⟩ := rot_int zero_le_one h₀.cont.continuousOn (fun t _ => h₀.2.2 t)
      (by simpa using (deriv_periodic h₀ 0).symm)
    exact H₀.trans ((mix A₀ A₁ z₀ z₁ a₀ a₁ ((same_index H₀).symm.trans hm)
      ((same_index H₁).symm.trans (eq.symm.trans hm)) (fun e => n₀ (by rw [hm, e]; simp))
      (fun e => n₁ (by rw [← eq, hm, e]; simp))).trans H₁.symm)
  · by_cases hm : m = 0
    · exact ⟨eight, eight_index.1, by rw [eight_index.2, hm]; simp⟩
    · exact ⟨_, circle_index hm⟩

end Arche.Lessons.VectorFields.WhitneyGraustein
