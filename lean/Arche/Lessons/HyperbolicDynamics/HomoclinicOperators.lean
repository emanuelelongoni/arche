import Arche.Lessons.HyperbolicDynamics.Splitting

/-! # The operators `v ↦ (v (k + 1) - a k (v k))` on bounded two-sided sequences

These are the first, the third and the fourth step of the proof of the theorem on transverse
homoclinic points, for general sequences `a` of linear maps. -/

namespace Arche.Lessons.HyperbolicDynamics.HomoclinicOperators

open Filter Topology BoundedContinuousFunction Metric

/-- The space of the bounded two-sided sequences. -/
abbrev X (E : Type*) [NormedAddCommGroup E] := ℤ →ᵇ E

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A bounded sequence as an element of `X`. -/
def mkX (f : ℤ → E) (C : ℝ) (h : ∀ k, ‖f k‖ ≤ C) : X E :=
  .ofNormedAddCommGroup f continuous_of_discreteTopology C h

omit [NormedSpace ℝ E] in
@[simp] theorem mkX_apply (f : ℤ → E) (C : ℝ) (h : ∀ k, ‖f k‖ ≤ C) (k : ℤ) : mkX f C h k = f k := rfl

omit [NormedSpace ℝ E] in
theorem mkX_norm_le (f : ℤ → E) (C : ℝ) (h : ∀ k, ‖f k‖ ≤ C) (hC : 0 ≤ C) : ‖mkX f C h‖ ≤ C :=
  (norm_le hC).2 h

/-- The operator `L_a`. -/
noncomputable def L (a : X (E →L[ℝ] E)) : X E →L[ℝ] X E :=
  LinearMap.mkContinuous
    { toFun := fun v => mkX (fun k => v (k + 1) - a k (v k)) (‖v‖ + ‖a‖ * ‖v‖) fun k =>
        (norm_sub_le _ _).trans (add_le_add (v.norm_coe_le_norm _)
          (((a k).le_of_opNorm_le (a.norm_coe_le_norm k) _).trans
            (mul_le_mul_of_nonneg_left (v.norm_coe_le_norm k) (norm_nonneg a))))
      map_add' := fun v w => by ext k; simp; abel
      map_smul' := fun c v => by ext k; simp [smul_sub] }
    (1 + ‖a‖) fun v => (norm_le (by positivity)).2 fun k => by
      rw [add_mul, one_mul]
      exact (norm_sub_le _ _).trans (add_le_add (v.norm_coe_le_norm _)
          (((a k).le_of_opNorm_le (a.norm_coe_le_norm k) _).trans
            (mul_le_mul_of_nonneg_left (v.norm_coe_le_norm k) (norm_nonneg a))))

@[simp] theorem L_apply (a : X (E →L[ℝ] E)) (v : X E) (k : ℤ) :
    L a v k = v (k + 1) - a k (v k) := rfl

theorem norm_L_sub_le (a b : X (E →L[ℝ] E)) : ‖L a - L b‖ ≤ ‖a - b‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (a - b)) fun v =>
    (norm_le (by positivity)).2 fun k => by
      have e : (L a - L b) v k = -((a - b) k (v k)) := by simp
      rw [e, norm_neg]
      exact ((a - b) k).le_of_opNorm_le ((a - b).norm_coe_le_norm k) _ |>.trans
        (mul_le_mul_of_nonneg_left (v.norm_coe_le_norm k) (norm_nonneg (a - b)))

/-- `L_a` is bijective and `‖v‖ ≤ C ‖L_a v‖`. -/
def Good (a : X (E →L[ℝ] E)) (C : ℝ) : Prop :=
  Function.Bijective (L a) ∧ ∀ v, ‖v‖ ≤ C * ‖L a v‖

section Inverse
variable [CompleteSpace E]

/-- The inverse of `L_a`. -/
theorem Good.exists_inv {a : X (E →L[ℝ] E)} {C : ℝ} (h : Good a C) :
    ∃ R : X E →L[ℝ] X E, (∀ w, L a (R w) = w) ∧ ∀ w, ‖R w‖ ≤ C * ‖w‖ := by
  let e := ContinuousLinearEquiv.ofBijective (L a) (LinearMap.ker_eq_bot.2 h.1.1)
    (LinearMap.range_eq_top.2 h.1.2)
  have h1 (w) : L a (e.symm w) = w :=
    ContinuousLinearEquiv.ofBijective_apply_symm_apply (L a) _ _ w
  exact ⟨(e.symm : X E →L[ℝ] X E), h1, fun w => by
    have := h.2 (e.symm w)
    rwa [h1] at this⟩

/-- A bijective `L_a` has a bounded inverse. -/
theorem exists_good {a : X (E →L[ℝ] E)} (h : Function.Bijective (L a)) : ∃ C ≥ 1, Good a C := by
  let e := ContinuousLinearEquiv.ofBijective (L a) (LinearMap.ker_eq_bot.2 h.1)
    (LinearMap.range_eq_top.2 h.2)
  refine ⟨max 1 ‖(e.symm : X E →L[ℝ] X E)‖, le_max_left _ _, h, fun v => ?_⟩
  have h1 := (e.symm : X E →L[ℝ] X E).le_opNorm (L a v)
  have h2 : (e.symm : X E →L[ℝ] X E) (L a v) = v :=
    ContinuousLinearEquiv.ofBijective_symm_apply_apply (L a) _ _ v
  rw [h2] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

omit [CompleteSpace E] in
theorem Good.mono {a : X (E →L[ℝ] E)} {C C' : ℝ} (h : Good a C) (hC : C ≤ C') : Good a C' :=
  ⟨h.1, fun v => (h.2 v).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))⟩

omit [CompleteSpace E] in
/-- A translate of a good sequence is good. -/
theorem Good.translate {a : X (E →L[ℝ] E)} {C : ℝ} (h : Good a C) (m : ℤ)
    {b : X (E →L[ℝ] E)} (hb : ∀ k, b k = a (k - m)) : Good b C := by
  let T (n : ℤ) (v : X E) : X E := mkX (fun k => v (k + n)) ‖v‖ fun k => v.norm_coe_le_norm _
  have hT (n v) : ‖T n v‖ ≤ ‖v‖ := (norm_le (norm_nonneg _)).2 fun k => v.norm_coe_le_norm _
  have hTT (n v) : T n (T (-n) v) = v := by ext k; simp [T]
  have hTT' (n v) : T (-n) (T n v) = v := by ext k; simp [T]
  have hL (v) : L b v = T (-m) (L a (T m v)) := by
    ext k
    simp only [L_apply, T, mkX_apply, hb]
    rw [show k + -m + 1 + m = k + 1 by ring, show k + -m + m = k by ring, ← sub_eq_add_neg]
  refine ⟨⟨fun v w hvw => ?_, fun w => ?_⟩, fun v => ?_⟩
  · have h1 := congrArg (T m) hvw
    rw [hL, hL, hTT, hTT] at h1
    have h2 := congrArg (T (-m)) (h.1.1 h1)
    rwa [hTT', hTT'] at h2
  · obtain ⟨v, hv⟩ := h.1.2 (T m w)
    exact ⟨T (-m) v, by rw [hL, hTT, hv, hTT']⟩
  · have hC : 0 ≤ C ∨ ‖v‖ = 0 := by
      by_contra hcon
      push Not at hcon
      have h1 := h.2 (T m v)
      have h2 : 0 ≤ ‖L a (T m v)‖ := norm_nonneg _
      have h3 : ‖v‖ ≤ ‖T m v‖ := by simpa [hTT'] using hT (-m) (T m v)
      have h4 : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hcon.2)
      nlinarith
    have h3 : ‖v‖ ≤ ‖T m v‖ := by simpa [hTT'] using hT (-m) (T m v)
    have h4 : ‖L a (T m v)‖ ≤ ‖L b v‖ := by
      have := hT m (T (-m) (L a (T m v)))
      rwa [hTT, ← hL] at this
    rcases hC with hC | hC
    · exact h3.trans ((h.2 _).trans (mul_le_mul_of_nonneg_left h4 hC))
    · have h5 : v = 0 := norm_eq_zero.1 hC
      simp [h5]

end Inverse

/-! ## Step 1 -/

section Step1
variable [FiniteDimensional ℝ E]

/-- `L_A` is bijective for a hyperbolic `A`. -/
theorem const_bijective (A : E ≃L[ℝ] E) (hA : Hyperbolic A) :
    Function.Bijective (L (BoundedContinuousFunction.const ℤ (A : E →L[ℝ] E))) := by
  obtain ⟨F, i1, i2, i3, e, lam, h⟩ := Splitting.exists_adapted A hA
  have := FiniteDimensional.completeSpace ℝ F
  let σ : ℤ ≃ₜ ℤ := Homeomorph.addRight 1
  have hlt : lam + 0 < 1 := by linarith [h.lt_one]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro v hv
    ext k
    have h1 := h.bound σ.toEquiv (δ := 0) le_rfl hlt (fun k => e (v k)) (fun _ => 0)
      ⟨‖(e : E →L[ℝ] F)‖ * ‖v‖, fun k => (e : E →L[ℝ] F).le_of_opNorm_le_of_le le_rfl
        (v.norm_coe_le_norm k)⟩ (by simp) (fun k => by
          have h2 : v (k + 1) - A (v k) = 0 := DFunLike.congr_fun hv k
          change e (v (k + 1)) = _
          rw [sub_eq_zero.1 h2]; simp) k
    simpa using h1
  · intro w
    obtain ⟨v, hv⟩ := h.solve σ (δ := ‖(e : E →L[ℝ] F)‖ * ‖w‖) le_rfl hlt (fun k _ => e (w k))
      ((continuous_of_discreteTopology (f := fun k => e (w k))).comp continuous_fst) (by simp)
      (fun k => (e : E →L[ℝ] F).le_of_opNorm_le_of_le le_rfl (w.norm_coe_le_norm k))
    refine ⟨mkX (fun k => e.symm (v k)) (‖(e.symm : F →L[ℝ] E)‖ * ‖v‖) fun k =>
      (e.symm : F →L[ℝ] E).le_of_opNorm_le_of_le le_rfl (v.norm_coe_le_norm k), ?_⟩
    ext k
    have h1 : v (k + 1) = _ := hv k
    change e.symm (v (k + 1)) - A (e.symm (v k)) = w k
    rw [h1]; simp

omit [FiniteDimensional ℝ E] in
private theorem tendsto_zero_aux {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E ≃L[ℝ] E) (e : E ≃L[ℝ] F) {lam : ℝ} (h : Adapted ((e.symm.trans A).trans e) lam)
    (v : ℕ → E) (hb : ∃ C, ∀ k, ‖v k‖ ≤ C)
    (hv : Tendsto (fun k => v (k + 1) - A (v k)) atTop (𝓝 0)) : Tendsto v atTop (𝓝 0) := by
  set B := (e.symm.trans A).trans e
  obtain ⟨C, hC⟩ := hb
  let u (k : ℕ) : F := e (v k)
  have hu : Tendsto (fun k => ‖u (k + 1) - B (u k)‖) atTop (𝓝 0) := by
    have := ((e.continuous.tendsto 0).comp hv).norm
    simpa [B, u, Function.comp_def] using this
  have hub (k) : ‖u k‖ ≤ ‖(e : E →L[ℝ] F)‖ * C :=
    (e : E →L[ℝ] F).le_of_opNorm_le_of_le le_rfl (hC k)
  -- an eventual bound `c` improves to `lam * c + η`
  have step (η c : ℝ) (hη : 0 < η) (hc : ∀ᶠ k in atTop, ‖u k‖ ≤ c) :
      ∀ᶠ k in atTop, ‖u k‖ ≤ lam * c + η := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((hu.eventually_le_const hη).and hc)
    refine eventually_atTop.2 ⟨N + 1, fun k hk => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [h.norm_eq]
    refine max_le ?_ ?_
    · have e1 : u (j + 1) = B (u j) + (u (j + 1) - B (u j)) := by abel
      rw [e1, map_add, h.ps_map]
      exact (norm_add_le _ _).trans (add_le_add ((h.norm_map_ps _).trans
        (mul_le_mul_of_nonneg_left (hN j (by omega)).2 h.pos.le))
        ((h.norm_ps_le _).trans (hN j (by omega)).1))
    · have e1 : u (j + 1) = B.symm (u (j + 1 + 1) - (u (j + 1 + 1) - B (u (j + 1)))) := by
        rw [sub_sub_cancel, B.symm_apply_apply]
      rw [e1, h.pu_symm]
      refine (h.norm_symm_pu _).trans ?_
      have h1 := mul_le_mul_of_nonneg_left ((norm_sub_le (u (j + 1 + 1)) _).trans
        (add_le_add (hN (j + 1 + 1) (by omega)).2 (hN (j + 1) (by omega)).1)) h.pos.le
      nlinarith [h.lt_one]
  -- so the least eventual bound (the upper limit) is zero
  let I : Set ℝ := {c | ∀ᶠ k in atTop, ‖u k‖ ≤ c}
  have hI0 : ∀ c ∈ I, 0 ≤ c := fun c hc => by
    obtain ⟨k, hk⟩ := hc.exists
    exact (norm_nonneg _).trans hk
  have hIb : BddBelow I := ⟨0, hI0⟩
  have hIn : I.Nonempty := ⟨_, Eventually.of_forall hub⟩
  have hS : sInf I ≤ 0 := by
    by_contra hcon
    push Not at hcon
    set S := sInf I
    have hη : 0 < (1 - lam) * S / 4 := by
      have : 0 < 1 - lam := by linarith [h.lt_one]
      positivity
    obtain ⟨c, hc, hcS⟩ := exists_lt_of_csInf_lt hIn (show sInf I < S + (1 - lam) * S / 4 by linarith)
    have h1 : S ≤ lam * c + (1 - lam) * S / 4 := csInf_le hIb (step _ c hη hc)
    nlinarith [h.pos, h.lt_one]
  have hu0 : Tendsto u atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
    intro η hη
    obtain ⟨c, hc, hcη⟩ := exists_lt_of_csInf_lt hIn (hS.trans_lt hη)
    filter_upwards [hc] with k hk
    simpa using hk.trans_lt hcη
  simpa [u, Function.comp_def] using (e.symm.continuous.tendsto 0).comp hu0

/-- A bounded sequence with `v (k + 1) = A (v k) + o(1)` tends to zero. -/
theorem tendsto_zero (A : E ≃L[ℝ] E) (hA : Hyperbolic A) (v : ℕ → E) (hb : ∃ C, ∀ k, ‖v k‖ ≤ C)
    (hv : Tendsto (fun k => v (k + 1) - A (v k)) atTop (𝓝 0)) : Tendsto v atTop (𝓝 0) := by
  obtain ⟨F, i1, i2, i3, e, lam, h⟩ := Splitting.exists_adapted A hA
  exact tendsto_zero_aux A e h v hb hv

/-- The same for the inverse of `A`. -/
theorem tendsto_zero_symm (A : E ≃L[ℝ] E) (hA : Hyperbolic A) (v : ℕ → E)
    (hb : ∃ C, ∀ k, ‖v k‖ ≤ C) (hv : Tendsto (fun k => v (k + 1) - A.symm (v k)) atTop (𝓝 0)) :
    Tendsto v atTop (𝓝 0) := by
  obtain ⟨F, i1, i2, i3, e, lam, h⟩ := Splitting.exists_adapted A hA
  exact tendsto_zero_aux A.symm e h.symm v hb hv

/-- If `a k` tends to `A` in both directions and `L_a` is injective, then `L_a` is bijective: it is
an invertible operator times `id - K`, where the range of `K` has a finite dimension. -/
theorem bijective_of_injective (A : E ≃L[ℝ] E) (hA : Hyperbolic A) (a : X (E →L[ℝ] E))
    (ha : Tendsto a cofinite (𝓝 (A : E →L[ℝ] E))) (hinj : Function.Injective (L a)) :
    Function.Bijective (L a) := by
  classical
  have := FiniteDimensional.completeSpace ℝ E
  let cA : X (E →L[ℝ] E) := .const ℤ (A : E →L[ℝ] E)
  have hu : IsUnit (L cA) := ContinuousLinearMap.isUnit_iff_bijective.2 (const_bijective A hA)
  obtain ⟨η, hη, hηu⟩ := Metric.isOpen_iff.1 Units.isOpen _ hu
  -- `b` agrees with `a` outside a finite set and is close to `A`
  have hS : {k | ¬ ‖a k - A‖ ≤ η / 2}.Finite := by
    have := (tendsto_iff_norm_sub_tendsto_zero.1 ha).eventually_le_const (half_pos hη)
    exact this
  let S := hS.toFinset
  have hSm (k : ℤ) (hk : k ∉ S) : ‖a k - A‖ ≤ η / 2 := by simpa [S] using hk
  let b : X (E →L[ℝ] E) := .ofNormedAddCommGroup (fun k => if k ∈ S then (A : E →L[ℝ] E) else a k)
    continuous_of_discreteTopology (max ‖(A : E →L[ℝ] E)‖ ‖a‖) fun k => by
      split_ifs
      · exact le_max_left _ _
      · exact (a.norm_coe_le_norm k).trans (le_max_right _ _)
  have hbk (k : ℤ) : b k = if k ∈ S then (A : E →L[ℝ] E) else a k := rfl
  have hbA : ‖b - cA‖ ≤ η / 2 := (norm_le (half_pos hη).le).2 fun k => by
    change ‖b k - (A : E →L[ℝ] E)‖ ≤ _
    rw [hbk]
    split_ifs with hk
    · simpa using (half_pos hη).le
    · exact hSm k hk
  have hub : IsUnit (L b) := hηu (by
    rw [mem_ball_iff_norm]
    exact ((norm_L_sub_le _ _).trans hbA).trans_lt (half_lt_self hη))
  obtain ⟨u, hu⟩ := hub
  -- the range of `L_b - L_a` has a finite dimension
  let Δ : X E →L[ℝ] X E := L b - L a
  have hΔ (v : X E) (k : ℤ) (hk : k ∉ S) : Δ v k = 0 := by
    simp [Δ, hbk, hk]
  let r : LinearMap.range (Δ : X E →ₗ[ℝ] X E) →ₗ[ℝ] (S → E) :=
    { toFun := fun w k => (w : X E) k, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hr : Function.Injective r := by
    rintro ⟨_, v, rfl⟩ ⟨_, v', rfl⟩ hvw
    ext k
    by_cases hk : k ∈ S
    · exact congrFun hvw ⟨k, hk⟩
    · exact (hΔ v k hk).trans (hΔ v' k hk).symm
  have hfr : FiniteDimensional ℝ (LinearMap.range (Δ : X E →ₗ[ℝ] X E)) :=
    FiniteDimensional.of_injective r hr
  let K : X E →ₗ[ℝ] X E := ((u⁻¹ : (X E →L[ℝ] X E)ˣ) : X E →L[ℝ] X E).toLinearMap ∘ₗ Δ.toLinearMap
  have hfK : FiniteDimensional ℝ (LinearMap.range K) := by
    rw [LinearMap.range_comp]; infer_instance
  have huu (v : X E) : L b (((u⁻¹ : (X E →L[ℝ] X E)ˣ) : X E →L[ℝ] X E) v) = v := by
    rw [← hu]; exact DFunLike.congr_fun u.mul_inv v
  have hLa (v : X E) : L a v = L b (v - K v) := by
    rw [map_sub]
    change _ = L b v - L b (((u⁻¹ : (X E →L[ℝ] X E)ˣ) : X E →L[ℝ] X E) (Δ v))
    rw [huu]; simp [Δ]
  -- `id - K` maps the range of `K` onto itself
  have hKinj (z : X E) (hz : z - K z = 0) : z = 0 := by
    apply hinj
    rw [hLa, hz, map_zero, map_zero]
  let T : LinearMap.range K →ₗ[ℝ] LinearMap.range K :=
    (LinearMap.id - K).restrict fun z hz => (LinearMap.range K).sub_mem hz ⟨z, rfl⟩
  have hT : Function.Surjective T := by
    refine LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero _).2 fun z hz => ?_)
    exact Subtype.ext (hKinj z (congrArg Subtype.val hz))
  refine ⟨hinj, fun w => ?_⟩
  obtain ⟨w', hw'⟩ : ∃ w', L b w' = w := ⟨_, huu w⟩
  obtain ⟨z, hz⟩ := hT ⟨K w', w', rfl⟩
  have hz' : (z : X E) - K z = K w' := congrArg Subtype.val hz
  refine ⟨w' + z, ?_⟩
  rw [hLa, ← hw', map_add]
  congr 1
  rw [← hz']; abel

end Step1

/-! ## Step 3: patching -/

/-- The cut-off function. -/
noncomputable def χ (t : ℝ) : ℝ := max 0 (min 1 (3 / 2 - 2 * |t|))

theorem χ_nonneg (t : ℝ) : 0 ≤ χ t := le_max_left _ _

theorem χ_le_one (t : ℝ) : χ t ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem χ_lipschitz (s t : ℝ) : |χ s - χ t| ≤ 2 * |s - t| := by
  have h1 : |χ s - χ t| ≤ |(3 / 2 - 2 * |s|) - (3 / 2 - 2 * |t|)| := by
    have h2 : ∀ p q : ℝ, |min 1 p - min 1 q| ≤ |p - q| := fun p q => by
      simpa using abs_min_sub_min_le_max (1 : ℝ) p 1 q
    have h3 : ∀ p q : ℝ, |max 0 p - max 0 q| ≤ |p - q| := fun p q => by
      simpa using abs_max_sub_max_le_max (0 : ℝ) p 0 q
    exact (h3 _ _).trans (h2 _ _)
  refine h1.trans ?_
  rw [show (3 / 2 - 2 * |s|) - (3 / 2 - 2 * |t|) = -(2 * (|s| - |t|)) by ring, abs_neg, abs_mul,
    abs_two]
  exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le s t) zero_le_two

theorem abs_lt_of_χ_ne {t : ℝ} (h : χ t ≠ 0) : |t| < 3 / 4 := by
  by_contra hcon
  refine h (max_eq_left ((min_le_right _ _).trans ?_))
  linarith

theorem χ_eq_zero {t : ℝ} (h : 3 / 4 ≤ |t|) : χ t = 0 := by
  by_contra hcon
  exact absurd (abs_lt_of_χ_ne hcon) (not_lt.2 h)

/-- The two numbers `j` for which `χ (t - j)` can be different from zero. -/
noncomputable def near (t : ℝ) : Finset ℤ := {⌊t⌋, ⌊t⌋ + 1}

theorem χ_far {t : ℝ} {j : ℤ} (h : j ∉ near t) : χ (t - j) = 0 := by
  simp only [near, Finset.mem_insert, Finset.mem_singleton, not_or] at h
  apply χ_eq_zero
  have h1 := Int.floor_le t
  have h2 := Int.lt_floor_add_one t
  rcases lt_or_gt_of_ne h.1 with hj | hj
  · have : (j : ℝ) + 1 ≤ ⌊t⌋ := by exact_mod_cast hj
    refine le_trans ?_ (le_abs_self _)
    linarith
  · have : (⌊t⌋ : ℝ) + 2 ≤ j := by
      have : ⌊t⌋ + 2 ≤ j := by omega
      exact_mod_cast this
    refine le_trans ?_ (neg_le_abs _)
    linarith

theorem sum_near {V : Type*} [AddCommGroup V] [Module ℝ V] (t : ℝ) (f : ℤ → V) {T : Finset ℤ}
    (h : near t ⊆ T) : ∑ j ∈ T, χ (t - j) • f j = ∑ j ∈ near t, χ (t - j) • f j :=
  (Finset.sum_subset h fun j _ hj => by rw [χ_far hj, zero_smul]).symm

theorem sum_χ (t : ℝ) : ∑ j ∈ near t, χ (t - j) = 1 := by
  rw [near, Finset.sum_pair (by omega)]
  have h1 := Int.floor_le t
  have h2 := Int.lt_floor_add_one t
  push_cast
  have e1 : |t - ⌊t⌋| = t - ⌊t⌋ := abs_of_nonneg (by linarith)
  have e2 : |t - (⌊t⌋ + 1)| = 1 - (t - ⌊t⌋) := by rw [abs_of_neg (by linarith)]; ring
  simp only [χ, e1, e2]
  set s := t - ⌊t⌋
  have hs0 : 0 ≤ s := by simp only [s]; linarith
  have hs1 : s < 1 := by simp only [s]; linarith
  rcases le_total (1 / 4) s with h3 | h3 <;> rcases le_total s (3 / 4) with h4 | h4
  · rw [min_eq_right (by linarith), min_eq_right (by linarith), max_eq_right (by linarith),
      max_eq_right (by linarith)]; ring
  · rw [min_eq_right (by linarith), min_eq_left (by linarith), max_eq_left (by linarith),
      max_eq_right (by linarith)]; ring
  · rw [min_eq_left (by linarith), min_eq_right (by linarith), max_eq_right (by linarith),
      max_eq_left (by linarith)]; ring
  · linarith

/-- Step 3: if `a` agrees, up to an error `η`, on each piece of length about `M` with a sequence
that has a good bound `C₀`, then `a` is good with the bound `8 C₀`. -/
theorem patch [CompleteSpace E] {M : ℕ} (hM : 1 ≤ M) {C₀ η : ℝ} (hC₀ : 1 ≤ C₀) (hη : 0 ≤ η)
    (a : X (E →L[ℝ] E)) (b : ℤ → X (E →L[ℝ] E)) (hb : ∀ j, Good (b j) C₀)
    (hab : ∀ j k : ℤ, χ ((k : ℝ) / M - j) ≠ 0 → ‖a k - b j k‖ ≤ η)
    (hsmall : C₀ * (2 / M + η) ≤ 1 / 8) : Good a (8 * C₀) := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  let c (j k : ℤ) : ℝ := χ ((k : ℝ) / M - j)
  have hc0 (j k) : 0 ≤ c j k := χ_nonneg _
  have hc1 (j k) : c j k ≤ 1 := χ_le_one _
  have hcs (j k : ℤ) : |c j (k + 1) - c j k| ≤ 2 / M := by
    refine (χ_lipschitz _ _).trans_eq ?_
    rw [show ((k + 1 : ℤ) : ℝ) / M - j - ((k : ℝ) / M - j) = 1 / M by push_cast; ring,
      abs_of_pos (by positivity)]
    ring
  have hcab (j k) (y : E) : ‖c j k • (a k - b j k) y‖ ≤ η * ‖y‖ := by
    by_cases h : c j k = 0
    · rw [h, zero_smul, norm_zero]; positivity
    · rw [norm_smul, Real.norm_of_nonneg (hc0 _ _)]
      have h1 := (a k - b j k).le_of_opNorm_le (hab j k h) y
      nlinarith [hc0 j k, hc1 j k, norm_nonneg ((a k - b j k) y)]
  have hsub (j k) (y : E) : (a k - b j k) y = a k y - b j k y := rfl
  -- the estimate from below
  have hbelow (v : X E) : ‖v‖ ≤ 8 * C₀ * ‖L a v‖ := by
    let u (j : ℤ) : X E := mkX (fun k => c j k • v k) ‖v‖ fun k => by
      rw [norm_smul, Real.norm_of_nonneg (hc0 _ _)]
      nlinarith [hc0 j k, hc1 j k, norm_nonneg (v k), v.norm_coe_le_norm k]
    have hu (j k : ℤ) : L (b j) (u j) k = c j k • L a v k +
        (c j (k + 1) - c j k) • v (k + 1) + c j k • (a k - b j k) (v k) := by
      simp only [L_apply, u, mkX_apply, map_smul, hsub]
      module
    have hu' (j : ℤ) : ‖u j‖ ≤ C₀ * (‖L a v‖ + (2 / M + η) * ‖v‖) := by
      refine ((hb j).2 _).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
      refine (norm_le (by positivity)).2 fun k => ?_
      rw [hu, add_mul, ← add_assoc]
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · rw [norm_smul, Real.norm_of_nonneg (hc0 _ _)]
        nlinarith [hc0 j k, hc1 j k, norm_nonneg (L a v k), (L a v).norm_coe_le_norm k]
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hcs j k) (v.norm_coe_le_norm _) (norm_nonneg _) (by positivity)
      · exact (hcab j k _).trans (mul_le_mul_of_nonneg_left (v.norm_coe_le_norm k) hη)
    set B := C₀ * (‖L a v‖ + (2 / M + η) * ‖v‖)
    have hB0 : 0 ≤ B := by positivity
    have hv : ‖v‖ ≤ 2 * B := by
      refine (norm_le (by positivity)).2 fun k => ?_
      obtain ⟨j, hj⟩ : ∃ j, 1 / 2 ≤ c j k := by
        by_contra hcon
        push Not at hcon
        have h1 := sum_χ ((k : ℝ) / M)
        rw [near, Finset.sum_pair (by omega)] at h1
        have h2 := hcon ⌊(k : ℝ) / M⌋
        have h3 := hcon (⌊(k : ℝ) / M⌋ + 1)
        simp only [c] at h2 h3
        linarith
      have h1 : ‖c j k • v k‖ ≤ B := ((u j).norm_coe_le_norm k).trans (hu' j)
      rw [norm_smul, Real.norm_of_nonneg (hc0 _ _)] at h1
      nlinarith [norm_nonneg (v k)]
    have h2 : B ≤ C₀ * ‖L a v‖ + 1 / 8 * ‖v‖ := by
      have := mul_le_mul_of_nonneg_right hsmall (norm_nonneg v)
      simp only [B]; nlinarith
    nlinarith [norm_nonneg (L a v), mul_nonneg (by linarith : (0 : ℝ) ≤ C₀) (norm_nonneg (L a v))]
  refine ⟨⟨?_, ?_⟩, hbelow⟩
  · rw [injective_iff_map_eq_zero]
    intro v hv
    have := hbelow v
    rw [hv, norm_zero, mul_zero] at this
    exact norm_le_zero_iff.1 this
  -- the patched inverse
  choose I hI hIn using fun j => (hb j).exists_inv
  have hIk (j w k) : ‖I j w k‖ ≤ C₀ * ‖w‖ := ((I j w).norm_coe_le_norm k).trans (hIn j w)
  have hRb (w : X E) (k : ℤ) : ‖∑ j ∈ near ((k : ℝ) / M), c j k • I j w k‖ ≤ C₀ * ‖w‖ := by
    refine (norm_sum_le_of_le (f := fun j => c j k • I j w k)
      (n := fun j => c j k * (C₀ * ‖w‖)) _ fun j _ => ?_).trans ?_
    · rw [norm_smul, Real.norm_of_nonneg (hc0 _ _)]
      exact mul_le_mul_of_nonneg_left (hIk j w k) (hc0 _ _)
    · rw [← Finset.sum_mul, sum_χ, one_mul]
  let R : X E →L[ℝ] X E := LinearMap.mkContinuous
    { toFun := fun w => mkX (fun k => ∑ j ∈ near ((k : ℝ) / M), c j k • I j w k) _ (hRb w)
      map_add' := fun w w' => by
        ext k; simp [smul_add, Finset.sum_add_distrib]
      map_smul' := fun r w => by
        ext k; simp [Finset.smul_sum, smul_comm r] }
    C₀ fun w => mkX_norm_le _ _ (hRb w) (by positivity)
  have hRk (w : X E) (k : ℤ) (T : Finset ℤ) (hT : near ((k : ℝ) / M) ⊆ T) :
      R w k = ∑ j ∈ T, c j k • I j w k := (sum_near _ (fun j => I j w k) hT).symm
  have hLR : ‖L a * R - 1‖ ≤ 1 / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w => ?_
    refine (norm_le (by positivity)).2 fun k => ?_
    let T := near ((k : ℝ) / M) ∪ near (((k + 1 : ℤ) : ℝ) / M)
    have hT4 : T.card ≤ 4 :=
      (Finset.card_union_le _ _).trans (add_le_add Finset.card_le_two Finset.card_le_two)
    have e1 : (L a * R - 1) w k = ∑ j ∈ T,
        ((c j (k + 1) - c j k) • I j w (k + 1) - c j k • (a k - b j k) (I j w k)) := by
      have e2 (j : ℤ) : I j w (k + 1) - b j k (I j w k) = w k := DFunLike.congr_fun (hI j w) k
      have e3 : w k = ∑ j ∈ T, c j k • (I j w (k + 1) - b j k (I j w k)) := by
        simp only [e2]
        rw [← Finset.sum_smul]
        have h1 := sum_near ((k : ℝ) / M) (fun _ => (1 : ℝ)) (T := T) Finset.subset_union_left
        simp only [smul_eq_mul, mul_one] at h1
        change w k = (∑ j ∈ T, χ ((k : ℝ) / M - j)) • w k
        rw [h1, sum_χ, one_smul]
      change R w (k + 1) - a k (R w k) - w k = _
      rw [hRk w k T Finset.subset_union_left, hRk w (k + 1) T Finset.subset_union_right, e3, map_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [map_smul, hsub]
      module
    rw [e1]
    have h2 (j : ℤ) (_ : j ∈ T) : ‖(c j (k + 1) - c j k) • I j w (k + 1) -
        c j k • (a k - b j k) (I j w k)‖ ≤ (2 / M + η) * (C₀ * ‖w‖) := by
      rw [add_mul]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hcs j k) (hIk j w _) (norm_nonneg _) (by positivity)
      · exact (hcab j k _).trans (mul_le_mul_of_nonneg_left (hIk j w k) hη)
    refine (norm_sum_le_of_le _ h2).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have h3 : (T.card : ℝ) ≤ 4 := by exact_mod_cast hT4
    have h4 : (2 / M + η) * (C₀ * ‖w‖) ≤ 1 / 8 * ‖w‖ := by
      have := mul_le_mul_of_nonneg_right hsmall (norm_nonneg w)
      linarith
    have h5 : 0 ≤ (2 / M + η) * (C₀ * ‖w‖) := by positivity
    nlinarith
  have hun : IsUnit (L a * R) := by
    have h1 : ‖1 - L a * R‖ < 1 := by rw [norm_sub_rev]; linarith
    have := (Units.oneSub (1 - L a * R) h1).isUnit
    simpa using this
  have hsur := (ContinuousLinearMap.isUnit_iff_bijective.1 hun).2
  intro w
  obtain ⟨v, hv⟩ := hsur w
  exact ⟨R v, hv⟩

/-! ## Step 4: true orbits near approximate ones -/

/-- Step 4: near an approximate orbit `x` of `F` along which the linear equation is solvable there
is exactly one orbit. -/
theorem exists_orbit [CompleteSpace E] (F : E → E) (x : ℤ → E) (a : X (E →L[ℝ] E)) {C ρ : ℝ}
    (hC : 0 < C) (hρ : 0 < ρ) (hg : Good a C)
    (hF : ∀ k v v', ‖v‖ ≤ ρ → ‖v'‖ ≤ ρ →
      ‖F (x k + v) - F (x k + v') - a k (v - v')‖ ≤ 1 / (2 * C) * ‖v - v'‖)
    (hx : ∀ k, ‖F (x k) - x (k + 1)‖ ≤ ρ / (2 * C)) :
    ∃ y : ℤ → E, ((∀ k, y (k + 1) = F (y k)) ∧ ∀ k, ‖y k - x k‖ ≤ ρ) ∧
      ∀ y' : ℤ → E, (∀ k, y' (k + 1) = F (y' k)) → (∀ k, ‖y' k - x k‖ ≤ ρ) → y' = y := by
  obtain ⟨R, hR, hRn⟩ := hg.exists_inv
  -- the right side of the equation `(L_a v) k = N_k (v k) + F (x k) - x (k + 1)`
  let N (k : ℤ) (v : E) : E := F (x k + v) - x (k + 1) - a k v
  have hN (k) (v v') (hv : ‖v‖ ≤ ρ) (hv' : ‖v'‖ ≤ ρ) :
      ‖N k v - N k v'‖ ≤ 1 / (2 * C) * ‖v - v'‖ := by
    refine le_of_eq_of_le ?_ (hF k v v' hv hv')
    congr 1; simp only [N, map_sub]; abel
  have hNb (k) (v) (hv : ‖v‖ ≤ ρ) : ‖N k v‖ ≤ ρ / C := by
    have h1 := hN k v 0 hv (by simpa using hρ.le)
    have h2 : ‖N k 0‖ ≤ ρ / (2 * C) := by simpa [N] using hx k
    have h3 := norm_add_le (N k v - N k 0) (N k 0)
    rw [sub_add_cancel] at h3
    rw [sub_zero] at h1
    have h4 : 1 / (2 * C) * ‖v‖ ≤ 1 / (2 * C) * ρ := by gcongr
    have h5 : 1 / (2 * C) * ρ + ρ / (2 * C) = ρ / C := by field_simp; ring
    linarith
  let S := closedBall (0 : X E) ρ
  have hS (v : S) (k : ℤ) : ‖(v : X E) k‖ ≤ ρ :=
    ((v : X E).norm_coe_le_norm k).trans (mem_closedBall_zero_iff.1 v.2)
  let NX (v : S) : X E := mkX (fun k => N k ((v : X E) k)) (ρ / C) fun k => hNb k _ (hS v k)
  have hNX (v v' : S) : ‖NX v - NX v'‖ ≤ 1 / (2 * C) * ‖(v : X E) - v'‖ :=
    (norm_le (by positivity)).2 fun k => (hN k _ _ (hS v k) (hS v' k)).trans
      (mul_le_mul_of_nonneg_left (((v : X E) - v').norm_coe_le_norm k) (by positivity))
  let G (v : S) : S := ⟨R (NX v), by
    refine mem_closedBall_zero_iff.2 ((hRn _).trans ?_)
    calc C * ‖NX v‖ ≤ C * (ρ / C) :=
          mul_le_mul_of_nonneg_left (mkX_norm_le _ _ (fun k => hNb k _ (hS v k)) (by positivity)) hC.le
      _ = ρ := by field_simp⟩
  have hG : ContractingWith (1 / 2) G := by
    refine ⟨by norm_num [← NNReal.coe_lt_coe], LipschitzWith.of_dist_le_mul fun v v' => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    change ‖R (NX v) - R (NX v')‖ ≤ _
    rw [← map_sub]
    refine (hRn _).trans ((mul_le_mul_of_nonneg_left (hNX v v') hC.le).trans_eq ?_)
    push_cast
    field_simp
  have : CompleteSpace S := isClosed_closedBall.completeSpace_coe
  have : Nonempty S := ⟨⟨0, mem_closedBall_self hρ.le⟩⟩
  have hfix (v : S) : G v = v ↔ ∀ k, x (k + 1) + (v : X E) (k + 1) = F (x k + (v : X E) k) := by
    have h1 : G v = v ↔ L a v = NX v := by
      constructor
      · intro h
        have h2 : R (NX v) = v := congrArg Subtype.val h
        rw [← h2, hR]
      · intro h
        exact Subtype.ext (hg.1.1 ((hR _).trans h.symm))
    rw [h1, DFunLike.ext_iff]
    refine forall_congr' fun k => ?_
    change (v : X E) (k + 1) - a k ((v : X E) k) =
      F (x k + (v : X E) k) - x (k + 1) - a k ((v : X E) k) ↔ _
    rw [sub_left_inj, eq_sub_iff_add_eq']
  let v := hG.fixedPoint
  have hv := (hfix v).1 hG.fixedPoint_isFixedPt
  refine ⟨fun k => x k + (v : X E) k, ⟨hv, fun k => by simpa using hS v k⟩, fun y' hy' hb => ?_⟩
  let v' : S := ⟨mkX (fun k => y' k - x k) ρ hb,
    mem_closedBall_zero_iff.2 (mkX_norm_le _ _ hb hρ.le)⟩
  have h1 : v' = v := hG.fixedPoint_unique ((hfix v').2 fun k => by
    change x (k + 1) + (y' (k + 1) - x (k + 1)) = F (x k + (y' k - x k))
    rw [add_sub_cancel, add_sub_cancel]; exact hy' k)
  funext k
  rw [← h1]
  change y' k = x k + (y' k - x k)
  abel

end Arche.Lessons.HyperbolicDynamics.HomoclinicOperators
