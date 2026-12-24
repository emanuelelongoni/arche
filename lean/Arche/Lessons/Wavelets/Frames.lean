import Arche.Lessons.HilbertSpaces.Orthonormal

open Filter Topology Submodule
open scoped InnerProductSpace

namespace Arche.Lessons.Wavelets.Frames

noncomputable section

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The family `e` is a frame with the bounds `A` and `B`. The coefficient `⟨x,e_i⟩` of the text
is `⟪e i, x⟫` in Mathlib's convention. -/
structure IsFrame (𝕜 : Type*) {H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (e : ι → H) (A B : ℝ) : Prop where
  pos : 0 < A
  le : A ≤ B
  summable : ∀ x : H, Summable fun i => ‖⟪e i, x⟫_𝕜‖^2
  lower : ∀ x : H, A * ‖x‖^2 ≤ ∑' i, ‖⟪e i, x⟫_𝕜‖^2
  upper : ∀ x : H, (∑' i, ‖⟪e i, x⟫_𝕜‖^2) ≤ B * ‖x‖^2

abbrev Coeff (𝕜 ι : Type*) [RCLike 𝕜] := lp (fun _ : ι => 𝕜) 2

lemma mem_coeff {a : ι → 𝕜} (h : Summable fun i => ‖a i‖^2) : Memℓp a 2 := by
  apply (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mpr
  simpa using h

lemma coeff_sum (a : Coeff 𝕜 ι) : Summable fun i => ‖a i‖^2 := by
  simpa using (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mp (lp.memℓp a)

lemma coeff_norm (a : Coeff 𝕜 ι) : ‖a‖^2 = ∑' i, ‖a i‖^2 := by
  simpa using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) a

variable {e : ι → H} {A B : ℝ}

/-- The map `T` that takes the coefficients. -/
def T (h : IsFrame 𝕜 e A B) : H →L[𝕜] Coeff 𝕜 ι :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun i => ⟪e i, x⟫_𝕜, mem_coeff (h.summable x)⟩
      map_add' := fun _ _ => lp.ext (funext fun _ => inner_add_right _ _ _)
      map_smul' := fun _ _ => lp.ext (funext fun _ => inner_smul_right _ _ _) }
    (√B) (fun x => by
      apply le_of_sq_le_sq _ (by positivity)
      rw [coeff_norm, mul_pow, Real.sq_sqrt (h.pos.le.trans h.le)]
      exact h.upper x)

lemma T_apply (h : IsFrame 𝕜 e A B) (x : H) (i : ι) : T h x i = ⟪e i, x⟫_𝕜 := rfl

lemma T_sq (h : IsFrame 𝕜 e A B) (x : H) : ‖T h x‖^2 = ∑' i, ‖⟪e i, x⟫_𝕜‖^2 := coeff_norm _

lemma T_norm (h : IsFrame 𝕜 e A B) : ‖T h‖ ≤ √B := LinearMap.mkContinuous_norm_le _ (by positivity) _

variable [CompleteSpace H]

/-- The adjoint of `T` forms combinations, which converge in every order. -/
lemma adj_sum (h : IsFrame 𝕜 e A B) (a : Coeff 𝕜 ι) :
    HasSum (fun i => a i • e i) ((T h).adjoint a) := by
  classical
  have unit (i : ι) : (T h).adjoint (lp.single 2 i (1:𝕜)) = e i := by
    refine ext_inner_right 𝕜 fun x => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, lp.inner_single_left, T_apply]
    simp
  have s := (T h).adjoint.hasSum (lp.hasSum_single (by norm_num) a)
  refine s.congr_fun fun i => ?_
  rw [← unit i, ← map_smul, ← lp.single_smul, smul_eq_mul, mul_one]

/-- The frame operator `T*T`. -/
def S (h : IsFrame 𝕜 e A B) : H →L[𝕜] H := (T h).adjoint ∘L T h

lemma S_sum (h : IsFrame 𝕜 e A B) (x : H) : HasSum (fun i => ⟪e i, x⟫_𝕜 • e i) (S h x) :=
  adj_sum h (T h x)

lemma S_adj (h : IsFrame 𝕜 e A B) (x y : H) : ⟪S h x, y⟫_𝕜 = ⟪x, S h y⟫_𝕜 := by
  simp only [S, ContinuousLinearMap.comp_apply]
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]

/-- `⟨Sx,x⟩ = ‖Tx‖²`. -/
lemma S_form (h : IsFrame 𝕜 e A B) (x : H) : ⟪S h x, x⟫_𝕜 = ((‖T h x‖^2 : ℝ) : 𝕜) := by
  simp only [S, ContinuousLinearMap.comp_apply]
  rw [ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K]
  push_cast; rfl

lemma S_below (h : IsFrame 𝕜 e A B) (x : H) : A * ‖x‖ ≤ ‖S h x‖ := by
  have h1 : A * ‖x‖^2 ≤ ‖S h x‖ * ‖x‖ := by
    calc A * ‖x‖^2 ≤ ‖T h x‖^2 := by rw [T_sq]; exact h.lower x
      _ = ‖⟪S h x, x⟫_𝕜‖ := by
          rw [S_form, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
      _ ≤ _ := norm_inner_le_norm _ _
  rcases (norm_nonneg x).eq_or_lt with z | z
  · rw [← z]; simp
  · nlinarith

/-- Step 1: injective with closed image, and nothing is perpendicular to the image. -/
lemma S_bij (h : IsFrame 𝕜 e A B) : Function.Bijective (S h) := by
  have inj : Function.Injective (S h) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have b := S_below h x
    rw [hx, norm_zero] at b
    exact norm_eq_zero.mp (le_antisymm (by nlinarith [h.pos, norm_nonneg x]) (norm_nonneg x))
  have anti : AntilipschitzWith (Real.toNNReal A⁻¹) (S h) :=
    ContinuousLinearMap.antilipschitz_of_bound _ fun x => by
      rw [Real.coe_toNNReal _ (inv_pos.mpr h.pos).le, ← div_eq_inv_mul, le_div_iff₀ h.pos,
        mul_comm]
      exact S_below h x
  have closed : IsClosed (Set.range (S h)) := anti.isClosed_range (S h).uniformContinuous
  refine ⟨inj, ?_⟩
  let R : Submodule 𝕜 H := (S h).toLinearMap.range
  have : CompleteSpace R := by
    have : IsClosed (R : Set H) := by
      rw [show (R : Set H) = Set.range (S h) from LinearMap.coe_range _]
      exact closed
    exact this.completeSpace_coe
  have bot : Rᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    have z : ⟪S h y, y⟫_𝕜 = 0 := (mem_orthogonal _ _).mp hy _ ⟨y, rfl⟩
    rw [S_form, RCLike.ofReal_eq_zero, T_sq] at z
    have l := h.lower y
    rw [z] at l
    have : ‖y‖^2 = 0 := le_antisymm (by nlinarith [h.pos, sq_nonneg ‖y‖]) (sq_nonneg _)
    simpa using this
  have top : R = ⊤ := (orthogonal_eq_bot_iff).mp bot
  exact LinearMap.range_eq_top.mp top

/-- Step 2. The dual frame. -/
lemma dual (h : IsFrame 𝕜 e A B) {d : ι → H} (hd : ∀ i, S h (d i) = e i) (x y : H)
    (hy : S h y = x) : ∀ i, ⟪d i, x⟫_𝕜 = T h y i := by
  intro i
  rw [T_apply, ← hd i, S_adj, hy]

lemma dual_frame (h : IsFrame 𝕜 e A B) {d : ι → H} (hd : ∀ i, S h (d i) = e i) :
    IsFrame 𝕜 d B⁻¹ A⁻¹ := by
  have Bpos : 0 < B := h.pos.trans_le h.le
  have key (x : H) : ∃ y, S h y = x ∧ (∀ i, ⟪d i, x⟫_𝕜 = T h y i) := by
    obtain ⟨y, hy⟩ := (S_bij h).2 x
    exact ⟨y, hy, dual h hd x y hy⟩
  refine ⟨inv_pos.mpr Bpos, inv_anti₀ h.pos h.le, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · obtain ⟨y, _, c⟩ := key x
    simp only [c]; exact coeff_sum _
  · obtain ⟨y, hy, c⟩ := key x
    simp only [c]
    rw [← coeff_norm, inv_mul_le_iff₀ Bpos]
    have n : ‖x‖ ≤ √B * ‖T h y‖ := by
      rw [← hy]
      calc ‖S h y‖ ≤ ‖(T h).adjoint‖ * ‖T h y‖ := (T h).adjoint.le_opNorm _
        _ ≤ _ := by
          rw [LinearIsometryEquiv.norm_map]
          exact mul_le_mul_of_nonneg_right (T_norm h) (norm_nonneg _)
    calc ‖x‖^2 ≤ (√B * ‖T h y‖)^2 := by gcongr
      _ = _ := by rw [mul_pow, Real.sq_sqrt Bpos.le]
  · obtain ⟨y, hy, c⟩ := key x
    simp only [c]
    rw [← coeff_norm]
    have n : ‖T h y‖^2 ≤ ‖x‖ * ‖y‖ := by
      calc ‖T h y‖^2 = ‖⟪S h y, y⟫_𝕜‖ := by
            rw [S_form, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
        _ ≤ _ := by rw [hy]; exact norm_inner_le_norm _ _
    have m : ‖y‖ ≤ A⁻¹ * ‖x‖ := by
      rw [← div_eq_inv_mul, le_div_iff₀ h.pos, mul_comm, ← hy]; exact S_below h y
    calc _ ≤ ‖x‖ * (A⁻¹ * ‖x‖) := n.trans (by gcongr)
      _ = _ := by ring

lemma expand (h : IsFrame 𝕜 e A B) {d : ι → H} (hd : ∀ i, S h (d i) = e i) (x : H) :
    HasSum (fun i => ⟪d i, x⟫_𝕜 • e i) x ∧ HasSum (fun i => ⟪e i, x⟫_𝕜 • d i) x := by
  constructor
  · obtain ⟨y, hy⟩ := (S_bij h).2 x
    simp only [dual h hd x y hy]
    have s := adj_sum h (T h y)
    rwa [show (T h).adjoint (T h y) = x from hy] at s
  · let E := ContinuousLinearEquiv.ofBijective (S h)
      (LinearMap.ker_eq_bot.mpr (S_bij h).1) (LinearMap.range_eq_top.mpr (S_bij h).2)
    have hE (z : H) : E.symm (S h z) = z := E.symm_apply_apply z
    have s := (E.symm : H →L[𝕜] H).hasSum (S_sum h x)
    simp only [ContinuousLinearEquiv.coe_coe, hE] at s
    refine s.congr_fun fun i => ?_
    rw [map_smul, ← hd i, hE]

/-- Step 3. The theorem of Pythagoras in the space of coefficients. -/
lemma smallest (h : IsFrame 𝕜 e A B) {d : ι → H} (hd : ∀ i, S h (d i) = e i) (x : H)
    (a : ι → 𝕜) (ha : Summable fun i => ‖a i‖^2) (hx : HasSum (fun i => a i • e i) x) :
    Summable (fun i => ‖a i - ⟪d i, x⟫_𝕜‖^2) ∧
    (∑' i, ‖a i‖^2) = (∑' i, ‖⟪d i, x⟫_𝕜‖^2) + ∑' i, ‖a i - ⟪d i, x⟫_𝕜‖^2 := by
  obtain ⟨y, hy⟩ := (S_bij h).2 x
  simp only [dual h hd x y hy]
  let α : Coeff 𝕜 ι := ⟨a, mem_coeff ha⟩
  let b := T h y
  have e1 : (T h).adjoint α = x := (adj_sum h α).unique hx
  have orth : ⟪b, α - b⟫_𝕜 = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, map_sub, e1,
      show (T h).adjoint b = x from hy, sub_self, inner_zero_right]
  have p := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ orth
  rw [add_sub_cancel, ← sq, ← sq, ← sq, coeff_norm, coeff_norm, coeff_norm] at p
  exact ⟨coeff_sum (α - b), p⟩

/-- Step 4. -/
lemma tight {e : ι → H} (h : IsFrame 𝕜 e 1 1) (h1 : ∀ i, ‖e i‖ = 1) :
    Orthonormal 𝕜 e ∧ ⊤ ≤ (span 𝕜 (Set.range e)).topologicalClosure := by
  classical
  have eq (x : H) : (∑' i, ‖⟪e i, x⟫_𝕜‖^2) = ‖x‖^2 :=
    le_antisymm (by simpa using h.upper x) (by simpa using h.lower x)
  have o : Orthonormal 𝕜 e := by
    refine ⟨h1, fun i j hij => ?_⟩
    have s := eq (e j)
    rw [(h.summable (e j)).tsum_eq_add_tsum_ite j, inner_self_eq_norm_sq_to_K, h1] at s
    have z : (∑' n, if n = j then 0 else ‖⟪e n, e j⟫_𝕜‖^2) = 0 := by
      simpa using s
    have su : Summable fun n => if n = j then 0 else ‖⟪e n, e j⟫_𝕜‖^2 :=
      (h.summable (e j)).of_nonneg_of_le (fun n => by split <;> positivity)
        (fun n => by split <;> first | positivity | exact le_rfl)
    have := congrFun ((hasSum_zero_iff_of_nonneg
      (fun n => by by_cases hn : n = j <;> simp [hn])).mp (z ▸ su.hasSum)) i
    simpa [hij] using this
  exact ⟨o, ((HilbertSpaces.Orthonormal.bases o).2.mpr eq).ge⟩

/-- ana.wavelets.frames.proof. Parts (a) to (d). -/
theorem frames :
    (∀ (e : ι → H) (A B : ℝ), IsFrame 𝕜 e A B →
      ∃ S : H →L[𝕜] H,
        ((∀ x, HasSum (fun i => ⟪e i, x⟫_𝕜 • e i) (S x)) ∧
          IsSelfAdjoint S ∧ Function.Bijective S ∧
          ∀ x, ∃ r : ℝ, ⟪x, S x⟫_𝕜 = r ∧ A * ‖x‖^2 ≤ r ∧ r ≤ B * ‖x‖^2) ∧
        ∃ d : ι → H, (∀ i, S (d i) = e i) ∧
          (IsFrame 𝕜 d B⁻¹ A⁻¹ ∧
            ∀ x, HasSum (fun i => ⟪d i, x⟫_𝕜 • e i) x ∧ HasSum (fun i => ⟪e i, x⟫_𝕜 • d i) x) ∧
          ∀ (x : H) (a : ι → 𝕜), Summable (fun i => ‖a i‖^2) → HasSum (fun i => a i • e i) x →
            Summable (fun i => ‖a i - ⟪d i, x⟫_𝕜‖^2) ∧
            (∑' i, ‖a i‖^2) = (∑' i, ‖⟪d i, x⟫_𝕜‖^2) + ∑' i, ‖a i - ⟪d i, x⟫_𝕜‖^2) ∧
    ∀ e : ι → H, IsFrame 𝕜 e 1 1 → (∀ i, ‖e i‖ = 1) →
      Orthonormal 𝕜 e ∧ ⊤ ≤ (span 𝕜 (Set.range e)).topologicalClosure := by
  refine ⟨fun e A B h => ?_, fun e h h1 => tight h h1⟩
  choose d hd using fun i => (S_bij h).2 (e i)
  refine ⟨S h, ⟨S_sum h, ?_, S_bij h, fun x => ⟨‖T h x‖^2, ?_, ?_, ?_⟩⟩, d, hd,
    ⟨dual_frame h hd, expand h hd⟩, smallest h hd⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    exact S_adj h
  · rw [← S_adj, S_form]
  · rw [T_sq]; exact h.lower x
  · rw [T_sq]; exact h.upper x

end
end Arche.Lessons.Wavelets.Frames
