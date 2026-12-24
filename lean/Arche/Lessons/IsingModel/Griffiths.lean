import Arche.Lessons.IsingModel.Expansion
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! `prob.ising.griffiths.proof`: expand, and compare two copies. -/

noncomputable section
namespace Arche.Lessons.IsingModel.Griffiths
open Finset Arche.Lessons.IsingModel.Expansion

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The exponent of the weight. -/
def energy (J : Finset V → ℝ) (σ : V → Bool) : ℝ := ∑ C with C.Nonempty, J C * mon σ C

/-- The powers of the exponent, multiplied out: all sums are at least zero. -/
lemma powers (J : Finset V → ℝ) (nonneg : ∀ C, C.Nonempty → 0 ≤ J C) (m : ℕ) (A : Finset V) :
    0 ≤ ∑ σ, mon σ A * energy J σ ^ m := by
  induction m generalizing A with
  | zero =>
    simp only [pow_zero, mul_one, sum_mon]
    split_ifs <;> positivity
  | succ m ih =>
    have : ∑ σ, mon σ A * energy J σ ^ (m + 1) =
        ∑ C with C.Nonempty, J C * ∑ σ, mon σ (symmDiff A C) * energy J σ ^ m := by
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun σ _ => ?_
      rw [pow_succ]
      conv_lhs => rw [energy.eq_1 J σ]
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun C _ => ?_
      rw [← mon_mul, energy]
      ring
    rw [this]
    exact sum_nonneg fun C hC => mul_nonneg (nonneg C (mem_filter.mp hC).2) (ih _)

/-- Step 1, before the division by `Z`. -/
lemma step1 (J : Finset V → ℝ) (nonneg : ∀ C, C.Nonempty → 0 ≤ J C) (A : Finset V) :
    0 ≤ ∑ σ, mon σ A * weight J σ := by
  have series (σ : V → Bool) :
      HasSum (fun m : ℕ => mon σ A * (energy J σ ^ m / m.factorial)) (mon σ A * weight J σ) := by
    refine HasSum.mul_left _ ?_
    have := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (energy J σ)
    rwa [← Real.exp_eq_exp_ℝ] at this
  refine (hasSum_sum fun σ (_ : σ ∈ univ) => series σ).nonneg fun m => ?_
  have : ∑ σ, mon σ A * (energy J σ ^ m / m.factorial) =
      (∑ σ, mon σ A * energy J σ ^ m) / m.factorial := by
    rw [sum_div]; exact sum_congr rfl fun σ _ => by ring
  rw [this]
  exact div_nonneg (powers J nonneg m A) (by positivity)

/-- For fixed `σ` the product with `σ` runs through all configurations. -/
def twist (σ : V → Bool) : (V → Bool) ≃ (V → Bool) where
  toFun ρ x := σ x == ρ x
  invFun ρ x := σ x == ρ x
  left_inv ρ := by ext x; cases h : σ x <;> cases k : ρ x <;> simp [h, k]
  right_inv ρ := by ext x; cases h : σ x <;> cases k : ρ x <;> simp [h, k]

omit [Fintype V] [DecidableEq V] in
lemma mon_twist (σ ρ : V → Bool) (C : Finset V) : mon (twist σ ρ) C = mon σ C * mon ρ C := by
  simp [mon, twist, sp_beq, prod_mul_distrib]

omit [DecidableEq V] in
/-- Two copies of the model become one model for each `ρ`. -/
lemma weight_twist (J : Finset V → ℝ) (σ ρ : V → Bool) :
    weight J σ * weight J (twist σ ρ) = weight (fun C => J C * (1 + mon ρ C)) σ := by
  rw [weight, weight, weight, ← Real.exp_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun C _ => ?_
  rw [mon_twist]; ring

/-- Step 2. -/
lemma step2 (J : Finset V → ℝ) (nonneg : ∀ C, C.Nonempty → 0 ≤ J C) (A B : Finset V) :
    avg J (fun σ => mon σ A) * avg J (fun σ => mon σ B) ≤
      avg J (fun σ => mon σ A * mon σ B) := by
  have copies : (∑ σ, mon σ A * mon σ B * weight J σ) * part J -
      (∑ σ, mon σ A * weight J σ) * (∑ σ, mon σ B * weight J σ) =
      ∑ σ, ∑ τ, mon σ A * (mon σ B - mon τ B) * (weight J σ * weight J τ) := by
    rw [part, sum_mul_sum, sum_mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun σ _ => ?_
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun τ _ => by ring
  have change : ∑ σ, ∑ τ, mon σ A * (mon σ B - mon τ B) * (weight J σ * weight J τ) =
      ∑ ρ, (1 - mon ρ B) *
        ∑ σ, mon σ A * mon σ B * weight (fun C => J C * (1 + mon ρ C)) σ := by
    simp_rw [mul_sum]
    rw [sum_comm (s := (univ : Finset (V → Bool)))
      (f := fun ρ σ => (1 - mon ρ B) *
        (mon σ A * mon σ B * weight (fun C => J C * (1 + mon ρ C)) σ))]
    refine sum_congr rfl fun σ _ => ?_
    rw [← (twist σ).sum_comp]
    refine sum_congr rfl fun ρ _ => ?_
    rw [weight_twist, mon_twist]; ring
  have pos : 0 ≤ ∑ ρ, (1 - mon ρ B) *
      ∑ σ, mon σ A * mon σ B * weight (fun C => J C * (1 + mon ρ C)) σ := by
    refine sum_nonneg fun ρ _ => mul_nonneg (by linarith [mon_le ρ B]) ?_
    simp_rw [mon_mul]
    exact step1 _ (fun C hC => mul_nonneg (nonneg C hC) (by linarith [le_mon ρ C])) _
  rw [← change, ← copies] at pos
  have Z := part_pos J
  rw [avg, avg, avg, div_mul_div_comm, div_le_div_iff₀ (mul_pos Z Z) Z]
  nlinarith

/-- The interaction between `J` and `J'`. -/
def between (J J' : Finset V → ℝ) (s : ℝ) (C : Finset V) : ℝ := J C + s * (J' C - J C)

omit [DecidableEq V] in
lemma deriv_weight (J J' : Finset V → ℝ) (σ : V → Bool) (s : ℝ) :
    HasDerivAt (fun s => weight (between J J' s) σ)
      (weight (between J J' s) σ * ∑ C with C.Nonempty, (J' C - J C) * mon σ C) s := by
  refine HasDerivAt.exp (HasDerivAt.fun_sum fun C _ => HasDerivAt.mul_const ?_ _)
  simpa [between] using ((hasDerivAt_id s).mul_const (J' C - J C)).const_add (J C)

/-- The derivative of an average, by the rule for a quotient. -/
lemma deriv_avg (J J' : Finset V → ℝ) (A : Finset V) (s : ℝ) :
    HasDerivAt (fun s => avg (between J J' s) (fun σ => mon σ A))
      (∑ C with C.Nonempty, (J' C - J C) *
        (avg (between J J' s) (fun σ => mon σ A * mon σ C) -
          avg (between J J' s) (fun σ => mon σ A) * avg (between J J' s) (fun σ => mon σ C))) s := by
  have Z := part_pos (between J J' s)
  have num : HasDerivAt (fun s => ∑ σ, mon σ A * weight (between J J' s) σ)
      (∑ C with C.Nonempty, (J' C - J C) *
        ∑ σ, mon σ A * mon σ C * weight (between J J' s) σ) s := by
    refine (HasDerivAt.fun_sum fun σ (_ : σ ∈ univ) =>
      (deriv_weight J J' σ s).const_mul (mon σ A)).congr_deriv ?_
    simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun C _ => sum_congr rfl fun σ _ => by ring
  have den : HasDerivAt (fun s => part (between J J' s))
      (∑ C with C.Nonempty, (J' C - J C) * ∑ σ, mon σ C * weight (between J J' s) σ) s := by
    refine (HasDerivAt.fun_sum fun σ (_ : σ ∈ univ) => deriv_weight J J' σ s).congr_deriv ?_
    simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun C _ => sum_congr rfl fun σ _ => by ring
  refine (num.div den Z.ne').congr_deriv ?_
  rw [sum_mul, mul_sum, ← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun C _ => ?_
  simp only [avg]
  field_simp

/-- `prob.ising.griffiths.proof`: the three inequalities, for interactions between arbitrary
nonempty sets. The value `J ∅` plays no role. -/
theorem certificate (J : Finset V → ℝ) (nonneg : ∀ C, C.Nonempty → 0 ≤ J C) (A B : Finset V) :
    0 ≤ avg J (fun σ => mon σ A) ∧
    avg J (fun σ => mon σ A) * avg J (fun σ => mon σ B) ≤ avg J (fun σ => mon σ A * mon σ B) ∧
    ∀ J' : Finset V → ℝ, (∀ C, C.Nonempty → J C ≤ J' C) →
      avg J (fun σ => mon σ A) ≤ avg J' (fun σ => mon σ A) := by
  refine ⟨div_nonneg (step1 J nonneg A) (part_pos J).le, step2 J nonneg A B, fun J' le => ?_⟩
  -- Step 3
  have mono : MonotoneOn (fun s => avg (between J J' s) (fun σ => mon σ A)) (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun s _ => (deriv_avg J J' A s).continuousAt.continuousWithinAt)
      (fun s _ => (deriv_avg J J' A s).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [interior_Icc] at hs
    rw [(deriv_avg J J' A s).deriv]
    refine sum_nonneg fun C hC => ?_
    have hC := (mem_filter.mp hC).2
    refine mul_nonneg (sub_nonneg.mpr (le C hC)) (sub_nonneg.mpr (step2 _ (fun D hD => ?_) A C))
    exact add_nonneg (nonneg D hD) (mul_nonneg hs.1.le (sub_nonneg.mpr (le D hD)))
  have := mono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  have e0 : between J J' 0 = J := by ext C; simp [between]
  have e1 : between J J' 1 = J' := by ext C; simp [between]
  simpa only [e0, e1] using this

end Arche.Lessons.IsingModel.Griffiths
