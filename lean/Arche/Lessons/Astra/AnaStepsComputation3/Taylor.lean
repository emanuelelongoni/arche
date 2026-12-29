import Mathlib
namespace Arche.Lessons.Astra.AnaStepsComputation3.Taylor
open Set
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def update (h : ℝ) (x₀ x₁ v₀ v₁ : V) :=
  (-4:ℝ) • x₁ + (5:ℝ) • x₀ + h • ((4:ℝ) • v₁ + (2:ℝ) • v₀)

def cubic (A B C D : V) (x : ℝ) := A + x • B + x^2 • C + x^3 • D

lemma cubicDeriv (A B C D : V) (x : ℝ) :
    deriv (cubic A B C D) x = B + (2*x) • C + (3*x^2) • D := by
  have hx := hasDerivAt_id' x
  have p := ((((hx.smul_const B).const_add A).add ((hx.pow 2).smul_const C)).add
    ((hx.pow 3).smul_const D)).deriv
  simpa [Pi.pow_def] using! p

theorem cubicExact (A B C D : V) (t h : ℝ) :
    cubic A B C D (t+2*h) = update h (cubic A B C D t) (cubic A B C D (t+h))
      (deriv (cubic A B C D) t) (deriv (cubic A B C D) (t+h)) := by
  rw [cubicDeriv,cubicDeriv]
  unfold cubic update
  module

variable {a b : ℝ} {y : ℝ → V}

/-- Move the expansion centre throughout the whole interval. The compact
bound for the highest derivative is taken once for all centres and steps. -/
lemma uniformTaylor (n : ℕ) (hab : a < b) (hy : ContDiffOn ℝ (n + 1) y (Icc a b)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t h : ℝ, 0 < h → a ≤ t → t+h ≤ b →
      ‖y (t+h) - taylorWithinEval y n (Icc a b) t (t+h)‖ ≤ C*h^(n+1) := by
  have hu := uniqueDiffOn_Icc hab
  have hc : ContinuousOn (iteratedDerivWithin (n+1) y (Icc a b)) (Icc a b) :=
    hy.continuousOn_iteratedDerivWithin (by simp) hu
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hm := (norm_nonneg _).trans (hM a (left_mem_Icc.mpr hab.le))
  refine ⟨(n.factorial:ℝ)⁻¹*M, by positivity, ?_⟩
  intro t h hh ht he
  have sub : Icc t (t+h) ⊆ Icc a b := Icc_subset_Icc ht he
  have d := hy.differentiableOn_iteratedDerivWithin (m := n) (mod_cast n.lt_succ_self) hu
  let p := fun s => taylorWithinEval y n (Icc a b) s (t+h)
  let v := fun s => ((n.factorial:ℝ)⁻¹ * (t+h-s)^n) • iteratedDerivWithin (n+1) y (Icc a b) s
  have dp : ∀ s ∈ Icc t (t+h), HasDerivWithinAt p (v s) (Icc t (t+h)) s :=
    fun s hs => (hasDerivWithinAt_taylorWithinEval_at_Icc _ hab (sub hs) hy.of_succ d).mono sub
  have bound : ∀ s ∈ Ico t (t+h), ‖v s‖ ≤ (n.factorial:ℝ)⁻¹*h^n*M := by
    intro s hs
    have hu' := sub_nonneg.mpr hs.2.le
    unfold v
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (n.factorial:ℝ)⁻¹ * (t+h-s)^n)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu'
      (by linarith [hs.1] : t+h-s ≤ h) n) (by positivity))
      (hM s (sub (Ico_subset_Icc_self hs))) (norm_nonneg _) (by positivity)
  have e := norm_image_sub_le_of_norm_deriv_le_segment' dp bound (t+h)
    (right_mem_Icc.mpr (by linarith))
  simp only [p,taylorWithinEval_self] at e
  exact e.trans_eq (by ring)

lemma cancellation (s : Set ℝ) (t h : ℝ) :
    taylorWithinEval y 3 s t (t+2*h) =
      update h (y t) (taylorWithinEval y 3 s t (t+h)) (derivWithin y s t)
        (taylorWithinEval (derivWithin y s) 2 s t (t+h)) := by
  norm_num [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_succ',
    Nat.factorial, update]
  module

theorem localError (hy : ContDiffOn ℝ 4 y (Icc a b)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t h : ℝ, 0 < h → a ≤ t → t+2*h ≤ b →
      ‖y (t+2*h) - update h (y t) (y (t+h)) (derivWithin y (Icc a b) t)
        (derivWithin y (Icc a b) (t+h))‖ ≤ C*h^4 := by
  by_cases hab : a < b
  · have hd : ContDiffOn ℝ 3 (derivWithin y (Icc a b)) (Icc a b) :=
      hy.derivWithin (uniqueDiffOn_Icc hab) (by norm_num)
    obtain ⟨K,hK,k⟩ := uniformTaylor 3 hab (y := y) (by norm_num; exact hy)
    obtain ⟨L,hL,l⟩ := uniformTaylor 2 hab (y := derivWithin y (Icc a b)) (by norm_num; exact hd)
    refine ⟨20*K+4*L, by positivity, ?_⟩
    intro t h hh ht he
    have mid : t+h ≤ b := by linarith
    let s := Icc a b
    let v := derivWithin y s
    let p := taylorWithinEval y 3 s t
    let q := taylorWithinEval v 2 s t
    have eq : y (t+2*h) - update h (y t) (y (t+h)) (v t) (v (t+h)) =
        y (t+2*h) - p (t+2*h) + (4:ℝ) • (y (t+h) - p (t+h)) -
          (4*h) • (v (t+h) - q (t+h)) := by
      unfold p
      rw [cancellation]
      unfold q v update
      module
    rw [eq]
    apply (norm_sub_le _ _).trans
    apply (add_le_add (norm_add_le _ _) le_rfl).trans
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4),
      Real.norm_of_nonneg (by positivity : 0 ≤ 4*h)]
    apply (add_le_add (add_le_add (k t (2*h) (by positivity) ht he)
      (mul_le_mul_of_nonneg_left (k t h hh ht mid) (by norm_num : (0:ℝ) ≤ 4)))
      (mul_le_mul_of_nonneg_left (l t h hh ht mid) (by positivity : 0 ≤ 4*h))).trans_eq
    ring
  · exact ⟨0, le_rfl, fun t h hh ht he => by exfalso; linarith⟩

theorem both : (type_of% (@cubicExact)) ∧ (type_of% (@localError)) :=
  ⟨@cubicExact, @localError⟩

end
end Arche.Lessons.Astra.AnaStepsComputation3.Taylor
