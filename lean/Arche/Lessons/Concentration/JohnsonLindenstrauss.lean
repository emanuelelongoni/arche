import Mathlib.Analysis.InnerProductSpace.PiL2
import Arche.Lessons.Concentration.Shared
import Arche.Lessons.Concentration.ChiSquare

noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped Classical
namespace Arche.Lessons.Concentration.JohnsonLindenstrauss

variable {k d : ℕ}

/-- The law of a `k × d` matrix with independent standard Gaussian entries. -/
def law (k d : ℕ) : Measure (Fin k → Fin d → ℝ) :=
  Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1

instance : IsProbabilityMeasure (law k d) := by unfold law; infer_instance

/-- The linear map `A = G/√k`. -/
def map (G : Fin k → Fin d → ℝ) : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) where
  toFun v := WithLp.toLp 2 fun i => (∑ j, G i j * v j) / √k
  map_add' v w := by
    ext i
    simp [mul_add, Finset.sum_add_distrib, add_div]
  map_smul' c v := by
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, ← mul_div_assoc, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

/-- Step 1: one vector. The squares of the coordinates of `Gv/|v|` form the sum of
`prob.concentration.chi-square`. -/
theorem one (hk : 1 ≤ k) {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) {ε : ℝ} (h0 : 0 < ε)
    (h1 : ε < 1) :
    (law k d).real {G | ¬ ((1 - ε) * ‖v‖ ^ 2 ≤ ‖map G v‖ ^ 2 ∧
      ‖map G v‖ ^ 2 ≤ (1 + ε) * ‖v‖ ^ 2)} < 2 * exp (-(k * ε ^ 2 / 12)) := by
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  have v0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let w : Fin d → ℝ := fun j => v j / ‖v‖
  have unit : ∑ j, w j ^ 2 = 1 := by
    simp only [w, div_pow, ← Finset.sum_div]
    rw [EuclideanSpace.norm_sq_eq]
    simp only [norm_eq_abs, sq_abs]
    refine div_self ?_
    have := EuclideanSpace.norm_sq_eq v
    simp only [norm_eq_abs, sq_abs] at this
    rw [← this]; positivity
  let g : (Fin d → ℝ) → ℝ := fun x => ∑ j, w j * x j
  have gm : Measurable g := by fun_prop
  let Z : Fin k → (Fin k → Fin d → ℝ) → ℝ := fun i G => g (G i)
  have Zm (i) : Measurable (Z i) := gm.comp (measurable_pi_apply i)
  have Zl (i) : (law k d).map (Z i) = gaussianReal 0 1 := by
    have e : (law k d).map (fun G => G i) = Measure.pi fun _ : Fin d => gaussianReal 0 1 :=
      (measurePreserving_eval (fun _ : Fin k => Measure.pi fun _ : Fin d => gaussianReal 0 1) i).map_eq
    have c : (law k d).map (Z i) = ((law k d).map fun G => G i).map g :=
      (Measure.map_map gm (measurable_pi_apply i)).symm
    rw [c, e, ChiSquare.combination, unit]; simp
  have ind : iIndepFun Z (law k d) := iIndepFun_pi (X := fun _ => g) fun _ => gm.aemeasurable
  have len (G : Fin k → Fin d → ℝ) : ∑ i, Z i G ^ 2 = k * ‖map G v‖ ^ 2 / ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [norm_eq_abs, sq_abs, map, LinearMap.coe_mk, AddHom.coe_mk, div_pow,
      sq_sqrt k0.le, ← Finset.sum_div]
    rw [mul_div_cancel₀ _ k0.ne', Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← div_pow, Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by simp only [w]; ring
  have cover : {G | ¬ ((1 - ε) * ‖v‖ ^ 2 ≤ ‖map G v‖ ^ 2 ∧ ‖map G v‖ ^ 2 ≤ (1 + ε) * ‖v‖ ^ 2)} ⊆
      {G | (1 + ε) * k ≤ ∑ i, Z i G ^ 2} ∪ {G | ∑ i, Z i G ^ 2 ≤ (1 - ε) * k} := by
    intro G hG
    have v2 : 0 < ‖v‖ ^ 2 := by positivity
    simp only [mem_union, mem_ofPred_eq, len, le_div_iff₀ v2, div_le_iff₀ v2] at hG ⊢
    rcases not_and_or.mp hG with h | h
    · right; nlinarith
    · left; nlinarith
  refine ((measureReal_mono cover).trans (measureReal_union_le _ _)).trans_lt ?_
  have a := ChiSquare.large Zm Zl ind h0 h1
  have b := ChiSquare.small Zm Zl ind h0 h1
  have : exp (-(k * ε ^ 2 / 4)) < exp (-(k * ε ^ 2 / 12)) :=
    exp_lt_exp.mpr (by nlinarith [mul_pos k0 (pow_pos h0 2)])
  linarith

/-- prob.concentration.johnson-lindenstrauss.proof. Step 2: all pairs. -/
theorem johnsonLindenstrauss {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1)
    (X : Finset (EuclideanSpace ℝ (Fin d))) (hX : 2 ≤ X.card)
    (hk : 24 * log X.card / ε ^ 2 ≤ k) :
    ∃ A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin k), ∀ x ∈ X, ∀ y ∈ X,
      (1 - ε) * ‖x - y‖ ^ 2 ≤ ‖A x - A y‖ ^ 2 ∧ ‖A x - A y‖ ^ 2 ≤ (1 + ε) * ‖x - y‖ ^ 2 := by
  let N := X.card
  have N2 : (2 : ℝ) ≤ N := by exact_mod_cast hX
  have l0 : 0 < log N := log_pos (by linarith)
  have k0 : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk
  have k1 : 1 ≤ k := by exact_mod_cast k0
  let x : Fin N → EuclideanSpace ℝ (Fin d) := fun a => (X.equivFin.symm a).1
  have inj : Function.Injective x := Subtype.val_injective.comp X.equivFin.symm.injective
  let good (G : Fin k → Fin d → ℝ) (v : EuclideanSpace ℝ (Fin d)) : Prop :=
    (1 - ε) * ‖v‖ ^ 2 ≤ ‖map G v‖ ^ 2 ∧ ‖map G v‖ ^ 2 ≤ (1 + ε) * ‖v‖ ^ 2
  let bad : Set (Fin k → Fin d → ℝ) :=
    ⋃ p ∈ Finset.univ.filter fun p : Fin N × Fin N => p.1 < p.2, {G | ¬ good G (x p.1 - x p.2)}
  have small : (law k d).real bad < 1 := by
    have le : (law k d).real bad ≤ N * (N - 1) * exp (-(k * ε ^ 2 / 12)) := by
      refine (measureReal_biUnion_finset_le _ _).trans ?_
      refine (Finset.sum_le_sum fun p hp => (one k1 (sub_ne_zero.mpr
        (inj.ne (Finset.mem_filter.mp hp).2.ne)) h0 h1).le).trans (le_of_eq ?_)
      rw [Finset.sum_const, nsmul_eq_mul, ← Shared.two_mul_pairs]; ring
    have ex : exp (-(k * ε ^ 2 / 12)) ≤ ((N : ℝ) * N)⁻¹ := by
      rw [div_le_iff₀ (by positivity)] at hk
      rw [← exp_log (by positivity : (0 : ℝ) < N * N), ← exp_neg,
        log_mul (by positivity) (by positivity)]
      exact exp_le_exp.mpr (by simp only [N]; linarith)
    calc _ ≤ _ := le
      _ ≤ N * (N - 1) * ((N : ℝ) * N)⁻¹ :=
        mul_le_mul_of_nonneg_left ex (mul_nonneg (by linarith) (by linarith))
      _ < 1 := by
        rw [mul_inv_lt_iff₀ (by positivity)]; nlinarith
  obtain ⟨G, hG⟩ : ∃ G, G ∉ bad := by
    by_contra! h
    rw [eq_univ_of_forall h, probReal_univ] at small
    exact lt_irrefl _ small
  simp only [bad, mem_iUnion, not_exists, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_ofPred_eq, not_not] at hG
  have all (a b : Fin N) : good G (x a - x b) := by
    rcases lt_trichotomy a b with h | h | h
    · exact hG (a, b) h
    · simp [good, h]
    · have := hG (b, a) h
      simp only [good] at this ⊢
      rwa [← neg_sub (x b) (x a), map_neg, norm_neg, norm_neg]
  refine ⟨map G, fun u hu v hv => ?_⟩
  have := all (X.equivFin ⟨u, hu⟩) (X.equivFin ⟨v, hv⟩)
  simpa only [good, x, Equiv.symm_apply_apply, map_sub] using this

end Arche.Lessons.Concentration.JohnsonLindenstrauss
