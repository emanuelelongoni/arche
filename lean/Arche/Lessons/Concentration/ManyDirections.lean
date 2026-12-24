import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.InnerProductSpace.PiL2
import Arche.Lessons.Concentration.Shared
import Arche.Lessons.Concentration.FalsePairwise

noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped Classical RealInnerProductSpace
namespace Arche.Lessons.Concentration.ManyDirections

open FalsePairwise (sign sign_sq)

variable {n N : ℕ}

/-- `n` independent rounds; in each one every one of the `N` vectors gets a coordinate by its own
fair coin. So all `nN` signs are independent. -/
def law (n N : ℕ) : Measure (Fin n → Fin N → Bool) := Measure.pi fun _ => FalsePairwise.P N

instance : IsProbabilityMeasure (law n N) := by unfold law; infer_instance

/-- The random vector with the coordinates `± 1/√n`. -/
def vector (ω : Fin n → Fin N → Bool) (a : Fin N) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => sign (ω i a) / √n

lemma inner_vector (hn : 1 ≤ n) (ω : Fin n → Fin N → Bool) (a b : Fin N) :
    n * ⟪vector ω a, vector ω b⟫ = ∑ i, sign (ω i a) * sign (ω i b) := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [vector, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := mul_self_sqrt h.le
  field_simp
  rw [sq, this]
  ring

lemma inner_self (hn : 1 ≤ n) (ω : Fin n → Fin N → Bool) (a : Fin N) :
    ⟪vector ω a, vector ω a⟫ = (1 : ℝ) := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  have := inner_vector hn ω a a
  simp only [sign_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  exact mul_left_cancel₀ h.ne' this

/-- The bound for the sum of the independent signs `n u_i v_i`, or of their negatives. -/
lemma tail (hn : 1 ≤ n) {a b : Fin N} (hab : a ≠ b) {ε : ℝ} (hε : 0 ≤ ε) (δ : ℝ)
    (hδ : δ = 1 ∨ δ = -1) :
    (law n N).real {ω | ε * n ≤ ∑ i, δ * (sign (ω i a) * sign (ω i b))} ≤
      exp (-(ε ^ 2 * n / 2)) := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  let g : (Fin N → Bool) → ℝ := fun x => δ * (sign (x a) * sign (x b))
  have ind : iIndepFun (fun i (ω : Fin n → Fin N → Bool) => g (ω i)) (law n N) :=
    iIndepFun_pi (fun _ => (measurable_of_finite g).aemeasurable)
  have mean : ∫ x, g x ∂FalsePairwise.P N = 0 := by
    have : ∀ x, sign (x a) * sign (x b) = FalsePairwise.X {a, b} x := fun x => by
      simp [FalsePairwise.X, Finset.prod_pair hab]
    simp only [g, integral_const_mul, this]
    rw [FalsePairwise.X_mean (by simp), mul_zero]
  have sub (i : Fin n) : HasSubgaussianMGF (fun ω : Fin n → Fin N → Bool => g (ω i))
      ((‖(1 : ℝ) - (-1)‖₊ / 2) ^ 2) (law n N) := by
    refine hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      ((measurable_of_finite g).comp (measurable_pi_apply i)).aemeasurable
      (Filter.Eventually.of_forall fun ω => ?_) ?_
    · have : g (ω i) = 1 ∨ g (ω i) = -1 := by
        rcases hδ with rfl | rfl <;> cases h1 : ω i a <;> cases h2 : ω i b <;>
          simp [g, h1, h2, sign]
      rcases this with e | e <;> rw [e] <;> norm_num
    · have := integral_map (μ := law n N) (measurable_pi_apply i).aemeasurable
        (measurable_of_finite g).aestronglyMeasurable
      have e : (law n N).map (fun f => f i) = FalsePairwise.P N :=
        (measurePreserving_eval (fun _ : Fin n => FalsePairwise.P N) i).map_eq
      rw [← this, e, mean]
  have := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun ind (s := Finset.univ)
    (fun i _ => sub i) (mul_nonneg hε h.le)
  refine this.trans (le_of_eq ?_)
  have two : (‖(1 : ℝ) - (-1)‖₊ / 2) ^ 2 = 1 := by
    rw [← NNReal.coe_inj]; norm_num
  simp only [two, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    NNReal.coe_natCast]
  congr 1
  field_simp

/-- x.prob.concentration.many-directions.solution, step 1: two vectors. -/
theorem two (hn : 1 ≤ n) {a b : Fin N} (hab : a ≠ b) {ε : ℝ} (hε : 0 ≤ ε) :
    (law n N).real {ω | ε < |⟪vector ω a, vector ω b⟫|} ≤ 2 * exp (-(ε ^ 2 * n / 2)) := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  have cover : {ω | ε < |⟪vector ω a, vector ω b⟫|} ⊆
      {ω : Fin n → Fin N → Bool | ε * n ≤ ∑ i, 1 * (sign (ω i a) * sign (ω i b))} ∪
      {ω | ε * n ≤ ∑ i, -1 * (sign (ω i a) * sign (ω i b))} := by
    intro ω hω
    simp only [mem_union, mem_ofPred_eq, ← Finset.mul_sum, ← inner_vector hn] at hω ⊢
    rcases lt_abs.mp hω with h1 | h1
    · left; nlinarith
    · right; nlinarith
  refine (measureReal_mono cover).trans ((measureReal_union_le _ _).trans ?_)
  linarith [tail hn hab hε 1 (Or.inl rfl), tail hn hab hε (-1) (Or.inr rfl)]

/-- x.prob.concentration.many-directions.solution, step 2: many vectors. -/
theorem solution (hn : 1 ≤ n) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin n)), 1 / 2 * exp (ε ^ 2 * n / 4) ≤ S.card ∧
      (∀ u ∈ S, ‖u‖ = 1) ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → |⟪u, v⟫| ≤ ε := by
  let N := ⌈1 / 2 * exp (ε ^ 2 * n / 4)⌉₊
  have hN : 1 / 2 * exp (ε ^ 2 * n / 4) ≤ N := Nat.le_ceil _
  have N1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have unit (ω : Fin n → Fin N → Bool) (a) : ‖vector ω a‖ = 1 := by
    rw [norm_eq_sqrt_real_inner, inner_self hn, sqrt_one]
  rcases N1.eq_or_lt with e | N2
  · -- one vector is enough
    refine ⟨{vector (fun _ _ => true) ⟨0, N1⟩}, by simpa [← e] using hN, ?_, ?_⟩
    · intro u hu; rw [Finset.mem_singleton.mp hu]; exact unit _ _
    · intro u hu v hv h
      exact absurd ((Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hv).symm) h
  -- the probability that some pair fails
  let bad : Set (Fin n → Fin N → Bool) :=
    ⋃ p ∈ Finset.univ.filter fun p : Fin N × Fin N => p.1 < p.2,
      {ω | ε < |⟪vector ω p.1, vector ω p.2⟫|}
  have small : (law n N).real bad < 1 / 2 := by
    have le : (law n N).real bad ≤ N * (N - 1) * exp (-(ε ^ 2 * n / 2)) := by
      refine (measureReal_biUnion_finset_le _ _).trans ?_
      refine (Finset.sum_le_sum fun p hp =>
        two hn (Finset.mem_filter.mp hp).2.ne h0.le).trans (le_of_eq ?_)
      rw [Finset.sum_const, nsmul_eq_mul, ← Shared.two_mul_pairs]; ring
    have m1 : (N : ℝ) - 1 < 1 / 2 * exp (ε ^ 2 * n / 4) := by
      have := Nat.ceil_lt_add_one (a := 1 / 2 * exp (ε ^ 2 * n / 4)) (by positivity)
      linarith
    have m2 : (2 : ℝ) ≤ N := by exact_mod_cast N2
    have m3 : (N : ℝ) < exp (ε ^ 2 * n / 4) := by linarith
    refine le.trans_lt ?_
    have : (N : ℝ) * (N - 1) < exp (ε ^ 2 * n / 4) * (1 / 2 * exp (ε ^ 2 * n / 4)) :=
      mul_lt_mul'' m3 m1 (by linarith) (by linarith)
    calc _ < exp (ε ^ 2 * n / 4) * (1 / 2 * exp (ε ^ 2 * n / 4)) * exp (-(ε ^ 2 * n / 2)) :=
          mul_lt_mul_of_pos_right this (exp_pos _)
      _ = 1 / 2 * exp (ε ^ 2 * n / 4 + ε ^ 2 * n / 4 + -(ε ^ 2 * n / 2)) := by
          rw [exp_add, exp_add]; ring
      _ = 1 / 2 := by ring_nf; simp
  obtain ⟨ω, hω⟩ : ∃ ω, ω ∉ bad := by
    by_contra! h
    rw [eq_univ_of_forall h, probReal_univ] at small
    norm_num at small
  have good {a b : Fin N} (h : a ≠ b) : |⟪vector ω a, vector ω b⟫| ≤ ε := by
    simp only [bad, mem_iUnion, not_exists, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_ofPred_eq, not_lt] at hω
    rcases h.lt_or_gt with h | h
    · exact hω (a, b) h
    · rw [real_inner_comm]; exact hω (b, a) h
  have inj : Function.Injective (vector ω) := fun a b h => by
    by_contra hab
    have := good hab
    rw [← h, inner_self hn, abs_one] at this
    linarith
  refine ⟨Finset.univ.image (vector ω), ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]; exact hN
  · simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index]
    rintro _ a rfl; exact unit ω a
  · simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index]
    rintro _ a rfl _ b rfl h
    exact good fun e => h (congrArg _ e)

end Arche.Lessons.Concentration.ManyDirections
