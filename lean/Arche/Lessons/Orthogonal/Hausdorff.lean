import Mathlib
open MeasureTheory Filter Topology Polynomial Finset
noncomputable section
namespace Arche.Lessons.Orthogonal.Hausdorff

abbrev I := Set.Icc (0:ℝ) 1
def L (m : ℕ → ℝ) := (basisMonomials ℝ).constr ℝ m
lemma LX (m : ℕ → ℝ) (i : ℕ) : L m (X^i) = m i := by
  have h := (basisMonomials ℝ).constr_basis ℝ m i
  simpa [coe_basisMonomials, ← C_mul_X_pow_eq_monomial, L] using h

def D (m : ℕ → ℝ) (n k : ℕ) :=
  ∑ j ∈ range (k+1), (-1:ℝ)^j * k.choose j * m (n+j)

lemma diff (m : ℕ → ℝ) (n k : ℕ) :
    L m (X^n * (1-X)^k) = D m n k := by
  rw [sub_eq_neg_add, add_pow, mul_sum, map_sum]
  apply sum_congr rfl
  intro j _
  rw [show (X:ℝ[X])^n * ((-X)^j * 1^(k-j) * ↑(k.choose j)) =
      ((-1:ℝ)^j * k.choose j) • (X^(n+j) : ℝ[X]) by
        rw [smul_eq_C_mul, map_mul, map_pow, map_natCast, pow_add]; simp; ring]
  rw [map_smul, LX, smul_eq_mul]

def w (m : ℕ → ℝ) (n k : ℕ) := (n.choose k : ℝ) * D m k (n-k)
def q (n i k : ℕ) : ℝ := (k.choose i : ℝ) / n.choose i

lemma binomial (m : ℕ → ℝ) {n i : ℕ} (hi : i ≤ n) :
    ∑ k ∈ range (n+1), w m n k * q n i k = m i := by
  rw [show n+1 = i+(n-i+1) by omega, sum_range_add,
    sum_eq_zero (s := range i) (by
      intro k hk
      simp [q, Nat.choose_eq_zero_of_lt (mem_range.mp hk)]), zero_add]
  conv_rhs => rw [← LX m i, ← mul_one (X^i : ℝ[X]), ← bernsteinPolynomial.sum ℝ (n-i),
    mul_sum, map_sum]
  apply sum_congr rfl
  intro k _
  have h : (n.choose (i+k) : ℝ) * (i+k).choose i =
      (n.choose i : ℝ) * (n-i).choose k := by
    exact_mod_cast (show n.choose (i+k) * (i+k).choose i = n.choose i * (n-i).choose k by
      rw [Nat.choose_mul (Nat.le_add_right i k), Nat.add_sub_cancel_left])
  have hn : (n.choose i : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi).ne'
  rw [show (X:ℝ[X])^i * bernsteinPolynomial ℝ (n-i) k =
      ((n-i).choose k : ℝ) • ((X:ℝ[X])^(i+k) * (1-X)^(n-(i+k))) by
        rw [bernsteinPolynomial, smul_eq_C_mul, map_natCast, pow_add, Nat.sub_sub]; ring,
    map_smul, diff, smul_eq_mul, w, q]
  field_simp
  linear_combination D m (i+k) (n-(i+k)) * h

lemma raiseQ (n i k : ℕ) (hi : i < n) :
    (k:ℝ)/n * q n i k = (i:ℝ)/n * q n i k + (1-(i:ℝ)/n) * q n (i+1) k := by
  by_cases hk : k < i
  · simp [q, Nat.choose_eq_zero_of_lt hk, Nat.choose_eq_zero_of_lt (show k < i+1 by omega)]
  have step (a : ℕ) (ha : i ≤ a) :
      (a.choose (i+1):ℝ) * (i+1:ℝ) = (a.choose i : ℝ) * (a-i:ℝ) := by
    simpa [Nat.cast_sub ha] using congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq a i)
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have h₀ : (n.choose i : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi.le).ne'
  have h₁ : (n.choose (i+1) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi).ne'
  unfold q
  field_simp
  apply mul_right_cancel₀ (show (i:ℝ)+1 ≠ 0 by positivity)
  linear_combination (k.choose i:ℝ) * (k-i:ℝ) * step n hi.le -
    (n.choose i:ℝ) * (n-i:ℝ) * step k (by omega)

def S (m : ℕ → ℝ) (r i n : ℕ) :=
  ∑ k ∈ range (n+1), w m n k * ((k:ℝ)/n)^r * q n i k

lemma triangular (m : ℕ → ℝ) (r i : ℕ) :
    Tendsto (S m r i) atTop (𝓝 (m (i+r))) := by
  induction r generalizing i with
  | zero =>
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop i] with n hn
    simp [S, binomial m hn]
  | succ r ih =>
    have t : Tendsto (fun n : ℕ => (i:ℝ)/n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have u := (t.mul (ih i)).add ((tendsto_const_nhds (x := (1:ℝ)) |>.sub t).mul (ih (i+1)))
    rw [zero_mul, zero_add, sub_zero, one_mul, show i+1+r = i+r.succ by omega] at u
    apply u.congr'
    filter_upwards [eventually_gt_atTop i] with n hn
    simp only [S, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    rw [pow_succ]
    linear_combination -(w m n k * ((k:ℝ)/n)^r) * raiseQ n i k hn

def grid (n k : ℕ) : I :=
  ⟨min ((k:ℝ)/n) 1, le_min (by positivity) zero_le_one, min_le_right _ _⟩

def discrete (m : ℕ → ℝ) (n : ℕ) : FiniteMeasure I :=
  ⟨∑ k ∈ range (n+1), ENNReal.ofReal (w m n k) • Measure.dirac (grid n k), by
    refine ⟨?_⟩; rw [sum_apply]; simp⟩

def moments (μ : FiniteMeasure I) (r : ℕ) := ∫ x : I, (x:ℝ)^r ∂(μ : Measure I)

lemma formula {m : ℕ → ℝ} (h : ∀ n k, 0 ≤ D m n k) (r n : ℕ) :
    moments (discrete m n) r = S m r 0 n := by
  unfold moments discrete
  change (∫ x : I, (x:ℝ)^r ∂(∑ k ∈ range (n+1),
    ENNReal.ofReal (w m n k) • Measure.dirac (grid n k))) = _
  rw [integral_finsetSum_measure]
  · apply sum_congr rfl
    intro k hk
    have hw : 0 ≤ w m n k := mul_nonneg (by positivity) (h _ _)
    have hg : (k:ℝ)/n ≤ 1 := by
      by_cases hn : n = 0
      · simp [hn]
      apply (div_le_one (by positivity : (0:ℝ) < n)).mpr
      exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hk)
    simp [integral_smul_measure, ENNReal.toReal_ofReal hw, grid, min_eq_left hg, q]
  · intro k _
    exact (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

lemma poly {μ : FiniteMeasure I} (p : ℝ[X]) :
    (∫ x : I, eval (x:ℝ) p ∂(μ : Measure I)) = L (moments μ) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add, map_add, ← hp, ← hq]
    apply integral_add <;> exact (by fun_prop : Continuous _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, LX]
    simp [smul_eq_C_mul, integral_const_mul, moments, smul_eq_mul]

lemma cont (μ : FiniteMeasure I) :
    Continuous (fun f : C(I,ℝ) => ∫ x, f x ∂(μ : Measure I)) := by
  apply LipschitzWith.continuous (K := μ.mass)
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [dist_eq_norm, dist_eq_norm, ← integral_sub
    (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)), mul_comm]
  exact norm_integral_le_of_norm_le_const
    (ae_of_all _ fun x => (f-g).norm_coe_le_norm x)

lemma unique {μ ν : FiniteMeasure I} (h : moments μ = moments ν) : μ = ν := by
  apply FiniteMeasure.ext_of_forall_integral_eq
  intro f
  apply closure_minimal _ (isClosed_eq (cont μ) (cont ν))
    (continuousMap_mem_polynomialFunctions_closure 0 1 f.toContinuousMap)
  rintro _ ⟨p,_,rfl⟩
  exact (poly (μ := μ) p).trans (by rw [h]; exact (poly (μ := ν) p).symm)

/-- ana.orthogonal.hausdorff.proof. Binomial measures and their unique moment limit. -/
theorem hausdorff (m : ℕ → ℝ) :
    (∃! μ : FiniteMeasure I, moments μ = m) ↔ ∀ n k, 0 ≤ D m n k := by
  constructor
  · rintro ⟨μ,rfl,_⟩ n k
    rw [← diff, ← poly]
    apply integral_nonneg
    intro x
    simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_one]
    exact mul_nonneg (pow_nonneg x.property.1 _) (pow_nonneg (sub_nonneg.mpr x.property.2) _)
  intro h
  have mass (n : ℕ) : (discrete m n).mass = (discrete m 0).mass := by
    have e (j : ℕ) : ((discrete m j).mass : ℝ) = m 0 := by
      have t := formula h 0 j
      simp [S, binomial m (Nat.zero_le j), moments] at t
      exact t
    exact NNReal.eq ((e n).trans (e 0).symm)
  have hc : Continuous moments := by
    apply continuous_pi
    intro r
    exact FiniteMeasure.continuous_integral_boundedContinuousFunction
      (BoundedContinuousFunction.mkOfCompact ⟨fun x : I => (x:ℝ)^r, by fun_prop⟩)
  have ht : Tendsto (fun n => moments (discrete m n)) atTop (𝓝 m) := by
    apply tendsto_pi_nhds.mpr
    intro r
    simp only [formula h]
    simpa using triangular m r 0
  have closed := ((isCompact_setOfPred_finiteMeasure_eq_of_compactSpace I
    (discrete m 0).mass).image hc).isClosed
  obtain ⟨μ,_,he⟩ := closed.mem_of_tendsto ht
    (Eventually.of_forall fun n => ⟨discrete m n, mass n, rfl⟩)
  exact ⟨μ,he,fun _ e => unique (e.trans he.symm)⟩

end Arche.Lessons.Orthogonal.Hausdorff
