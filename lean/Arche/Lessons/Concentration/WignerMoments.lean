import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Analysis.PSeries
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Order.Sym2
import Arche.Lessons.Concentration.WignerMean
import Arche.Lessons.Concentration.WignerTrees

/-!
Wigner's theorem on the moments of a random symmetric matrix, by closed walks. The walks are in
`WignerWalks`, the count of the walks around trees is in `WignerTrees`, and the means of the
products of entries are in `WignerMean`.
-/

namespace Arche.Lessons.Concentration.WignerMoments

set_option linter.unusedSectionVars false

open Finset MeasureTheory ProbabilityTheory Filter Topology
open WignerWalks WignerTrees WignerMean

/-! ### The trace as a sum over closed walks -/

section Trace

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem pow_entry (M : Matrix V V ℝ) (k : ℕ) (x z : V) :
    (M ^ (k + 1)) x z = ∑ u : Fin k → V, ∏ t : Fin (k + 1),
      M (Fin.cons (α := fun _ => V) x u t) (Fin.snoc (α := fun _ => V) u z t) := by
  induction k generalizing x with
  | zero => simp [Fin.snoc]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply, ← (Fin.consEquiv fun _ => V).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun y _ => ?_
    rw [ih, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [Fin.prod_univ_succ (n := k + 1)]
    simp [Fin.consEquiv, ← Fin.cons_snoc_eq_snoc_cons]

theorem trace_pow (M : Matrix V V ℝ) (m : ℕ) :
    (M ^ (m + 1)).trace = ∑ w : Fin (m + 1) → V, ∏ t, M (w t) (w (t + 1)) := by
  rw [Matrix.trace, ← (Fin.consEquiv fun _ => V).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [Matrix.diag, pow_entry]
  refine sum_congr rfl fun u _ => prod_congr rfl fun t _ => ?_
  congr 1
  induction t using Fin.lastCases with
  | last => simp [Fin.consEquiv]
  | cast t => simp [Fin.consEquiv, Fin.coeSucc_eq_succ]

end Trace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-! ### Means and covariances for matrices of a fixed size -/

section Fixed

variable {V : Type*} [Fintype V] [DecidableEq V] {X : Sym2 V → Ω → ℝ} {C : ℕ → ℝ} {m : ℕ}

/-- The sum over all closed walks of length `m + 1`. -/
def total (X : Sym2 V → Ω → ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  ∑ w : Fin (m + 1) → V, term X (edge w) ω

/-- Step 1. A walk with more than `(m + 1) / 2 + 1 / 2` vertices has the mean `1` if it goes around
a tree and uses each edge twice, and otherwise the mean `0`. -/
theorem mean_of_many (h : Entries X C μ) (w : Fin (m + 1) → V)
    (hw : m + 1 + 2 ≤ 2 * #(univ.image w)) :
    (Around w → ∫ ω, term X (edge w) ω ∂μ = 1) ∧
    (¬ Around w → ∫ ω, term X (edge w) ω ∂μ = 0) := by
  refine ⟨fun ha => twice h _ ha.edges.2, fun ha => ?_⟩
  by_cases h2 : ∀ t, 2 ≤ uses (edge w) (edge w t)
  · exact absurd ⟨le_antisymm (vertices w h2) hw, h2⟩ ha
  · push Not at h2
    obtain ⟨t, ht⟩ := h2
    have := uses_pos (edge w) t
    exact once h _ (edge w t) (by omega)

open Classical in
/-- Step 1, continued. The walks with fewer vertices contribute little. -/
theorem mean_total (h : Entries X C μ) :
    |∫ ω, total X m ω ∂μ - #{w : Fin (m + 1) → V | Around w}| ≤
      C (m + 1) * (Fintype.card V ^ ((m + 2) / 2) * ((m + 2) / 2 : ℕ) ^ (m + 1)) := by
  have h1 : ∫ ω, total X m ω ∂μ - #{w : Fin (m + 1) → V | Around w} =
      ∑ w : Fin (m + 1) → V, (∫ ω, term X (edge w) ω ∂μ - if Around w then 1 else 0) := by
    unfold total
    rw [integral_finsetSum _ fun w _ => term_integrable h _, sum_sub_distrib, sum_boole]
  have h2 (w : Fin (m + 1) → V) : |∫ ω, term X (edge w) ω ∂μ - if Around w then 1 else 0| ≤
      if #(univ.image w) ≤ (m + 2) / 2 then C (m + 1) else 0 := by
    by_cases hw : #(univ.image w) ≤ (m + 2) / 2
    · have ha : ¬ Around w := fun ha => by have := ha.1; omega
      rw [ite_eq_right ha, ite_eq_left hw, sub_zero]
      simpa using term_bound h (edge w)
    · rw [ite_eq_right hw]
      have := mean_of_many h w (by omega)
      by_cases ha : Around w
      · simp [ha, this.1 ha]
      · simp [ha, this.2 ha]
  rw [h1]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun w _ => h2 w).trans ?_)
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (h.nonneg _)
  have := few (ι := Fin (m + 1)) (V := V) ((m + 2) / 2)
  rw [Fintype.card_fin] at this
  exact_mod_cast this

theorem total_measurable (h : Entries X C μ) : Measurable (total X m) :=
  Finset.measurable_fun_sum _ fun _ _ => term_measurable h _

theorem total_sq (ω : Ω) : total X m ω ^ 2 = ∑ w : Fin (m + 1) → V, ∑ w' : Fin (m + 1) → V,
    term X (edge w) ω * term X (edge w') ω := by
  rw [total, sq, sum_mul_sum]

theorem mul_integrable (h : Entries X C μ) (w w' : Fin (m + 1) → V) :
    Integrable (fun ω => term X (edge w) ω * term X (edge w') ω) μ := by
  simp_rw [← term_sum]
  exact term_integrable h _

theorem total_memLp (h : Entries X C μ) : MemLp (total X m) 2 μ := by
  rw [memLp_two_iff_integrable_sq (total_measurable h).aestronglyMeasurable]
  simp_rw [total_sq]
  exact integrable_finsetSum _ fun w _ => integrable_finsetSum _ fun w' _ => mul_integrable h w w'

/-- Step 3. The covariance of two walks is `0`, unless they have together at most `m + 1`
vertices. -/
theorem cov_zero (h : Entries X C μ) (w w' : Fin (m + 1) → V)
    (hw : m + 1 < #(univ.image (Sum.elim w w'))) :
    ∫ ω, term X (edge w) ω * term X (edge w') ω ∂μ =
      (∫ ω, term X (edge w) ω ∂μ) * ∫ ω, term X (edge w') ω ∂μ := by
  by_cases hd : ∀ t t', edge w t ≠ edge w' t'
  · exact apart h _ _ hd
  · push Not at hd
    by_cases h2 : ∀ t, 2 ≤ uses (Sum.elim (edge w) (edge w')) (Sum.elim (edge w) (edge w') t)
    · exact absurd (pair_vertices w w' hd h2) (not_le.mpr hw)
    · push Not at h2
      obtain ⟨t, ht⟩ := h2
      have := uses_pos (Sum.elim (edge w) (edge w')) t
      exact lonely h _ _ (Sum.elim (edge w) (edge w') t) (by omega)

theorem cov_bound (h : Entries X C μ) (w w' : Fin (m + 1) → V) :
    ∫ ω, term X (edge w) ω * term X (edge w') ω ∂μ -
      (∫ ω, term X (edge w) ω ∂μ) * ∫ ω, term X (edge w') ω ∂μ ≤
      C (m + 1 + (m + 1)) + C (m + 1) ^ 2 := by
  have h1 := term_bound h (Sum.elim (edge w) (edge w'))
  simp_rw [term_sum] at h1
  rw [Fintype.card_sum, Fintype.card_fin] at h1
  have h2 := term_bound h (edge w)
  have h3 := term_bound h (edge w')
  rw [Fintype.card_fin] at h2 h3
  have h4 := mul_le_mul h2 h3 (abs_nonneg _) (h.nonneg _)
  rw [← abs_mul] at h4
  have := le_abs_self (∫ ω, term X (edge w) ω * term X (edge w') ω ∂μ)
  have := neg_abs_le ((∫ ω, term X (edge w) ω ∂μ) * ∫ ω, term X (edge w') ω ∂μ)
  nlinarith

theorem few_pairs : #{p : (Fin (m + 1) → V) × (Fin (m + 1) → V) |
    #(univ.image (Sum.elim p.1 p.2)) ≤ m + 1} ≤
    Fintype.card V ^ (m + 1) * (m + 1) ^ (m + 1 + (m + 1)) := by
  have := few (ι := Fin (m + 1) ⊕ Fin (m + 1)) (V := V) (m + 1)
  rw [Fintype.card_sum, Fintype.card_fin] at this
  refine le_trans ?_ this
  refine card_le_card_of_injOn (fun p => Sum.elim p.1 p.2) ?_ ?_
  · intro p hp
    simpa using hp
  · intro p _ q _ hpq
    exact Prod.ext (funext fun t => congrFun hpq (Sum.inl t))
      (funext fun t => congrFun hpq (Sum.inr t))

/-- Step 3, continued. The variance of the sum over all walks. -/
theorem variance_total (h : Entries X C μ) : variance (total X m) μ ≤
    (C (m + 1 + (m + 1)) + C (m + 1) ^ 2) * ((m + 1 : ℕ) ^ (m + 1 + (m + 1))) *
      Fintype.card V ^ (m + 1) := by
  have h1 : variance (total X m) μ = ∑ p : (Fin (m + 1) → V) × (Fin (m + 1) → V),
      (∫ ω, term X (edge p.1) ω * term X (edge p.2) ω ∂μ -
        (∫ ω, term X (edge p.1) ω ∂μ) * ∫ ω, term X (edge p.2) ω ∂μ) := by
    rw [variance_eq_sub (total_memLp h), Fintype.sum_prod_type]
    simp only [Pi.pow_apply, total_sq, sum_sub_distrib]
    rw [integral_finsetSum _ fun w _ => integrable_finsetSum _ fun w' _ => mul_integrable h w w']
    congr 1
    · refine sum_congr rfl fun w _ => ?_
      rw [integral_finsetSum _ fun w' _ => mul_integrable h w w']
    · unfold total
      rw [integral_finsetSum _ fun w _ => term_integrable h _, sq, sum_mul_sum]
  have hD : 0 ≤ C (m + 1 + (m + 1)) + C (m + 1) ^ 2 := by
    have := h.nonneg (m + 1 + (m + 1)); positivity
  have h2 (p : (Fin (m + 1) → V) × (Fin (m + 1) → V)) :
      (∫ ω, term X (edge p.1) ω * term X (edge p.2) ω ∂μ -
        (∫ ω, term X (edge p.1) ω ∂μ) * ∫ ω, term X (edge p.2) ω ∂μ) ≤
      if #(univ.image (Sum.elim p.1 p.2)) ≤ m + 1 then
        C (m + 1 + (m + 1)) + C (m + 1) ^ 2 else 0 := by
    split_ifs with hp
    · exact cov_bound h _ _
    · rw [cov_zero h _ _ (by omega), sub_self]
  rw [h1]
  refine (sum_le_sum fun p _ => h2 p).trans ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hD
  rw [mul_comm (((m + 1 : ℕ) : ℝ) ^ _)]
  exact_mod_cast few_pairs (V := V) (m := m)

end Fixed

/-! ### The theorem -/

/-- The entries of Wigner's matrices: `a i j = a j i`, the variables with `i ≤ j` are independent
with mean `0` and variance `1`, and for each `k` the absolute moments of order `k` have a common
bound. They need not have the same distribution. -/
structure IsWigner (a : ℕ → ℕ → Ω → ℝ) (μ : Measure Ω) : Prop where
  measurable : ∀ i j, i ≤ j → Measurable (a i j)
  symm : ∀ i j, a j i = a i j
  indep : iIndepFun (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} => a p.1.1 p.1.2) μ
  mean : ∀ i j, i ≤ j → ∫ ω, a i j ω ∂μ = 0
  square : ∀ i j, i ≤ j → ∫ ω, a i j ω ^ 2 ∂μ = 1
  moments : ∀ k : ℕ, ∃ C : ℝ, ∀ i j, i ≤ j →
    Integrable (fun ω => |a i j ω| ^ k) μ ∧ ∫ ω, |a i j ω| ^ k ∂μ ≤ C

/-- The matrix `W_n` with the entries `a i j / √n`. -/
noncomputable def matrix (a : ℕ → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => a i j ω / √n

/-- The limits: `m_{2l} = (2l choose l) / (l + 1)` and `m_{2l+1} = 0`. -/
noncomputable def limitMoment (k : ℕ) : ℝ :=
  if Even k then ((k.choose (k / 2) : ℕ) : ℝ) / ((k / 2 : ℕ) + 1) else 0

theorem limitMoment_even (l : ℕ) : limitMoment (2 * l) = catalan l := by
  rw [limitMoment, ite_eq_left (even_two_mul l), Nat.mul_div_cancel_left l two_pos,
    ← Nat.centralBinom_eq_two_mul_choose, ← succ_mul_catalan_eq_centralBinom]
  push_cast; field_simp

/-- The entry for the edge `s`. -/
def entry (a : ℕ → ℕ → Ω → ℝ) (n : ℕ) (s : Sym2 (Fin n)) : Ω → ℝ :=
  a (s.map Fin.val).inf (s.map Fin.val).sup

variable {a : ℕ → ℕ → Ω → ℝ}

theorem entry_mk (ha : IsWigner a μ) (n : ℕ) (i j : Fin n) : entry a n s(i, j) = a i j := by
  rcases le_total (i : ℕ) j with h | h
  · simp [entry, h]
  · simp [entry, h, ha.symm]

theorem entries (ha : IsWigner a μ) : ∃ C : ℕ → ℝ, ∀ n, Entries (entry a n) C μ := by
  choose C hC using ha.moments
  have le (n) (s : Sym2 (Fin n)) : (s.map Fin.val).inf ≤ (s.map Fin.val).sup := Sym2.inf_le_sup _
  refine ⟨fun k => |C k|, fun n => ⟨fun _ => abs_nonneg _, fun s => ha.measurable _ _ (le n s), ?_,
    fun s => ha.mean _ _ (le n s), fun s => ha.square _ _ (le n s),
    fun k s => (hC k _ _ (le n s)).1, fun k s => (hC k _ _ (le n s)).2.trans (le_abs_self _)⟩⟩
  exact ha.indep.precomp (g := fun s : Sym2 (Fin n) => Sym2.sortEquiv (s.map Fin.val))
    (Sym2.sortEquiv.injective.comp (Sym2.map.injective Fin.val_injective))

/-- The scale in front of the sum over all walks. -/
noncomputable def scale (m n : ℕ) : ℝ := (n : ℝ)⁻¹ * (√n)⁻¹ ^ (m + 1)

theorem trace_eq (ha : IsWigner a μ) (m n : ℕ) (ω : Ω) :
    (1 / n : ℝ) * (matrix a n ω ^ (m + 1)).trace = scale m n * total (entry a n) m ω := by
  rw [trace_pow, scale, total, one_div, mul_assoc]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun w _ => ?_
  simp only [matrix, Matrix.of_apply, div_eq_mul_inv, prod_mul_distrib, prod_const, term, edge,
    entry_mk ha, Finset.card_univ, Fintype.card_fin]
  rw [mul_comm]

theorem scale_nonneg (m n : ℕ) : 0 ≤ scale m n := by unfold scale; positivity

theorem scale_even (m n l : ℕ) (hl : m + 1 = 2 * l) : scale m n = ((n : ℝ) ^ (l + 1))⁻¹ := by
  rw [scale, hl, inv_pow, pow_mul, Real.sq_sqrt (Nat.cast_nonneg n), ← mul_inv, pow_succ']

/-- With at most `(m + 2) / 2` vertices the number of names is too small for the scale. -/
theorem scale_small (m n : ℕ) (hn : 1 ≤ n) :
    scale m n * (n : ℝ) ^ ((m + 2) / 2) ≤ (√n)⁻¹ := by
  have h1 : (1 : ℝ) ≤ √n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have h0 : (0 : ℝ) < √n := by linarith
  have h2 : (n : ℝ) = √n ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg n)).symm
  rw [scale]
  nth_rw 1 [h2]
  nth_rw 3 [h2]
  rw [← pow_mul, inv_pow, ← mul_inv, ← pow_add, inv_mul_le_iff₀ (by positivity),
    ← div_eq_mul_inv, le_div_iff₀ h0, ← pow_succ]
  exact pow_le_pow_right₀ h1 (by omega)

theorem sqrt_tendsto : Tendsto (fun n : ℕ => (√n)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

open Classical in
/-- The number of the walks around trees, divided by the scale, tends to `m_k`. -/
theorem count_tendsto (m : ℕ) :
    Tendsto (fun n : ℕ => scale m n * #{w : Fin (m + 1) → Fin n | Around w}) atTop
      (𝓝 (limitMoment (m + 1))) := by
  rcases Nat.even_or_odd (m + 1) with he | ho
  · obtain ⟨l, hl⟩ := he
    have hl : m + 1 = 2 * l := by omega
    simp_rw [card_around hl, Fintype.card_fin, scale_even m _ l hl]
    rw [hl, limitMoment_even]
    have hz : ∀ᶠ n : ℕ in atTop, ((n : ℝ) ^ (l + 1)) ≠ 0 :=
      eventually_atTop.mpr ⟨1, fun n hn => by positivity⟩
    have h1 := (Asymptotics.isEquivalent_iff_tendsto_one hz).mp (isEquivalent_descFactorial (l + 1))
    have h2 := h1.const_mul (catalan l : ℝ)
    rw [mul_one] at h2
    refine h2.congr fun n => ?_
    simp only [Pi.div_apply]
    push_cast; ring
  · have h0 (n : ℕ) : #{w : Fin (m + 1) → Fin n | Around w} = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro w _ hw
      have := hw.1
      obtain ⟨r, hr⟩ := ho
      omega
    simp_rw [h0]
    rw [limitMoment, ite_eq_right (Nat.not_even_iff_odd.mpr ho)]
    simp

/-- Step 2. The mean of `tr (W_n ^ k) / n` tends to `m_k`. -/
theorem mean_tendsto (ha : IsWigner a μ) (m : ℕ) :
    Tendsto (fun n => scale m n * ∫ ω, total (entry a n) m ω ∂μ) atTop
      (𝓝 (limitMoment (m + 1))) := by
  classical
  obtain ⟨C, hC⟩ := entries ha
  set K := C (m + 1) * ((m + 2) / 2 : ℕ) ^ (m + 1)
  have hK : 0 ≤ K := mul_nonneg ((hC 0).nonneg _) (by positivity)
  have small : Tendsto (fun n : ℕ => scale m n * ∫ ω, total (entry a n) m ω ∂μ -
      scale m n * #{w : Fin (m + 1) → Fin n | Around w}) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ => K * (√n)⁻¹) atTop (𝓝 0) := by
      simpa using sqrt_tendsto.const_mul K
    refine squeeze_zero_norm' (eventually_atTop.mpr ⟨1, fun n hn => ?_⟩) hlim
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (scale_nonneg m n)]
    have h1 := mean_total (m := m) (hC n)
    rw [Fintype.card_fin] at h1
    calc _ ≤ scale m n * (C (m + 1) * (n ^ ((m + 2) / 2) * ((m + 2) / 2 : ℕ) ^ (m + 1))) :=
          mul_le_mul_of_nonneg_left h1 (scale_nonneg m n)
      _ = K * (scale m n * (n : ℝ) ^ ((m + 2) / 2)) := by ring
      _ ≤ K * (√n)⁻¹ := mul_le_mul_of_nonneg_left (scale_small m n hn) hK
  simpa using small.add (count_tendsto m)

/-- Step 3. The variance of `tr (W_n ^ k) / n` is at most `D / n ^ 2`. -/
theorem variance_le (ha : IsWigner a μ) (m : ℕ) : ∃ D : ℝ, ∀ n : ℕ,
    variance (fun ω => scale m n * total (entry a n) m ω) μ ≤ D / n ^ 2 := by
  obtain ⟨C, hC⟩ := entries ha
  refine ⟨(C (m + 1 + (m + 1)) + C (m + 1) ^ 2) * ((m + 1 : ℕ) ^ (m + 1 + (m + 1))), fun n => ?_⟩
  rw [variance_const_mul]
  refine (mul_le_mul_of_nonneg_left (variance_total (m := m) (hC n)) (sq_nonneg _)).trans ?_
  rw [Fintype.card_fin]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · refine le_of_eq ?_
    have h0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h2 : scale m n ^ 2 = ((n : ℝ) ^ 2 * n ^ (m + 1))⁻¹ := by
      rw [scale, mul_pow, inv_pow, inv_pow, inv_pow, ← pow_mul, mul_comm (m + 1), pow_mul,
        Real.sq_sqrt h0.le, mul_inv]
    rw [h2]
    field_simp

/-- **Step 4, the theorem of Wigner.** By the inequality of Chebyshev and the lemma of Borel and
Cantelli the moments differ from their means by a sequence that tends to `0`.
prob.concentration.wigner-moments.proof -/
theorem moments (ha : IsWigner a μ) (k : ℕ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (1 / n : ℝ) * (matrix a n ω ^ k).trace) atTop
      (𝓝 (limitMoment k)) := by
  cases k with
  | zero =>
    refine .of_forall fun ω => ?_
    have : limitMoment 0 = 1 := by simp [limitMoment]
    rw [this]
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
    have : (n : ℝ) ≠ 0 := by positivity
    simp [this]
  | succ m =>
    obtain ⟨C, hC⟩ := entries ha
    obtain ⟨D, hD⟩ := variance_le ha m
    set Z : ℕ → Ω → ℝ := fun n ω => scale m n * total (entry a n) m ω
    have hZ (n) : MemLp (Z n) 2 μ := (total_memLp (hC n)).const_mul _
    have cheb (r : ℝ) (hr : 0 < r) : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, |Z n ω - ∫ ω, Z n ω ∂μ| < r := by
      have hs : ∑' n, μ {ω | r ≤ |Z n ω - ∫ ω, Z n ω ∂μ|} ≠ ⊤ := by
        have hsum : Summable fun n : ℕ => D / r ^ 2 * (1 / (n : ℝ) ^ 2) :=
          (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left _
        refine ne_top_of_le_ne_top hsum.tsum_ofReal_ne_top (tsum_le_tsum fun n => ?_)
        refine (meas_ge_le_variance_div_sq (hZ n) hr).trans (ENNReal.ofReal_le_ofReal ?_)
        calc variance (Z n) μ / r ^ 2 ≤ D / n ^ 2 / r ^ 2 := by gcongr; exact hD n
          _ = D / r ^ 2 * (1 / (n : ℝ) ^ 2) := by ring
      filter_upwards [ae_eventually_notMem hs] with ω hω
      filter_upwards [hω] with n hn
      simpa using hn
    have all : ∀ᵐ ω ∂μ, ∀ j : ℕ, ∀ᶠ n in atTop, |Z n ω - ∫ ω, Z n ω ∂μ| < 1 / ((j : ℝ) + 1) :=
      ae_all_iff.mpr fun j => cheb _ (by positivity)
    filter_upwards [all] with ω hω
    simp_rw [trace_eq ha]
    have hzero : Tendsto (fun n => Z n ω - ∫ ω, Z n ω ∂μ) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
      filter_upwards [hω j] with n hn
      rw [Real.dist_0_eq_abs]
      exact hn.trans hj
    have := hzero.add (mean_tendsto ha m)
    rw [zero_add] at this
    refine this.congr fun n => ?_
    simp only [Z, integral_const_mul, sub_add_cancel]

end Arche.Lessons.Concentration.WignerMoments
