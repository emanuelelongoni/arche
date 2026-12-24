import Arche.Lessons.GaussianVectors.Slepian

/-!
Sudakov's lower bound for the mean of the maximum of Gaussian variables: the `2^k` sums
`±Z_1 ± ... ± Z_k`, and Fernique's comparison.
-/

open MeasureTheory ProbabilityTheory Real Filter Set Topology Matrix
open scoped ENNReal NNReal

namespace Arche.Lessons.GaussianVectors.Sudakov

open Shared Slepian

variable {ι : Type*} [Fintype ι]

/-- `E|Z| = √(2/π)` for a standard normal variable. -/
lemma absMean : ∫ x, |x| ∂(gaussianReal 0 1) = √(2/π) := by
  have half : ∫ x in Ioi (0:ℝ), x * gaussianPDFReal 0 1 x = gaussianPDFReal 0 1 0 := by
    have i : Integrable (fun x => x * gaussianPDFReal 0 1 x) :=
      SharedAnalysis.toVol ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl)
    have t : Tendsto (gaussianPDFReal 0 1) atTop (𝓝 0) := by
      have e : gaussianPDFReal 0 1 = fun x => (√(2*π))⁻¹ * rexp (-(x^2/2)) := by
        ext y; simp [gaussianPDFReal, neg_div]
      rw [e]
      have : Tendsto (fun x : ℝ => x^2/2) atTop atTop :=
        (tendsto_pow_atTop two_ne_zero).atTop_div_const two_pos
      simpa using (tendsto_exp_neg_atTop_nhds_zero.comp this).const_mul (√(2*π))⁻¹
    have := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (m := 0)
      (fun x _ => SharedAnalysis.pdf_deriv x) i.neg.integrableOn t
    rw [integral_neg] at this
    linarith
  have ev (x : ℝ) : gaussianPDFReal 0 1 x = gaussianPDFReal 0 1 |x| := by simp [gaussianPDFReal]
  rw [SharedAnalysis.ofVol]
  calc _ = ∫ x, (fun y => y * gaussianPDFReal 0 1 y) |x| := by
        congr with x; simp only; rw [← ev]
    _ = 2 * gaussianPDFReal 0 1 0 := by rw [integral_comp_abs (f := fun y => y * gaussianPDFReal 0 1 y), half]
    _ = _ := by
        have : 2 * gaussianPDFReal 0 1 0 = 2 / √(2*π) := by simp [gaussianPDFReal]; ring
        rw [this, div_eq_iff (by positivity), ← Real.sqrt_mul (by positivity),
          show 2/π*(2*π) = 2^2 by field_simp, Real.sqrt_sq zero_le_two]

/-- A vector `c V`, where `V` has the covariance matrix `1`. -/
lemma scaled [DecidableEq ι] [Nonempty ι] {ν : Measure (ι → ℝ)} (h : IsGauss 0 1 ν) {c : ℝ}
    (hc : 0 ≤ c) : ∃ ρ : Measure (ι → ℝ), IsGauss 0 (c^2 • (1 : Matrix ι ι ℝ)) ρ ∧
      ∫ x, (⨆ i, x i) ∂ρ = c * ∫ x, (⨆ i, x i) ∂ν := by
  obtain ⟨k, hk, A, hA, rfl⟩ := h
  refine ⟨_, ⟨k, hk, c • A, ?_, rfl⟩, ?_⟩
  · rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hA, sq]
  · rw [Slepian.image _ supCont, Slepian.image _ supCont, ← integral_const_mul]
    congr with z
    rw [Real.mul_iSup_of_nonneg hc, smul_mulVec]
    rfl

/-- The table of all signs. -/
def sg (k : ℕ) : Matrix (Fin k → Bool) (Fin k) ℝ := fun e j => if e j then 1 else -1

/-- The largest of the sums `±z_1 ± ... ± z_k` is `|z_1| + ... + |z_k|`. -/
lemma largest {k : ℕ} (z : Fin k → ℝ) : ⨆ e, (sg k *ᵥ z) e = ∑ j, |z j| := by
  apply le_antisymm
  · refine ciSup_le fun e => ?_
    simp only [mulVec, dotProduct]
    refine Finset.sum_le_sum fun j _ => (le_abs_self _).trans ?_
    rw [abs_mul]
    unfold sg; split_ifs <;> simp
  · have : ∑ j, |z j| = (sg k *ᵥ z) fun j => decide (0 ≤ z j) := by
      simp only [mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : 0 ≤ z j
      · simp [sg, h, abs_of_nonneg h]
      · simp [sg, h, abs_of_neg (not_le.1 h)]
    rw [this]
    exact le_ciSup (f := fun e => (sg k *ᵥ z) e) (finite_range _).bddAbove _

/-- Step 1: `N = 2^k` variables with the covariance matrix `1`. -/
lemma powers {k : ℕ} (hk : 1 ≤ k) {ν : Measure ((Fin k → Bool) → ℝ)} (h : IsGauss 0 1 ν) :
    √(k/π) ≤ ∫ x, (⨆ e, x e) ∂ν := by
  obtain ⟨ρ, h1, h2⟩ := scaled h (sqrt_nonneg (2*k : ℝ))
  have h3 : IsGauss 0 (sg k * (sg k)ᵀ) ((stdLaw (Fin k)).map fun z => 0 + sg k *ᵥ z) :=
    ⟨k, hk, sg k, rfl, rfl⟩
  have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have key := ferniqueLaw h1 h3 fun e e' => by
    rw [Real.sq_sqrt (by positivity)]
    by_cases q : e = e'
    · subst q; linarith
    have l : (sg k * (sg k)ᵀ) e e + (sg k * (sg k)ᵀ) e' e' - 2 * (sg k * (sg k)ᵀ) e e'
        = ∑ j, (sg k e j - sg k e' j)^2 := by
      simp only [Matrix.mul_apply, transpose_apply]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have b : ∑ j, (sg k e j - sg k e' j)^2 ≤ ∑ _j : Fin k, (4:ℝ) := by
      refine Finset.sum_le_sum fun j _ => ?_
      unfold sg; split_ifs <;> norm_num
    rw [l]
    refine b.trans (le_of_eq ?_)
    simp [q]; ring
  rw [h2, Slepian.image _ supCont] at key
  simp_rw [largest] at key
  have ab (j : Fin k) : ∫ z, |z j| ∂stdLaw (Fin k) = √(2/π) := by
    rw [← absMean]
    exact integral_comp_eval (μ := fun _ : Fin k => gaussianReal 0 1) (f := fun x : ℝ => |x|)
      (by fun_prop)
  rw [integral_finsetSum _ fun j _ => by
    have := (std_memLp j 1 : MemLp (fun z : Fin k → ℝ => z j) _ _)
    exact (this.integrable (by simp)).abs] at key
  simp only [ab, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at key
  have kp : (0:ℝ) < k := by exact_mod_cast hk
  have e : √(2*k) * √(k/π) = k * √(2/π) := by
    rw [← Real.sqrt_mul (by positivity), show 2*(k:ℝ)*(k/π) = k^2*(2/π) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq k0]
  rw [← e] at key
  exact le_of_mul_le_mul_left key (Real.sqrt_pos.2 (by positivity))

/-- Step 2: any number `n ≥ 2` of variables with the covariance matrix `1`. -/
lemma independent {n : ℕ} (hn : 2 ≤ n) {ν : Measure (Fin n → ℝ)} (h : IsGauss 0 1 ν) :
    √(Real.log n / (2*π*Real.log 2)) ≤ ∫ x, (⨆ i, x i) ∂ν := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set k := Nat.log 2 n
  have hk : 1 ≤ k := Nat.log_pos one_lt_two hn
  have lo : 2^k ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hi : n < 2^(k+1) := Nat.lt_pow_succ_log_self one_lt_two n
  have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- the first `2^k` of the variables
  obtain ⟨g⟩ : Nonempty ((Fin k → Bool) ↪ Fin n) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa using lo
  have iν := supInt h
  have hp := h.prob
  obtain ⟨m, hm, A, hA, rfl⟩ := h
  have sub : IsGauss 0 (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℝ)
      ((stdLaw (Fin m)).map fun z => 0 + (A.submatrix g id) *ᵥ z) := by
    refine ⟨m, hm, A.submatrix g id, ?_, rfl⟩
    have : A.submatrix g id * (A.submatrix g id)ᵀ = (A * Aᵀ).submatrix g g := by
      ext e e'; simp [Matrix.mul_apply]
    rw [this, hA, submatrix_one g g.injective]
  have p := powers hk sub
  have le : √(Real.log n / (2*π*Real.log 2)) ≤ √(k/π) := by
    apply Real.sqrt_le_sqrt
    have : Real.log n ≤ (k+1) * Real.log 2 := by
      have h1 : (n:ℝ) ≤ 2^(k+1) := by exact_mod_cast hi.le
      have h2 := Real.log_le_log (by positivity : (0:ℝ) < n) h1
      rw [Real.log_pow] at h2
      exact_mod_cast h2
    have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
    rw [div_le_div_iff₀ (by positivity) pi_pos]
    calc _ ≤ (k+1) * Real.log 2 * π := by gcongr
      _ ≤ (2*k) * Real.log 2 * π := by gcongr; linarith
      _ = _ := by ring
  refine le.trans (p.trans ?_)
  have is := supInt sub
  rw [Slepian.image _ supCont, Slepian.image _ supCont]
  rw [integrable_map_measure supCont.aestronglyMeasurable (by fun_prop)] at is iν
  simp only [Function.comp_def, zero_add] at is iν
  refine integral_mono is iν fun z => ?_
  exact ciSup_le fun e => le_ciSup (f := fun i => (A *ᵥ z) i) (finite_range _).bddAbove (g e)

/-- Coordinates of a Gaussian vector with mean `0` have the mean `0`. -/
lemma meanZero {C : Matrix ι ι ℝ} {ν : Measure (ι → ℝ)} (h : IsGauss 0 C ν) (i : ι) :
    ∫ x, x i ∂ν = 0 := by
  obtain ⟨k, -, A, -, rfl⟩ := h
  rw [Slepian.image A (continuous_apply i)]
  simp only [mulVec, dotProduct]
  rw [integral_finsetSum _ fun j _ => by
    have := (std_memLp j 1 : MemLp (fun z : Fin k → ℝ => z j) _ _)
    exact (this.integrable (by simp)).const_mul _]
  simp [integral_const_mul, std_mean]

lemma stdGauss {n : ℕ} (hn : 1 ≤ n) :
    IsGauss 0 (1 : Matrix (Fin n) (Fin n) ℝ) (stdLaw (Fin n)) :=
  ⟨n, hn, 1, by simp, by simp⟩

/-- Step 3: the lower bound for laws. -/
lemma lower {n : ℕ} (hn : 1 ≤ n) {C : Matrix (Fin n) (Fin n) ℝ} {ν : Measure (Fin n → ℝ)}
    (h : IsGauss 0 C ν) {a : ℝ} (ha : 0 ≤ a)
    (sep : ∀ i j, i ≠ j → a^2 ≤ C i i + C j j - 2 * C i j) :
    a/3 * √(Real.log n) ≤ ∫ x, (⨆ i, x i) ∂ν := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rcases hn.eq_or_lt with rfl | hn2
  · have : ∫ x : Fin 1 → ℝ, (⨆ i, x i) ∂ν = 0 := by
      rw [← meanZero h 0]
      congr with x
      exact ciSup_unique
    rw [this]; simp
  obtain ⟨ρ, h1, h2⟩ := scaled (stdGauss hn) (by positivity : 0 ≤ a/√2)
  have s2 : (a/√2)^2 = a^2/2 := by rw [div_pow, Real.sq_sqrt zero_le_two]
  have key := ferniqueLaw h h1 fun i j => by
    rw [s2]
    by_cases q : i = j
    · subst q; linarith
    · have := sep i j q
      simp [q]; linarith
  rw [h2] at key
  refine le_trans ?_ key
  have st := independent hn2 (stdGauss hn)
  have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have ln : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have num : 2 * (2 * π * Real.log 2) ≤ 9 := by
    have := Real.log_two_lt_d9
    have := Real.pi_lt_d2
    have : π * Real.log 2 ≤ 3.15 * 0.7 := by gcongr; linarith
    linarith
  calc a/3 * √(Real.log n) = a/√2 * (√2 / 3 * √(Real.log n)) := by field_simp
    _ ≤ a/√2 * √(Real.log n / (2*π*Real.log 2)) := by
        gcongr
        apply Real.le_sqrt_of_sq_le
        rw [mul_pow, div_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt ln, div_mul_eq_mul_div,
          div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith
    _ ≤ _ := by gcongr

/-- Step 4: the upper bound for normal variables with variance `1`. -/
lemma upper {n : ℕ} (hn : 1 ≤ n) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → Fin n → ℝ}
    (hX : ∀ i, HasLaw (fun ω => X ω i) (gaussianReal 0 1) P) :
    Integrable (fun ω => ⨆ i, X ω i) P ∧ ∫ ω, (⨆ i, X ω i) ∂P ≤ √(2 * Real.log n) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have mX : AEMeasurable X P := aemeasurable_pi_iff.2 fun i => (hX i).aemeasurable
  have mS : AEStronglyMeasurable (fun ω => ⨆ i, X ω i) P :=
    (supCont.measurable.comp_aemeasurable mX).aestronglyMeasurable
  have iX (i) : Integrable (fun ω => X ω i) P := by
    have := (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
    rw [← (hX i).map_eq, integrable_map_measure (by fun_prop) (hX i).aemeasurable] at this
    exact this
  have iS : Integrable (fun ω => ⨆ i, X ω i) P := by
    refine (integrable_finsetSum Finset.univ fun i _ => (iX i).abs).mono' mS
      (ae_of_all _ fun ω => ?_)
    obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := X ω)
    rw [← hi]
    exact Finset.single_le_sum (f := fun i => |X ω i|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ i)
  refine ⟨iS, ?_⟩
  have iE (t : ℝ) (i) : Integrable (fun ω => rexp (t * X ω i)) P := by
    have := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t
    rw [← (hX i).map_eq, integrable_map_measure (by fun_prop) (hX i).aemeasurable] at this
    exact this
  have vE (t : ℝ) (i) : ∫ ω, rexp (t * X ω i) ∂P = rexp (t^2/2) := by
    have := mgf_gaussianReal (hX i) t
    simpa [mgf] using this
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have main {t : ℝ} (ht : 0 < t) : t * ∫ ω, (⨆ i, X ω i) ∂P ≤ Real.log n + t^2/2 := by
    have pt (ω) : rexp (t * ⨆ i, X ω i) ≤ ∑ i, rexp (t * X ω i) := by
      obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := X ω)
      rw [← hi]
      exact Finset.single_le_sum (f := fun i => rexp (t * X ω i)) (fun i _ => exp_nonneg _)
        (Finset.mem_univ i)
    have sI := integrable_finsetSum Finset.univ fun i _ => iE t i
    have iM : Integrable (fun ω => rexp (t * ⨆ i, X ω i)) P :=
      sI.mono' (Real.continuous_exp.comp_aestronglyMeasurable (mS.const_mul t))
        (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (exp_nonneg _)]; exact pt ω)
    have jensen : rexp (∫ ω, t * ⨆ i, X ω i ∂P) ≤ ∫ ω, rexp (t * ⨆ i, X ω i) ∂P :=
      convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
        (ae_of_all _ fun _ => mem_univ _) (iS.const_mul t) iM
    rw [integral_const_mul] at jensen
    have s := jensen.trans (integral_mono iM sI pt)
    rw [integral_finsetSum _ fun i _ => iE t i] at s
    simp only [vE, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s
    have := (Real.le_log_iff_exp_le (by positivity)).2 s
    rwa [Real.log_mul n0.ne' (exp_pos _).ne', Real.log_exp] at this
  rcases hn.eq_or_lt with rfl | hn2
  · have : ∫ ω, (⨆ i, X ω i) ∂P ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have := main hε
      simp only [Nat.cast_one, Real.log_one, zero_add] at this
      have h2 : ε * ∫ ω, (⨆ i, X ω i) ∂P ≤ ε * (ε/2) := by linarith
      have := le_of_mul_le_mul_left h2 hε
      linarith
    simpa using this
  · have l0 : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
    have t0 : 0 < √(2 * Real.log n) := Real.sqrt_pos.2 (by positivity)
    have := main t0
    have sq := Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.log n)
    refine le_of_mul_le_mul_left (?_ : √(2 * Real.log n) * _ ≤ _) t0
    nlinarith

/-- `prob.gaussian.sudakov.proof`. (i) For a Gaussian vector `X` in `ℝⁿ`, `n ≥ 1`, with mean `0`
and `E (X_i - X_j)² ≥ a²` for `i ≠ j`, the maximum is integrable and
`E max X_i ≥ (a/3) √(ln n)`. The order is right: (ii) `n` normal variables with mean `0` and
variance `1`, independent or not, satisfy `E max X_i ≤ √(2 ln n)`, and (iii) independent ones
form a Gaussian vector to which (i) applies with `a = √2`. -/
theorem sudakov {n : ℕ} (hn : 1 ≤ n) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → Fin n → ℝ} (mX : AEMeasurable X P) :
    (∀ C : Matrix (Fin n) (Fin n) ℝ, IsGauss 0 C (P.map X) → ∀ a : ℝ, 0 ≤ a →
      (∀ i j, i ≠ j → a^2 ≤ ∫ ω, (X ω i - X ω j)^2 ∂P) →
      Integrable (fun ω => ⨆ i, X ω i) P ∧ a/3 * √(Real.log n) ≤ ∫ ω, (⨆ i, X ω i) ∂P) ∧
    ((∀ i, P.map (fun ω => X ω i) = gaussianReal 0 1) →
      Integrable (fun ω => ⨆ i, X ω i) P ∧ ∫ ω, (⨆ i, X ω i) ∂P ≤ √(2 * Real.log n)) ∧
    ((∀ i, P.map (fun ω => X ω i) = gaussianReal 0 1) → iIndepFun (fun i ω => X ω i) P →
      IsGauss 0 1 (P.map X) ∧ (∀ i j, i ≠ j → ∫ ω, (X ω i - X ω j)^2 ∂P = (√2)^2) ∧
      √2/3 * √(Real.log n) ≤ ∫ ω, (⨆ i, X ω i) ∂P) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have mi (i) : AEMeasurable (fun ω => X ω i) P := aemeasurable_pi_iff.1 mX i
  have dif {C : Matrix (Fin n) (Fin n) ℝ} (h : IsGauss 0 C (P.map X)) (i j) :
      ∫ ω, (X ω i - X ω j)^2 ∂P = C i i + C j j - 2 * C i j := by
    rw [← difference h i j, integral_map mX (by fun_prop)]
  have low {C : Matrix (Fin n) (Fin n) ℝ} (h : IsGauss 0 C (P.map X)) {a : ℝ} (ha : 0 ≤ a)
      (sep : ∀ i j, i ≠ j → a^2 ≤ ∫ ω, (X ω i - X ω j)^2 ∂P) :
      Integrable (fun ω => ⨆ i, X ω i) P ∧ a/3 * √(Real.log n) ≤ ∫ ω, (⨆ i, X ω i) ∂P := by
    refine ⟨(integrable_map_measure supCont.aestronglyMeasurable mX).1 (supInt h), ?_⟩
    have := lower hn h ha fun i j q => (sep i j q).trans_eq (dif h i j)
    rwa [integral_map mX supCont.aestronglyMeasurable] at this
  refine ⟨fun C h a ha sep => low h ha sep, fun h => upper hn fun i => ⟨mi i, h i⟩,
    fun h ind => ?_⟩
  have G : IsGauss 0 1 (P.map X) := by
    have := (iIndepFun_iff_map_fun_eq_pi_map mi).1 ind
    simp only [h] at this
    rw [show X = fun ω i => X ω i from rfl, this]
    exact stdGauss hn
  have d (i j) (q : i ≠ j) : ∫ ω, (X ω i - X ω j)^2 ∂P = (√2)^2 := by
    rw [dif G, Real.sq_sqrt zero_le_two]; simp [q]; norm_num
  exact ⟨G, d, (low G (sqrt_nonneg 2) fun i j q => (d i j q).ge).2⟩

end Arche.Lessons.GaussianVectors.Sudakov
