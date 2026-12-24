import Arche.Lessons.Interpolation.GaussianSigns
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds

open MeasureTheory Set Real
open scoped RealInnerProductSpace Nat
noncomputable section
namespace Arche.Lessons.Interpolation.Grothendieck
open GaussianSigns

/-! ### The number `c = ln (1 + √2)` -/

def c : ℝ := log (1 + √2)

lemma sinh_c : sinh c = 1 := by
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h0 : 0 ≤ √2 := sqrt_nonneg 2
  rw [c, sinh_log (by positivity)]
  field_simp
  nlinarith

lemma c_pos : 0 < c := log_pos (by have : 0 < √2 := by positivity
                                   linarith)

lemma c_lt : c < π / 2 := by
  have h1 : c ≤ 1 + √2 - 1 := log_le_sub_one_of_pos (by positivity)
  have h2 : √2 < 1.5 := by rw [sqrt_lt' (by norm_num)]; norm_num
  linarith [pi_gt_three]

/-! ### Step 1: unit vectors in finite dimension -/

/-- Finitely many vectors of an inner product space have copies in some `ℝ^N` with the same
inner products. -/
lemma to_finite {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*} [Finite ι]
    (z : ι → H) : ∃ (N : ℕ) (w : ι → EuclideanSpace ℝ (Fin N)), ∀ i j, ⟪w i, w j⟫ = ⟪z i, z j⟫ := by
  let S := Submodule.span ℝ (range z)
  have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (finite_range z)
  let b := stdOrthonormalBasis ℝ S
  let z' : ι → S := fun i => ⟨z i, Submodule.subset_span (mem_range_self i)⟩
  exact ⟨_, fun i => b.repr (z' i), fun i j => by rw [b.repr.inner_map_map]; rfl⟩

/-- Two additional coordinates make the vectors unit vectors. -/
lemma lengthen {N : ℕ} (x y : EuclideanSpace ℝ (Fin N)) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    let x' : EuclideanSpace ℝ (Fin N ⊕ Fin 2) := WithLp.toLp 2 (Sum.elim x ![√(1 - ‖x‖ ^ 2), 0])
    let y' : EuclideanSpace ℝ (Fin N ⊕ Fin 2) := WithLp.toLp 2 (Sum.elim y ![0, √(1 - ‖y‖ ^ 2)])
    ‖x'‖ = 1 ∧ ‖y'‖ = 1 ∧ ⟪x', y'⟫ = ⟪x, y⟫ := by
  intro x' y'
  have h1 : ∀ z : EuclideanSpace ℝ (Fin N), ‖z‖ ≤ 1 → √(1 - ‖z‖ ^ 2) ^ 2 = 1 - ‖z‖ ^ 2 := fun z hz =>
    sq_sqrt (by nlinarith [norm_nonneg z])
  have h2 : ∀ z : EuclideanSpace ℝ (Fin N), ∑ i, z i ^ 2 = ‖z‖ ^ 2 := fun z => by
    rw [EuclideanSpace.real_norm_sq_eq]
  refine ⟨?_, ?_, ?_⟩
  · have : ‖x'‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [x', Fintype.sum_sum_type, h1 x hx, h2]
    nlinarith [norm_nonneg x']
  · have : ‖y'‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [y', Fintype.sum_sum_type, h1 y hy, h2]
    nlinarith [norm_nonneg y']
  · simp [x', y', PiLp.inner_apply, Fintype.sum_sum_type]

/-! ### Step 2: new vectors -/

variable {J : Type*} [Fintype J]

/-- The vector `x^(k)` with the coordinates `x_{l_1} ⋯ x_{l_k}`. -/
def power (k : ℕ) (x : EuclideanSpace ℝ J) : EuclideanSpace ℝ (Fin k → J) :=
  WithLp.toLp 2 fun l => ∏ i, x (l i)

lemma inner_power (k : ℕ) (x y : EuclideanSpace ℝ J) : ⟪power k x, power k y⟫ = ⟪x, y⟫ ^ k := by
  simp only [PiLp.inner_apply, power]
  rw [Fintype.sum_pow]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp [Finset.prod_mul_distrib]

/-- The weight `c^(2k+1)/(2k+1)!`. -/
def wt (k : ℕ) : ℝ := c ^ (2 * k + 1) / (2 * k + 1)!

lemma wt_nonneg (k : ℕ) : 0 ≤ wt k := by have := c_pos; unfold wt; positivity

/-- The Hilbert space of square-summable sequences, written in blocks. -/
abbrev Seq (J : Type*) [Fintype J] := lp (fun k : ℕ => EuclideanSpace ℝ (Fin (2 * k + 1) → J)) 2

/-- The blocks `ε^k √(c^(2k+1)/(2k+1)!) x^(2k+1)`; `ε = 1` gives `u`, `ε = -1` gives `v`. -/
def block (ε : ℝ) (x : EuclideanSpace ℝ J) (k : ℕ) : EuclideanSpace ℝ (Fin (2 * k + 1) → J) :=
  (ε ^ k * √(wt k)) • power (2 * k + 1) x

lemma inner_block (ε δ : ℝ) (x y : EuclideanSpace ℝ J) (k : ℕ) :
    ⟪block ε x k, block δ y k⟫ = (ε * δ) ^ k * (wt k * ⟪x, y⟫ ^ (2 * k + 1)) := by
  rw [block, block, inner_smul_left, inner_smul_right, inner_power, mul_pow]
  have := mul_self_sqrt (wt_nonneg k)
  simp only [conj_trivial]
  linear_combination (ε ^ k * δ ^ k * ⟪x, y⟫ ^ (2 * k + 1)) * this

lemma norm_block {ε : ℝ} (hε : ε * ε = 1) {x : EuclideanSpace ℝ J} (hx : ‖x‖ = 1) (k : ℕ) :
    ‖block ε x k‖ ^ 2 = wt k := by
  rw [← real_inner_self_eq_norm_sq, inner_block, hε, real_inner_self_eq_norm_sq, hx]; simp

lemma hasSum_wt : HasSum wt 1 := by
  rw [← sinh_c]; exact hasSum_sinh c

lemma mem_block {ε : ℝ} (hε : ε * ε = 1) {x : EuclideanSpace ℝ J} (hx : ‖x‖ = 1) :
    Memℓp (block ε x) 2 := by
  refine memℓp_gen ?_
  have : ∀ k, ‖block ε x k‖ ^ (2 : ENNReal).toReal = wt k := fun k => by
    rw [← norm_block hε hx k]; simp
  simp only [this]
  exact hasSum_wt.summable

/-- The vectors `u(x)` (for `ε = 1`) and `v(x)` (for `ε = -1`). -/
def bend {ε : ℝ} (hε : ε * ε = 1) {x : EuclideanSpace ℝ J} (hx : ‖x‖ = 1) : Seq J :=
  ⟨block ε x, mem_block hε hx⟩

lemma norm_bend {ε : ℝ} (hε : ε * ε = 1) {x : EuclideanSpace ℝ J} (hx : ‖x‖ = 1) :
    ‖bend hε hx‖ = 1 := by
  have h : HasSum (fun k => ⟪block ε x k, block ε x k⟫) ⟪bend hε hx, bend hε hx⟫ :=
    lp.hasSum_inner (𝕜 := ℝ) (bend hε hx) (bend hε hx)
  have h2 : ⟪bend hε hx, bend hε hx⟫ = 1 := by
    refine h.unique ?_
    simp only [real_inner_self_eq_norm_sq, norm_block hε hx]
    exact hasSum_wt
  rw [real_inner_self_eq_norm_sq] at h2
  nlinarith [norm_nonneg (bend hε hx)]

lemma inner_bend {x y : EuclideanSpace ℝ J} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ⟪bend (ε := 1) (by norm_num) hx, bend (ε := -1) (by norm_num) hy⟫ = sin (c * ⟪x, y⟫) := by
  have h : HasSum (fun k => ⟪block 1 x k, block (-1) y k⟫)
      ⟪bend (ε := 1) (by norm_num) hx, bend (ε := -1) (by norm_num) hy⟫ :=
    lp.hasSum_inner (𝕜 := ℝ) _ _
  refine h.unique ?_
  convert! hasSum_sin (c * ⟪x, y⟫) using 2 with k
  rw [inner_block, wt, mul_pow]; ring

/-- Step 2: unit vectors in some `ℝ^N` with the inner products `sin (c ⟪x_i, y_j⟫)`. -/
lemma bent {m n : ℕ} (x : Fin m → EuclideanSpace ℝ J) (y : Fin n → EuclideanSpace ℝ J)
    (hx : ∀ i, ‖x i‖ = 1) (hy : ∀ j, ‖y j‖ = 1) :
    ∃ (N : ℕ) (u : Fin m → EuclideanSpace ℝ (Fin N)) (v : Fin n → EuclideanSpace ℝ (Fin N)),
      (∀ i, ‖u i‖ = 1) ∧ (∀ j, ‖v j‖ = 1) ∧ ∀ i j, ⟪u i, v j⟫ = sin (c * ⟪x i, y j⟫) := by
  let z : Fin m ⊕ Fin n → Seq J := Sum.elim (fun i => bend (ε := 1) (by norm_num) (hx i))
    fun j => bend (ε := -1) (by norm_num) (hy j)
  obtain ⟨N, w, hw⟩ := to_finite z
  have hn : ∀ i, ‖w i‖ = ‖z i‖ := fun i => by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hw]
  exact ⟨N, fun i => w (.inl i), fun j => w (.inr j), fun i => (hn _).trans (norm_bend (by norm_num) (hx i)),
    fun j => (hn _).trans (norm_bend (by norm_num) (hy j)),
    fun i j => (hw _ _).trans (inner_bend (hx i) (hy j))⟩

/-! ### Step 3: signs -/

lemma sg_or (t : ℝ) : sg t = 1 ∨ sg t = -1 := by unfold sg; split_ifs <;> simp

/-- Step 3 for unit vectors with the inner products `sin (c b_ij)`, `|b_ij| ≤ 1`. -/
lemma average {m n N : ℕ} (hN : 1 ≤ N) (a : Matrix (Fin m) (Fin n) ℝ)
    (ha : ∀ (s : Fin m → ℝ) (t : Fin n → ℝ), (∀ i, s i = 1 ∨ s i = -1) →
      (∀ j, t j = 1 ∨ t j = -1) → |∑ i, ∑ j, a i j * s i * t j| ≤ 1)
    (b : Fin m → Fin n → ℝ) (hb : ∀ i j, |b i j| ≤ 1)
    (u : Fin m → EuclideanSpace ℝ (Fin N)) (v : Fin n → EuclideanSpace ℝ (Fin N))
    (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ j, ‖v j‖ = 1) (huv : ∀ i j, ⟪u i, v j⟫ = sin (c * b i j)) :
    2 * c / π * |∑ i, ∑ j, a i j * b i j| ≤ 1 := by
  obtain ⟨-, hmass, hgs⟩ := gaussianSigns N hN
  have : IsProbabilityMeasure (gamma N) := ⟨hmass⟩
  have hm : ∀ w : EuclideanSpace ℝ (Fin N), Measurable fun g => sg ⟪g, w⟫ := fun w =>
    sg_measurable.comp (by fun_prop)
  have h1 : ∀ t, |sg t| = 1 := fun t => by rcases sg_or t with h | h <;> simp [h]
  have hint : ∀ i j, Integrable (fun g => a i j * (sg ⟪g, u i⟫ * sg ⟪g, v j⟫)) (gamma N) :=
    fun i j => (Integrable.of_bound ((hm _).mul (hm _)).aestronglyMeasurable 1
      (ae_of_all _ fun g => by rw [Pi.mul_apply, norm_eq_abs, abs_mul, h1, h1, mul_one])).const_mul _
  have hval : ∫ g, ∑ i, ∑ j, a i j * (sg ⟪g, u i⟫ * sg ⟪g, v j⟫) ∂(gamma N) =
      2 * c / π * ∑ i, ∑ j, a i j * b i j := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hint i j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcb : |c * b i j| ≤ c := by
      rw [abs_mul, abs_of_pos c_pos]
      exact mul_le_of_le_one_right c_pos.le (hb i j)
    have hcb' := abs_le.mp hcb
    rw [integral_const_mul, hgs _ _ (hu i) (hv j), huv,
      arcsin_sin (by linarith [c_lt]) (by linarith [c_lt])]
    ring
  have habs : |2 * c / π * ∑ i, ∑ j, a i j * b i j| ≤ 1 := by
    rw [← hval, ← norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun g => ?_)).trans (by simp)
    rw [norm_eq_abs]
    simpa only [mul_assoc] using ha (fun i => sg ⟪g, u i⟫) (fun j => sg ⟪g, v j⟫)
      (fun _ => sg_or _) fun _ => sg_or _
  rwa [abs_mul, abs_of_pos (by have := c_pos; positivity)] at habs

/-- **ana.interpolation.grothendieck.proof** -/
theorem grothendieck {m n : ℕ} (a : Matrix (Fin m) (Fin n) ℝ)
    (ha : ∀ (s : Fin m → ℝ) (t : Fin n → ℝ), (∀ i, s i = 1 ∨ s i = -1) →
      (∀ j, t j = 1 ∨ t j = -1) → |∑ i, ∑ j, a i j * s i * t j| ≤ 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x : Fin m → H) (y : Fin n → H) (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ j, ‖y j‖ ≤ 1) :
    |∑ i, ∑ j, a i j * ⟪x i, y j⟫| ≤ π / (2 * log (1 + √2)) := by
  have hc := c_pos
  change _ ≤ π / (2 * c)
  rcases isEmpty_or_nonempty (Fin m) with hm | ⟨⟨i₀⟩⟩
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, abs_zero]; positivity
  -- Step 1
  obtain ⟨N', w, hw⟩ := to_finite (Sum.elim x y)
  have hn : ∀ i, ‖w i‖ = ‖Sum.elim x y i‖ := fun i => by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hw]
  have hl := fun i j => lengthen (w (.inl i)) (w (.inr j)) ((hn _).trans_le (hx i))
    ((hn _).trans_le (hy j))
  have hx' := fun i => (lengthen (w (.inl i)) 0 ((hn _).trans_le (hx i)) (by simp)).1
  have hy' := fun j => (lengthen 0 (w (.inr j)) (by simp) ((hn _).trans_le (hy j))).2.1
  -- Step 2
  obtain ⟨N, u, v, hu, hv, huv⟩ := bent _ _ hx' hy'
  have hN : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · have h0 : u i₀ = 0 := Subsingleton.elim _ _
      have := hu i₀
      simp [h0] at this
    · exact h
  -- Step 3
  have h3 := average hN a ha (fun i j => ⟪x i, y j⟫)
    (fun i j => (abs_real_inner_le_norm _ _).trans
      (by nlinarith [hx i, hy j, norm_nonneg (x i), norm_nonneg (y j)])) u v hu hv
    fun i j => by rw [huv, (hl i j).2.2, hw]; rfl
  rw [le_div_iff₀ (by positivity)]
  rw [div_mul_eq_mul_div, div_le_one pi_pos] at h3
  linarith

end Arche.Lessons.Interpolation.Grothendieck
