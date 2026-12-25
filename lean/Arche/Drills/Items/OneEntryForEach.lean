import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.OneEntryForEach

/-!
Certificates for the drills of
`library/drills/dev.lin.spectral.infinite.one-entry-for-each-number.yaml`.

The space `ℓ²` of lists is Mathlib's `lp (fun _ : ℕ => ℝ) 2`. The lemmas `exists_list_iff`,
`sq_norm_eq` and `inner_eq` say that it is the space that the drills describe.
-/

open Filter Topology Finset
open scoped RealInnerProductSpace unitInterval

/-- The lists `x = (x₀, x₁, …)` of real numbers with a finite sum `∑ xᵢ²`. -/
abbrev L2 : Type := lp (fun _ : ℕ => ℝ) 2

/-! ### The space of lists -/

theorem mem_iff (x : ℕ → ℝ) : Memℓp x 2 ↔ Summable fun i => x i ^ 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simp

/-- A list belongs to `ℓ²` exactly if the sum of its squares is finite. -/
theorem exists_list_iff (x : ℕ → ℝ) : (∃ y : L2, ∀ i, y i = x i) ↔ Summable fun i => x i ^ 2 := by
  rw [← mem_iff]
  constructor
  · rintro ⟨y, hy⟩
    have : (y : ℕ → ℝ) = x := funext hy
    rw [← this]
    exact lp.memℓp y
  · intro h
    exact ⟨⟨x, h⟩, fun _ => rfl⟩

theorem summable_sq (x : L2) : Summable fun i => x i ^ 2 := (mem_iff _).1 (lp.memℓp x)

/-- The product is `⟨x, y⟩ = ∑ xᵢyᵢ`, and the sum converges. -/
theorem inner_eq (x y : L2) : HasSum (fun i => x i * y i) ⟪x, y⟫ := by
  have := lp.hasSum_inner (𝕜 := ℝ) x y
  simpa [mul_comm] using this

/-- The square of the length is `∑ xᵢ²`. -/
theorem sq_norm_eq (x : L2) : ‖x‖ ^ 2 = ∑' i, x i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← (inner_eq x x).tsum_eq]
  simp only [sq]

/-- If each entry of `y` is at most `c` times that of `x`, then `‖y‖ ≤ c‖x‖`. -/
theorem norm_le_of_entries (x y : L2) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, |y i| ≤ c * |x i|) :
    ‖y‖ ≤ c * ‖x‖ := by
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, mul_pow, sq_norm_eq,
    sq_norm_eq, ← tsum_mul_left]
  refine (summable_sq y).tsum_le_tsum (fun i => ?_) ((summable_sq x).mul_left _)
  rw [← sq_abs (y i), ← sq_abs (x i), ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2

/-- The list with a single `1`, at the place `i`. -/
noncomputable def e (i : ℕ) : L2 := lp.single 2 i (1 : ℝ)

theorem e_apply (i j : ℕ) : e i j = if j = i then 1 else 0 := by
  by_cases h : j = i
  · subst h; simp [e]
  · simp [e, h]

theorem norm_e (i : ℕ) : ‖e i‖ = 1 := by
  simp [e, lp.norm_single]

/-! ### Vectors that measure -/

theorem hasSum_quarter : HasSum (fun i : ℕ => ((1 / 2 : ℝ) ^ i) ^ 2) (4 / 3) := by
  have := hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
  convert this using 1
  · ext i
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  · norm_num

/-- Drill `dev.lin.spectral.infinite.one-entry-for-each-number/largest-on-unit-lists`. The sum
`∑ xᵢ/2ⁱ` converges for every list in `ℓ²`. Its largest value for the lists with `∑ xᵢ² = 1` is
`√(4/3)`, and it is reached. The only fraction `a/b` in lowest terms with this root is `4/3`.
With `u = (1, 1/2, 1/4, …)` the sum is `⟨x, u⟩`, it is at most `‖x‖‖u‖`, the value `‖u‖` is reached for
`x = u/‖u‖`, and `‖u‖² = 1 + 1/4 + 1/16 + ⋯ = 4/3`. -/
theorem largest_on_unit_lists :
    let S : Set ℝ := {s | ∃ x : L2, ∑' i, x i ^ 2 = 1 ∧ HasSum (fun i => x i / 2 ^ i) s}
    (∀ x : L2, Summable fun i => x i / 2 ^ i) ∧
    IsGreatest S (√(4 / 3)) ∧
    (∀ a b : ℕ, 0 < b → a.Coprime b → (IsGreatest S (√((a : ℝ) / b)) ↔ a = 4 ∧ b = 3)) ∧
    (∃ u : L2, (∀ i, u i = 1 / 2 ^ i) ∧ (∀ x : L2, HasSum (fun i => x i / 2 ^ i) ⟪x, u⟫) ∧
      (∀ x : L2, ⟪x, u⟫ ≤ ‖x‖ * ‖u‖) ∧ ‖(‖u‖⁻¹ • u)‖ = 1 ∧ ⟪‖u‖⁻¹ • u, u⟫ = ‖u‖ ∧
      ‖u‖ ^ 2 = 4 / 3 ∧ HasSum (fun i : ℕ => ((1 / 2 : ℝ) ^ i) ^ 2) (4 / 3)) := by
  intro S
  obtain ⟨u, hu⟩ := (exists_list_iff fun i => (1 / 2 : ℝ) ^ i).2 hasSum_quarter.summable
  have hs : ∀ x : L2, HasSum (fun i => x i / 2 ^ i) ⟪x, u⟫ := by
    intro x
    convert inner_eq x u using 2 with i
    rw [hu, one_div, inv_pow, div_eq_mul_inv]
  have hn : ‖u‖ ^ 2 = 4 / 3 := by
    rw [sq_norm_eq, ← hasSum_quarter.tsum_eq]
    simp only [hu]
  have hr : √(4 / 3) = ‖u‖ := by rw [← hn, Real.sqrt_sq (norm_nonneg _)]
  have h0 : ‖u‖ ≠ 0 := by
    intro h
    rw [h] at hn
    norm_num at hn
  have h1 : ‖(‖u‖⁻¹ • u)‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0]
  have h2 : ⟪‖u‖⁻¹ • u, u⟫ = ‖u‖ := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  have hg : IsGreatest S (√(4 / 3)) := by
    rw [hr]
    constructor
    · refine ⟨‖u‖⁻¹ • u, ?_, ?_⟩
      · rw [← sq_norm_eq, h1, one_pow]
      · have := hs (‖u‖⁻¹ • u)
        rwa [h2] at this
    · rintro s ⟨x, hx, hxs⟩
      rw [← sq_norm_eq] at hx
      have hx1 : ‖x‖ = 1 := by
        nlinarith [norm_nonneg x]
      rw [hxs.unique (hs x)]
      simpa [hx1] using real_inner_le_norm x u
  refine ⟨fun x => (hs x).summable, hg, fun a b hb hab => ?_, u, fun i => ?_, hs,
    fun x => real_inner_le_norm x u, h1, h2, hn, hasSum_quarter⟩
  · constructor
    · intro h
      have h3 := h.unique hg
      rw [Real.sqrt_inj (by positivity) (by norm_num),
        div_eq_div_iff (by positivity) (by norm_num)] at h3
      have h4 : a * 3 = 4 * b := by exact_mod_cast h3
      have ha : a ∣ 4 := hab.dvd_of_dvd_mul_right ⟨3, h4.symm⟩
      have hb' : b ∣ 3 := hab.symm.dvd_of_dvd_mul_left ⟨4, by rw [h4, mul_comm]⟩
      have := Nat.le_of_dvd (by norm_num) ha
      have := Nat.le_of_dvd (by norm_num) hb'
      have : b ≠ 0 := hb.ne'
      omega
    · rintro ⟨rfl, rfl⟩
      exact_mod_cast hg
  · rw [hu, one_div, inv_pow, one_div]

/-- The sum `y₀ + y₁ + ⋯` converges: the sums of the first `n` members have a limit. -/
def Converges (y : ℕ → ℝ) : Prop := ∃ s, Tendsto (fun n => ∑ i ∈ range n, y i) atTop (𝓝 s)

/-- The sum `y₀ + y₁ + ⋯` is infinite: the sums of the first `n` members exceed every bound. -/
def IsInfinite (y : ℕ → ℝ) : Prop := Tendsto (fun n => ∑ i ∈ range n, y i) atTop atTop

theorem IsInfinite.not_converges {y : ℕ → ℝ} (h : IsInfinite y) : ¬ Converges y :=
  fun ⟨_, hs⟩ => not_tendsto_nhds_of_tendsto_atTop h _ hs

theorem isInfinite_of_not_summable {y : ℕ → ℝ} (h0 : ∀ i, 0 ≤ y i) (h : ¬ Summable y) :
    IsInfinite y :=
  (not_summable_iff_tendsto_nat_atTop_of_nonneg h0).1 h

/-- If `u` lies in `ℓ²`, then `∑ uᵢxᵢ` converges for every `x` in `ℓ²`. -/
theorem converges_of_mem {u : ℕ → ℝ} (hu : Summable fun i => u i ^ 2) (x : L2) :
    Converges fun i => u i * x i := by
  obtain ⟨v, hv⟩ := (exists_list_iff u).2 hu
  refine ⟨⟪v, x⟫, ?_⟩
  simpa only [hv] using (inner_eq v x).tendsto_sum_nat

theorem not_summable_succ : ¬ Summable fun i : ℕ => 1 / ((i : ℝ) + 1) := by
  have := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)) 1).not.2
    Real.not_summable_one_div_natCast
  simpa using this

theorem summable_succ_sq : Summable fun i : ℕ => (1 / ((i : ℝ) + 1)) ^ 2 := by
  have := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).2
    (Real.summable_one_div_nat_pow.2 (by norm_num))
  simpa using this

theorem log_succ_pos {n : ℕ} (hn : 0 < n) : 0 < Real.log ((n : ℝ) + 1) :=
  Real.log_pos (by have : (0 : ℝ) < n := by exact_mod_cast hn
                   linarith)

/-- `∑ 1/(n logᵖ(n + 1))` converges exactly if `∑ 1/logᵖ(2ᵏ + 1)` does. -/
theorem condensed (p : ℕ) :
    (Summable fun k : ℕ => 1 / Real.log ((2 : ℝ) ^ k + 1) ^ p) ↔
      Summable fun n : ℕ => 1 / ((n : ℝ) * Real.log ((n : ℝ) + 1) ^ p) := by
  rw [← summable_condensed_iff_of_nonneg
    (f := fun n : ℕ => 1 / ((n : ℝ) * Real.log ((n : ℝ) + 1) ^ p))]
  · refine summable_congr fun k => ?_
    have : (2 : ℝ) ^ k ≠ 0 := by positivity
    push_cast
    field_simp
  · intro n
    have : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith [n.cast_nonneg (α := ℝ)])
    positivity
  · intro m n hm hmn
    have h1 := log_succ_pos hm
    have h2 : (0 : ℝ) < m := by exact_mod_cast hm
    have h3 : (m : ℝ) ≤ n := by exact_mod_cast hmn
    gcongr

/-- `∑ 1/((i + 1) log(i + 2))` is infinite. -/
theorem not_summable_log : ¬ Summable fun i : ℕ => 1 / (((i : ℝ) + 1) * Real.log ((i : ℝ) + 2)) := by
  intro h
  have h1 : Summable fun n : ℕ => 1 / ((n : ℝ) * Real.log ((n : ℝ) + 1) ^ 1) := by
    rw [← summable_nat_add_iff 1]
    convert h using 3 with i
    push_cast
    rw [pow_one, add_assoc]
    norm_num
  have h2 := (condensed 1).2 h1
  apply not_summable_succ
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun k => ?_) (h2.mul_left (Real.log 2))
  have hp : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have h4 : 0 < Real.log ((2 : ℝ) ^ k + 1) := Real.log_pos (by linarith)
  have h5 : Real.log ((2 : ℝ) ^ k + 1) ≤ (k + 1) * Real.log 2 := by
    have : Real.log ((2 : ℝ) ^ (k + 1)) = (k + 1) * Real.log 2 := by
      rw [Real.log_pow]; push_cast; ring
    rw [← this]
    exact Real.log_le_log (by positivity) (by rw [pow_succ]; linarith)
  rw [pow_one, mul_one_div, div_le_div_iff₀ (by positivity) h4]
  linarith

/-- `∑ 1/((i + 1) log²(i + 2))` is finite. -/
theorem summable_log_sq :
    Summable fun i : ℕ => 1 / (((i : ℝ) + 1) * Real.log ((i : ℝ) + 2) ^ 2) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : Summable fun k : ℕ => 1 / Real.log ((2 : ℝ) ^ k + 1) ^ 2 := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun i => by positivity) (fun k => ?_)
      (summable_succ_sq.mul_left (1 / Real.log 2 ^ 2))
    have h5 : ((k : ℝ) + 1) * Real.log 2 ≤ Real.log ((2 : ℝ) ^ (k + 1) + 1) := by
      have : Real.log ((2 : ℝ) ^ (k + 1)) = (k + 1) * Real.log 2 := by
        rw [Real.log_pow]; push_cast; ring
      rw [← this]
      exact Real.log_le_log (by positivity) (by linarith)
    calc 1 / Real.log ((2 : ℝ) ^ (k + 1) + 1) ^ 2 ≤ 1 / (((k : ℝ) + 1) * Real.log 2) ^ 2 := by
          gcongr
      _ = _ := by field_simp
  have h2 := (summable_nat_add_iff 1).2 ((condensed 2).1 h1)
  convert h2 using 3 with i
  push_cast
  rw [add_assoc]
  norm_num

/-- Drill `dev.lin.spectral.infinite.one-entry-for-each-number/which-lists-measure`. The sum
`∑ uᵢxᵢ` converges for every `x` in `ℓ²` if `uᵢ = 1/(i + 1)`, if `uᵢ = (-1)ⁱ/2ⁱ` and if `u₅ = 1` and all
other `uᵢ = 0` (options 0, 2, 3). It does not for `uᵢ = 1` and `uᵢ = 1/√(i + 1)` (options 1, 4).
For every `u` in `ℓ²` it converges, because `|uᵢxᵢ| ≤ (uᵢ² + xᵢ²)/2`, and options 0, 2, 3 lie in `ℓ²`.
For `uᵢ = 1` the list `xᵢ = 1/(i + 1)` lies in `ℓ²` and gives an infinite sum. The list
`uᵢ = 1/√(i + 1)` is not in `ℓ²`, since `∑ 1/(i + 1)` is infinite; for it the list
`xᵢ = 1/(√(i + 1) log(i + 2))` lies in `ℓ²` and gives an infinite sum. -/
theorem which_lists_measure :
    ((∀ x : L2, Converges fun i => 1 / ((i : ℝ) + 1) * x i) ∧
      (¬ ∀ x : L2, Converges fun i => 1 * x i) ∧
      (∀ x : L2, Converges fun i => (-1) ^ i / 2 ^ i * x i) ∧
      (∀ x : L2, Converges fun i => (if i = 5 then 1 else 0) * x i) ∧
      (¬ ∀ x : L2, Converges fun i => 1 / √((i : ℝ) + 1) * x i)) ∧
    (∀ u : ℕ → ℝ, (Summable fun i => u i ^ 2) → ∀ x : L2, Converges fun i => u i * x i) ∧
    (∀ a b : ℝ, |a * b| ≤ 1 / 2 * (a ^ 2 + b ^ 2)) ∧
    ((Summable fun i : ℕ => (1 / ((i : ℝ) + 1)) ^ 2) ∧
      (Summable fun i : ℕ => ((-1 : ℝ) ^ i / 2 ^ i) ^ 2) ∧
      (Summable fun i : ℕ => (if i = 5 then (1 : ℝ) else 0) ^ 2)) ∧
    (∃ x : L2, (∀ i, x i = 1 / ((i : ℝ) + 1)) ∧ IsInfinite fun i => 1 * x i) ∧
    (IsInfinite (fun i : ℕ => 1 / ((i : ℝ) + 1)) ∧
      ¬ Summable fun i : ℕ => (1 / √((i : ℝ) + 1)) ^ 2) ∧
    (∃ x : L2, (∀ i, x i = 1 / (√((i : ℝ) + 1) * Real.log ((i : ℝ) + 2))) ∧
      IsInfinite fun i : ℕ => 1 / √((i : ℝ) + 1) * x i) := by
  have s2 : Summable fun i : ℕ => ((-1 : ℝ) ^ i / 2 ^ i) ^ 2 := by
    convert hasSum_quarter.summable using 2 with i
    rw [div_pow, ← pow_mul, mul_comm i 2, pow_mul, one_div, inv_pow, inv_pow]
    simp
  have s3 : Summable fun i : ℕ => (if i = 5 then (1 : ℝ) else 0) ^ 2 := by
    refine summable_of_ne_finset_zero (s := {5}) fun i hi => ?_
    have : i ≠ 5 := by simpa using hi
    simp [this]
  have hinf : IsInfinite (fun i : ℕ => 1 / ((i : ℝ) + 1)) :=
    isInfinite_of_not_summable (fun i => by positivity) not_summable_succ
  have x1 : ∃ x : L2, (∀ i, x i = 1 / ((i : ℝ) + 1)) ∧ IsInfinite fun i => 1 * x i := by
    obtain ⟨x, hx⟩ := (exists_list_iff _).2 summable_succ_sq
    exact ⟨x, hx, by simpa only [hx, one_mul] using hinf⟩
  have hlog : ∀ i : ℕ, 0 < Real.log ((i : ℝ) + 2) := fun i =>
    Real.log_pos (by linarith [i.cast_nonneg (α := ℝ)])
  have hsq : ∀ i : ℕ, √((i : ℝ) + 1) ^ 2 = (i : ℝ) + 1 := fun i => Real.sq_sqrt (by positivity)
  have x4 : ∃ x : L2, (∀ i, x i = 1 / (√((i : ℝ) + 1) * Real.log ((i : ℝ) + 2))) ∧
      IsInfinite fun i : ℕ => 1 / √((i : ℝ) + 1) * x i := by
    obtain ⟨x, hx⟩ := (exists_list_iff
      fun i : ℕ => 1 / (√((i : ℝ) + 1) * Real.log ((i : ℝ) + 2))).2 (by
        convert summable_log_sq using 2 with i
        rw [div_pow, mul_pow, hsq, one_pow])
    refine ⟨x, hx, ?_⟩
    have : (fun i : ℕ => 1 / √((i : ℝ) + 1) * x i) =
        fun i : ℕ => 1 / (((i : ℝ) + 1) * Real.log ((i : ℝ) + 2)) := by
      ext i
      rw [hx, div_mul_div_comm, one_mul, ← mul_assoc, ← sq, hsq]
    rw [this]
    refine isInfinite_of_not_summable (fun i => ?_) not_summable_log
    have := hlog i
    positivity
  refine ⟨⟨converges_of_mem summable_succ_sq, fun h => ?_, converges_of_mem s2,
    converges_of_mem s3, fun h => ?_⟩, fun u hu x => converges_of_mem hu x, fun a b => ?_,
    ⟨summable_succ_sq, s2, s3⟩, x1, ⟨hinf, ?_⟩, x4⟩
  · obtain ⟨x, -, hx⟩ := x1
    exact hx.not_converges (h x)
  · obtain ⟨x, -, hx⟩ := x4
    exact hx.not_converges (h x)
  · rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (a + b), sq_nonneg (a - b)]
  · simpa only [div_pow, hsq, one_pow] using not_summable_succ

/-! ### Eigenvectors or not? -/

/-- The continuous real functions on the interval from `0` to `1`. -/
abbrev V : Type := C(I, ℝ)

/-- `T` has an eigenvector: a function `f ≠ 0` with `Tf = lf` for some real `l`. -/
def HasEigenvector (T : V →ₗ[ℝ] V) : Prop := ∃ f : V, f ≠ 0 ∧ ∃ l : ℝ, T f = l • f

/-- The operator that multiplies by the continuous function `g`. -/
def mulBy (g : V) : V →ₗ[ℝ] V := LinearMap.mulLeft ℝ g

theorem mulBy_apply (g f : V) (t : I) : mulBy g f t = g t * f t := rfl

/-- The operator `(Tf)(t) = f(1 - t)`. -/
def flip : V →ₗ[ℝ] V where
  toFun f := ⟨fun t => f (σ t), by fun_prop⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The operator that sends `f` to the constant function with the value `∫₀¹ f(s) ds`. -/
noncomputable def mean : V →ₗ[ℝ] V where
  toFun f := ContinuousMap.const I (∫ s : I, f s)
  map_add' f g := by
    ext t
    exact MeasureTheory.integral_add
      (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  map_smul' c f := by
    ext t
    exact MeasureTheory.integral_const_mul c _

/-- If `f ≠ 0` and `gf = lf`, then `g` has the constant value `l` on an interval. -/
theorem constant_of_eigen {g f : V} {l : ℝ} (hf : f ≠ 0) (h : mulBy g f = l • f) :
    ∃ a b : I, a < b ∧ ∀ t ∈ Set.Icc a b, g t = l := by
  obtain ⟨t₀, ht₀⟩ : ∃ t, f t ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hf (ContinuousMap.ext hc)
  have hU : {t | f t ≠ 0} ∈ 𝓝 t₀ := (isOpen_ne_fun f.continuous continuous_const).mem_nhds ht₀
  have hg : ∀ t, f t ≠ 0 → g t = l := by
    intro t ht
    have := congrArg (fun k : V => k t) h
    exact mul_right_cancel₀ ht this
  obtain ⟨a, b, hab, hn, hs⟩ := exists_Icc_mem_subset_of_mem_nhds hU
  refine ⟨a, b, lt_of_le_of_ne (hab.1.trans hab.2) ?_, fun t ht => hg t (hs ht)⟩
  rintro rfl
  rw [Set.Icc_self] at hn
  have h1 : a = t₀ := le_antisymm hab.1 hab.2
  rw [h1] at hn
  obtain ⟨s, h2, h3⟩ := nonempty_of_mem (inter_mem_nhdsWithin {t₀}ᶜ hn)
  exact h2 h3

/-- If `g` has the constant value `l` between `a` and `b`, then some `f ≠ 0` that is `0` outside this
interval satisfies `gf = lf`. -/
theorem eigen_of_constant {g : V} {l : ℝ} {a b : I} (hab : a < b)
    (h : ∀ t ∈ Set.Icc a b, g t = l) :
    ∃ f : V, f ≠ 0 ∧ (∀ t, t ∉ Set.Icc a b → f t = 0) ∧ mulBy g f = l • f := by
  have hab' : (a : ℝ) < b := hab
  let f : V := ⟨fun t => max 0 (((t : ℝ) - a) * (b - t)), by fun_prop⟩
  have h0 : ∀ t, t ∉ Set.Icc a b → f t = 0 := by
    intro t ht
    refine max_eq_left ?_
    by_cases h1 : a ≤ t
    · have h2 : (b : ℝ) < t := lt_of_not_ge fun h2 => ht ⟨h1, h2⟩
      have h1' : (a : ℝ) ≤ t := h1
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h1') (sub_nonpos.2 h2.le)
    · have h1' : (t : ℝ) < a := not_le.1 h1
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h1'.le)
        (sub_nonneg.2 (h1'.le.trans hab'.le))
  refine ⟨f, fun hf => ?_, h0, ?_⟩
  · have hm : ((a : ℝ) + b) / 2 ∈ I := ⟨by linarith [a.2.1, b.2.1], by linarith [a.2.2, b.2.2]⟩
    have h1 : f ⟨_, hm⟩ = 0 := by rw [hf]; rfl
    have h2 : (((a : ℝ) + b) / 2 - a) * (b - (a + b) / 2) ≤ f ⟨_, hm⟩ := le_max_right _ _
    rw [h1] at h2
    nlinarith
  · ext t
    by_cases ht : t ∈ Set.Icc a b
    · simp [mulBy_apply, h t ht]
    · simp [mulBy_apply, h0 t ht]

/-- The function `t`. -/
def g₀ : V := ⟨fun t => (t : ℝ), by fun_prop⟩
/-- The function `t²`. -/
def g₃ : V := ⟨fun t => (t : ℝ) ^ 2, by fun_prop⟩
/-- The function `max(t, 1/2)`. -/
noncomputable def g₄ : V := ⟨fun t => max (t : ℝ) (1 / 2), by fun_prop⟩

/-- Drill `dev.lin.spectral.infinite.one-entry-for-each-number/which-have-an-eigenvector`. On the
continuous real functions on the interval from `0` to `1` the operators `f(1 - t)`, `∫₀¹ f(s) ds` and
`max(t, 1/2) f(t)` have an eigenvector (options 1, 2, 4), and `t f(t)` and `t² f(t)` have none
(options 0, 3). The first part says which operators these are.
If `(t - l)f(t) = 0` for all `t`, or `(t² - l)f(t) = 0` for all `t`, then `f` is `0` except perhaps at one
point, and then `f = 0`. The constant function `1` is an eigenvector of the second and the third
operator. Every function that is `0` for `t ≥ 1/2` is multiplied by `1/2` in the last, and there is
such a function `≠ 0`. The last part is the note: the operator that multiplies by a continuous
function `g` has an eigenvector exactly if `g` is constant on some interval from `a` to `b` with
`a < b`. -/
theorem which_have_an_eigenvector :
    ((∀ f t, mulBy g₀ f t = (t : ℝ) * f t) ∧
      (∀ f (t t' : I), (t' : ℝ) = 1 - t → flip f t = f t') ∧
      (∀ f t, mean f t = ∫ s : I, f s) ∧
      (∀ f t, mulBy g₃ f t = (t : ℝ) ^ 2 * f t) ∧
      (∀ f t, mulBy g₄ f t = max (t : ℝ) (1 / 2) * f t)) ∧
    (¬ HasEigenvector (mulBy g₀) ∧ HasEigenvector flip ∧ HasEigenvector mean ∧
      ¬ HasEigenvector (mulBy g₃) ∧ HasEigenvector (mulBy g₄)) ∧
    (∀ (l : ℝ) (f : V), ((∀ t : I, ((t : ℝ) - l) * f t = 0) ∨
      (∀ t : I, ((t : ℝ) ^ 2 - l) * f t = 0)) → {t | f t ≠ 0}.Subsingleton ∧ f = 0) ∧
    ((1 : V) ≠ 0 ∧ flip 1 = 1 ∧ mean 1 = 1) ∧
    ((∀ f : V, (∀ t : I, 1 / 2 ≤ (t : ℝ) → f t = 0) → mulBy g₄ f = (1 / 2 : ℝ) • f) ∧
      ∃ f : V, f ≠ 0 ∧ ∀ t : I, 1 / 2 ≤ (t : ℝ) → f t = 0) ∧
    (∀ g : V, HasEigenvector (mulBy g) ↔
      ∃ a b : I, a < b ∧ ∃ l : ℝ, ∀ t ∈ Set.Icc a b, g t = l) := by
  have note : ∀ g : V, HasEigenvector (mulBy g) ↔
      ∃ a b : I, a < b ∧ ∃ l : ℝ, ∀ t ∈ Set.Icc a b, g t = l := by
    intro g
    constructor
    · rintro ⟨f, hf, l, h⟩
      obtain ⟨a, b, hab, hl⟩ := constant_of_eigen hf h
      exact ⟨a, b, hab, l, hl⟩
    · rintro ⟨a, b, hab, l, h⟩
      obtain ⟨f, hf, -, hl⟩ := eigen_of_constant hab h
      exact ⟨f, hf, l, hl⟩
  have n0 : ¬ HasEigenvector (mulBy g₀) := by
    rw [note]
    rintro ⟨a, b, hab, l, h⟩
    have h1 : (a : ℝ) = l := h a ⟨le_rfl, hab.le⟩
    have h2 : (b : ℝ) = l := h b ⟨hab.le, le_rfl⟩
    exact hab.ne (Subtype.ext (h1.trans h2.symm))
  have n3 : ¬ HasEigenvector (mulBy g₃) := by
    rw [note]
    rintro ⟨a, b, hab, l, h⟩
    have h1 : (a : ℝ) ^ 2 = l := h a ⟨le_rfl, hab.le⟩
    have h2 : (b : ℝ) ^ 2 = l := h b ⟨hab.le, le_rfl⟩
    have h3 : (a : ℝ) < b := hab
    nlinarith [a.2.1]
  have one_ne : (1 : V) ≠ 0 := one_ne_zero
  have f1 : flip 1 = 1 := rfl
  have m1 : mean 1 = 1 := by
    ext t
    change ∫ _ : I, (1 : ℝ) = 1
    simp
  have half : ∃ f : V, f ≠ 0 ∧ ∀ t : I, 1 / 2 ≤ (t : ℝ) → f t = 0 := by
    refine ⟨⟨fun t => max 0 (1 / 2 - (t : ℝ)), by fun_prop⟩, fun h => ?_, fun t ht => ?_⟩
    · have := congrArg (fun k : V => k 0) h
      norm_num at this
    · exact max_eq_left (sub_nonpos.2 ht)
  have mul4 : ∀ f : V, (∀ t : I, 1 / 2 ≤ (t : ℝ) → f t = 0) → mulBy g₄ f = (1 / 2 : ℝ) • f := by
    intro f hf
    ext t
    change max (t : ℝ) (1 / 2) * f t = 1 / 2 * f t
    rcases le_total (1 / 2) (t : ℝ) with h | h
    · rw [hf t h, mul_zero, mul_zero]
    · rw [max_eq_right h]
  refine ⟨⟨fun _ _ => rfl, fun f t t' h => ?_, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩,
    ⟨n0, ⟨1, one_ne, 1, by rw [f1, one_smul]⟩, ⟨1, one_ne, 1, by rw [m1, one_smul]⟩, n3, ?_⟩,
    fun l f h => ⟨?_, ?_⟩, ⟨one_ne, f1, m1⟩, ⟨mul4, half⟩, note⟩
  · exact congrArg f (Subtype.ext h.symm)
  · obtain ⟨f, hf, h⟩ := half
    exact ⟨f, hf, _, mul4 f h⟩
  · intro s hs t ht
    rcases h with h | h
    · have h1 := (mul_eq_zero.1 (h s)).resolve_right hs
      have h2 := (mul_eq_zero.1 (h t)).resolve_right ht
      exact Subtype.ext (by linarith)
    · have h1 := (mul_eq_zero.1 (h s)).resolve_right hs
      have h2 := (mul_eq_zero.1 (h t)).resolve_right ht
      exact Subtype.ext ((pow_left_inj₀ s.2.1 t.2.1 two_ne_zero).1 (by linarith))
  · by_contra hf
    rcases h with h | h
    · refine n0 ⟨f, hf, l, ContinuousMap.ext fun t => ?_⟩
      change (t : ℝ) * f t = l * f t
      linarith [h t]
    · refine n3 ⟨f, hf, l, ContinuousMap.ext fun t => ?_⟩
      change (t : ℝ) ^ 2 * f t = l * f t
      linarith [h t]

/-- An operator on `ℓ²` is compact if it sends each bounded sequence of vectors to a sequence of
which some part converges. -/
def Compact (T : L2 → L2) : Prop :=
  ∀ x : ℕ → L2, (∃ C : ℝ, ∀ n, ‖x n‖ ≤ C) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y : L2, Tendsto (fun n => T (x (φ n))) atTop (𝓝 y)

/-- `T` multiplies `xᵢ` by `aᵢ`, for all `i`. -/
def Multiplies (T : L2 → L2) (a : ℕ → ℝ) : Prop := ∀ x i, T x i = a i * x i

/-- For bounded numbers `aᵢ` there is such an operator, linear and continuous. -/
theorem exists_diagonal {a : ℕ → ℝ} {C : ℝ} (h : ∀ i, |a i| ≤ C) :
    ∃ T : L2 →L[ℝ] L2, Multiplies T a := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (h 0)
  have hm : ∀ x : L2, Memℓp (fun i => a i * x i) 2 := by
    intro x
    rw [mem_iff]
    refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_)
      ((summable_sq x).mul_left (C ^ 2))
    rw [mul_pow, ← sq_abs (a i)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (h i) 2) (sq_nonneg _)
  let L : L2 →ₗ[ℝ] L2 :=
    { toFun := fun x => ⟨fun i => a i * x i, hm x⟩
      map_add' := fun x y => by ext i; exact mul_add _ _ _
      map_smul' := fun c x => by ext i; exact mul_left_comm _ _ _ }
  refine ⟨L.mkContinuous C fun x => norm_le_of_entries _ _ hC fun i => ?_, fun x i => rfl⟩
  change |a i * x i| ≤ _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (h i) (abs_nonneg _)

/-- With all entries after the first `k` replaced by `0` the operator is compact. -/
theorem exists_truncated (a : ℕ → ℝ) (k : ℕ) :
    ∃ F : L2 →L[ℝ] L2, IsCompactOperator F ∧ ∀ x i, F x i = if i < k then a i * x i else 0 := by
  induction k with
  | zero => exact ⟨0, isCompactOperator_zero, fun x i => by simp⟩
  | succ k ih =>
    obtain ⟨F, hF, h⟩ := ih
    let G : ℝ →L[ℝ] L2 := ContinuousLinearMap.toSpanSingleton ℝ (a k • e k)
    have hG : IsCompactOperator (G ∘ innerSL ℝ (e k)) :=
      (isCompactOperator_of_locallyCompactSpace_rng G).comp_clm _
    refine ⟨F + G.comp (innerSL ℝ (e k)), hF.add hG, fun x i => ?_⟩
    have h1 : ⟪e k, x⟫ = x k := by
      simp [e, lp.inner_single_left]
    have h2 : (F + G.comp (innerSL ℝ (e k))) x i = F x i + ⟪e k, x⟫ * (a k * e k i) := rfl
    rw [h2, h, h1, e_apply]
    rcases lt_trichotomy i k with hi | rfl | hi
    · simp [hi, hi.ne, hi.trans (Nat.lt_succ_self k)]
    · simp [mul_comm]
    · simp [hi.not_gt, hi.ne', Nat.not_lt.2 (Nat.succ_le_of_lt hi)]

/-- A diagonal operator on `ℓ²` is compact exactly if its entries tend to `0`. -/
theorem compact_iff {T : L2 → L2} {a : ℕ → ℝ} (hT : Multiplies T a) :
    Compact T ↔ Tendsto a atTop (𝓝 0) := by
  constructor
  · intro hc
    by_contra ha
    rw [Metric.tendsto_atTop] at ha
    push Not at ha
    obtain ⟨ε, hε, ha⟩ := ha
    obtain ⟨ψ, hψ, hψa⟩ := extraction_of_frequently_atTop (frequently_atTop.2 ha)
    obtain ⟨φ, hφ, y, hy⟩ := hc (fun n => e (ψ n)) ⟨1, fun n => (norm_e _).le⟩
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hy.cauchySeq ε hε
    have h1 := hN (N + 1) (Nat.le_succ N)
    have hne : ψ (φ (N + 1)) ≠ ψ (φ N) := (hψ (hφ (Nat.lt_succ_self N))).ne'
    have h2 := lp.norm_apply_le_norm (two_ne_zero) (T (e (ψ (φ (N + 1)))) - T (e (ψ (φ N))))
      (ψ (φ (N + 1)))
    rw [FunLike.coe_sub, Pi.sub_apply, hT, hT, e_apply, e_apply, ite_eq_left rfl,
      ite_eq_right hne, mul_one, mul_zero, sub_zero] at h2
    have h3 := hψa (φ (N + 1))
    rw [dist_zero_right] at h3
    rw [dist_eq_norm] at h1
    linarith
  · intro ha x hx
    obtain ⟨C, hC⟩ := hx
    obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto a ha).exists_norm_le
    obtain ⟨D, hD⟩ := exists_diagonal (a := a) (C := B) fun i => hB _ ⟨i, rfl⟩
    have hTD : T = D := by
      ext x i
      rw [hT, hD]
    choose F hF hFa using exists_truncated a
    have hlim : Tendsto F atTop (𝓝 D) := by
      rw [Metric.tendsto_atTop] at ha ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := ha (ε / 2) (by linarith)
      refine ⟨N, fun k hk => ?_⟩
      rw [dist_eq_norm]
      refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun x => ?_)
        (half_lt_self hε)
      refine norm_le_of_entries _ _ (by linarith) fun i => ?_
      have : (F k - D) x i = F k x i - D x i := rfl
      rw [this, hFa, hD]
      split_ifs with hi
      · rw [sub_self, abs_zero]; positivity
      · have h1 := (hN i (hk.trans (not_lt.1 hi))).le
        rw [dist_zero_right, Real.norm_eq_abs] at h1
        rw [zero_sub, abs_neg, abs_mul]
        exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    have hDc : IsCompactOperator D := isCompactOperator_of_tendsto hlim (Eventually.of_forall hF)
    obtain ⟨K, hK, hKs⟩ := IsCompactOperator.image_closedBall_subset_compact (f := D.toLinearMap)
      hDc C
    obtain ⟨y, -, φ, hφ, hy⟩ := hK.tendsto_subseq (x := fun n => D (x n)) fun n =>
      hKs ⟨x n, by simpa using hC n, rfl⟩
    exact ⟨φ, hφ, y, by rw [hTD]; exact hy⟩

/-- If `|aᵢ|` and `|aⱼ|` are at least `1`, the lists with a single `1` at the places `i ≠ j` are sent to
vectors with at least the distance `√2`. -/
theorem sqrt_two_le {T : L2 → L2} {a : ℕ → ℝ} (hT : Multiplies T a) {i j : ℕ} (hij : i ≠ j)
    (hi : 1 ≤ |a i|) (hj : 1 ≤ |a j|) : √2 ≤ ‖T (e i) - T (e j)‖ := by
  have h : ∀ k, T (e k) = a k • e k := by
    intro k
    ext m
    rw [hT, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, e_apply]
    split_ifs with hm
    · rw [hm]
    · simp
  have h0 : ⟪e i, e j⟫ = 0 := by
    have : ⟪e i, e j⟫ = e j i := by simp [e, lp.inner_single_left]
    rw [this, e_apply, ite_eq_right hij]
  refine Real.sqrt_le_iff.2 ⟨norm_nonneg _, ?_⟩
  rw [h, h, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, h0, norm_smul, norm_smul,
    norm_e, norm_e, Real.norm_eq_abs, Real.norm_eq_abs]
  nlinarith

/-- Drill `dev.lin.spectral.infinite.one-entry-for-each-number/which-are-compact`. An operator on
`ℓ²` that multiplies `xᵢ` by `aᵢ` is compact for `aᵢ = 1/(i + 1)`, for `a₀ = a₁ = a₂ = 5` and all others
`0`, and for `aᵢ = 1/log(i + 2)` (options 0, 2, 4). It is not for `aᵢ = 1` for even `i` and `0` for odd
`i`, and for `aᵢ = 1 + 1/(i + 1)` (options 1, 3). For each of the five, and for all bounded `aᵢ`, there
is such an operator. In general it is compact exactly if the `aᵢ` tend to `0`. In options 1 and 3
infinitely many `aᵢ` are at least `1`, and the lists with a single `1` at two such places are sent to
vectors with at least the distance `√2`. -/
theorem which_are_compact :
    let a₀ : ℕ → ℝ := fun i => 1 / ((i : ℝ) + 1)
    let a₁ : ℕ → ℝ := fun i => if Even i then 1 else 0
    let a₂ : ℕ → ℝ := fun i => if i ≤ 2 then 5 else 0
    let a₃ : ℕ → ℝ := fun i => 1 + 1 / ((i : ℝ) + 1)
    let a₄ : ℕ → ℝ := fun i => 1 / Real.log ((i : ℝ) + 2)
    (∀ T : L2 → L2, (Multiplies T a₀ → Compact T) ∧ (Multiplies T a₁ → ¬ Compact T) ∧
      (Multiplies T a₂ → Compact T) ∧ (Multiplies T a₃ → ¬ Compact T) ∧
      (Multiplies T a₄ → Compact T)) ∧
    (∀ a ∈ [a₀, a₁, a₂, a₃, a₄], ∃ T : L2 →L[ℝ] L2, Multiplies T a) ∧
    (∀ (a : ℕ → ℝ) (C : ℝ), (∀ i, |a i| ≤ C) → ∃ T : L2 →L[ℝ] L2, Multiplies T a) ∧
    (∀ (T : L2 → L2) (a : ℕ → ℝ), Multiplies T a → (Compact T ↔ Tendsto a atTop (𝓝 0))) ∧
    ({i | 1 ≤ a₁ i}.Infinite ∧ {i | 1 ≤ a₃ i}.Infinite) ∧
    (∀ (T : L2 → L2) (a : ℕ → ℝ), Multiplies T a → ∀ i j, i ≠ j → 1 ≤ a i → 1 ≤ a j →
      √2 ≤ ‖T (e i) - T (e j)‖) := by
  intro a₀ a₁ a₂ a₃ a₄
  have t0 : Tendsto a₀ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have t2 : Tendsto a₂ atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 2] with i hi
    simp [a₂, not_le.2 hi]
  have t4 : Tendsto a₄ atTop (𝓝 0) := by
    simp only [a₄, one_div]
    exact (Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)).inv_tendsto_atTop
  have i1 : {i | 1 ≤ a₁ i}.Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => 2 * n)
      (fun m n h => by simpa using h) fun n => ?_
    simp [a₁]
  have i3 : {i | 1 ≤ a₃ i}.Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := id) Function.injective_id fun n => ?_
    have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    change 1 ≤ 1 + 1 / ((n : ℝ) + 1)
    linarith
  have no : ∀ a : ℕ → ℝ, {i | 1 ≤ a i}.Infinite → ¬ Tendsto a atTop (𝓝 0) := by
    intro a hi h
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually_lt_const one_pos)
    obtain ⟨i, h1, h2⟩ := hi.exists_gt N
    exact absurd (hN i h2.le) (not_lt.2 h1)
  have bd : ∀ a : ℕ → ℝ, ∀ l, Tendsto a atTop (𝓝 l) → ∃ T : L2 →L[ℝ] L2, Multiplies T a := by
    intro a l h
    obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto a h).exists_norm_le
    exact exists_diagonal (C := B) fun i => hB _ ⟨i, rfl⟩
  refine ⟨fun T => ⟨fun h => (compact_iff h).2 t0, fun h => (compact_iff h).not.2 (no _ i1),
    fun h => (compact_iff h).2 t2, fun h => (compact_iff h).not.2 (no _ i3),
    fun h => (compact_iff h).2 t4⟩, ?_, fun a C h => exists_diagonal h,
    fun T a h => compact_iff h, ⟨i1, i3⟩, fun T a h i j hij hi hj =>
      sqrt_two_le h hij (hi.trans (le_abs_self _)) (hj.trans (le_abs_self _))⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨bd _ _ t0, exists_diagonal (C := 1) fun i => ?_, bd _ _ t2, bd _ (1 + 0) (t0.const_add 1),
    bd _ _ t4⟩
  simp only [a₁]
  split_ifs <;> simp

end Arche.Drills.Items.OneEntryForEach
