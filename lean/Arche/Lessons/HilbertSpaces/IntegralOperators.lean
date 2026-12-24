import Mathlib
import Arche.Lessons.HilbertSpaces.CompactOperators
import Arche.Lessons.HilbertSpaces.KernelOperator

/-!
Integral operators on `L²([0,1])` are compact: step 2 of `ana.hilbert.integral-operators.proof`, by
kernels that are constant on small squares, and the whole statement.

`I` is the interval `[0,1]` with the measure of Lebesgue, and `L²(I)` is the space of classes of
functions `Lp 𝕜 2 volume`.
-/

noncomputable section
open scoped InnerProductSpace ComplexConjugate ENNReal unitInterval
open Filter Topology MeasureTheory
namespace Arche.Lessons.HilbertSpaces.IntegralOperators
open KernelOperator CompactOperators

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The number `j` of the interval `[j/(n+1), (j+1)/(n+1)]` that contains `s`. -/
@[irreducible] def cell (n : ℕ) (s : I) : ℕ := min ⌊(s : ℝ) * (n + 1)⌋₊ n

/-- The left end of this interval. -/
@[irreducible] def corner (n j : ℕ) : I := Set.projIcc 0 1 zero_le_one ((j : ℝ) / (n + 1))

lemma cell_le (n : ℕ) (s : I) : cell n s ≤ n := by
  unfold cell
  exact min_le_right _ _

lemma measurableCell (n : ℕ) : Measurable (cell n) := by
  unfold cell
  fun_prop

/-- Every point is close to the left end of its interval. -/
lemma near (n : ℕ) (s : I) : dist s (corner n (cell n s)) ≤ 1 / ((n : ℝ) + 1) := by
  have p : (0 : ℝ) < n + 1 := by positivity
  have j1 : (cell n s : ℝ) ≤ n := by exact_mod_cast cell_le n s
  have e : ((corner n (cell n s) : I) : ℝ) = cell n s / (n + 1) := by
    unfold corner
    rw [Set.projIcc_of_mem zero_le_one
      ⟨by positivity, (div_le_one p).mpr (by linarith)⟩]
  have s0 := s.2.1
  have s1 := s.2.2
  have low : (cell n s : ℝ) ≤ s * (n + 1) :=
    (Nat.cast_le.mpr (by unfold cell; exact min_le_left _ _)).trans (Nat.floor_le (by positivity))
  have high : (s : ℝ) * (n + 1) ≤ cell n s + 1 := by
    unfold cell
    rcases min_choice ⌊(s : ℝ) * (n + 1)⌋₊ n with h | h <;> rw [h]
    · exact (Nat.lt_floor_add_one _).le
    · nlinarith
  rw [Subtype.dist_eq, Real.dist_eq, e, abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add, div_le_iff₀ p, add_mul, one_div, inv_mul_cancel₀ p.ne']
    linarith
  · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ p]
    linarith

/-- The kernel `k₂` that is constant on each small square, with the values of `k₁` at the
corners. -/
def step (n : ℕ) (k : I × I → 𝕜) (p : I × I) : 𝕜 :=
  k (corner n (cell n p.1), corner n (cell n p.2))

lemma measurableStep (n : ℕ) (k : I × I → 𝕜) : StronglyMeasurable (step n k) := by
  have h : Measurable fun p : I × I => (cell n p.1, cell n p.2) :=
    ((measurableCell n).comp measurable_fst).prodMk ((measurableCell n).comp measurable_snd)
  have d : StronglyMeasurable fun q : ℕ × ℕ => k (corner n q.1, corner n q.2) := .of_discrete
  exact d.comp_measurable h

/-- Step 2: a continuous `k₁` differs from `k₂` by at most `ε` if the squares are small. -/
lemma uniform {k : I × I → 𝕜} (hk : Continuous k) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∀ p, ‖k p - step n k p‖ ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hk) ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  refine ⟨n, fun p => ?_⟩
  rw [← dist_eq_norm_sub]
  exact (h (max_lt ((near n p.1).trans_lt hn) ((near n p.2).trans_lt hn))).le

lemma memberCell (n j : ℕ) :
    MemLp (fun s : I => if cell n s = j then (1 : 𝕜) else 0) 2 volume := by
  refine MemLp.of_bound (C := 1) ?_ (ae_of_all _ fun s => ?_)
  · exact ((measurable_from_top (f := fun i : ℕ => if i = j then (1 : 𝕜) else 0)).comp
      (measurableCell n)).aestronglyMeasurable
  · split_ifs <;> simp

/-- The function that is `1` on one of the intervals and `0` on the others. -/
def block (n j : ℕ) : Lp 𝕜 2 (volume : Measure I) := (memberCell (𝕜 := 𝕜) n j).toLp

/-- Step 2: the image of the operator of `k₂` lies in the space of the functions that are constant
on the finitely many intervals. -/
lemma finiteRank (n : ℕ) (k : I × I → 𝕜) (h : MemLp (step n k) 2 (volume.prod volume)) :
    FiniteDimensional 𝕜 (LinearMap.range (op (step n k) h).toLinearMap) := by
  let W := Submodule.span 𝕜 ((block (𝕜 := 𝕜) n) '' (Finset.range (n + 1) : Set ℕ))
  have : FiniteDimensional 𝕜 W :=
    Module.Finite.span_of_finite 𝕜 ((Finset.finite_toSet _).image _)
  suffices le : LinearMap.range (op (step n k) h).toLinearMap ≤ W from
    Module.Finite.of_injective (Submodule.inclusion le) (Submodule.inclusion_injective le)
  rintro _ ⟨f, rfl⟩
  let G (j : ℕ) : 𝕜 := ∫ t, k (corner n j, corner n (cell n t)) * f t
  have e : op (step n k) h f = ∑ j ∈ Finset.range (n + 1), G j • block (𝕜 := 𝕜) n j := by
    refine Lp.ext ?_
    have blocks : ∀ᵐ s : I, ∀ j : ℕ, (G j • block (𝕜 := 𝕜) n j : Lp 𝕜 2 (volume : Measure I)) s =
        G j * if cell n s = j then 1 else 0 := by
      refine ae_all_iff.mpr fun j => ?_
      filter_upwards [Lp.coeFn_smul (G j) (block (𝕜 := 𝕜) n j),
        MemLp.coeFn_toLp (memberCell (𝕜 := 𝕜) n j)] with s a b
      rw [a, Pi.smul_apply, smul_eq_mul]
      exact congrArg _ b
    filter_upwards [op_apply h f, blocks, Lp.coeFn_finsetSum (Finset.range (n + 1))
      fun j => G j • block (𝕜 := 𝕜) n j] with s a b c
    rw [a, c, Finset.sum_apply]
    simp_rw [b, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_of_le (cell_le n s)))]
    rfl
  change op (step n k) h f ∈ W
  rw [e]
  exact W.sum_mem fun j hj => W.smul_mem _ (Submodule.subset_span ⟨j, hj, rfl⟩)

/-- `ana.hilbert.integral-operators.proof`, step 2: the operator is compact, by
`ana.hilbert.compact`. -/
theorem compact {k : I × I → 𝕜} (hk : MemLp k 2 (volume.prod volume)) :
    CompactSeq (op k hk).toLinearMap := by
  refine (characterization _).mpr fun ε hε => ?_
  have half : 0 < ε / 2 := half_pos hε
  -- A continuous kernel `k₁` with `‖k - k₁‖₂ ≤ ε/2`.
  obtain ⟨k₁, h₁, m₁⟩ := hk.exists_boundedContinuous_eLpNorm_sub_le ENNReal.ofNat_ne_top
    (ENNReal.ofReal_pos.mpr half).ne'
  -- A step kernel `k₂` with `|k₁ - k₂| ≤ ε/2`.
  obtain ⟨n, hn⟩ := uniform k₁.continuous half
  have m₂ : MemLp (step n k₁) 2 ((volume : Measure I).prod volume) :=
    MemLp.of_bound (C := ‖k₁‖) (measurableStep n k₁).aestronglyMeasurable
      (ae_of_all _ fun p => k₁.norm_coe_le_norm _)
  have h₂ : eLpNorm (⇑k₁ - step n k₁) 2 ((volume : Measure I).prod volume) ≤
      ENNReal.ofReal (ε / 2) := by
    have := eLpNorm_le_of_ae_bound (p := 2) (m₁.sub m₂).aestronglyMeasurable (ae_of_all _ hn)
    simpa using this
  refine ⟨op (step n k₁) m₂, finiteRank n k₁ m₂, ?_⟩
  have split : op k hk - op (step n k₁) m₂ =
      op (k - ⇑k₁) (hk.sub m₁) + op (⇑k₁ - step n k₁) (m₁.sub m₂) := by
    rw [← op_sub hk m₁, ← op_sub m₁ m₂]
    abel
  have small {q : I × I → 𝕜} (hq : MemLp q 2 ((volume : Measure I).prod volume))
      (b : eLpNorm q 2 ((volume : Measure I).prod volume) ≤ ENNReal.ofReal (ε / 2)) :
      ‖op q hq‖ ≤ ε / 2 :=
    (op_norm hq).trans (ENNReal.toReal_le_of_le_ofReal half.le b)
  rw [split]
  exact (norm_add_le _ _).trans ((add_le_add (small _ h₁) (small _ h₂)).trans_eq (add_halves ε))

/-- `ana.hilbert.integral-operators.proof`. Let `k` be a class of functions in `L²` of the square
`[0,1] × [0,1]`, with real or complex values. There is a bounded operator `T` on `L²([0,1])` with
`(Tf)(s) = ∫ k(s,t) f(t) dt` for almost all `s`, for each representative of `k`, where the integral
exists for almost all `s`. It satisfies `‖T‖ ≤ ‖k‖₂` and is compact in the sense of
`ana.hilbert.compact`. If `k(t,s) = \overline{k(s,t)}` for almost all `(s,t)`, it is
self-adjoint. -/
theorem integralOperators {𝕜 : Type*} [RCLike 𝕜] (k : Lp 𝕜 2 (volume : Measure (I × I))) :
    ∃ T : Lp 𝕜 2 (volume : Measure I) →L[𝕜] Lp 𝕜 2 (volume : Measure I),
      (∀ k' : I × I → 𝕜, k' =ᵐ[volume] k → ∀ f : Lp 𝕜 2 (volume : Measure I),
        (∀ᵐ s : I, Integrable fun t : I => k' (s, t) * f t) ∧
          ∀ᵐ s : I, T f s = ∫ t : I, k' (s, t) * f t) ∧
      ‖T‖ ≤ ‖k‖ ∧ CompactSeq T.toLinearMap ∧
      ((∀ᵐ p : I × I, k (p.2, p.1) = conj (k p)) → ∀ f g, ⟪T f, g⟫_𝕜 = ⟪f, T g⟫_𝕜) := by
  have hk : MemLp k 2 ((volume : Measure I).prod volume) := Lp.memLp k
  refine ⟨op k hk, fun k' h f => ⟨?_, ?_⟩, op_norm hk, compact hk, fun h f g => ?_⟩
  · filter_upwards [KernelOperator.integrable (hk.ae_eq h.symm)] with s hs
    exact hs f (Lp.memLp f)
  · exact (op_apply hk f).trans (value_congr h.symm f)
  · exact (symmetric hk h g f).symm

end Arche.Lessons.HilbertSpaces.IntegralOperators
