import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option autoImplicit false

namespace Arche.Developments.OneEntryForEach.Claim8

open Set

/-!
Certificate for the claim `m8` of `dev.lin.spectral.infinite.one-entry-for-each-number`, stated in
the note on gaps and in the section "What takes the place of an eigenvector?". In the first part the
scalars are the real or the complex numbers.
-/

/-- The space of the lists `x_0, x_1, ...` for which the sum of the `|x_i| ^ 2` is finite. -/
abbrev L2 (K : Type*) [RCLike K] := lp (fun _ : ℕ => K) 2

/-- The lists with only finitely many entries other than 0, with the product of `L2`. -/
def finiteLists (K : Type*) [RCLike K] : Submodule K (L2 K) where
  carrier := {x | (Function.support fun i => x i).Finite}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    exact (Set.Finite.union hx hy).subset (Function.support_add _ _)
  smul_mem' := by
    intro c x hx
    refine Set.Finite.subset hx fun i hi h => hi ?_
    simp only at h
    simp [h]

/-- The list with the entry `a` at the place `i` and 0 elsewhere. -/
noncomputable def single {K : Type*} [RCLike K] (i : ℕ) (a : K) : finiteLists K :=
  ⟨lp.single 2 i a, (Set.finite_singleton i).subset fun j hj => by
    by_contra hne
    exact hj (by simp only [lp.single_apply]; exact Pi.single_eq_of_ne hne _)⟩

/-- For a list with finitely many entries other than 0 the sum of the `x_i / 3 ^ i` has only
finitely many terms other than 0. -/
theorem summable_thirds {K : Type*} [RCLike K] (x : finiteLists K) :
    Summable fun i => x.1 i / (3 : K) ^ i :=
  summable_of_hasFiniteSupport (Set.Finite.subset x.2 fun i hi h => hi (by
    simp only at h
    simp [h]))

/-- The operator `T x = (∑ x_i / 3 ^ i, 0, 0, ...)` on the lists with finitely many entries other
than 0. -/
noncomputable def T (K : Type*) [RCLike K] : finiteLists K →ₗ[K] finiteLists K where
  toFun x := single 0 (∑' i, x.1 i / (3 : K) ^ i)
  map_add' x y := by
    have h : ∑' i, (x + y).1 i / (3 : K) ^ i =
        ∑' i, x.1 i / (3 : K) ^ i + ∑' i, y.1 i / (3 : K) ^ i := by
      rw [← (summable_thirds x).tsum_add (summable_thirds y)]
      exact tsum_congr fun i => add_div _ _ _
    rw [h]
    exact Subtype.ext (map_add (lp.singleAddMonoidHom 2 0) _ _)
  map_smul' c x := by
    have h : ∑' i, (c • x).1 i / (3 : K) ^ i = c * ∑' i, x.1 i / (3 : K) ^ i := by
      rw [← tsum_mul_left]
      exact tsum_congr fun i => mul_div_assoc _ _ _
    rw [h]
    exact Subtype.ext (lp.single_smul 2 0 c _)

/-- The list `1, 1/3, 1/9, ...`. It is in `L2`, but not among the finite lists. -/
noncomputable def thirds (K : Type*) [RCLike K] : L2 K :=
  ⟨fun i => ((3 : K) ^ i)⁻¹, memℓp_gen (by
    have g := summable_geometric_of_lt_one (r := (9⁻¹ : ℝ)) (by norm_num) (by norm_num)
    refine g.congr fun i => ?_
    rw [norm_inv, norm_pow, RCLike.norm_ofNat, ENNReal.toReal_ofNat, Real.rpow_ofNat, inv_pow,
      inv_pow, ← pow_mul, mul_comm, pow_mul]
    norm_num)⟩

/-- The sum in `T` is a product with the list `1, 1/3, 1/9, ...`. -/
theorem sum_eq {K : Type*} [RCLike K] (x : finiteLists K) :
    ∑' i, x.1 i / (3 : K) ^ i = inner K (thirds K) x.1 := by
  rw [lp.inner_eq_tsum]
  refine tsum_congr fun i => ?_
  change _ = inner K ((3 : K) ^ i)⁻¹ (x.1 i)
  rw [RCLike.inner_apply, map_inv₀, map_pow, map_ofNat, div_eq_mul_inv]

/-- The claim `m8`. Mathlib's `inner` is linear in the second place, the product of the page in the
first. So the page's `⟨a, b⟩` is `inner K b a`. -/
theorem certificate :
    (∀ (K : Type*) [RCLike K],
      -- the entries of `T x`
      (∀ x : finiteLists K, (T K x).1 0 = ∑' i, x.1 i / (3 : K) ^ i ∧
        ∀ i, i ≠ 0 → (T K x).1 i = 0) ∧
      -- `T` is bounded
      (∃ c : ℝ, ∀ x : finiteLists K, ‖T K x‖ ≤ c * ‖x‖) ∧
      -- no map `S` at all, linear or not, takes the place of an adjoint
      ¬ ∃ S : finiteLists K → finiteLists K,
        ∀ x y : finiteLists K, inner K y (T K x) = inner K (S y) x) ∧
    -- outside `[0, 1]` there are no functions that are almost eigenvectors
    (∀ l d : ℝ, 0 < d → Metric.infDist l (Icc (0 : ℝ) 1) = d →
      ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) →
        d ^ 2 * ∫ t in (0 : ℝ)..1, f t ^ 2 ≤ ∫ t in (0 : ℝ)..1, (t * f t - l * f t) ^ 2) := by
  refine ⟨fun K _ => ⟨fun x => ⟨?_, fun i hi => ?_⟩, ⟨‖thirds K‖, fun x => ?_⟩, ?_⟩,
    fun l d hd hl f hf => ?_⟩
  · exact lp.single_apply_self 2 0 _
  · exact Pi.single_eq_of_ne hi _
  · change ‖(lp.single 2 0 (∑' i, x.1 i / (3 : K) ^ i) : L2 K)‖ ≤ ‖thirds K‖ * ‖x.1‖
    rw [lp.norm_single (by norm_num), sum_eq]
    exact norm_inner_le_norm _ _
  · rintro ⟨S, hS⟩
    -- the image of `(1, 0, 0, ...)` would have no entry 0
    have h : ∀ i, (S (single 0 1)).1 i ≠ 0 := by
      intro i h0
      have h1 := hS (single i 1) (single 0 1)
      change inner K (lp.single 2 0 (1 : K) : L2 K)
          (lp.single 2 0 (∑' j, (lp.single 2 i (1 : K) : L2 K) j / (3 : K) ^ j)) =
        inner K (S (single 0 1)).1 (lp.single 2 i (1 : K)) at h1
      rw [lp.inner_single_left, lp.inner_single_right, h0, inner_zero_left,
        tsum_eq_single i fun j hj => by
          rw [lp.single_apply, Pi.single_eq_of_ne hj, zero_div]] at h1
      simp at h1
    refine Set.infinite_univ (α := ℕ) (Set.Finite.subset (S (single 0 1)).2 fun i _ => h i)
  · rw [← intervalIntegral.integral_const_mul]
    have hu : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
    refine intervalIntegral.integral_mono_on zero_le_one
      (ContinuousOn.intervalIntegrable (by rw [hu]; fun_prop))
      (ContinuousOn.intervalIntegrable (by rw [hu]; fun_prop)) fun t ht => ?_
    have h1 : d ≤ |t - l| := by
      rw [← hl, abs_sub_comm, ← Real.dist_eq]
      exact Metric.infDist_le_dist_of_mem ht
    have h2 : d ^ 2 ≤ (t - l) ^ 2 := by
      rw [← sq_abs (t - l)]
      exact pow_le_pow_left₀ hd.le h1 2
    calc d ^ 2 * f t ^ 2 ≤ (t - l) ^ 2 * f t ^ 2 :=
          mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      _ = (t * f t - l * f t) ^ 2 := by ring

end Arche.Developments.OneEntryForEach.Claim8
