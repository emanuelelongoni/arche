import Mathlib.Tactic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.FrobeniusNumber
import Mathlib.Topology.Sequences

/-!
The limits in the renewal theorem of Erdős, Feller and Pollard: from the two equations for the
probabilities `uₙ` to `uₙ → 1/m`, by the limits along subsequences on which `uₙ` is as large (or as
small) as possible. The equations are derived in `RenewalIntegers.lean`.
-/

open Filter Finset
open scoped Topology
namespace Arche.Lessons.Processes.RenewalLimit
noncomputable section

/-! ### Steps 4 and 5: the largest and the smallest limit -/

/-- The data of step 3: `p` is the distribution of a waiting time, `r k = P(T > k)`, `m = ∑ r k` is
the mean, and `u` satisfies the two equations. -/
structure Renews (p r u : ℕ → ℝ) (m : ℝ) : Prop where
  p_nonneg : ∀ k, 0 ≤ p k
  p_zero : p 0 = 0
  p_sum : HasSum p 1
  gcd : ∀ d : ℕ, (∀ k, 0 < p k → d ∣ k) → d = 1
  r_nonneg : ∀ k, 0 ≤ r k
  r_sum : HasSum r m
  mem : ∀ n, u n ∈ Set.Icc (0 : ℝ) 1
  first : ∀ n, 1 ≤ n → u n = ∑ k ∈ range (n + 1), p k * u (n - k)
  second : ∀ n, ∑ k ∈ range (n + 1), r k * u (n - k) = 1

/-- `uₙ` for all integers, with `uₙ = 0` for `n < 0`. -/
def ext (u : ℕ → ℝ) (z : ℤ) : ℝ := if z < 0 then 0 else u z.toNat

lemma tsum_ext (a u : ℕ → ℝ) (n : ℕ) :
    ∑' k : ℕ, a k * ext u (n - k) = ∑ k ∈ range (n + 1), a k * u (n - k) := by
  rw [tsum_eq_sum (s := range (n + 1))]
  · refine sum_congr rfl fun k hk => ?_
    have := mem_range.mp hk
    rw [ext, ite_eq_right (by omega), show ((n : ℤ) - k).toNat = n - k by omega]
  · intro k hk
    have : ¬ k < n + 1 := fun e => hk (mem_range.mpr e)
    rw [ext, ite_eq_left (by omega), mul_zero]

variable {p r u : ℕ → ℝ} {m : ℝ} (h : Renews p r u m)
include h

lemma ext_mem (z : ℤ) : ext u z ∈ Set.Icc (0 : ℝ) 1 := by
  unfold ext; split_ifs
  · simp
  · exact h.mem _

/-- An extremal limit `α` of `u` is `1/m`. For `s = 1` it is the largest limit, for `s = -1` the
smallest one. -/
lemma extremal {α s : ℝ} (hs : s ≠ 0) (hα : MapClusterPt α atTop u)
    (ex : ∀ l, MapClusterPt l atTop u → 0 ≤ s * (α - l)) : m * α = 1 := by
  obtain ⟨φ, hφ, lφ⟩ := hα.tendsto_subseq
  -- a subsequence along which all limits `w k = lim u (n_j - k)` exist
  obtain ⟨w, -, ψ, hψ, lψ⟩ := (isCompact_univ_pi fun _ : ℤ => isCompact_Icc).tendsto_subseq
    (x := fun j k => ext u (φ j - k)) fun j k _ => ext_mem h _
  let n : ℕ → ℕ := φ ∘ ψ
  have hn : Tendsto n atTop atTop := (hφ.comp hψ).tendsto_atTop
  have lw (k : ℤ) : Tendsto (fun j => ext u (n j - k)) atTop (𝓝 (w k)) :=
    (tendsto_pi_nhds.mp lψ) k
  have large (k : ℤ) : ∀ᶠ j in atTop, k ≤ n j := by
    filter_upwards [hn.eventually_ge_atTop k.toNat] with j hj
    omega
  have w0 : w 0 = α := by
    refine tendsto_nhds_unique (lw 0) ((lφ.comp hψ.tendsto_atTop).congr fun j => ?_)
    simp [ext, n]
  have nn (k : ℤ) : 0 ≤ s * (α - w k) := by
    refine ex _ (MapClusterPt.of_comp (φ := fun j => ((n j : ℤ) - k).toNat) (p := atTop) ?_
      (Tendsto.mapClusterPt ((lw k).congr' ?_)))
    · refine tendsto_atTop.mpr fun N => ?_
      filter_upwards [large (N + k)] with j hj
      omega
    · filter_upwards [large k] with j hj
      simp [ext, not_lt.mpr (sub_nonneg.mpr hj)]
  -- the first equation in the limit
  have eq (k : ℤ) : HasSum (fun i : ℕ => p i * w (k + i)) (w k) := by
    have sm : Summable fun i : ℕ => p i * w (k + i) := by
      refine .of_nonneg_of_le (fun i => mul_nonneg (h.p_nonneg i) ?_)
        (fun i => mul_le_of_le_one_right (h.p_nonneg i) ?_) h.p_sum.summable
      · exact ge_of_tendsto' (lw _) fun j => (ext_mem h _).1
      · exact le_of_tendsto' (lw _) fun j => (ext_mem h _).2
    convert sm.hasSum
    refine tendsto_nhds_unique (lw k) ((tendsto_tsum_of_dominated_convergence h.p_sum.summable
      (fun i => (lw (k + i)).const_mul (p i)) ?_).congr' ?_)
    · refine .of_forall fun j i => ?_
      rw [Real.norm_of_nonneg (mul_nonneg (h.p_nonneg i) (ext_mem h _).1)]
      exact mul_le_of_le_one_right (h.p_nonneg i) (ext_mem h _).2
    · filter_upwards [large (k + 1)] with j hj
      obtain ⟨N, hN⟩ : ∃ N : ℕ, (n j : ℤ) - k = N := ⟨_, (Int.toNat_of_nonneg (by omega)).symm⟩
      have := tsum_ext p u N
      rw [← h.first N (by omega)] at this
      rw [hN, ext, ite_eq_right (by omega), Int.toNat_natCast, ← this]
      exact tsum_congr fun i => by rw [← hN, sub_sub]
  -- an equation between the largest value and a mean of values
  have step (k : ℤ) (hk : w k = α) (i : ℕ) (hi : 0 < p i) : w (k + i) = α := by
    have z : HasSum (fun i : ℕ => p i * (s * (α - w (k + i)))) 0 := by
      convert ((h.p_sum.mul_right α).sub (eq k)).mul_left s using 1
      · funext i; ring
      · rw [hk]; ring
    have := (hasSum_zero_iff_of_nonneg fun i => mul_nonneg (h.p_nonneg i) (nn _)).mp z
    have := congrFun this i
    simp only [Pi.zero_apply, mul_eq_zero, hi.ne', hs, false_or] at this
    linarith
  have sums (a : ℕ) (ha : a ∈ AddSubmonoid.closure {i | 0 < p i}) :
      ∀ k, w k = α → w (k + a) = α := by
    induction ha using AddSubmonoid.closure_induction with
    | mem i hi => exact fun k hk => step k hk i hi
    | zero => simp
    | add a b _ _ ha hb =>
      intro k hk
      rw [Nat.cast_add, ← add_assoc]; exact hb _ (ha _ hk)
  -- the numbers have no common divisor, so their sums contain all large integers
  obtain ⟨k₀, hk₀⟩ := Nat.exists_mem_closure_of_ge {i | 0 < p i}
  have one : Nat.setGcd {i | 0 < p i} = 1 := h.gcd _ fun k hk => Nat.setGcd_dvd_of_mem hk
  have top (k : ℕ) (hk : k₀ ≤ k) : w k = α := by
    simpa using sums k (hk₀ k hk (one ▸ one_dvd k)) 0 w0
  -- and downwards
  have down (j : ℕ) : ∀ k : ℤ, (k₀ : ℤ) - j ≤ k → w k = α := by
    induction j with
    | zero =>
      intro k hk
      obtain ⟨K, rfl⟩ : ∃ K : ℕ, k = K := ⟨_, (Int.toNat_of_nonneg (by omega)).symm⟩
      exact top K (by omega)
    | succ j ih =>
      intro k hk
      have e : (fun i : ℕ => p i * w (k + i)) = fun i => p i * α := by
        funext i
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · simp [h.p_zero]
        · rw [ih (k + i) (by omega)]
      have f := eq k
      rw [e] at f
      exact (f.unique (h.p_sum.mul_right α)).trans (one_mul α)
  have all (k : ℤ) : w k = α := down (k₀ - k).toNat k (by omega)
  -- step 5: the second equation in the limit
  refine tendsto_nhds_unique (f := fun j => ∑' k : ℕ, r k * ext u (n j - k)) (l := atTop) ?_ ?_
  · rw [← h.r_sum.tsum_eq, ← tsum_mul_right]
    refine tendsto_tsum_of_dominated_convergence h.r_sum.summable (fun k => ?_) ?_
    · simpa [all] using (lw k).const_mul (r k)
    · refine .of_forall fun j i => ?_
      rw [Real.norm_of_nonneg (mul_nonneg (h.r_nonneg i) (ext_mem h _).1)]
      exact mul_le_of_le_one_right (h.r_nonneg i) (ext_mem h _).2
  · simp only [tsum_ext, h.second]; exact tendsto_const_nhds

/-- Step 5: the largest and the smallest limit are both `1/m`. -/
theorem limit : Tendsto u atTop (𝓝 m⁻¹) := by
  have cpt := isCompact_Icc (a := (0 : ℝ)) (b := 1)
  have ev : ∀ᶠ n in atTop, u n ∈ Set.Icc (0 : ℝ) 1 := .of_forall h.mem
  have ne {α : ℝ} (e : m * α = 1) : α = m⁻¹ := (inv_eq_of_mul_eq_one_right e).symm
  let K : Set ℝ := {l | MapClusterPt l atTop u}
  have sub : K ⊆ Set.Icc 0 1 := fun l hl => isClosed_Icc.mem_of_mapClusterPt hl ev
  have clo : IsClosed K := isClosed_setOfPred_clusterPt
  have cK : IsCompact K := cpt.of_isClosed_subset clo sub
  have nK : K.Nonempty := by
    obtain ⟨l, -, hl⟩ := cpt.exists_mapClusterPt (f := atTop) (tendsto_principal.mpr ev)
    exact ⟨l, hl⟩
  obtain ⟨a, ha, ha'⟩ := cK.exists_isGreatest nK
  obtain ⟨b, hb, hb'⟩ := cK.exists_isLeast nK
  have ea := ne (extremal h (s := 1) one_ne_zero ha fun l hl => by linarith [ha' hl])
  have eb := ne (extremal h (s := -1) (by norm_num) hb fun l hl => by linarith [hb' hl])
  refine cpt.tendsto_nhds_of_unique_mapClusterPt ev fun l _ hl => ?_
  exact le_antisymm (ea ▸ ha' hl) (eb ▸ hb' hl)

end
end Arche.Lessons.Processes.RenewalLimit
