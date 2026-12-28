import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-!
# Boxes with infinitely many edges

Certificate for `top.finite.box.proof`.  The space `ℓ²` is Mathlib's `lp (fun _ : ℕ => ℝ) 2`;
`mem_ell` and `dist_ell` say that it is the space of the prose with the distance of the prose.
The coordinates are numbered from `0`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N4Finite.Box

open Filter Topology Finset

/-- The space of the square-summable real sequences. -/
abbrev Ell : Type := lp (fun _ : ℕ => ℝ) 2

/-- The box with the edges `a 0, a 1, …`. -/
def Q (a : ℕ → ℝ) : Set Ell := {x | ∀ n, 0 ≤ x n ∧ x n ≤ a n}

/-! ### The space is the one of the prose -/

/-- The members of `Ell` are exactly the sequences whose squares have a finite sum. -/
theorem mem_ell (f : ℕ → ℝ) :
    Memℓp (E := fun _ : ℕ => ℝ) f 2 ↔ Summable fun n => f n ^ 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simp

theorem hasSum_sq (x : Ell) : HasSum (fun n => x n ^ 2) (‖x‖ ^ 2) := by
  simpa using lp.hasSum_norm (p := 2) (by norm_num) x

/-- The distance is the square root of the sum of the squares of the differences. -/
theorem dist_ell (x y : Ell) : dist x y = √(∑' n, (x n - y n) ^ 2) := by
  have h := (hasSum_sq (x - y)).tsum_eq
  simp only [FunLike.coe_sub, Pi.sub_apply] at h
  rw [h, Real.sqrt_sq (norm_nonneg _), dist_eq_norm]

/-- The sequence `(x 0, …, x (N-1), 0, 0, …)`. -/
def cut (N : ℕ) (x : ℕ → ℝ) : Ell :=
  ⟨fun n => if n < N then x n else 0, (mem_ell _).2 <|
    summable_of_ne_finset_zero (s := range N) fun n hn => by
      simp [show ¬ n < N by simpa using hn]⟩

@[simp] theorem cut_apply (N : ℕ) (x : ℕ → ℝ) (n : ℕ) :
    cut N x n = if n < N then x n else 0 := rfl

theorem cut_mem {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (N : ℕ) {x : ℕ → ℝ}
    (hx : ∀ n, 0 ≤ x n ∧ x n ≤ a n) : cut N x ∈ Q a := by
  intro n
  rw [cut_apply]
  split_ifs
  · exact hx n
  · exact ⟨le_rfl, ha n⟩

/-! ### Step 1 -/

/-- Limits in `ℓ²` are limits in each coordinate, so the box is closed. -/
theorem isClosed_box (a : ℕ → ℝ) : IsClosed (Q a) := by
  refine IsSeqClosed.isClosed fun u x hu hx n => ?_
  have hn : Tendsto (fun k => u k n) atTop (𝓝 (x n)) := by
    rw [tendsto_iff_dist_tendsto_zero] at hx ⊢
    refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) hx
    rw [dist_eq_norm, dist_eq_norm]
    exact lp.norm_apply_le_norm (by norm_num) (u k - x) n
  exact ⟨ge_of_tendsto' hn fun k => (hu k n).1, le_of_tendsto' hn fun k => (hu k n).2⟩

/-- Step 1. The box is complete. -/
theorem isComplete_box (a : ℕ → ℝ) : IsComplete (Q a) := (isClosed_box a).isComplete

/-! ### Step 2 -/

/-- The piece of length `δ` in which the number `s ≥ 0` lies. -/
noncomputable def piece (δ s : ℝ) : ℕ := ⌊s / δ⌋₊

theorem abs_sub_lt_of_piece {δ s t : ℝ} (hδ : 0 < δ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : piece δ s = piece δ t) : |s - t| < δ := by
  have h1 := Nat.floor_le (div_nonneg hs hδ.le)
  have h2 := Nat.lt_floor_add_one (s / δ)
  have h3 := Nat.floor_le (div_nonneg ht hδ.le)
  have h4 := Nat.lt_floor_add_one (t / δ)
  unfold piece at h
  rw [h] at h1 h2
  rw [le_div_iff₀ hδ] at h1 h3
  rw [div_lt_iff₀ hδ] at h2 h4
  rw [abs_lt]
  constructor <;> nlinarith

/-- The small box in which the first `N` coordinates lie. -/
noncomputable def label (N : ℕ) (δ : ℝ) (x : Ell) : Fin N → ℕ := fun i => piece δ (x i)

/-- There are only finitely many small boxes. -/
theorem finite_labels (a : ℕ → ℝ) (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (label N δ '' Q a).Finite := by
  refine (Set.Finite.pi' fun i : Fin N => Set.finite_Iic (piece δ (a i))).subset ?_
  rintro _ ⟨x, hx, rfl⟩ i
  exact Nat.floor_le_floor (div_le_div_of_nonneg_right (hx i).2 hδ.le)

/-- The estimate of Step 2: the first `N` coordinates and the late ones contribute less than
`ε² / 4` each. -/
theorem dist_cut_lt {a : ℕ → ℝ} (hsum : Summable fun n => a n ^ 2) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) {N : ℕ} (hN : ∑' n, a (n + N) ^ 2 < ε ^ 2 / 4) (hNδ : N * δ ^ 2 < ε ^ 2 / 4)
    {x p : Ell} (hx : x ∈ Q a) (hp : p ∈ Q a) (h : label N δ x = label N δ p) :
    dist x (cut N p) < ε := by
  have hs := hasSum_sq (x - cut N p)
  have split := hs.summable.sum_add_tsum_nat_add N
  rw [hs.tsum_eq] at split
  have early : ∑ n ∈ range N, (x - cut N p) n ^ 2 ≤ N * δ ^ 2 := by
    calc _ ≤ ∑ _n ∈ range N, δ ^ 2 := by
          refine sum_le_sum fun n hn => ?_
          have hn := mem_range.1 hn
          have := abs_sub_lt_of_piece hδ (hx n).1 (hp n).1 (congrFun h ⟨n, hn⟩)
          rw [FunLike.coe_sub, Pi.sub_apply, cut_apply, ite_eq_left hn]
          exact sq_le_sq.2 (by rw [abs_of_pos hδ]; exact this.le)
      _ = _ := by simp
  have late : ∑' n, (x - cut N p) (n + N) ^ 2 ≤ ∑' n, a (n + N) ^ 2 := by
    refine Summable.tsum_le_tsum (fun n => ?_) ((summable_nat_add_iff N).2 hs.summable)
      ((summable_nat_add_iff N).2 hsum)
    rw [FunLike.coe_sub, Pi.sub_apply, cut_apply, ite_eq_right (by omega), sub_zero]
    exact pow_le_pow_left₀ (hx _).1 (hx _).2 2
  rw [dist_eq_norm]
  refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
  nlinarith [sq_pos_of_pos hε]

/-- Step 2. If the squares of the edges have a finite sum, the box is totally bounded. -/
theorem totallyBounded_box {a : ℕ → ℝ} (hsum : Summable fun n => a n ^ 2) :
    TotallyBounded (Q a) := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  have hq : 0 < ε ^ 2 / 4 := by positivity
  obtain ⟨N, hN⟩ := ((tendsto_sum_nat_add fun n => a n ^ 2).eventually_lt_const hq).exists
  obtain ⟨δ, hδ, hNδ⟩ : ∃ δ : ℝ, 0 < δ ∧ N * δ ^ 2 < ε ^ 2 / 4 := by
    refine ⟨ε / (2 * (N + 1)), by positivity, ?_⟩
    have h : (N : ℝ) * (ε / (2 * (N + 1))) ^ 2 = ε ^ 2 / 4 * (N / (N + 1) ^ 2) := by
      field_simp
      ring
    rw [h]
    refine mul_lt_of_lt_one_right hq ?_
    rw [div_lt_one (by positivity)]
    nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  -- Choose a point in each of the finitely many small boxes that contain one.
  choose! p hpQ hpl using fun (k : Fin N → ℕ) (hk : k ∈ label N δ '' Q a) => hk
  refine ⟨(fun k => cut N (p k)) '' (label N δ '' Q a), (finite_labels a N hδ).image _,
    fun x hx => ?_⟩
  have hk : label N δ x ∈ label N δ '' Q a := ⟨x, hx, rfl⟩
  simp only [Set.mem_iUnion]
  exact ⟨_, ⟨_, hk, rfl⟩, dist_cut_lt hsum hε hδ hN hNδ hx (hpQ _ hk) (hpl _ hk).symm⟩

/-- The centres of the balls in Step 2 lie in the box. -/
theorem centre_mem {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (N : ℕ) {p : Ell} (hp : p ∈ Q a) :
    cut N p ∈ Q a := cut_mem ha N hp

/-! ### Step 3 -/

/-- Step 3. If the box is compact, the squares of the edges have a finite sum. -/
theorem summable_of_isCompact {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hQ : IsCompact (Q a)) :
    Summable fun n => a n ^ 2 := by
  obtain ⟨t, ht, hcov⟩ := Metric.totallyBounded_iff.1
    (isCompact_iff_totallyBounded_isComplete.1 hQ).1 1 one_pos
  -- Finitely many balls of radius `1` give a bound for the length.
  obtain ⟨M, hM⟩ := (ht.image norm).bddAbove
  have hR : ∀ x ∈ Q a, ‖x‖ ≤ M + 1 := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hcov hx)
    have h1 : ‖y‖ ≤ M := hM ⟨y, hy, rfl⟩
    have h2 : ‖x - y‖ < 1 := by simpa [dist_eq_norm] using hxy
    linarith [norm_le_norm_add_norm_sub' x y]
  refine summable_of_sum_range_le (c := (M + 1) ^ 2) (fun n => sq_nonneg _) fun N => ?_
  -- The sequence `(a 0, …, a (N-1), 0, 0, …)` lies in the box.
  have hmem : cut N a ∈ Q a := cut_mem ha N fun n => ⟨ha n, le_rfl⟩
  calc ∑ n ∈ range N, a n ^ 2 = ∑ n ∈ range N, cut N a n ^ 2 :=
        sum_congr rfl fun n hn => by rw [cut_apply, ite_eq_left (mem_range.1 hn)]
    _ ≤ ‖cut N a‖ ^ 2 := sum_le_hasSum _ (fun n _ => sq_nonneg _) (hasSum_sq _)
    _ ≤ (M + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hR _ hmem) 2

/-- The equivalence of `top.finite.box`. -/
theorem isCompact_iff {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) :
    IsCompact (Q a) ↔ Summable fun n => a n ^ 2 :=
  ⟨summable_of_isCompact ha, fun h =>
    isCompact_iff_totallyBounded_isComplete.2 ⟨totallyBounded_box h, isComplete_box a⟩⟩

/-- `top.finite.box.proof`.  A box is compact if and only if the squares of its edges have a finite
sum.  The box with the edges `1, 1/2, 1/3, …` is compact.  The box with the edges
`1, 1/√2, 1/√3, …` is not, although its edges tend to `0`. -/
theorem box :
    (∀ a : ℕ → ℝ, (∀ n, 0 ≤ a n) → (IsCompact (Q a) ↔ Summable fun n => a n ^ 2)) ∧
    IsCompact (Q fun n => 1 / ((n : ℝ) + 1)) ∧
    ¬ IsCompact (Q fun n => 1 / √((n : ℝ) + 1)) ∧
    Tendsto (fun n : ℕ => 1 / √((n : ℝ) + 1)) atTop (𝓝 0) := by
  refine ⟨fun a ha => isCompact_iff ha, ?_, ?_, ?_⟩
  · rw [isCompact_iff fun n => by positivity]
    have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    simpa [div_pow] using h
  · rw [isCompact_iff fun n => by positivity]
    intro h
    refine Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 ?_)
    refine h.congr fun n => ?_
    rw [div_pow, Real.sq_sqrt (by positivity)]
    simp
  · have h : Tendsto (fun n : ℕ => √((n : ℝ) + 1)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp h

end Arche.Lessons.Next.N4Finite.Box
