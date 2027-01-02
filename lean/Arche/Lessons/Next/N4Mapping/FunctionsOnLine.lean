import Arche.Lessons.Next.N4Mapping.UniformOnCompacts
import Arche.Lessons.Next.N4Mapping.HiddenDistance
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
Functions on the line with the compact-open topology: three sequences, a distance that gives the
topology, and the continuity of the composition, which is the picture of a film.
-/

namespace Arche.Lessons.Next.N4Mapping.FunctionsOnLine
open Set Filter Topology unitInterval
open OneTopology Wishes
open HiddenDistance (IsDistance Gives)
open UniformOnCompacts (N N_mem_nhds contains_N)

/-! Step 1: the three sequences. -/

/-- The functions `x / k` on the line. -/
noncomputable def quotients (k : ℕ) : C(ℝ, ℝ) := ⟨fun x => x / k, by fun_prop⟩

/-- The functions `x ^ k` on a set `A` of real numbers. -/
def powers (A : Set ℝ) (k : ℕ) : C(A, ℝ) := ⟨fun x => (x : ℝ) ^ k, by fun_prop⟩

/-- A compact set of real numbers lies in some interval `[-r, r]`, and there `|x / k| ≤ r / k`. -/
theorem quotients_converge : Tendsto quotients atTop (@nhds _ (wishes ℝ ℝ) 0) := by
  rw [UniformOnCompacts.tendsto_iff]
  intro K hK ε hε
  obtain ⟨r, hr⟩ := hK.isBounded.exists_norm_le
  obtain ⟨n, hn⟩ := eventually_atTop.mp
    ((tendsto_const_div_atTop_nhds_zero_nat r).eventually_lt_const hε)
  refine ⟨n, fun k hk x hx => lt_of_le_of_lt ?_ (hn k hk)⟩
  change dist (x / k) 0 ≤ r / k
  rw [dist_zero_right, norm_div, Real.norm_natCast]
  exact div_le_div_of_nonneg_right (hr x hx) k.cast_nonneg

/-- A nonempty compact subset of `[0,1)` has a greatest element `r < 1`, and there `x ^ k ≤ r ^ k`. -/
theorem powers_converge :
    Tendsto (powers (Ico 0 1)) atTop (@nhds _ (wishes (Ico (0 : ℝ) 1) ℝ) 0) := by
  rw [UniformOnCompacts.tendsto_iff]
  intro K hK ε hε
  rcases K.eq_empty_or_nonempty with rfl | ne
  · exact ⟨0, fun _ _ x hx => hx.elim⟩
  obtain ⟨r, -, hr⟩ := hK.exists_isMaxOn ne (f := fun x : Ico (0 : ℝ) 1 => (x : ℝ))
    continuous_subtypeVal.continuousOn
  obtain ⟨n, hn⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one r.2.1 r.2.2).eventually_lt_const hε)
  refine ⟨n, fun k hk x hx => lt_of_le_of_lt ?_ (hn k hk)⟩
  change dist ((x : ℝ) ^ k) 0 ≤ (r : ℝ) ^ k
  rw [dist_zero_right, Real.norm_of_nonneg (pow_nonneg x.2.1 k)]
  exact pow_le_pow_left₀ x.2.1 (hr hx) k

/-- On `[0,1]` a limit would be `0` at each `x < 1` and `1` at `1`, and it would be continuous. -/
theorem powers_diverge :
    ¬ ∃ f, Tendsto (powers (Icc 0 1)) atTop (@nhds _ (wishes (Icc (0 : ℝ) 1) ℝ) f) := by
  rintro ⟨f, hf⟩
  rw [UniformOnCompacts.tendsto_iff] at hf
  -- points are compact sets, so there is convergence at each point
  have pt : ∀ x : Icc (0 : ℝ) 1, Tendsto (fun k => (x : ℝ) ^ k) atTop (𝓝 (f x)) := fun x => by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨n, hn⟩ := hf {x} isCompact_singleton ε hε
    exact ⟨n, fun k hk => hn k hk x rfl⟩
  have below : ∀ x : Icc (0 : ℝ) 1, (x : ℝ) < 1 → f x = 0 := fun x hx =>
    tendsto_nhds_unique (pt x) (tendsto_pow_atTop_nhds_zero_of_lt_one x.2.1 hx)
  have top : f 1 = 1 := by
    have h := pt 1
    simp only [Icc.coe_one, one_pow] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  -- the set where `f` is less than `1 / 2` away from `1` contains some `x < 1`
  obtain ⟨δ, hδ, hd⟩ := Metric.continuous_iff.mp f.continuous 1 (1 / 2) (by norm_num)
  let y : Icc (0 : ℝ) 1 :=
    ⟨max 0 (1 - δ / 2), le_max_left _ _, max_le zero_le_one (by linarith)⟩
  have hy : (y : ℝ) < 1 := max_lt zero_lt_one (by linarith)
  have hy' : 1 - δ / 2 ≤ (y : ℝ) := le_max_right _ _
  have := hd y (by
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
    constructor
    · change -δ < (y : ℝ) - 1; linarith
    · change (y : ℝ) - 1 < δ; linarith)
  rw [below y hy, top] at this
  norm_num at this

/-! Step 2: the distance. -/

/-- The greatest value of `|f - g|` on `[-n, n]`. -/
noncomputable def M (n : ℕ) (f g : C(ℝ, ℝ)) : ℝ := sSup ((fun x => |f x - g x|) '' Icc (-n : ℝ) n)

theorem M_greatest (n : ℕ) (f g : C(ℝ, ℝ)) :
    IsGreatest ((fun x => |f x - g x|) '' Icc (-n : ℝ) n) (M n f g) :=
  (isCompact_Icc.image (by fun_prop)).isGreatest_sSup
    ((nonempty_Icc.mpr (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])).image _)

theorem le_M {n : ℕ} (f g : C(ℝ, ℝ)) {x : ℝ} (hx : x ∈ Icc (-n : ℝ) n) : |f x - g x| ≤ M n f g :=
  (M_greatest n f g).2 ⟨x, hx, rfl⟩

theorem M_nonneg (n : ℕ) (f g : C(ℝ, ℝ)) : 0 ≤ M n f g := by
  obtain ⟨x, -, h⟩ := (M_greatest n f g).1
  exact h ▸ abs_nonneg _

theorem M_comm (n : ℕ) (f g : C(ℝ, ℝ)) : M n f g = M n g f := by simp only [M, abs_sub_comm]

theorem M_triangle (n : ℕ) (f g h : C(ℝ, ℝ)) : M n f h ≤ M n f g + M n g h := by
  obtain ⟨x, hx, e⟩ := (M_greatest n f h).1
  rw [← e]
  exact (abs_sub_le (f x) (g x) (h x)).trans (add_le_add (le_M f g hx) (le_M g h hx))

/-- The term number `n + 1` of the sum, with the greatest value on `[-(n+1), n+1]`. -/
noncomputable def term (f g : C(ℝ, ℝ)) (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 1) * min 1 (M (n + 1) f g)

/-- The function `ρ`. -/
noncomputable def ρ (f g : C(ℝ, ℝ)) : ℝ := ∑' n, term f g n

theorem term_nonneg (f g : C(ℝ, ℝ)) (n : ℕ) : 0 ≤ term f g n :=
  mul_nonneg (by positivity) (le_min zero_le_one (M_nonneg _ f g))

theorem weights : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) 1 := by
  have h := hasSum_geometric_two.mul_left (1 / 2 : ℝ)
  simp only [← pow_succ'] at h
  convert h using 1
  norm_num

theorem term_le (f g : C(ℝ, ℝ)) (n : ℕ) : term f g n ≤ (1 / 2 : ℝ) ^ (n + 1) :=
  mul_le_of_le_one_right (by positivity) (min_le_left _ _)

theorem term_summable (f g : C(ℝ, ℝ)) : Summable (term f g) :=
  .of_nonneg_of_le (term_nonneg f g) (term_le f g) weights.summable

theorem term_le_ρ (f g : C(ℝ, ℝ)) (n : ℕ) : term f g n ≤ ρ f g :=
  (term_summable f g).le_tsum n fun m _ => term_nonneg f g m

/-- If `ρ(f, g) < 2 ^ (-(n+1)) ε` with `ε ≤ 1`, then `|f - g| < ε` on `[-(n+1), n+1]`. -/
theorem close_of_ρ {f g : C(ℝ, ℝ)} {n : ℕ} {ε : ℝ} (hε : ε ≤ 1)
    (h : ρ f g < (1 / 2 : ℝ) ^ (n + 1) * ε) {x : ℝ} (hx : x ∈ Icc (-(n + 1 : ℕ) : ℝ) (n + 1 : ℕ)) :
    |f x - g x| < ε := by
  have h1 : min 1 (M (n + 1) f g) < ε :=
    lt_of_mul_lt_mul_left ((term_le_ρ f g n).trans_lt h) (by positivity)
  exact (le_M f g hx).trans_lt ((min_lt_iff.mp h1).resolve_left (not_lt.mpr hε))

theorem in_interval (x : ℝ) : ∃ n : ℕ, x ∈ Icc (-(n + 1 : ℕ) : ℝ) (n + 1 : ℕ) := by
  obtain ⟨n, hn⟩ := exists_nat_ge |x|
  have := abs_le.mp hn
  exact ⟨n, by push_cast; constructor <;> linarith⟩

theorem ρ_isDistance : IsDistance ρ where
  zero_iff f g := by
    constructor
    · intro h
      ext x
      obtain ⟨n, hn⟩ := in_interval x
      -- `f = g` on every interval
      have : |f x - g x| ≤ 0 := by
        refine le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_
        have hε : 0 < ε := hε
        have := close_of_ρ (f := f) (g := g) (ε := min 1 ε) (min_le_left _ _)
          (by rw [h]; positivity) hn
        exact this.le.trans (min_le_right _ _)
      exact sub_eq_zero.mp (abs_nonpos_iff.mp this)
    · rintro rfl
      have z : ∀ n, M n f f = 0 := fun n => by
        obtain ⟨x, -, h⟩ := (M_greatest n f f).1
        rw [← h]; simp
      simp [ρ, term, z]
  symm f g := by simp only [ρ, term, M_comm]
  triangle f g h := by
    rw [ρ, ρ, ρ, ← (term_summable f g).tsum_add (term_summable g h)]
    refine (term_summable f h).tsum_le_tsum (fun n => ?_)
      ((term_summable f g).add (term_summable g h))
    rw [term, term, term, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    -- the triangle inequality for `min(1, max |f - g|)`
    have a := M_triangle (n + 1) f g h
    have b := M_nonneg (n + 1) f g
    have c := M_nonneg (n + 1) g h
    rcases le_total 1 (M (n + 1) f g) with h1 | h1 <;> rcases le_total 1 (M (n + 1) g h) with h2 | h2 <;>
      simp only [h1, h2, min_eq_left, min_eq_right]
    · linarith [min_le_left 1 (M (n + 1) f h)]
    · linarith [min_le_left 1 (M (n + 1) f h)]
    · linarith [min_le_left 1 (M (n + 1) f h)]
    · exact (min_le_right _ _).trans a

/-- If `2 ^ (-n) < ε / 2` and `|f - g| < ε / 2` on `[-n, n]`, then `ρ(f, g) < ε`. -/
theorem ρ_lt {f g : C(ℝ, ℝ)} {n : ℕ} {ε : ℝ} (hn : (1 / 2 : ℝ) ^ n < ε / 2)
    (h : ∀ x ∈ Icc (-n : ℝ) n, |f x - g x| < ε / 2) : ρ f g < ε := by
  have hε : 0 < ε / 2 := lt_trans (by positivity) hn
  rw [ρ, ← (term_summable f g).sum_add_tsum_nat_add n]
  -- the first `n` terms
  have first : ∑ i ∈ Finset.range n, term f g i ≤ ε / 2 := by
    have each : ∀ i ∈ Finset.range n, term f g i ≤ (1 / 2 : ℝ) ^ (i + 1) * (ε / 2) := by
      intro i hi
      refine mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ?_) (by positivity)
      obtain ⟨x, hx, e⟩ := (M_greatest (i + 1) f g).1
      rw [← e]
      have : ((i + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Finset.mem_range.mp hi
      exact (h x ⟨by linarith [hx.1], hx.2.trans this⟩).le
    refine (Finset.sum_le_sum each).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left hε.le (sum_le_hasSum _ (fun _ _ => by positivity) weights)
  -- the other terms
  have rest : ∑' i, term f g (i + n) ≤ (1 / 2 : ℝ) ^ n := by
    have w : HasSum (fun i : ℕ => (1 / 2 : ℝ) ^ (i + n + 1)) ((1 / 2 : ℝ) ^ n) := by
      have := weights.mul_left ((1 / 2 : ℝ) ^ n)
      rw [mul_one] at this
      refine this.congr_fun fun i => ?_
      rw [← pow_add]; congr 1; ring
    exact hasSum_le (fun i => term_le f g (i + n))
      ((summable_nat_add_iff n).mpr (term_summable f g)).hasSum w
  linarith

/-- Step 2: `ρ` gives the compact-open topology. -/
theorem ρ_gives : @Gives C(ℝ, ℝ) (wishes ℝ ℝ) ρ := by
  intro U
  rw [@isOpen_iff_mem_nhds _ (wishes ℝ ℝ)]
  refine forall₂_congr fun f _ => ?_
  constructor
  · -- every `N(f, K, ε)` contains a ball
    intro hU
    obtain ⟨K, ε, hK, hε, hN⟩ := contains_N f hU
    obtain ⟨r, hr⟩ := hK.isBounded.exists_norm_le
    obtain ⟨n, hn⟩ := in_interval r
    have hmin : 0 < min 1 ε := lt_min one_pos hε
    refine ⟨(1 / 2 : ℝ) ^ (n + 1) * min 1 ε, by positivity, fun g hg => hN fun x hx => ?_⟩
    have hx' := abs_le.mp (hr x hx)
    rw [dist_comm, Real.dist_eq]
    exact (close_of_ρ (min_le_left _ _) hg ⟨by linarith [hn.2, hx'.1], hx'.2.trans hn.2⟩).trans_le
      (min_le_right _ _)
  · -- every ball contains some `N(f, [-n, n], ε / 2)`
    rintro ⟨ε, hε, h⟩
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos hε) (show (1 / 2 : ℝ) < 1 by norm_num)
    refine @Filter.mem_of_superset _ (@nhds _ (wishes ℝ ℝ) f) _ _
      (N_mem_nhds f (isCompact_Icc (a := (-n : ℝ)) (b := n)) (half_pos hε)) fun g hg => h g ?_
    refine ρ_lt hn fun x hx => ?_
    have := hg x hx
    rwa [dist_comm, Real.dist_eq] at this

/-! Step 3: the composition. -/

universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]

/-- If the evaluations on `X × C(X, Y)` and `Y × C(Y, Z)` are continuous and the topology on `C(X, Z)`
lets every film pass, then the composition is continuous: it is the path of the pictures of the film
`(x, (f, g)) ↦ g (f x)`. No compact set occurs. -/
theorem composition_of_films {S : TopologicalSpace C(X, Y)} {T : TopologicalSpace C(Y, Z)}
    {R : TopologicalSpace C(X, Z)} (hS : EvaluationContinuous S) (hT : EvaluationContinuous T)
    (hR : EveryFilm.{u, w, max u v w} R) :
    Continuous[@instTopologicalSpaceProd _ _ S T, R] fun p : C(X, Y) × C(Y, Z) => p.2.comp p.1 := by
  -- the two evaluations for the given topologies
  let P : Type (max u v w) := C(X, Y) × C(Y, Z)
  let tP : TopologicalSpace P := @instTopologicalSpaceProd _ _ S T
  have p1 : Continuous[tP, S] (Prod.fst : P → C(X, Y)) := @continuous_fst _ _ S T
  have p2 : Continuous[tP, T] (Prod.snd : P → C(Y, Z)) := @continuous_snd _ _ S T
  have inner : Continuous fun q : X × P => q.2.1 q.1 := only_of_evaluation hS P Prod.fst p1
  have outer : Continuous fun q : Y × P => q.2.2 q.1 := only_of_evaluation hT P Prod.snd p2
  have film : Continuous fun q : X × P => q.2.2 (q.2.1 q.1) :=
    outer.comp (inner.prodMk continuous_snd)
  exact hR P ⟨_, film⟩

/-- Certifies `x.top.mapping.line.solution`. The sequences are numbered from `0`. -/
theorem solution :
    -- (a)
    (Tendsto quotients atTop (@nhds _ (wishes ℝ ℝ) 0) ∧
      Tendsto (powers (Ico 0 1)) atTop (@nhds _ (wishes (Ico (0 : ℝ) 1) ℝ) 0) ∧
      ¬ ∃ f, Tendsto (powers (Icc 0 1)) atTop (@nhds _ (wishes (Icc (0 : ℝ) 1) ℝ) f)) ∧
    -- (b)
    ((∀ (n : ℕ) f g, IsGreatest ((fun x => |f x - g x|) '' Icc (-n : ℝ) n) (M n f g)) ∧
      (∀ f g, HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) * min 1 (M (n + 1) f g)) (ρ f g)) ∧
      IsDistance ρ ∧ @Gives C(ℝ, ℝ) (wishes ℝ ℝ) ρ) ∧
    -- (c)
    ∀ (X : Type u) (Y : Type v) (Z : Type w) [TopologicalSpace X] [TopologicalSpace Y]
      [TopologicalSpace Z] [T2Space X] [T2Space Y], (∀ x : X, ∃ C ∈ 𝓝 x, IsCompact C) →
      (∀ y : Y, ∃ C ∈ 𝓝 y, IsCompact C) →
      Continuous[@instTopologicalSpaceProd _ _ (wishes X Y) (wishes Y Z), wishes X Z]
        fun p : C(X, Y) × C(Y, Z) => p.2.comp p.1 :=
  ⟨⟨quotients_converge, powers_converge, powers_diverge⟩,
    ⟨M_greatest, fun f g => (term_summable f g).hasSum, ρ_isDistance, ρ_gives⟩,
    fun _ _ _ _ _ _ _ _ hX hY => composition_of_films (evaluation_of_only (only_films hX))
      (evaluation_of_only (only_films hY)) every_film⟩

end Arche.Lessons.Next.N4Mapping.FunctionsOnLine
