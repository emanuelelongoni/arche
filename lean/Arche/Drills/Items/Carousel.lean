import Arche.Lessons.First.W5Operators.Exponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.Instances.Int
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.Carousel

/-!
Certificates for the drills of `library/drills/dev.ana.operators.exponential.carousel.yaml`.

`V →L[𝕜] W` is the space of the bounded linear maps from `V` to `W` with the norm of maps, and the
scalars `𝕜` are `ℝ` or `ℂ`. The product `S * T` is first `T` and then `S`, and `1` is the map that
does nothing. `exp A` is the sum of the series `∑ Aᵏ/k!`, as it is defined and certified in
`Arche.Lessons.First.W5Operators.Exponential`; nothing about Mathlib's exponential of maps is used.
The plane is `ℝ × ℝ` and space is `ℝ × ℝ × ℝ`, with the largest size of an entry as length. In
a space of finite dimension every linear map is bounded, and which series of maps converge, and to
what, is the same for every norm.
-/

open Filter Topology
open Arche.Lessons.First.W5Operators.Exponential
open scoped Nat BoundedContinuousFunction

universe u v

/-! ### Sequences with finitely many entries -/

section Sequences

variable {𝕜 : Type*} [RCLike 𝕜]

variable (𝕜) in
/-- The space of all sequences of numbers with only finitely many entries that are not `0`, with the
largest size of an entry as length (`exists_entry` below): a subspace of the bounded sequences. -/
def FinSeq : Submodule 𝕜 (ℕ →ᵇ 𝕜) where
  carrier := {x | (Function.support x).Finite}
  add_mem' {x y} hx hy := (hx.union hy).subset (Function.support_add x y)
  zero_mem' := by simp
  smul_mem' c x hx := hx.subset (Function.support_const_smul_subset c x)

/-- The sequence `f`, which has only finitely many entries that are not `0`, as a point. -/
noncomputable def seq (f : ℕ → 𝕜) (h : (Function.support f).Finite) : FinSeq 𝕜 :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroupDiscrete f (∑ k ∈ h.toFinset, ‖f k‖) fun k => by
    by_cases hk : f k = 0
    · rw [hk, norm_zero]; exact Finset.sum_nonneg fun _ _ => norm_nonneg _
    · exact Finset.single_le_sum (f := fun k => ‖f k‖) (fun _ _ => norm_nonneg _)
        (h.mem_toFinset.2 hk), h⟩

theorem seq_apply (f : ℕ → 𝕜) (h : (Function.support f).Finite) (k : ℕ) : (seq f h).1 k = f k := rfl

/-- No entry is larger than the length. -/
theorem entry_le (x : FinSeq 𝕜) (k : ℕ) : ‖x.1 k‖ ≤ ‖x‖ := x.1.norm_coe_le_norm k

theorem norm_le {x : FinSeq 𝕜} {C : ℝ} (hC : 0 ≤ C) (h : ∀ k, ‖x.1 k‖ ≤ C) : ‖x‖ ≤ C :=
  (BoundedContinuousFunction.norm_le hC).2 h

/-- The length is the size of an entry. -/
theorem exists_entry (x : FinSeq 𝕜) : ∃ k, ‖x.1 k‖ = ‖x‖ := by
  rcases (x.2 : (Function.support x.1).Finite).toFinset.eq_empty_or_nonempty with h | h
  · have h0 : ∀ k, x.1 k = 0 := fun k => by
      by_contra hk
      have := (x.2 : (Function.support x.1).Finite).mem_toFinset.2 hk
      simp [h] at this
    exact ⟨0, le_antisymm (entry_le x 0) (norm_le (norm_nonneg _) fun k => by simp [h0])⟩
  · obtain ⟨k, -, hk⟩ := Finset.exists_max_image _ (fun k => ‖x.1 k‖) h
    refine ⟨k, le_antisymm (entry_le x k) (norm_le (norm_nonneg _) fun j => ?_)⟩
    by_cases hj : x.1 j = 0
    · simp [hj]
    · exact hk j ((x.2 : (Function.support x.1).Finite).mem_toFinset.2 hj)

/-- The sequence with a `1` at the place `n` and `0` everywhere else. -/
noncomputable def unit (n : ℕ) : FinSeq 𝕜 :=
  seq (Pi.single n 1) ((Set.finite_singleton n).subset Pi.support_single_subset)

theorem unit_same (n : ℕ) : (unit n : FinSeq 𝕜).1 n = 1 := by simp [unit, seq_apply]

theorem unit_other {n k : ℕ} (h : k ≠ n) : (unit n : FinSeq 𝕜).1 k = 0 := by
  simp [unit, seq_apply, h]

theorem norm_unit (n : ℕ) : ‖(unit n : FinSeq 𝕜)‖ = 1 := by
  refine le_antisymm (norm_le zero_le_one fun k => ?_) ?_
  · by_cases h : k = n
    · rw [h, unit_same, norm_one]
    · rw [unit_other h, norm_zero]; exact zero_le_one
  · have := entry_le (unit n : FinSeq 𝕜) n
    rwa [unit_same, norm_one] at this

variable (𝕜) in
/-- The map `Tₙ` that shows the entry number `n` of a sequence. -/
noncomputable def entry (n : ℕ) : FinSeq 𝕜 →L[𝕜] 𝕜 :=
  LinearMap.mkContinuous ⟨⟨fun x => x.1 n, fun _ _ => rfl⟩, fun _ _ => rfl⟩ 1
    fun x => by simpa using entry_le x n

theorem entry_apply (n : ℕ) (x : FinSeq 𝕜) : entry 𝕜 n x = x.1 n := rfl

theorem norm_entry (n : ℕ) : ‖entry 𝕜 n‖ = 1 := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one _) ?_
  have := (entry 𝕜 n).le_opNorm (unit n)
  rwa [entry_apply, unit_same, norm_unit, norm_one, mul_one] at this

/-- The map that multiplies the entry number `k`, counted from `0`, by `(k + 1)/(k + 2)`. -/
noncomputable def fade : FinSeq 𝕜 →L[𝕜] FinSeq 𝕜 :=
  LinearMap.mkContinuous
    { toFun := fun x => seq (fun k => ((k + 1 : ℝ) / (k + 2) : ℝ) • x.1 k)
        ((x.2 : (Function.support x.1).Finite).subset fun k hk h => hk (by simp [h]))
      map_add' := fun x y => Subtype.ext <| BoundedContinuousFunction.ext fun k =>
        smul_add _ (x.1 k) (y.1 k)
      map_smul' := fun c x => Subtype.ext <| BoundedContinuousFunction.ext fun k =>
        smul_comm _ c (x.1 k) } 1 fun x => by
    rw [one_mul]
    refine norm_le (norm_nonneg _) fun k => ?_
    change ‖((k + 1 : ℝ) / (k + 2) : ℝ) • x.1 k‖ ≤ ‖x‖
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      ((div_le_one (by positivity)).2 (by linarith))).trans (entry_le x k)

theorem fade_apply (x : FinSeq 𝕜) (k : ℕ) :
    (fade x).1 k = ((k + 1 : ℝ) / (k + 2) : ℝ) • x.1 k := rfl

/-- `fade` makes every sequence but `0` shorter. -/
theorem fade_lt {x : FinSeq 𝕜} (hx : x ≠ 0) : ‖fade x‖ < ‖x‖ := by
  obtain ⟨k, hk⟩ := exists_entry (fade x)
  rw [← hk, fade_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hx' := norm_pos_iff.2 hx
  have h1 : (k + 1 : ℝ) / (k + 2) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  calc (k + 1 : ℝ) / (k + 2) * ‖x.1 k‖ ≤ (k + 1 : ℝ) / (k + 2) * ‖x‖ := by
        gcongr; exact entry_le x k
    _ < ‖x‖ := mul_lt_of_lt_one_left hx' h1

theorem norm_fade_le : ‖(fade : FinSeq 𝕜 →L[𝕜] FinSeq 𝕜)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem norm_fade_sq : ‖(fade * fade : FinSeq 𝕜 →L[𝕜] FinSeq 𝕜)‖ = 1 := by
  have hle := norm_mul_le (fade : FinSeq 𝕜 →L[𝕜] FinSeq 𝕜) fade
  have h1 := norm_fade_le (𝕜 := 𝕜)
  refine le_antisymm (by nlinarith [norm_nonneg (fade : FinSeq 𝕜 →L[𝕜] FinSeq 𝕜)]) ?_
  have hlim : Tendsto (fun k : ℕ => ((k + 1 : ℝ) / (k + 2)) * ((k + 1 : ℝ) / (k + 2))) atTop
      (𝓝 (1 * 1)) := by
    have h : Tendsto (fun k : ℕ => (k + 1 : ℝ) / (k + 2)) atTop (𝓝 1) := by
      have := (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1))
      rw [sub_zero] at this
      refine this.congr fun k => ?_
      simp only [Function.comp]
      push_cast
      field_simp
      ring
    exact h.mul h
  rw [one_mul] at hlim
  refine le_of_tendsto hlim (Eventually.of_forall fun k => ?_)
  have h1 := (fade * fade : FinSeq 𝕜 →L[𝕜] FinSeq 𝕜).le_opNorm (unit k)
  have h2 := entry_le ((fade * fade : FinSeq 𝕜 →L[𝕜] FinSeq 𝕜) (unit k)) k
  rw [norm_unit, mul_one] at h1
  refine le_trans (le_of_eq ?_) (h2.trans h1)
  change _ = ‖(fade (fade (unit k))).1 k‖
  rw [fade_apply, fade_apply, unit_same, norm_smul, norm_smul, norm_one, mul_one,
    Real.norm_of_nonneg (by positivity)]

/-- A sequence of points of `FinSeq` that runs into a hole: `1, 1/2, …, 1/n, 0, 0, …`. -/
noncomputable def begin (n : ℕ) : FinSeq 𝕜 :=
  seq (fun k => if k < n then ((k : 𝕜) + 1)⁻¹ else 0)
    ((Set.finite_lt_nat n).subset fun k hk => by by_contra h; exact hk (ite_eq_right h))

variable (𝕜) in
theorem not_complete : ¬ CompleteSpace (FinSeq 𝕜) := by
  intro hc
  have hn : ∀ k : ℕ, ‖((k : 𝕜) + 1)⁻¹‖ = 1 / ((k : ℝ) + 1) := fun k => by
    rw [norm_inv, one_div]
    congr 1
    exact_mod_cast RCLike.norm_natCast (K := 𝕜) (k + 1)
  have hd : ∀ N n m : ℕ, N ≤ n → N ≤ m →
      ‖(begin n - begin m : FinSeq 𝕜)‖ ≤ 1 / ((N : ℝ) + 1) := by
    intro N n m h1 h2
    refine norm_le (by positivity) fun k => ?_
    change ‖(if k < n then ((k : 𝕜) + 1)⁻¹ else 0) - (if k < m then ((k : 𝕜) + 1)⁻¹ else 0)‖ ≤ _
    have h0 : (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) := by positivity
    have h3 : N ≤ k → 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := fun h => by gcongr
    split_ifs with h4 h5 h5
    · simpa using h0
    · rw [sub_zero, hn]; exact h3 (by omega)
    · rw [zero_sub, norm_neg, hn]; exact h3 (by omega)
    · simpa using h0
  have hC : CauchySeq (begin : ℕ → FinSeq 𝕜) := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    exact ⟨N, fun n h1 m h2 => by rw [dist_eq_norm]; exact (hd N n m h1 h2).trans_lt hN⟩
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hC
  have hk : ∀ k, x.1 k = ((k : 𝕜) + 1)⁻¹ := fun k => by
    refine tendsto_nhds_unique (((entry 𝕜 k).continuous.tendsto x).comp hx)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop k] with n hn
    exact (ite_eq_left hn).symm
  have : Function.support x.1 = Set.univ := Set.eq_univ_of_forall fun k => by
    rw [Function.mem_support, hk]
    exact inv_ne_zero (by exact_mod_cast k.succ_ne_zero)
  have hf : (Function.support x.1).Finite := x.2
  rw [this] at hf
  exact Set.infinite_univ hf

end Sequences

/-! ### Maps with a length -/

/-- The map of the plane that multiplies the first entry by `a` and the second by `b`. -/
noncomputable def factors (a b : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  (a • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (b • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem factors_apply (a b x y : ℝ) : factors a b (x, y) = (a * x, b * y) := rfl

theorem norm_factors (a b : ℝ) : ‖factors a b‖ = max |a| |b| := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => ?_)
    (max_le ?_ ?_)
  · obtain ⟨x, y⟩ := p
    rw [factors_apply, Prod.norm_mk, Prod.norm_mk, norm_mul, norm_mul]
    simp only [Real.norm_eq_abs]
    exact max_le (mul_le_mul (le_max_left _ _) (le_max_left _ _) (abs_nonneg _) (by positivity))
      (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity))
  · have := (factors a b).le_opNorm (1, 0)
    simpa [factors_apply, Prod.norm_mk] using this
  · have := (factors a b).le_opNorm (0, 1)
    simpa [factors_apply, Prod.norm_mk] using this

theorem factors_mul (a b c d : ℝ) : factors a b * factors c d = factors (a * c) (b * d) := by
  ext <;> simp [factors]

/-- Drill `dev.ana.operators.exponential.carousel/norm-of-a-product`. In every normed space, real or
complex, `‖S‖ = 2` and `‖T‖ = 3` give `‖ST‖ ≤ 6`, so that `7` (option 3) is impossible. In the plane, with
the largest size of an entry as length, all of `0`, `5` and `6` occur, for the maps of the
explanation, which multiply the entries by the factors `2, 0` and `0, 3`; `2, 5/3` and `1, 3`; `2, 2`
and `3, 3`. -/
theorem norm_of_a_product :
    (∀ (𝕜 : Type u) (V : Type v) [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
      (S T : V →L[𝕜] V), ‖S‖ = 2 → ‖T‖ = 3 → ‖S * T‖ ≤ 6 ∧ ‖S * T‖ ≠ 7) ∧
    (‖factors 2 0‖ = 2 ∧ ‖factors 0 3‖ = 3 ∧ ‖factors 2 0 * factors 0 3‖ = 0) ∧
    (‖factors 2 (5 / 3)‖ = 2 ∧ ‖factors 1 3‖ = 3 ∧ ‖factors 2 (5 / 3) * factors 1 3‖ = 5 ∧
      factors 2 (5 / 3) * factors 1 3 = factors 2 5) ∧
    (‖factors 2 2‖ = 2 ∧ ‖factors 3 3‖ = 3 ∧ ‖factors 2 2 * factors 3 3‖ = 6) := by
  refine ⟨fun 𝕜 V _ _ _ S T hS hT => ?_, ?_, ?_, ?_⟩
  · have h : ‖S * T‖ ≤ 6 := (norm_mul_le S T).trans (by rw [hS, hT]; norm_num)
    exact ⟨h, fun h7 => by rw [h7] at h; norm_num at h⟩
  all_goals
    simp only [factors_mul, norm_factors]
    norm_num [abs_of_pos]

/-- The note of the pile "Maps with a length". If `S` stretches the image of a vector that `T`
stretches most as much as it can, then `‖ST‖ = ‖S‖‖T‖`. In a real space of finite dimension, not `0`,
the converse holds: if the ceiling is reached, there is such a vector. In a space of infinite dimension
it can be reached without any such vector: on the finite sequences, for `S = T = fade`, there is no
vector but `0` that `T` stretches most. -/
theorem ceiling :
    (∀ (𝕜 : Type u) (V : Type v) [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
      (S T : V →L[𝕜] V) (x : V), x ≠ 0 → ‖T x‖ = ‖T‖ * ‖x‖ → ‖S (T x)‖ = ‖S‖ * ‖T x‖ →
      ‖S * T‖ = ‖S‖ * ‖T‖) ∧
    (∀ (V : Type v) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      [Nontrivial V] (S T : V →L[ℝ] V), ‖S * T‖ = ‖S‖ * ‖T‖ →
      ∃ x : V, x ≠ 0 ∧ ‖T x‖ = ‖T‖ * ‖x‖ ∧ ‖S (T x)‖ = ‖S‖ * ‖T x‖) ∧
    ∃ T : FinSeq ℝ →L[ℝ] FinSeq ℝ, ‖T * T‖ = ‖T‖ * ‖T‖ ∧ ∀ x, x ≠ 0 → ‖T x‖ < ‖T‖ * ‖x‖ := by
  refine ⟨fun 𝕜 V _ _ _ S T x hx h1 h2 => ?_, fun V _ _ _ _ S T h => ?_, fade, ?_⟩
  · refine le_antisymm (norm_mul_le S T) (le_of_mul_le_mul_right ?_ (norm_pos_iff.2 hx))
    calc ‖S‖ * ‖T‖ * ‖x‖ = ‖(S * T) x‖ := by
          rw [mul_assoc, ← h1, ← h2]; rfl
      _ ≤ _ := (S * T).le_opNorm x
  · -- a linear map reaches its norm on the unit sphere
    have reach : ∀ R : V →L[ℝ] V, ∃ x : V, ‖x‖ = 1 ∧ ‖R x‖ = ‖R‖ := fun R => by
      obtain ⟨x, hx, hm⟩ := (isCompact_sphere (0 : V) 1).exists_isMaxOn
        (NormedSpace.sphere_nonempty.2 zero_le_one) R.continuous.norm.continuousOn
      have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
      refine ⟨x, hx1, le_antisymm (by simpa [hx1] using R.le_opNorm x) ?_⟩
      exact ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _) fun y hy =>
        hm (mem_sphere_zero_iff_norm.2 hy)
    have ne : ∀ x : V, ‖x‖ = 1 → x ≠ 0 := fun x hx h0 => by simp [h0] at hx
    by_cases hS : S = 0
    · obtain ⟨x, hx, hT⟩ := reach T
      exact ⟨x, ne x hx, by rw [hT, hx, mul_one], by simp [hS]⟩
    · obtain ⟨x, hx, hST⟩ := reach (S * T)
      have h1 : ‖S (T x)‖ = ‖S‖ * ‖T‖ := by rw [← h, ← hST]; rfl
      have h2 := S.le_opNorm (T x)
      have h3 : ‖T x‖ ≤ ‖T‖ := by simpa [hx] using T.le_opNorm x
      have h4 : ‖T x‖ = ‖T‖ := le_antisymm h3
        (le_of_mul_le_mul_left (h1 ▸ h2) (norm_pos_iff.2 hS))
      exact ⟨x, ne x hx, by rw [h4, hx, mul_one], by rw [h1, h4]⟩
  · have h1 : ‖(fade : FinSeq ℝ →L[ℝ] FinSeq ℝ)‖ = 1 := by
      refine le_antisymm norm_fade_le ?_
      have h := norm_mul_le (fade : FinSeq ℝ →L[ℝ] FinSeq ℝ) fade
      rw [norm_fade_sq] at h
      nlinarith [norm_fade_le (𝕜 := ℝ), norm_nonneg (fade : FinSeq ℝ →L[ℝ] FinSeq ℝ)]
    refine ⟨by rw [norm_fade_sq, h1, one_mul], fun x hx => ?_⟩
    rw [h1, one_mul]
    exact fade_lt hx

/-- The distances `‖Tₙ - Tₘ‖` become as small as one likes for all large `n` and `m`. -/
def Settles {W : Type*} [NormedAddCommGroup W] (T : ℕ → W) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n m, N ≤ n → N ≤ m → ‖T n - T m‖ < ε

theorem settles_iff {W : Type*} [NormedAddCommGroup W] (T : ℕ → W) : Settles T ↔ CauchySeq T := by
  simp only [Settles, Metric.cauchySeq_iff, dist_eq_norm]
  exact ⟨fun h ε hε => (h ε hε).imp fun N hN n hn m hm => hN n m hn hm,
    fun h ε hε => (h ε hε).imp fun N hN n m hn hm => hN n hn m hm⟩

/-- Drill `dev.ana.operators.exponential.carousel/which-is-complete`. If `W` is complete (option 1),
every sequence of bounded linear maps from any `V` to `W` whose distances become small converges in
the norm to a bounded linear map, which takes `x` to the limit of the `Tₙx`.
That `V` is complete (option 0), and so nothing at all (option 2), is not enough: for the complete line
`V = 𝕜` and *every* `W` that is not complete there is such a sequence without a limit. There are spaces
that are not complete, for example the finite sequences. The linear maps from the line to `W` are
the maps `x ↦ xw`, and the distances between them are those between the points `w`. -/
theorem which_is_complete (𝕜 : Type*) [RCLike 𝕜] :
    (∀ (V : Type u) (W : Type v) [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W]
      [NormedSpace 𝕜 W], CompleteSpace W → ∀ T : ℕ → V →L[𝕜] W, Settles T →
      ∃ S : V →L[𝕜] W, Tendsto (fun n => ‖T n - S‖) atTop (𝓝 0) ∧
        ∀ x, Tendsto (fun n => T n x) atTop (𝓝 (S x))) ∧
    CompleteSpace 𝕜 ∧
    (∀ (W : Type v) [NormedAddCommGroup W] [NormedSpace 𝕜 W], ¬ CompleteSpace W →
      ∃ T : ℕ → 𝕜 →L[𝕜] W, Settles T ∧
        ¬ ∃ S : 𝕜 →L[𝕜] W, Tendsto (fun n => ‖T n - S‖) atTop (𝓝 0)) ∧
    ¬ CompleteSpace (FinSeq 𝕜) ∧
    (∀ (W : Type v) [NormedAddCommGroup W] [NormedSpace 𝕜 W],
      (∀ T : 𝕜 →ₗ[𝕜] W, ∃! w : W, ∀ x, T x = x • w) ∧
      ∀ w w' : W, ‖ContinuousLinearMap.toSpanSingleton 𝕜 w -
        ContinuousLinearMap.toSpanSingleton 𝕜 w'‖ = ‖w - w'‖) := by
  have dist' : ∀ (W : Type v) [NormedAddCommGroup W] [NormedSpace 𝕜 W] (w w' : W),
      ‖ContinuousLinearMap.toSpanSingleton 𝕜 w - ContinuousLinearMap.toSpanSingleton 𝕜 w'‖
        = ‖w - w'‖ := fun W _ _ w w' => by
    rw [← ContinuousLinearMap.norm_toSpanSingleton (𝕜 := 𝕜) (w - w')]
    congr 1
    ext
    simp
  refine ⟨fun V W _ _ _ _ hW T hT => ?_, inferInstance, fun W _ _ hW => ?_, not_complete 𝕜,
    fun W _ _ => ⟨fun T => ⟨T 1, fun x => ?_, fun w hw => ?_⟩, dist' W⟩⟩
  · obtain ⟨S, hS⟩ := cauchySeq_tendsto_of_complete ((settles_iff T).1 hT)
    exact ⟨S, tendsto_iff_norm_sub_tendsto_zero.1 hS, fun x =>
      ((ContinuousLinearMap.apply 𝕜 W x).continuous.tendsto S).comp hS⟩
  · by_contra hno
    refine hW (Metric.complete_of_cauchySeq_tendsto fun w hw => ?_)
    by_contra hw'
    refine hno ⟨fun n => ContinuousLinearMap.toSpanSingleton 𝕜 (w n), fun ε hε => ?_, ?_⟩
    · obtain ⟨N, hN⟩ := (settles_iff w).2 hw ε hε
      exact ⟨N, fun n m hn hm => by rw [dist']; exact hN n m hn hm⟩
    · rintro ⟨S, hS⟩
      refine hw' ⟨S 1, ?_⟩
      have := ((ContinuousLinearMap.apply 𝕜 W (1 : 𝕜)).continuous.tendsto S).comp
        (tendsto_iff_norm_sub_tendsto_zero.2 hS)
      simpa [Function.comp_def] using this
  · rw [← map_smul, smul_eq_mul, mul_one]
  · rw [hw 1, one_smul]

/-- Drill `dev.ana.operators.exponential.carousel/vector-by-vector`. `FinSeq 𝕜` is the space of the
question: its points are all the sequences with finitely many entries that are not `0`, and the length
is the largest size of an entry. For each `x` the numbers `Tₙx` go to `0`, and are even `0` from some
`n` on. But the maps `Tₙ` do not converge to `0` in the norm: `‖Tₙ‖ = 1` for every `n`, because the
sequence with a single `1` at the place `n` has the length `1`, and `Tₙ` shows `1`. -/
theorem vector_by_vector (𝕜 : Type*) [RCLike 𝕜] :
    ((∀ f : ℕ → 𝕜, (Function.support f).Finite ↔ ∃ x : FinSeq 𝕜, ∀ k, x.1 k = f k) ∧
      ∀ x : FinSeq 𝕜, (∀ k, ‖x.1 k‖ ≤ ‖x‖) ∧ ∃ k, ‖x.1 k‖ = ‖x‖) ∧
    (∀ n (x : FinSeq 𝕜), entry 𝕜 n x = x.1 n) ∧
    (∀ x : FinSeq 𝕜, (∀ᶠ n in atTop, entry 𝕜 n x = 0) ∧
      Tendsto (fun n => entry 𝕜 n x) atTop (𝓝 0)) ∧
    ¬ Tendsto (fun n => ‖entry 𝕜 n - 0‖) atTop (𝓝 0) ∧
    (∀ n, ‖entry 𝕜 n‖ = 1 ∧ ‖(unit n : FinSeq 𝕜)‖ = 1 ∧ entry 𝕜 n (unit n) = 1 ∧
      ∀ k, k ≠ n → (unit n : FinSeq 𝕜).1 k = 0) := by
  have h0 : ∀ x : FinSeq 𝕜, ∀ᶠ n in atTop, entry 𝕜 n x = 0 := fun x => by
    have := (x.2 : (Function.support x.1).Finite).compl_mem_cofinite
    rw [Nat.cofinite_eq_atTop] at this
    filter_upwards [this] with n hn
    exact Function.notMem_support.1 hn
  refine ⟨⟨fun f => ⟨fun h => ⟨seq f h, fun _ => rfl⟩, ?_⟩, fun x => ⟨entry_le x, exists_entry x⟩⟩,
    entry_apply, fun x => ⟨h0 x, tendsto_const_nhds.congr' ((h0 x).mono fun n hn => hn.symm)⟩,
    fun h => ?_, fun n => ⟨norm_entry n, norm_unit n, unit_same n, fun k hk => unit_other hk⟩⟩
  · rintro ⟨x, hx⟩
    rw [← funext hx]
    exact x.2
  · have e : ∀ n, ‖entry 𝕜 n - 0‖ = 1 := fun n => by
      rw [show entry 𝕜 n - 0 = entry 𝕜 n from ContinuousLinearMap.ext fun x => sub_zero _]
      exact norm_entry n
    exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds.congr fun n => (e n).symm) h)

/-! ### The exponential of a map -/

section General

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [CompleteSpace V]

/-- The series, vector by vector. -/
theorem hasSum_apply (A : V →L[𝕜] V) (v : V) :
    HasSum (fun k : ℕ => ((k ! : 𝕜)⁻¹) • (A ^ k) v) (exp A v) :=
  (ContinuousLinearMap.apply 𝕜 V v).hasSum (hasSum_exp A)

/-- If the third power sends `v` to `0`, the series stops. -/
theorem exp_apply_stops (A : V →L[𝕜] V) (v : V) (h : A (A (A v)) = 0) :
    exp A v = v + A v + (2⁻¹ : 𝕜) • A (A v) := by
  have h3 : ∀ k ∉ Finset.range 3, ((k ! : 𝕜)⁻¹) • (A ^ k) v = 0 := fun k hk => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 fun h => hk (Finset.mem_range.2 h))
    have : (A ^ 3) v = 0 := by simpa [pow_succ] using h
    rw [pow_add, mul_apply_eq_comp, this, map_zero, smul_zero]
  rw [(hasSum_apply A v).unique (hasSum_sum_of_ne_finset_zero h3)]
  simp [Finset.sum_range_succ, pow_succ, Nat.factorial]

/-- The exponential of the map that multiplies every vector by the number `c` multiplies every vector
by `e^c`. -/
theorem exp_multiple [NormedSpace ℝ V] (c : ℝ) :
    exp (c • (1 : V →L[ℝ] V)) = Real.exp c • (1 : V →L[ℝ] V) := by
  refine (hasSum_exp _).unique ?_
  convert (hasSum_real c).smul_const (1 : V →L[ℝ] V) using 2 with k
  rw [term, smul_pow, one_pow, smul_smul, div_eq_inv_mul]

/-- If `M³v = -θ²Mv`, then `e^{tM}v = v + (sin θt)/θ · Mv + (1 - cos θt)/θ² · M²v`: the right side has
the slope `M(…)` and the value `v` at the time `0`, and there is only one such function. -/
theorem exp_turn [NormedSpace ℝ V] (M : V →L[ℝ] V) (θ : ℝ) (hθ : θ ≠ 0) (v : V)
    (h : M (M (M v)) = -(θ ^ 2) • M v) (t : ℝ) :
    exp (t • M) v = v + (Real.sin (θ * t) / θ) • M v +
      ((1 - Real.cos (θ * t)) / θ ^ 2) • M (M v) := by
  have hl : ∀ t : ℝ, HasDerivAt (fun s : ℝ => θ * s) θ t := fun t => by
    simpa using (hasDerivAt_id t).const_mul θ
  have key := unique M v (y := fun t => v + (Real.sin (θ * t) / θ) • M v +
      ((1 - Real.cos (θ * t)) / θ ^ 2) • M (M v)) (fun t => ?_) (by simp) t
  · simpa using key.symm
  · have h1 : HasDerivAt (fun s : ℝ => Real.sin (θ * s) / θ) (Real.cos (θ * t)) t := by
      convert ((hl t).sin).div_const θ using 1
      field_simp
    have h2 : HasDerivAt (fun s : ℝ => (1 - Real.cos (θ * s)) / θ ^ 2)
        (Real.sin (θ * t) / θ) t := by
      convert (((hl t).cos).const_sub 1).div_const (θ ^ 2) using 1
      field_simp
    convert ((h1.smul_const (M v)).const_add v).add (h2.smul_const (M (M v))) using 1
    simp only [map_add, map_smul, h, smul_smul]
    have : (1 - Real.cos (θ * t)) / θ ^ 2 * -θ ^ 2 = Real.cos (θ * t) - 1 := by field_simp; ring
    rw [this]
    module

end General

/-- Drill `dev.ana.operators.exponential.carousel/the-series-stops`. A linear map `A` of space with
`A(x, y, z) = (2y, 3z, 0)` exists, and `e^A` takes `(0, 0, 1)` to `(3, 3, 1)`. The steps of the
explanation: `(0, 0, 1)` goes to `(0, 3, 0)`, this to `(6, 0, 0)`, and this to `0`. -/
theorem the_series_stops :
    (∃ A : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ, ∀ x y z, A (x, y, z) = (2 * y, 3 * z, 0)) ∧
    ∀ A : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ, (∀ x y z, A (x, y, z) = (2 * y, 3 * z, 0)) →
      exp A (0, 0, 1) = (3, 3, 1) ∧
      A (0, 0, 1) = (0, 3, 0) ∧ A (0, 3, 0) = (6, 0, 0) ∧ A (6, 0, 0) = 0 ∧
      exp A (0, 0, 1) = (0, 0, 1) + (0, 3, 0) + (1 / 2 : ℝ) • (6, 0, 0) := by
  constructor
  · refine ⟨LinearMap.toContinuousLinearMap
      { toFun := fun p => (2 * p.2.1, 3 * p.2.2, 0)
        map_add' := fun p q => ?_
        map_smul' := fun c p => ?_ }, fun x y z => rfl⟩
    · ext <;> simp [mul_add]
    · ext <;> simp [mul_left_comm]
  · intro A hA
    have h1 : A (0, 0, 1) = (0, 3, 0) := by rw [hA]; norm_num
    have h2 : A (0, 3, 0) = (6, 0, 0) := by rw [hA]; norm_num
    have h3 : A (6, 0, 0) = 0 := by rw [hA]; norm_num
    have h : exp A (0, 0, 1) = (0, 0, 1) + (0, 3, 0) + (1 / 2 : ℝ) • (6, 0, 0) := by
      rw [exp_apply_stops A _ (by rw [h1, h2, h3]), h1, h2, one_div]
    exact ⟨by rw [h]; norm_num, h1, h2, h3, h⟩

/-- The quarter turn to the left, `J(x, y) = (-y, x)`. -/
noncomputable def J : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  (-ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)

theorem J_apply (x y : ℝ) : J (x, y) = (-y, x) := rfl

/-- `e^{sJ}` turns the plane by the angle `s`. -/
theorem exp_J (s x y : ℝ) : exp (s • J) (x, y) =
    (Real.cos s * x - Real.sin s * y, Real.sin s * x + Real.cos s * y) := by
  rw [exp_turn J 1 one_ne_zero (x, y) (by simp [J_apply])]
  ext <;> simp [J_apply] <;> ring

/-- A continuous angle of the point `(cos ct, sin ct)` grows by `cT` in the time `T`. -/
theorem angle_grows {c : ℝ} {θ : ℝ → ℝ} (hθ : Continuous θ)
    (h : ∀ t, (Real.cos (c * t), Real.sin (c * t)) = (Real.cos (θ t), Real.sin (θ t))) (T : ℝ) :
    θ T - θ 0 = c * T := by
  have hk : ∀ t, ∃ k : ℤ, (k : ℝ) = (θ t - c * t) / (2 * Real.pi) := fun t => by
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj
      (Prod.ext_iff.1 (h t)).1.symm (Prod.ext_iff.1 (h t)).2.symm)
    exact ⟨k, by rw [hk]; field_simp⟩
  have hd : IsDiscrete (Set.range ((↑) : ℤ → ℝ)) :=
    Int.isClosedEmbedding_coe_real.isInducing.isDiscrete_range
  have := isPreconnected_univ.constant_of_mapsTo hd
    (f := fun t => (θ t - c * t) / (2 * Real.pi)) (by fun_prop) (fun t _ => hk t)
    (Set.mem_univ T) (Set.mem_univ 0)
  have hp := Real.pi_pos
  field_simp at this
  linarith

/-- The point `(cos 3t, sin 3t)` is at `(1, 0)` exactly `3m` times after the time `0` and until the time
`2πm`. -/
theorem returns (m : ℕ) : {t : ℝ | 0 < t ∧ t ≤ 2 * Real.pi * m ∧
    (Real.cos (3 * t), Real.sin (3 * t)) = (1, 0)}.ncard = 3 * m := by
  have hp := Real.pi_pos
  have : {t : ℝ | 0 < t ∧ t ≤ 2 * Real.pi * m ∧ (Real.cos (3 * t), Real.sin (3 * t)) = (1, 0)} =
      (fun n : ℕ => (n : ℝ) * (2 * Real.pi) / 3) '' (Finset.Icc 1 (3 * m) : Finset ℕ) := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.coe_Icc, Set.mem_Icc]
    constructor
    · rintro ⟨h0, h1, h2⟩
      obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 (Prod.ext_iff.1 h2).1
      have hn0 : (0 : ℝ) < n := by
        by_contra hle
        nlinarith
      have hn1 : (n : ℝ) ≤ 3 * m := by
        by_contra hle
        nlinarith
      lift n to ℕ using by exact_mod_cast hn0.le
      refine ⟨n, ⟨by exact_mod_cast hn0, by exact_mod_cast hn1⟩, ?_⟩
      push_cast at hn
      linarith
    · rintro ⟨n, ⟨h1, h2⟩, rfl⟩
      have h1' : (1 : ℝ) ≤ n := by exact_mod_cast h1
      have h2' : (n : ℝ) ≤ 3 * m := by exact_mod_cast h2
      have e : 3 * ((n : ℝ) * (2 * Real.pi) / 3) = n * (2 * Real.pi) := by ring
      refine ⟨by positivity, by nlinarith, ?_⟩
      rw [e, Real.cos_nat_mul_two_pi, ← sub_zero ((n : ℝ) * (2 * Real.pi)),
        Real.sin_nat_mul_two_pi_sub, Real.sin_zero, neg_zero]
  rw [this, Set.ncard_image_of_injective _ fun a b h => ?_, Set.ncard_coe_finset]
  · simp
  · have h' : (a : ℝ) * (2 * Real.pi) / 3 = b * (2 * Real.pi) / 3 := h
    field_simp at h'
    exact_mod_cast h'

/-- Drill `dev.ana.operators.exponential.carousel/how-many-rounds`. There is exactly one motion with
the velocity `(-3y, 3x)` at the place `(x, y)` and the start `(1, 0)`. It is
`e^{3tJ}(1, 0) = (cos 3t, sin 3t)`, where `J` is the quarter turn to the left, and `e^{sJ}` turns every
vector by the angle `s`. The rounds are counted in two ways. Every continuous angle of the point grows
by `3 · 2π = 6π` in the time `2π` and by `12 · 2π = 24π` in the time `8π`; and after the start the point
comes back to `(1, 0)` for `3` and for `12` times. -/
theorem how_many_rounds :
    (∃! p : ℝ → ℝ × ℝ,
      (∀ t, HasDerivAt p (-3 * (p t).2, 3 * (p t).1) t) ∧ p 0 = (1, 0)) ∧
    (∀ p : ℝ → ℝ × ℝ, (∀ t, HasDerivAt p (-3 * (p t).2, 3 * (p t).1) t) → p 0 = (1, 0) →
      ((∀ θ : ℝ → ℝ, Continuous θ → (∀ t, p t = (Real.cos (θ t), Real.sin (θ t))) →
          θ (2 * Real.pi) - θ 0 = 3 * (2 * Real.pi) ∧
          θ (8 * Real.pi) - θ 0 = 12 * (2 * Real.pi)) ∧
        {t : ℝ | 0 < t ∧ t ≤ 2 * Real.pi ∧ p t = (1, 0)}.ncard = 3 ∧
        {t : ℝ | 0 < t ∧ t ≤ 8 * Real.pi ∧ p t = (1, 0)}.ncard = 12) ∧
      ∀ t, p t = exp ((3 * t) • J) (1, 0) ∧ p t = (Real.cos (3 * t), Real.sin (3 * t))) ∧
    (∀ x y, J (x, y) = (-y, x) ∧ (-3 * y, 3 * x) = (3 : ℝ) • J (x, y)) ∧
    ∀ s x y : ℝ, exp (s • J) (x, y) =
      (Real.cos s * x - Real.sin s * y, Real.sin s * x + Real.cos s * y) := by
  have hv : ∀ q : ℝ × ℝ, (-3 * q.2, 3 * q.1) = ((3 : ℝ) • J) q := fun q => by
    ext <;> simp [J]
  have he : ∀ t : ℝ, exp ((3 * t) • J) (1, 0) = (Real.cos (3 * t), Real.sin (3 * t)) := fun t => by
    rw [exp_J]; simp
  have hs : ∀ t : ℝ, t • (3 : ℝ) • J = (3 * t) • J := fun t => by rw [smul_smul, mul_comm]
  have only : ∀ p : ℝ → ℝ × ℝ, (∀ t, HasDerivAt p (-3 * (p t).2, 3 * (p t).1) t) → p 0 = (1, 0) →
      ∀ t, p t = exp ((3 * t) • J) (1, 0) := fun p hp h0 t => by
    simp only [hv] at hp
    simpa [hs] using unique ((3 : ℝ) • J) (1, 0) hp h0 t
  refine ⟨⟨fun t => exp ((3 * t) • J) (1, 0), ⟨fun t => ?_, ?_⟩, fun p hp =>
      funext (only p hp.1 hp.2)⟩, fun p hp h0 => ?_, fun x y => ⟨rfl, hv (x, y)⟩, exp_J⟩
  · rw [hv]
    simpa [hs] using solves ((3 : ℝ) • J) ((1, 0) : ℝ × ℝ) t
  · simp [exp_zero]
  · have hc : ∀ t, p t = (Real.cos (3 * t), Real.sin (3 * t)) := fun t => by
      rw [only p hp h0 t, he]
    refine ⟨⟨fun θ hθ h => ?_, ?_, ?_⟩, fun t => ⟨only p hp h0 t, hc t⟩⟩
    · have := angle_grows hθ (c := 3) fun t => by rw [← hc, h]
      exact ⟨this _, by rw [this]; ring⟩
    · simp only [hc]
      simpa using returns 1
    · simp only [hc]
      have := returns 4
      rwa [show 2 * Real.pi * (4 : ℕ) = 8 * Real.pi by push_cast; ring] at this

/-- Drill `dev.ana.operators.exponential.carousel/how-large`. A plane with any norm is a real normed
space `V` of dimension `2`. For every `A` with `‖A‖ = 2` we have `‖e^A‖ ≤ e²` (option 0) and
`‖e^A‖ ≥ e^{-2}` (option 1). The steps: `‖e^{-A}‖ ≤ e²`, and
`1 = ‖e^{-A}e^A‖ ≤ ‖e^{-A}‖‖e^A‖`. Options 2 and 3 are false in *every* plane: the map that multiplies
every vector by `-2` has `‖A‖ = 2` and `‖e^A‖ = e^{-2}`, which is less than `1` and not `e²`. -/
theorem how_large (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hV : Module.finrank ℝ V = 2) :
    (∀ A : V →L[ℝ] V, ‖A‖ = 2 → ‖exp A‖ ≤ Real.exp 2 ∧ Real.exp (-2) ≤ ‖exp A‖ ∧
      ‖exp (-A)‖ ≤ Real.exp 2 ∧ exp (-A) * exp A = 1 ∧ ‖exp (-A) * exp A‖ = 1) ∧
    (∃ A : V →L[ℝ] V, (∀ x, A x = (-2 : ℝ) • x) ∧ ‖A‖ = 2 ∧ ‖exp A‖ = Real.exp (-2) ∧
      ¬ 1 ≤ ‖exp A‖ ∧ ‖exp A‖ ≠ Real.exp 2) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  constructor
  · intro A hA
    have h1 : ‖exp (-A)‖ ≤ Real.exp 2 := by simpa [hA] using norm_exp_le (-A)
    have h2 : ‖exp (-A) * exp A‖ = 1 := by rw [exp_neg_mul_exp, norm_one]
    refine ⟨by simpa [hA] using norm_exp_le A, ?_, h1, exp_neg_mul_exp A, h2⟩
    have h3 := norm_mul_le (exp (-A)) (exp A)
    rw [h2] at h3
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀' (Real.exp_pos 2)]
    exact h3.trans (by gcongr)
  · have h : ‖exp ((-2 : ℝ) • (1 : V →L[ℝ] V))‖ = Real.exp (-2) := by
      rw [exp_multiple, norm_smul, norm_one, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine ⟨(-2 : ℝ) • 1, fun x => rfl, ?_, h, ?_, ?_⟩
    · rw [norm_smul, norm_one]; norm_num
    · rw [h, not_le, Real.exp_lt_one_iff]; norm_num
    · rw [h]; exact fun h' => by have := Real.exp_injective h'; norm_num at this

/-! ### Together or in turn -/

/-- The map `A(x, y) = (y, 0)` of the plane. -/
noncomputable def up : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0

/-- The map `B(x, y) = (0, x)` of the plane. -/
noncomputable def down : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  (0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- Drill `dev.ana.operators.exponential.carousel/which-pairs`. For every linear map `A` of the plane
the rule holds for `B = 1`, `B = 5A` and `B = A²` (options 0, 1, 2), because these commute with `A`. For
the fixed map `B(x, y) = (0, x)` (option 3) it fails for `A(x, y) = (y, 0)`: then
`(A + B)(x, y) = (y, x)`, and if `e^{A + B}` takes `(1, 0)` to `(p, q)`, it takes `(0, 1)` to `(q, p)`;
but `e^Ae^B` takes `(1, 0)` to `(2, 1)` and `(0, 1)` to `(1, 1)`. The last two parts are the note of
the pile, in every complete normed space: maps that commute satisfy the rule, and all maps that are
built from one map `A` by sums, multiples and powers commute. -/
theorem which_pairs :
    (∀ A : (ℝ × ℝ) →L[ℝ] ℝ × ℝ,
      exp (A + 1) = exp A * exp 1 ∧ exp (A + (5 : ℝ) • A) = exp A * exp ((5 : ℝ) • A) ∧
      exp (A + A ^ 2) = exp A * exp (A ^ 2)) ∧
    ((∀ x y, down (x, y) = (0, x)) ∧ ∃ A : (ℝ × ℝ) →L[ℝ] ℝ × ℝ, (∀ x y, A (x, y) = (y, 0)) ∧
      exp (A + down) ≠ exp A * exp down ∧
      (∀ x y, (A + down) (x, y) = (y, x)) ∧
      (∀ p q, exp (A + down) (1, 0) = (p, q) → exp (A + down) (0, 1) = (q, p)) ∧
      (exp A * exp down) (1, 0) = (2, 1) ∧ (exp A * exp down) (0, 1) = (1, 1)) ∧
    (∀ (𝕜 : Type u) (V : Type v) [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
      [CompleteSpace V] (A : V →L[𝕜] V),
      (∀ B, A * B = B * A → exp (A + B) = exp A * exp B) ∧
      ∀ f g : Polynomial 𝕜, Polynomial.aeval A f * Polynomial.aeval A g =
        Polynomial.aeval A g * Polynomial.aeval A f) := by
  refine ⟨fun A => ⟨exp_add (by simp), exp_add (by simp), exp_add (by simp [pow_succ, mul_assoc])⟩,
    ⟨fun _ _ => rfl, up, fun _ _ => rfl, ?_⟩, fun 𝕜 V _ _ _ _ A => ⟨fun B => exp_add, fun f g => ?_⟩⟩
  · have hu : ∀ x y, up (x, y) = (y, 0) := fun _ _ => rfl
    have hd : ∀ x y, down (x, y) = (0, x) := fun _ _ => rfl
    have hs : ∀ x y, (up + down) (x, y) = (y, x) := fun x y => by
      rw [_root_.add_apply, hu, hd]; simp
    have eu : ∀ x y, exp up (x, y) = (x + y, y) := fun x y => by
      rw [exp_apply_stops _ _ (by simp [hu])]; simp [hu]
    have ed : ∀ x y, exp down (x, y) = (x, x + y) := fun x y => by
      rw [exp_apply_stops _ _ (by simp [hd])]; simp [hd, add_comm]
    -- the exchange of the two entries commutes with `up + down`, which it is
    have hx : ∀ p q, exp (up + down) (1, 0) = (p, q) → exp (up + down) (0, 1) = (q, p) := by
      intro p q h
      have hc := mul_exp_comm (up + down) (up + down) (Commute.refl _)
      have := DFunLike.congr_fun hc ((1, 0) : ℝ × ℝ)
      rw [mul_apply_eq_comp, mul_apply_eq_comp, h, hs, hs] at this
      exact this.symm
    have h1 : (exp up * exp down) (1, 0) = (2, 1) := by
      rw [mul_apply_eq_comp, ed, eu]; norm_num
    have h2 : (exp up * exp down) (0, 1) = (1, 1) := by
      rw [mul_apply_eq_comp, ed, eu]; norm_num
    refine ⟨fun h => ?_, hs, hx, h1, h2⟩
    have h3 := hx 2 1 (by rw [h, h1])
    rw [h, h2] at h3
    norm_num at h3
  · rw [← map_mul, mul_comm, map_mul]

/-- The vector product `u × v` in space. For a vector `u` of the Euclidean length `1` the law
`x' = θ (u × x)` is a turn about the axis `u` with the speed `θ`. -/
noncomputable def cross (u : ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (u.2.1 * v.2.2 - u.2.2 * v.2.1, u.2.2 * v.1 - u.1 * v.2.2,
        u.1 * v.2.1 - u.2.1 * v.1)
      map_add' := fun p q => by ext <;> simp <;> ring
      map_smul' := fun c p => by ext <;> simp <;> ring }

theorem cross_apply (a b c x y z : ℝ) :
    cross (a, b, c) (x, y, z) = (b * z - c * y, c * x - a * z, a * y - b * x) := rfl

/-- The law `x' = θ (u × x)` with `u` of the Euclidean length `1` turns about the axis `u`: after the
time `t` the vector `v` is at `v + sin(θt) u × v + (1 - cos(θt)) u × (u × v)`. -/
theorem exp_cross (a b c : ℝ) (hu : a ^ 2 + b ^ 2 + c ^ 2 = 1) (θ : ℝ) (hθ : θ ≠ 0) (t : ℝ)
    (v : ℝ × ℝ × ℝ) : exp (t • θ • cross (a, b, c)) v =
      v + Real.sin (θ * t) • cross (a, b, c) v +
        (1 - Real.cos (θ * t)) • cross (a, b, c) (cross (a, b, c) v) := by
  have h3 : cross (a, b, c) (cross (a, b, c) (cross (a, b, c) v)) = -cross (a, b, c) v := by
    obtain ⟨x, y, z⟩ := v
    simp only [cross_apply, Prod.neg_mk, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (-(b * z - c * y)) * hu
    · linear_combination (-(c * x - a * z)) * hu
    · linear_combination (-(a * y - b * x)) * hu
  rw [exp_turn (θ • cross (a, b, c)) θ hθ v]
  · simp only [_root_.smul_apply, map_smul, smul_smul]
    congr 2
    · congr 1; field_simp
    · field_simp
  · simp only [_root_.smul_apply, map_smul, h3, smul_smul, smul_neg, ← neg_smul]
    ring_nf

/-- A turn with `n` full turns in one unit of time, `n ≥ 1`, has the exponential `1`. -/
theorem exp_full (a b c : ℝ) (hu : a ^ 2 + b ^ 2 + c ^ 2 = 1) (n : ℕ) (hn : n ≠ 0) :
    exp ((n * (2 * Real.pi)) • cross (a, b, c)) = 1 := by
  refine ContinuousLinearMap.ext fun v => ?_
  have hθ : (n : ℝ) * (2 * Real.pi) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hn) (by positivity)
  have hs : Real.sin (n * (2 * Real.pi)) = 0 := by
    rw [← sub_zero ((n : ℝ) * (2 * Real.pi)), Real.sin_nat_mul_two_pi_sub, Real.sin_zero, neg_zero]
  have := exp_cross a b c hu _ hθ 1 v
  rw [one_smul, mul_one, hs, Real.cos_nat_mul_two_pi] at this
  simpa using this

/-- Drill `dev.ana.operators.exponential.carousel/must-they-commute`. There are linear maps `A` and `B`
of space that do not commute and satisfy `e^{A + B} = e^Ae^B`: `A(x, y, z) = 6π(0, -z, y)` and
`B(x, y, z) = 8π(-y, x, 0)`. The claims of the explanation: `A`, `B` and `A + B` are the laws
`x' = θ (u × x)` for the first axis with `θ = 3 · 2π`, for the third axis with `θ = 4 · 2π`, and for the
axis `(3/5, 0, 4/5)` between them with `θ = 5 · 2π`, where `5 = √(3² + 4²)`; and all three exponentials
are `1`. The last part says that such a law is a turn about `u`: the point `u` stays where it is, and
`v` goes to `v + sin(θt) u × v + (1 - cos(θt)) u × (u × v)`. -/
theorem must_they_commute :
    ∃ A B : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ,
      (A * B ≠ B * A ∧ exp (A + B) = exp A * exp B) ∧
      (∀ x y z, A (x, y, z) = (6 * Real.pi) • (0, -z, y)) ∧
      (∀ x y z, B (x, y, z) = (8 * Real.pi) • (-y, x, 0)) ∧
      (exp A = 1 ∧ exp B = 1 ∧ exp (A + B) = 1) ∧
      (A = (3 * (2 * Real.pi)) • cross (1, 0, 0) ∧ B = (4 * (2 * Real.pi)) • cross (0, 0, 1) ∧
        A + B = (5 * (2 * Real.pi)) • cross (3 / 5, 0, 4 / 5) ∧
        Real.sqrt (3 ^ 2 + 4 ^ 2) = 5 ∧
        ((3 / 5, 0, 4 / 5) : ℝ × ℝ × ℝ) = (3 / 5 : ℝ) • (1, 0, 0) + (4 / 5 : ℝ) • (0, 0, 1)) ∧
      ∀ a b c : ℝ, a ^ 2 + b ^ 2 + c ^ 2 = 1 → ∀ θ : ℝ, θ ≠ 0 → ∀ t : ℝ,
        exp (t • θ • cross (a, b, c)) (a, b, c) = (a, b, c) ∧
        ∀ v, exp (t • θ • cross (a, b, c)) v = v + Real.sin (θ * t) • cross (a, b, c) v +
          (1 - Real.cos (θ * t)) • cross (a, b, c) (cross (a, b, c) v) := by
  have hsum : (3 * (2 * Real.pi)) • cross (1, 0, 0) + (4 * (2 * Real.pi)) • cross (0, 0, 1) =
      (5 * (2 * Real.pi)) • cross (3 / 5, 0, 4 / 5) := by
    refine ContinuousLinearMap.ext fun ⟨x, y, z⟩ => ?_
    simp only [_root_.add_apply, _root_.smul_apply, cross_apply, Prod.smul_mk, Prod.mk_add_mk,
      smul_eq_mul, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  have eA : exp ((3 * (2 * Real.pi)) • cross (1, 0, 0)) = 1 := by
    exact_mod_cast exp_full 1 0 0 (by norm_num) 3 (by norm_num)
  have eB : exp ((4 * (2 * Real.pi)) • cross (0, 0, 1)) = 1 := by
    exact_mod_cast exp_full 0 0 1 (by norm_num) 4 (by norm_num)
  have eS : exp ((5 * (2 * Real.pi)) • cross (3 / 5, 0, 4 / 5)) = 1 := by
    exact_mod_cast exp_full (3 / 5) 0 (4 / 5) (by norm_num) 5 (by norm_num)
  refine ⟨(3 * (2 * Real.pi)) • cross (1, 0, 0), (4 * (2 * Real.pi)) • cross (0, 0, 1),
    ⟨fun h => ?_, by rw [hsum, eA, eB, eS, one_mul]⟩, fun x y z => ?_, fun x y z => ?_,
    ⟨eA, eB, by rw [hsum, eS]⟩, ⟨rfl, rfl, hsum, ?_, ?_⟩,
    fun a b c hu θ hθ t => ⟨?_, exp_cross a b c hu θ hθ t⟩⟩
  · have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (DFunLike.congr_fun h ((1, 0, 0) : ℝ × ℝ × ℝ))
    simp [mul_apply_eq_comp, cross_apply] at this
  · simp only [_root_.smul_apply, cross_apply, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  · simp only [_root_.smul_apply, cross_apply, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  · rw [show (3 ^ 2 + 4 ^ 2 : ℝ) = 5 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  · simp
  · have h0 : cross (a, b, c) (a, b, c) = 0 := by
      rw [cross_apply, Prod.mk_eq_zero, Prod.mk_eq_zero]
      refine ⟨?_, ?_, ?_⟩ <;> ring
    rw [exp_cross a b c hu θ hθ, h0, map_zero, smul_zero, smul_zero, add_zero, add_zero]

end Arche.Drills.Items.Carousel
