import Arche.Lessons.First.W5Exchange.Continuous
import Arche.Lessons.First.W5Near.Limits
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Sequences

/-!
# Bounded maps into a complete space

Certifies `ana.exchange.bounded-functions.proof`. The space `B(S,Y)` is built here from the maps
`S → Y` with bounded distances of values. Mathlib's spaces of bounded functions are not used.
Sequences are indexed from `0`.
-/

namespace Arche.Lessons.First.W5Exchange.Bounded

open Filter Topology

section Metric

variable {S Y : Type*} [MetricSpace Y]

/-- `f` is bounded: the distances `d(f(s),f(t))` are bounded. -/
def IsBdd (f : S → Y) : Prop := ∃ C, ∀ s t, dist (f s) (f t) ≤ C

variable (S Y) in
/-- The set `B(S,Y)` of the bounded maps. -/
def B : Type _ := {f : S → Y // IsBdd f}

instance : CoeFun (B S Y) fun _ => S → Y := ⟨Subtype.val⟩

@[ext] theorem B.ext {f g : B S Y} (h : ∀ s, f s = g s) : f = g := Subtype.ext (funext h)

variable [Nonempty S]

/-- Step 1. The distances of the values of two bounded maps are bounded: fix a point `t` of `S`. -/
theorem finite (f g : B S Y) : BddAbove (Set.range fun s => dist (f s) (g s)) := by
  obtain ⟨t⟩ := ‹Nonempty S›
  obtain ⟨C, hC⟩ := f.2
  obtain ⟨C', hC'⟩ := g.2
  refine ⟨C + dist (f t) (g t) + C', ?_⟩
  rintro _ ⟨s, rfl⟩
  exact (dist_triangle4 (f s) (f t) (g t) (g s)).trans
    (add_le_add (add_le_add (hC s t) le_rfl) (hC' t s))

theorem le_sup (f g : B S Y) (s : S) : dist (f s) (g s) ≤ ⨆ s, dist (f s) (g s) :=
  le_ciSup (finite f g) s

/-- Step 1. The laws of a distance hold at each `s` and pass to the least upper bound. -/
noncomputable instance metric : MetricSpace (B S Y) where
  dist f g := ⨆ s, dist (f s) (g s)
  dist_self f := by simp
  dist_comm f g := by simp only [dist_comm]
  dist_triangle f g h := ciSup_le fun s =>
    (dist_triangle (f s) (g s) (h s)).trans (add_le_add (le_sup f g s) (le_sup g h s))
  eq_of_dist_eq_zero {f g} h := B.ext fun s =>
    dist_le_zero.1 ((le_sup f g s).trans_eq h)

theorem dist_def (f g : B S Y) : dist f g = ⨆ s, dist (f s) (g s) := rfl

theorem value_le (f g : B S Y) (s : S) : dist (f s) (g s) ≤ dist f g := le_sup f g s

/-- Step 1. Convergence for this distance is uniform convergence. -/
theorem tendsto_iff_uniform {f : ℕ → B S Y} {g : B S Y} : Tendsto f atTop (𝓝 g) ↔
    ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ s, dist (f n s) (g s) < ε := by
  rw [Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun n hn s => (value_le _ _ s).trans_lt (hN n hn)⟩
  · intro h ε hε
    obtain ⟨N, hN⟩ := h (ε / 2) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have : dist (f n) g ≤ ε / 2 := ciSup_le fun s => (hN n hn s).le
    linarith

/-- Step 2. A Cauchy sequence in `B(S,Y)` converges to its limit at each point: keep `n` fixed and
let `m → ∞` in `d(f_m(s),f_n(s)) ≤ ε`. -/
theorem cauchy_converges [CompleteSpace Y] {f : ℕ → B S Y} (hf : CauchySeq f) :
    ∃ g, Tendsto f atTop (𝓝 g) := by
  have values : ∀ s, CauchySeq fun n => f n s := fun s => Metric.cauchySeq_iff.2 fun ε hε => by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hf ε hε
    exact ⟨N, fun m hm n hn => (value_le _ _ s).trans_lt (hN m hm n hn)⟩
  choose g hg using fun s => cauchySeq_tendsto_of_complete (values s)
  have pace : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ s, dist (g s) (f n s) ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hf ε hε
    refine ⟨N, fun n hn s => ?_⟩
    have lim := W5Near.Limits.dist_limit (hg s) (tendsto_const_nhds (x := f n s))
    exact le_of_tendsto lim (eventually_atTop.2 ⟨N, fun m hm =>
      (value_le _ _ s).trans (hN m hm n hn).le⟩)
  have bounded : IsBdd g := by
    obtain ⟨N, hN⟩ := pace 1 one_pos
    obtain ⟨C, hC⟩ := (f N).2
    refine ⟨2 * 1 + C, fun s t => ?_⟩
    have h1 := hN N le_rfl s
    have h2 := hN N le_rfl t
    have h3 := dist_triangle4 (g s) (f N s) (f N t) (g t)
    rw [dist_comm (f N t) (g t)] at h3
    linarith [hC s t]
  refine ⟨⟨g, bounded⟩, tendsto_iff_uniform.2 fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := pace (ε / 2) (by positivity)
  refine ⟨N, fun n hn s => ?_⟩
  rw [dist_comm]
  exact (hN n hn s).trans_lt (by linarith)

/-- Step 2. `B(S,Y)` is complete. -/
instance complete [CompleteSpace Y] : CompleteSpace (B S Y) :=
  Metric.complete_of_cauchySeq_tendsto fun _ => cauchy_converges

/-- Step 3. The bounded continuous maps contain the limits of their sequences, because a uniform
limit of continuous maps is continuous. -/
theorem continuous_closed [MetricSpace S] : IsClosed {f : B S Y | Continuous f} := by
  refine IsSeqClosed.isClosed fun f g hf hg => ?_
  exact continuous_iff_continuousAt.2 fun a =>
    (Continuous.uniform_limit S Y (fun n => f n) g (tendsto_iff_uniform.1 hg)).1 a
      fun n => (hf n).continuousAt

/-- Step 3. A closed subset of a complete space is complete. -/
theorem continuous_complete [CompleteSpace Y] [MetricSpace S] :
    IsComplete {f : B S Y | Continuous f} := continuous_closed.isComplete

end Metric

section Vectors

variable {𝕜 S Y : Type*} [RCLike 𝕜] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Step 4. If the numbers `‖f(s)‖` are bounded, so are the distances of the values. -/
theorem isBdd_of_norm {f : S → Y} {C : ℝ} (h : ∀ s, ‖f s‖ ≤ C) : IsBdd f :=
  ⟨C + C, fun s t => (dist_le_norm_add_norm _ _).trans (add_le_add (h s) (h t))⟩

/-- Step 4. For vectors as values, bounded means that the numbers `‖f(s)‖` are bounded. -/
theorem isBdd_iff [Nonempty S] {f : S → Y} : IsBdd f ↔ ∃ C, ∀ s, ‖f s‖ ≤ C := by
  refine ⟨fun ⟨C, hC⟩ => ?_, fun ⟨C, hC⟩ => isBdd_of_norm hC⟩
  obtain ⟨t⟩ := ‹Nonempty S›
  refine ⟨C + ‖f t‖, fun s => ?_⟩
  have h1 := hC s t
  have h2 := norm_add_le (f s - f t) (f t)
  rw [sub_add_cancel] at h2
  rw [dist_eq_norm] at h1
  linarith

variable [Nonempty S]

/-- Step 4. Sums of bounded maps are bounded. -/
theorem isBdd_add {f g : S → Y} (hf : IsBdd f) (hg : IsBdd g) : IsBdd (f + g) := by
  obtain ⟨C, hC⟩ := isBdd_iff.1 hf
  obtain ⟨C', hC'⟩ := isBdd_iff.1 hg
  exact isBdd_of_norm fun s => (norm_add_le (f s) (g s)).trans (add_le_add (hC s) (hC' s))

/-- Step 4. Multiples of bounded maps are bounded. -/
theorem isBdd_smul (t : 𝕜) {f : S → Y} (hf : IsBdd f) : IsBdd (t • f) := by
  obtain ⟨C, hC⟩ := isBdd_iff.1 hf
  refine isBdd_of_norm (C := ‖t‖ * C) fun s => ?_
  rw [Pi.smul_apply, norm_smul]
  exact mul_le_mul_of_nonneg_left (hC s) (norm_nonneg t)

theorem isBdd_neg {f : S → Y} (hf : IsBdd f) : IsBdd (-f) := by
  obtain ⟨C, hC⟩ := isBdd_iff.1 hf
  exact isBdd_of_norm fun s => (norm_neg (f s)).trans_le (hC s)

variable (S Y) in
/-- The bounded maps form a group under the addition of values. -/
def boundedMaps : AddSubgroup (S → Y) where
  carrier := {f | IsBdd f}
  zero_mem' := isBdd_of_norm (C := 0) fun s => by simp
  add_mem' := isBdd_add
  neg_mem' := isBdd_neg

/-- The addition of values on `B(S,Y)`. -/
instance group : AddCommGroup (B S Y) := inferInstanceAs (AddCommGroup (boundedMaps S Y))

/-- The scaling of values on `B(S,Y)`. -/
instance scaling : SMul 𝕜 (B S Y) := ⟨fun t f => ⟨t • f.1, isBdd_smul t f.2⟩⟩

theorem add_apply (f g : B S Y) (s : S) : (f + g) s = f s + g s := rfl

theorem sub_apply (f g : B S Y) (s : S) : (f - g) s = f s - g s := rfl

theorem zero_apply (s : S) : (0 : B S Y) s = 0 := rfl

theorem smul_apply (t : 𝕜) (f : B S Y) (s : S) : (t • f) s = t • f s := rfl

/-- `B(S,Y)` is a vector space: the laws hold at each `s`. -/
instance vectorSpace : Module 𝕜 (B S Y) where
  one_smul f := B.ext fun s => one_smul 𝕜 (f s)
  mul_smul t u f := B.ext fun s => mul_smul t u (f s)
  smul_zero t := B.ext fun _ => smul_zero t
  smul_add t f g := B.ext fun s => smul_add t (f s) (g s)
  add_smul t u f := B.ext fun s => add_smul t u (f s)
  zero_smul f := B.ext fun s => zero_smul 𝕜 (f s)

/-- Step 4. The number `sup ‖f(s)‖`. -/
noncomputable def supNorm (f : B S Y) : ℝ := ⨆ s, ‖f s‖

theorem norm_le_sup (f : B S Y) (s : S) : ‖f s‖ ≤ supNorm f := by
  obtain ⟨C, hC⟩ := isBdd_iff.1 f.2
  exact le_ciSup (f := fun s => ‖f s‖) ⟨C, by rintro _ ⟨s, rfl⟩; exact hC s⟩ s

/-- Step 4, the first law of a norm. -/
theorem supNorm_zero (f : B S Y) (h : supNorm f = 0) : f = 0 :=
  B.ext fun s => norm_le_zero_iff.1 ((norm_le_sup f s).trans_eq h)

/-- Step 4, the second law of a norm. -/
theorem supNorm_smul (t : 𝕜) (f : B S Y) : supNorm (t • f) = ‖t‖ * supNorm f := by
  have le : ∀ (u : 𝕜) (g : B S Y), supNorm (u • g) ≤ ‖u‖ * supNorm g := fun u g =>
    ciSup_le fun s => by
      rw [smul_apply, norm_smul]
      exact mul_le_mul_of_nonneg_left (norm_le_sup g s) (norm_nonneg u)
  refine (le t f).antisymm ?_
  rcases eq_or_ne t 0 with rfl | ht
  · rw [norm_zero, zero_mul]
    exact (norm_nonneg _).trans (norm_le_sup ((0 : 𝕜) • f) (Classical.arbitrary S))
  · have h := le t⁻¹ (t • f)
    rw [inv_smul_smul₀ ht, norm_inv] at h
    rwa [← le_inv_mul_iff₀ (norm_pos_iff.2 ht)]

/-- Step 4, the third law of a norm. -/
theorem supNorm_add (f g : B S Y) : supNorm (f + g) ≤ supNorm f + supNorm g :=
  ciSup_le fun s =>
    (norm_add_le (f s) (g s)).trans (add_le_add (norm_le_sup f s) (norm_le_sup g s))

/-- Step 4. `d(f,g) = ‖f - g‖`. -/
theorem dist_eq_supNorm (f g : B S Y) : dist f g = supNorm (f - g) := by
  simp only [dist_def, supNorm, sub_apply, dist_eq_norm]

/-- Step 4. The distance of (a) is the distance of the norm, so the two structures agree. -/
noncomputable instance normed : NormedAddCommGroup (B S Y) where
  toMetricSpace := metric
  toAddCommGroup := group
  norm := supNorm
  dist_eq f g := by
    rw [dist_comm, dist_eq_supNorm, sub_eq_add_neg, add_comm]

/-- Step 4. `B(S,Y)` is a normed space over `𝕜`. -/
noncomputable instance normedSpace : NormedSpace 𝕜 (B S Y) where
  toModule := vectorSpace
  norm_smul_le t f := (supNorm_smul t f).le

variable (𝕜 S Y) in
/-- Step 4. The bounded continuous maps form a subspace, since sums and multiples of continuous
maps are continuous. -/
def continuousMaps [MetricSpace S] : Submodule 𝕜 (B S Y) where
  carrier := {f | Continuous f}
  zero_mem' := continuous_const (y := (0 : Y))
  add_mem' {f g} hf hg := Continuous.add (f := f) (g := g) hf hg
  smul_mem' t f hf := Continuous.const_smul (g := f) hf t

end Vectors

/-- `ana.exchange.bounded-functions.proof`: parts (a), (b) and (c) of
`ana.exchange.bounded-functions`. In (c) the norm and the vector space are the instances `normed`
and `normedSpace` on the metric space of (a), described here by their values. -/
theorem bounded_functions (S : Type*) [Nonempty S] :
    (∀ (Y : Type*) [MetricSpace Y] [CompleteSpace Y],
      (∀ f g : B S Y, BddAbove (Set.range fun s => dist (f s) (g s)) ∧
        dist f g = ⨆ s, dist (f s) (g s)) ∧
      CompleteSpace (B S Y) ∧
      (∀ (f : ℕ → B S Y) (g : B S Y), Tendsto f atTop (𝓝 g) ↔
        ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ s, dist (f n s) (g s) < ε) ∧
      (∀ [MetricSpace S], IsClosed {f : B S Y | Continuous f} ∧
        IsComplete {f : B S Y | Continuous f})) ∧
    (∀ (𝕜 Y : Type*) [RCLike 𝕜] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y],
      (∀ (f g : B S Y) (s : S), (f + g) s = f s + g s) ∧
      (∀ (t : 𝕜) (f : B S Y) (s : S), (t • f) s = t • f s) ∧
      (∀ f : B S Y, ‖f‖ = ⨆ s, ‖f s‖) ∧
      (∀ f : B S Y, ‖f‖ = 0 → f = 0) ∧
      (∀ (t : 𝕜) (f : B S Y), ‖t • f‖ = ‖t‖ * ‖f‖) ∧
      (∀ f g : B S Y, ‖f + g‖ ≤ ‖f‖ + ‖g‖) ∧
      (∀ f g : B S Y, dist f g = ‖f - g‖ ∧ dist f g = ⨆ s, dist (f s) (g s)) ∧
      CompleteSpace (B S Y) ∧
      (∀ [MetricSpace S], ∃ C : Submodule 𝕜 (B S Y), (∀ f, f ∈ C ↔ Continuous f) ∧
        IsClosed (C : Set (B S Y)) ∧ CompleteSpace C)) := by
  refine ⟨fun Y _ _ => ⟨fun f g => ⟨finite f g, rfl⟩, complete, fun f g => tendsto_iff_uniform,
    ⟨continuous_closed, continuous_complete⟩⟩, fun 𝕜 Y _ _ _ _ => ⟨add_apply, smul_apply,
    fun _ => rfl, supNorm_zero, supNorm_smul, supNorm_add, fun f g => ⟨dist_eq_supNorm f g, rfl⟩,
    complete, ⟨continuousMaps 𝕜 S Y, fun _ => Iff.rfl, continuous_closed,
      continuous_complete.completeSpace_coe⟩⟩⟩

end Arche.Lessons.First.W5Exchange.Bounded
