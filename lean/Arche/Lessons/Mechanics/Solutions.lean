import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic

/-!
Solutions of `y' = f(y)` on an interval `[0, T]` for a continuously differentiable `f` on an open
set `U`: solutions that start near a given one exist on the whole interval and stay near it.
This is the first step in the proof of geo.mechanics.flow-derivative.
-/

open Set Metric Filter Topology
open scoped NNReal

namespace Arche.Lessons.Mechanics.Solutions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `y` solves `y' = f(y)` on `[0, T]` and stays in `U`. -/
def Sol (f : E → E) (U : Set E) (T : ℝ) (y : ℝ → E) : Prop :=
  ∀ s ∈ Icc 0 T, y s ∈ U ∧ HasDerivWithinAt y (f (y s)) (Icc 0 T) s

variable {f : E → E} {U K : Set E} {T τ ε ρ B : ℝ} {L : ℝ≥0} {y z w : ℝ → E}

lemma Sol.continuousOn (h : Sol f U T y) : ContinuousOn y (Icc 0 T) :=
  fun s hs => (h s hs).2.continuousWithinAt

lemma Sol.mono (h : Sol f U T y) (hτ : τ ≤ T) : Sol f U τ y := fun s hs =>
  have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans hτ⟩
  ⟨(h s hs').1, (h s hs').2.mono (Icc_subset_Icc le_rfl hτ)⟩

lemma right_deriv {g : ℝ → E} {g' : E} {s : ℝ} (hs : s ∈ Ico 0 T)
    (h : HasDerivWithinAt g g' (Icc 0 T) s) : HasDerivWithinAt g g' (Ici s) s :=
  h.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)

/-- Two solutions, the second one starting where the first one ends, form one solution. -/
lemma glue (h0 : 0 ≤ τ) (hε : 0 ≤ ε) (hz : Sol f U τ z) (hw : Sol f U ε w) (e : w 0 = z τ) :
    ∃ v, v 0 = z 0 ∧ Sol f U (τ + ε) v := by
  let v : ℝ → E := fun s => if s ≤ τ then z s else w (s - τ)
  have vl : ∀ s ≤ τ, v s = z s := fun s hs => ite_eq_left hs
  have vr : ∀ s, τ ≤ s → v s = w (s - τ) := by
    intro s hs
    rcases hs.eq_or_lt with rfl | hs
    · rw [vl _ le_rfl, sub_self, e]
    · exact ite_eq_right (not_le.mpr hs)
  have dl : ∀ s ∈ Icc 0 τ, HasDerivWithinAt v (f (v s)) (Icc 0 τ) s := by
    intro s hs
    rw [vl s hs.2]
    exact (hz s hs).2.congr (fun r hr => vl r hr.2) (vl s hs.2)
  have dr : ∀ s ∈ Icc τ (τ + ε), HasDerivWithinAt v (f (v s)) (Icc τ (τ + ε)) s := by
    intro s hs
    have hs' : s - τ ∈ Icc 0 ε := ⟨sub_nonneg.mpr hs.1, by linarith [hs.2]⟩
    rw [vr s hs.1]
    have shift : HasDerivWithinAt (fun r => r - τ) 1 (Icc τ (τ + ε)) s :=
      ((hasDerivAt_id' s).sub_const τ).hasDerivWithinAt
    have h := HasDerivWithinAt.scomp (g₁ := w) (h := fun r => r - τ) s (hw _ hs').2 shift
      (fun r hr => ⟨sub_nonneg.mpr hr.1, by linarith [hr.2]⟩)
    rw [one_smul] at h
    exact h.congr (fun r hr => vr r hr.1) (vr s hs.1)
  have union : Icc 0 τ ∪ Icc τ (τ + ε) = Icc 0 (τ + ε) :=
    Icc_union_Icc_eq_Icc h0 (by linarith)
  refine ⟨v, vl 0 h0, fun s hs => ⟨?_, ?_⟩⟩
  · rcases le_total s τ with h | h
    · rw [vl s h]
      exact (hz s ⟨hs.1, h⟩).1
    · rw [vr s h]
      exact (hw _ ⟨sub_nonneg.mpr h, by linarith [hs.2]⟩).1
  · rw [← union]
    rcases lt_trichotomy s τ with h | rfl | h
    · refine (dl s ⟨hs.1, h.le⟩).mono_of_mem_nhdsWithin ?_
      rw [union]
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with r hr hr'
      exact ⟨hr.1, le_of_lt hr'⟩
    · exact (dl s ⟨h0, le_rfl⟩).union (dr s ⟨le_rfl, by linarith⟩)
    · refine (dr s ⟨h.le, hs.2⟩).mono_of_mem_nhdsWithin ?_
      rw [union]
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with r hr hr'
      exact ⟨le_of_lt hr', hr.2⟩

/-- A compact set `K ⊆ U` that contains the balls of radius `ρ` about the points of the
solution `y`, with bounds for `f` and its derivative on `K`. -/
structure Tube (f : E → E) (U : Set E) (T : ℝ) (y : ℝ → E) (K : Set E) (ρ : ℝ) (L : ℝ≥0)
    (B : ℝ) : Prop where
  pos : 0 < ρ
  compact : IsCompact K
  sub : K ⊆ U
  ball : ∀ s ∈ Icc 0 T, closedBall (y s) ρ ⊆ K
  deriv_le : ∀ x ∈ K, ‖fderiv ℝ f x‖ ≤ L
  value_le : ∀ x ∈ K, ‖f x‖ ≤ B

lemma exists_tube [FiniteDimensional ℝ E] (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (hy : Sol f U T y) : ∃ K ρ L B, Tube f U T y K ρ L B := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have cy : IsCompact (y '' Icc 0 T) := isCompact_Icc.image_of_continuousOn hy.continuousOn
  have sub : y '' Icc 0 T ⊆ U := by
    rintro _ ⟨s, hs, rfl⟩
    exact (hy s hs).1
  obtain ⟨ρ, hρ, hK⟩ := cy.exists_cthickening_subset_open hU sub
  have cK := cy.cthickening (r := ρ)
  obtain ⟨M, hM⟩ := cK.exists_bound_of_continuousOn
    ((hf.continuousOn_fderiv_of_isOpen hU le_rfl).mono hK)
  obtain ⟨B, hB⟩ := cK.exists_bound_of_continuousOn (hf.continuousOn.mono hK)
  refine ⟨_, ρ, M.toNNReal, B, hρ, cK, hK, fun s hs => ?_, fun x hx => ?_, hB⟩
  · exact closedBall_subset_cthickening (mem_image_of_mem y hs) ρ
  · exact (hM x hx).trans (Real.le_coe_toNNReal M)

lemma Tube.lipschitz (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (h : Tube f U T y K ρ L B)
    {C : Set E} (hC : C ⊆ K) (cC : Convex ℝ C) : LipschitzOnWith L f C :=
  cC.lipschitzOnWith_of_nnNorm_fderiv_le
    (fun _ hx => (hf.differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds (h.sub (hC hx)))) (fun _ hx => h.deriv_le _ (hC hx))

/-- Step 1, the bound: as long as the solution `z` exists, it satisfies
`|z(t) - y(t)| ≤ |z(0) - y(0)| e^{Λt}`. -/
lemma Tube.bound (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (h : Tube f U T y K ρ L B)
    (hy : Sol f U T y) (hτ : τ ≤ T) (hz : Sol f U τ z)
    (small : ‖z 0 - y 0‖ * Real.exp (L * T) < ρ) :
    ∀ t ∈ Icc 0 τ, ‖z t - y t‖ ≤ ‖z 0 - y 0‖ * Real.exp (L * t) := by
  have cz := hz.continuousOn
  have cy := (hy.mono hτ).continuousOn
  -- Gronwall's inequality as long as the distance is at most `ρ`
  have gron : ∀ r ≤ τ, (∀ t ∈ Ico 0 r, ‖z t - y t‖ ≤ ρ) →
      ∀ t ∈ Icc 0 r, ‖z t - y t‖ ≤ ‖z 0 - y 0‖ * Real.exp (L * t) := by
    intro r hr near t ht
    have sub : Icc 0 r ⊆ Icc 0 τ := Icc_subset_Icc le_rfl hr
    have g := dist_le_of_trajectories_ODE_of_mem (v := fun _ => f)
      (s := fun s => closedBall (y s) ρ) (K := L) (f := z) (g := y) (a := 0) (b := r)
      (δ := ‖z 0 - y 0‖)
      (fun s hs => h.lipschitz hU hf (h.ball s ⟨hs.1, hs.2.le.trans (hr.trans hτ)⟩)
        (convex_closedBall _ _))
      (cz.mono sub)
      (fun s hs => right_deriv (T := τ) ⟨hs.1, hs.2.trans_le hr⟩ (hz s ⟨hs.1, hs.2.le.trans hr⟩).2)
      (fun s hs => by rw [mem_closedBall, dist_eq_norm]; exact near s hs)
      (cy.mono sub)
      (fun s hs => right_deriv (T := T) ⟨hs.1, hs.2.trans_le (hr.trans hτ)⟩
        (hy s ⟨hs.1, hs.2.le.trans (hr.trans hτ)⟩).2)
      (fun s _ => mem_closedBall_self h.pos.le) (dist_eq_norm _ _).le t ht
    rwa [sub_zero, dist_eq_norm] at g
  -- so the distance stays smaller than `ρ`
  have stays : ∀ t ∈ Icc 0 τ, ‖z t - y t‖ < ρ := by
    by_contra! far
    have cS : IsCompact (Icc 0 τ ∩ {t | ρ ≤ ‖z t - y t‖}) := by
      refine isCompact_Icc.of_isClosed_subset ?_ inter_subset_left
      exact (cz.sub cy).norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    obtain ⟨r, ⟨hr, far'⟩, first⟩ := cS.exists_isLeast far
    have near : ∀ t ∈ Ico 0 r, ‖z t - y t‖ ≤ ρ := fun t ht => by
      by_contra! c
      exact absurd (first ⟨⟨ht.1, ht.2.le.trans hr.2⟩, c.le⟩) (not_le.mpr ht.2)
    have b := gron r hr.2 near r ⟨hr.1, le_rfl⟩
    have : ‖z 0 - y 0‖ * Real.exp (L * r) ≤ ‖z 0 - y 0‖ * Real.exp (L * T) := by
      gcongr
      exact hr.2.trans hτ
    exact absurd (far'.trans (b.trans this)) (not_le.mpr small)
  exact gron τ le_rfl fun t ht => (stays t ⟨ht.1, ht.2.le⟩).le

/-- The theorem of Picard and Lindelöf in a ball inside `K`: the length of the interval
depends only on the radius and on the bound for `f`. -/
lemma Tube.start [CompleteSpace E] (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (h : Tube f U T y K ρ L B) {p : E} {r : ℝ} (hr : 0 < r) (hp : closedBall p r ⊆ K)
    (hε : 0 ≤ ε) (hB : |B| * ε ≤ r) : ∃ w, w 0 = p ∧ Sol f U ε w := by
  have pl : IsPicardLindelof (fun _ => f) (⟨0, le_rfl, hε⟩ : Icc 0 ε) p r.toNNReal 0
      |B|.toNNReal L := by
    apply IsPicardLindelof.of_time_independent
    · intro x hx
      rw [Real.coe_toNNReal _ hr.le] at hx
      rw [Real.coe_toNNReal _ (abs_nonneg B)]
      exact (h.value_le x (hp hx)).trans (le_abs_self B)
    · rw [Real.coe_toNNReal _ hr.le]
      exact h.lipschitz hU hf hp (convex_closedBall _ _)
    · rw [Real.coe_toNNReal _ (abs_nonneg B), Real.coe_toNNReal _ hr.le]
      simpa [hε] using hB
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next pl (mem_closedBall_self le_rfl)
  have start : α.compProj 0 = p := by
    have := ODE.FunSpace.next_apply₀ pl (mem_closedBall_self le_rfl) α
    rw [hα] at this
    exact (ODE.FunSpace.compProj_val (t := ⟨0, le_rfl, hε⟩)).trans this
  have ball : ∀ s, α.compProj s ∈ closedBall p r := fun s => by
    have := α.compProj_mem_closedBall pl.mul_max_le (t := s)
    rwa [Real.coe_toNNReal _ hr.le] at this
  refine ⟨α.compProj, start, fun s hs => ⟨h.sub (hp (ball s)), ?_⟩⟩
  refine (ODE.hasDerivWithinAt_picard_Icc (t₀ := 0) ⟨le_rfl, hε⟩ pl.continuousOn_uncurry
    α.continuous_compProj.continuousOn (fun s _ => α.compProj_mem_closedBall pl.mul_max_le)
    p hs).congr_of_mem ?_ hs
  intro s hs
  nth_rw 1 [← hα]
  rw [ODE.FunSpace.compProj_of_mem hs, ODE.FunSpace.next_apply]

/-- Step 1, existence: if `|x - y(0)| e^{ΛT} < ρ`, the solution from `x` exists on `[0, T]`. -/
lemma Tube.exists_sol [CompleteSpace E] (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (h : Tube f U T y K ρ L B) (hT : 0 ≤ T) (hy : Sol f U T y) {x : E}
    (small : ‖x - y 0‖ * Real.exp (L * T) < ρ) : ∃ z, z 0 = x ∧ Sol f U T z := by
  let r := ρ - ‖x - y 0‖ * Real.exp (L * T)
  have hr : 0 < r := sub_pos.mpr small
  let ε := r / (|B| + 1)
  have hε : 0 < ε := by positivity
  have hB : |B| * ε ≤ r := by
    have : (|B| + 1) * ε = r := by simp only [ε]; field_simp
    nlinarith
  have hx : x ∈ U := by
    apply h.sub (h.ball 0 ⟨le_rfl, hT⟩ _)
    rw [mem_closedBall, dist_eq_norm]
    exact (le_mul_of_one_le_right (norm_nonneg _)
      (Real.one_le_exp (by positivity))).trans small.le
  -- continue the solution `n` times by the length `ε`
  have grow : ∀ n : ℕ, ∃ z, z 0 = x ∧ Sol f U (min (n * ε) T) z := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun _ => x, rfl, fun s hs => ⟨hx, ?_⟩⟩
      rw [Nat.cast_zero, zero_mul, min_eq_left hT] at hs ⊢
      obtain rfl : s = 0 := le_antisymm hs.2 hs.1
      rw [Icc_self]
      exact HasFDerivWithinAt.of_subsingleton subsingleton_singleton
    | succ n ih =>
      obtain ⟨z, z0, hz⟩ := ih
      let τ := min (n * ε) T
      have hτ0 : 0 ≤ τ := le_min (by positivity) hT
      have hτ : τ ∈ Icc 0 T := ⟨hτ0, min_le_right _ _⟩
      have near := h.bound hU hf hy hτ.2 hz (by rwa [z0]) τ ⟨hτ0, le_rfl⟩
      have near' : ‖z τ - y τ‖ ≤ ρ - r := by
        rw [z0] at near
        refine near.trans ?_
        rw [sub_sub_cancel]
        gcongr
        exact hτ.2
      have ball : closedBall (z τ) r ⊆ K := by
        refine (closedBall_subset_closedBall' ?_).trans (h.ball τ hτ)
        rw [dist_eq_norm]
        linarith
      obtain ⟨w, w0, hw⟩ := h.start hU hf hr ball hε.le hB
      obtain ⟨v, v0, hv⟩ := glue hτ0 hε.le hz hw w0
      refine ⟨v, v0.trans z0, hv.mono ?_⟩
      push_cast
      rw [add_mul, one_mul]
      simp only [τ]
      rcases le_total (n * ε) T with c | c
      · rw [min_eq_left c]
        exact min_le_left _ _
      · rw [min_eq_right c]
        exact (min_le_right _ _).trans (by linarith)
  obtain ⟨n, hn⟩ := exists_nat_ge (T / ε)
  obtain ⟨z, z0, hz⟩ := grow n
  rw [min_eq_right ((div_le_iff₀ hε).mp hn)] at hz
  exact ⟨z, z0, hz⟩

/-- Solutions with the same start are equal. -/
lemma unique [FiniteDimensional ℝ E] (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (hy : Sol f U T y) (hz : Sol f U T z) (e : z 0 = y 0) : ∀ t ∈ Icc 0 T, z t = y t := by
  obtain ⟨K, ρ, L, B, h⟩ := exists_tube hU hf hy
  intro t ht
  have := h.bound hU hf hy le_rfl hz (by simpa [e] using h.pos) t ht
  simpa [e, sub_eq_zero] using this

end Arche.Lessons.Mechanics.Solutions
