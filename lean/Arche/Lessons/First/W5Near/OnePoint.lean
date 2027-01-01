import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# The positive integers with the distance `|1/m - 1/n|`

The convergent sequences, the Cauchy sequences, a completion with one new point, and the
functions that extend to it.
-/

open Set Filter Topology

namespace Arche.Lessons.First.W5Near.OnePoint

/-- The set `{1, 2, 3, …}`. -/
def X : Type := {m : ℕ // 1 ≤ m}

/-- The reciprocal `1/m`. -/
noncomputable def rec (m : X) : ℝ := 1 / (m.1 : ℝ)

theorem pos (m : X) : (0 : ℝ) < m.1 := by exact_mod_cast m.2

theorem rec_pos (m : X) : 0 < rec m := one_div_pos.mpr (pos m)

theorem rec_injective : Function.Injective rec := fun m n h => by
  have : (m.1 : ℝ) = n.1 := by simpa [rec] using h
  exact Subtype.ext (by exact_mod_cast this)

/-- The distance of the problem. -/
noncomputable instance : MetricSpace X := MetricSpace.induced rec rec_injective inferInstance

theorem dist_def (m n : X) : dist m n = |1 / (m.1 : ℝ) - 1 / (n.1 : ℝ)| := rfl

theorem dist_rec (m n : X) : dist (rec m) (rec n) = dist m n := rfl

/-! ## Part (a) -/

/-- The gap at `m`. -/
noncomputable def gap (m : X) : ℝ := 1 / ((m.1 : ℝ) * (m.1 + 1))

theorem gap_pos (m : X) : 0 < gap m := by have := pos m; unfold gap; positivity

theorem gap_eq (m : X) : gap m = 1 / (m.1 : ℝ) - 1 / ((m.1 : ℝ) + 1) := by
  have := pos m
  unfold gap
  field_simp
  ring

/-- Two different points `m` and `n` have at least the distance `1/(m(m+1))`. -/
theorem gap_le {m n : X} (h : n ≠ m) : gap m ≤ dist m n := by
  have hm := pos m
  have hn := pos n
  rw [dist_def]
  rcases lt_or_gt_of_ne (fun e => h (Subtype.ext e) : n.1 ≠ m.1) with h | h
  · -- `n ≤ m - 1`
    have h1 : (n.1 : ℝ) + 1 ≤ m.1 := by exact_mod_cast h
    have : gap m ≤ 1 / (n.1 : ℝ) - 1 / (m.1 : ℝ) := by
      have e : 1 / (n.1 : ℝ) - 1 / (m.1 : ℝ) = (m.1 - n.1) / (n.1 * m.1) := by field_simp
      rw [e, gap, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hm hn, mul_pos hm hm]
    rw [abs_sub_comm]
    exact this.trans (le_abs_self _)
  · -- `n ≥ m + 1`
    have h1 : (m.1 : ℝ) + 1 ≤ n.1 := by exact_mod_cast h
    have := one_div_le_one_div_of_le (by positivity) h1
    rw [gap_eq]
    exact le_trans (by linarith) (le_abs_self _)

theorem tendsto_iff (x : ℕ → X) (m : X) : Tendsto x atTop (𝓝 m) ↔ ∀ᶠ n in atTop, x n = m := by
  constructor
  · intro h
    filter_upwards [Metric.tendsto_nhds.mp h _ (gap_pos m)] with n hn
    by_contra hne
    rw [dist_comm] at hn
    exact absurd (gap_le hne) (not_le.mpr hn)
  · intro h
    exact tendsto_const_nhds.congr' (h.mono fun n hn => hn.symm)

/-! ## Part (b) -/

theorem rec_lt {M : ℕ} (hM : 1 ≤ M) {m : X} (h : M < m.1) : rec m < 1 / (M : ℝ) :=
  one_div_lt_one_div_of_lt (by exact_mod_cast hM) (by exact_mod_cast h)

/-- If `xₙ → ∞`, then `1/xₙ → 0`. -/
theorem rec_tendsto {x : ℕ → X} (h : ∀ M : ℕ, ∀ᶠ n in atTop, M < (x n).1) :
    Tendsto (fun n => rec (x n)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt he
  filter_upwards [h (M + 1)] with n hn
  have := rec_lt (Nat.le_add_left 1 M) hn
  rw [Real.dist_eq, sub_zero, abs_of_pos (rec_pos _)]
  push_cast at this
  linarith

theorem cauchy_iff (x : ℕ → X) : (CauchySeq x ∧ ¬∃ m, Tendsto x atTop (𝓝 m)) ↔
    ∀ M : ℕ, ∀ᶠ n in atTop, M < (x n).1 := by
  constructor
  · rintro ⟨hc, hl⟩
    by_contra hx
    push Not at hx
    obtain ⟨M, hM⟩ := hx
    -- One of the finitely many values up to `M` is taken infinitely often.
    have : ∃ m : X, ∃ᶠ n in atTop, x n = m := by
      by_contra hno
      push Not at hno
      have fin : {m : X | m.1 ≤ M}.Finite :=
        (Set.finite_Iic M).preimage Subtype.val_injective.injOn
      have all := (Filter.eventually_all_finite fin).mpr fun m _ => hno m
      obtain ⟨n, hn, hn'⟩ := (hM.and_eventually all).exists
      exact hn' (x n) hn rfl
    obtain ⟨m, hm⟩ := this
    -- So a subsequence converges to `m`, and the whole sequence does.
    obtain ⟨φ, hφ, hφm⟩ := extraction_of_frequently_atTop hm
    refine hl ⟨m, tendsto_nhds_of_cauchySeq_of_subseq hc hφ.tendsto_atTop ?_⟩
    exact (tendsto_iff _ m).mpr (Eventually.of_forall hφm)
  · intro h
    constructor
    · have := (rec_tendsto h).cauchySeq
      rw [Metric.cauchySeq_iff] at this ⊢
      exact this
    · rintro ⟨m, hm⟩
      obtain ⟨n, h1, h2⟩ := (((tendsto_iff x m).mp hm).and (h m.1)).exists
      rw [h1] at h2
      exact lt_irrefl _ h2

/-! ## Part (c) -/

/-- The set `{0} ∪ {1, 1/2, 1/3, …}` with the distance of `ℝ`. -/
noncomputable def Y : Set ℝ := {0} ∪ range fun m : X => 1 / (m.1 : ℝ)

/-- The map `m ↦ 1/m`. -/
noncomputable def i (m : X) : Y := ⟨1 / (m.1 : ℝ), Or.inr ⟨m, rfl⟩⟩

/-- The new point. -/
noncomputable def zero : Y := ⟨0, Or.inl rfl⟩

theorem i_val (m : X) : (i m : ℝ) = rec m := rfl

theorem i_isometry : Isometry i := Isometry.of_dist_eq fun _ _ => rfl

theorem i_ne_zero (m : X) : i m ≠ zero := fun h => (rec_pos m).ne' (congrArg Subtype.val h)

theorem cases (y : Y) : y = zero ∨ ∃ m, y = i m := by
  obtain ⟨y, rfl | ⟨m, rfl⟩⟩ := y
  · exact Or.inl rfl
  · exact Or.inr ⟨m, rfl⟩

/-- Between `1/(m+1)` and `1/m` there is no point of `Y`. -/
theorem no_point {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (h1 : 1 / ((m : ℝ) + 1) < y) (h2 : y < 1 / (m : ℝ)) :
    y ∉ Y := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rintro (h | ⟨k, rfl⟩)
  · rw [mem_singleton_iff.mp h] at h1
    exact absurd h1 (not_lt.mpr (by positivity))
  · have a : (m : ℝ) < k.1 := (one_div_lt_one_div (pos k) hm').mp h2
    have b : (k.1 : ℝ) < m + 1 := (one_div_lt_one_div (by positivity) (pos k)).mp h1
    have a' : m < k.1 := by exact_mod_cast a
    have b' : k.1 < m + 1 := by exact_mod_cast b
    omega

theorem Y_closed : IsClosed Y := by
  refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun y hy => ?_)
  rcases lt_trichotomy y 0 with h | h | h
  · filter_upwards [Iio_mem_nhds h]
    rintro z hz (h' | ⟨m, rfl⟩)
    · exact (ne_of_lt hz) h'
    · exact absurd (rec_pos m) (not_lt.mpr (le_of_lt hz))
  · exact absurd (Or.inl h) hy
  rcases lt_or_ge 1 y with h1 | h1
  · filter_upwards [Ioi_mem_nhds h1]
    rintro z hz (h' | ⟨m, rfl⟩)
    · rw [mem_singleton_iff.mp h'] at hz
      exact absurd (mem_Ioi.mp hz) (not_lt.mpr zero_le_one)
    · have hm : (1 : ℝ) ≤ m.1 := by exact_mod_cast m.2
      exact absurd hz (not_lt.mpr ((div_le_one (pos m)).mpr hm))
  · -- `m` is the integral part of `1/y`.
    have hm : 1 ≤ ⌊1 / y⌋₊ := Nat.le_floor (by rw [Nat.cast_one]; exact (one_le_div h).mpr h1)
    have hm' : (0 : ℝ) < ⌊1 / y⌋₊ := by exact_mod_cast hm
    have up : y ≤ 1 / (⌊1 / y⌋₊ : ℝ) :=
      (le_one_div h hm').mpr (Nat.floor_le (by positivity))
    have low : 1 / ((⌊1 / y⌋₊ : ℝ) + 1) < y :=
      (one_div_lt (by positivity) h).mpr (Nat.lt_floor_add_one _)
    have up' : y < 1 / (⌊1 / y⌋₊ : ℝ) :=
      lt_of_le_of_ne up fun e => hy (Or.inr ⟨⟨_, hm⟩, e.symm⟩)
    filter_upwards [Ioo_mem_nhds low up'] with z hz
    exact no_point hm hz.1 hz.2

/-- The sequence `1, 1/2, 1/3, …` converges to the new point. -/
theorem i_tendsto : Tendsto (fun n : ℕ => i ⟨n + 1, Nat.le_add_left 1 n⟩) atTop (𝓝 zero) := by
  refine tendsto_subtype_rng.mpr ?_
  exact rec_tendsto fun M => (eventually_ge_atTop M).mono fun n hn => Nat.lt_succ_of_le hn

theorem i_dense : DenseRange i := by
  intro y
  rcases cases y with rfl | ⟨m, rfl⟩
  · exact mem_closure_of_tendsto i_tendsto (Eventually.of_forall fun n => ⟨_, rfl⟩)
  · exact subset_closure ⟨m, rfl⟩

/-! ## Part (d) -/

/-- The numbers `f(m)` have the limit `c` for `m → ∞`. -/
def HasLimit (f : X → ℝ) (c : ℝ) : Prop := ∀ ε > 0, ∃ M : ℕ, ∀ m : X, M ≤ m.1 → |f m - c| < ε

theorem limit_of_extension {f : X → ℝ} {F : Y → ℝ} (cF : Continuous F) (e : ∀ m, F (i m) = f m) :
    HasLimit f (F zero) := by
  intro ε he
  have lim := (cF.tendsto zero).comp i_tendsto
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp lim ε he
  refine ⟨M + 1, fun m hm => ?_⟩
  have := hM (m.1 - 1) (by omega)
  have em : (⟨m.1 - 1 + 1, Nat.le_add_left 1 _⟩ : X) = m := Subtype.ext (Nat.sub_add_cancel m.2)
  rwa [Function.comp_apply, em, e, Real.dist_eq] at this

theorem extension_of_limit {f : X → ℝ} {c : ℝ} (hf : HasLimit f c) {F : Y → ℝ}
    (F0 : F zero = c) (e : ∀ m, F (i m) = f m) : Continuous F := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  rcases cases y with rfl | ⟨m, rfl⟩
  · -- At `0`: the points `y` with `|y| < 1/(M+1)` are `0` or `1/m` with `m > M+1`.
    refine Metric.continuousAt_iff.mpr fun ε he => ?_
    obtain ⟨M, hM⟩ := hf ε he
    have hp : (0 : ℝ) < 1 / ((M : ℝ) + 1) := by positivity
    refine ⟨1 / ((M : ℝ) + 1), hp, fun {y} hy => ?_⟩
    rcases cases y with rfl | ⟨m, rfl⟩
    · rwa [dist_self]
    · rw [F0, e, Real.dist_eq]
      apply hM
      have h1 : rec m < 1 / ((M : ℝ) + 1) := by
        have : dist (i m) zero = |rec m - 0| := rfl
        rwa [this, sub_zero, abs_of_pos (rec_pos m)] at hy
      have h2 : (M : ℝ) + 1 < m.1 := (one_div_lt_one_div (pos m) (by positivity)).mp h1
      have h3 : M + 1 < m.1 := by exact_mod_cast h2
      omega
  · -- At `1/m`: a sequence in `Y` with this limit is constant from some index on.
    refine tendsto_nhds_iff_seq_tendsto.mpr fun s hs => ?_
    have const : ∀ᶠ n in atTop, s n = i m := by
      filter_upwards [Metric.tendsto_nhds.mp hs _ (gap_pos m)] with n hn
      rcases cases (s n) with h | ⟨k, h⟩
      · -- The distance of `0` and `1/m` is larger than the gap at `m`.
        exfalso
        rw [h, dist_comm] at hn
        have h1 : dist (i m) zero = |rec m - 0| := rfl
        rw [h1, sub_zero, abs_of_pos (rec_pos m), gap_eq] at hn
        have h2 : (0 : ℝ) < 1 / ((m.1 : ℝ) + 1) := by have := pos m; positivity
        have h3 : rec m = 1 / (m.1 : ℝ) := rfl
        linarith
      · rw [h, dist_comm, i_isometry.dist_eq] at hn
        by_contra hne
        exact absurd (gap_le fun e => hne (by rw [h, e])) (not_le.mpr hn)
    exact tendsto_const_nhds.congr' (const.mono fun n hn => by rw [Function.comp_apply, hn])

/-- Certifies `x.ana.near.one-point.solution`, parts (a) to (d). -/
theorem onePoint :
    (∀ m n : X, dist m n = |1 / (m.1 : ℝ) - 1 / (n.1 : ℝ)|) ∧
    -- (a)
    (∀ (x : ℕ → X) (m : X), Tendsto x atTop (𝓝 m) ↔ ∀ᶠ n in atTop, x n = m) ∧
    -- (b)
    (∀ x : ℕ → X, (CauchySeq x ∧ ¬∃ m, Tendsto x atTop (𝓝 m)) ↔
      ∀ M : ℕ, ∀ᶠ n in atTop, M < (x n).1) ∧
    -- (c)
    (CompleteSpace Y ∧ Isometry i ∧ DenseRange i ∧ (range i)ᶜ = {zero}) ∧
    -- (d)
    ∀ f : X → ℝ, (∃ F : Y → ℝ, Continuous F ∧ ∀ m, F (i m) = f m) ↔ ∃ c, HasLimit f c := by
  refine ⟨dist_def, tendsto_iff, cauchy_iff,
    ⟨Y_closed.completeSpace_coe, i_isometry, i_dense, ?_⟩, fun f => ⟨?_, ?_⟩⟩
  · ext y
    constructor
    · intro hy
      exact (cases y).resolve_right fun ⟨m, h⟩ => hy ⟨m, h.symm⟩
    · rintro rfl ⟨m, h⟩
      exact i_ne_zero m h
  · rintro ⟨F, cF, e⟩
    exact ⟨F zero, limit_of_extension cF e⟩
  · rintro ⟨c, hc⟩
    have h (y : Y) : ∃ r : ℝ, (y = zero → r = c) ∧ ∀ m, y = i m → r = f m := by
      rcases cases y with rfl | ⟨m, rfl⟩
      · exact ⟨c, fun _ => rfl, fun m h => absurd h.symm (i_ne_zero m)⟩
      · exact ⟨f m, fun h => absurd h (i_ne_zero m), fun k h => by rw [i_isometry.injective h]⟩
    choose F F0 e using h
    exact ⟨F, extension_of_limit hc (F0 _ rfl) fun m => e _ m rfl, fun m => e _ m rfl⟩

end Arche.Lessons.First.W5Near.OnePoint
