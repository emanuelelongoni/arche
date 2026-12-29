import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.TheHorizon

/-!
Certificates for the drills of `library/drills/dev.ana.near.completion.the-horizon.yaml`.

A completion of a metric space `X` is any complete metric space `Y` with a map `i : X → Y` that keeps
distances and has a dense image (`IsCompletion`). No particular construction is used: what is said about
"the" completion is proved for every one. A sequence that settles is a Cauchy sequence. Sequences are
numbered from `0`.
-/

open Filter Topology Set

/-- `i : X → Y` is a completion of `X`: `Y` is complete, `i` keeps all distances, and the image of `i`
is dense. -/
structure IsCompletion {X Y : Type*} [MetricSpace X] [MetricSpace Y] (i : X → Y) : Prop where
  complete : CompleteSpace Y
  isometry : Isometry i
  dense : DenseRange i

/-- Every metric space has a completion. -/
theorem exists_completion (X : Type*) [MetricSpace X] :
    IsCompletion ((↑) : X → UniformSpace.Completion X) :=
  ⟨inferInstance, UniformSpace.Completion.coe_isometry, UniformSpace.Completion.denseRange_coe⟩

section General

variable {X Y E : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace E]

/-- If `X` lies in a complete space `E`, by a map `j` that keeps distances, then every completion of `X`
is matched with the closure of `X` in `E`. -/
theorem IsCompletion.model {i : X → Y} (h : IsCompletion i) [CompleteSpace E] {j : X → E}
    (hj : Isometry j) : ∃ g : Y → E, Isometry g ∧ (∀ x, g (i x) = j x) ∧
      range g = closure (range j) := by
  have := h.complete
  have di := h.isometry.isUniformInducing.isDenseInducing h.dense
  have cg : Continuous (di.extend j) :=
    (uniformContinuous_uniformly_extend h.isometry.isUniformInducing h.dense
      hj.uniformContinuous).continuous
  have eg : ∀ x, di.extend j (i x) = j x := di.extend_eq hj.continuous
  have ig : Isometry (di.extend j) := by
    refine Isometry.of_dist_eq fun y z => ?_
    refine h.dense.induction_on₂ (p := fun y z => dist (di.extend j y) (di.extend j z) = dist y z)
      (isClosed_eq ((cg.comp continuous_fst).dist (cg.comp continuous_snd)) continuous_dist)
      (fun a b => ?_) y z
    rw [eg, eg, hj.dist_eq, h.isometry.dist_eq]
  refine ⟨_, ig, eg, subset_antisymm ?_ ?_⟩
  · rintro _ ⟨y, rfl⟩
    have := image_closure_subset_closure_image (s := range i) cg ⟨y, h.dense y, rfl⟩
    rwa [← range_comp, show di.extend j ∘ i = j from funext eg] at this
  · refine closure_minimal ?_ ig.isClosedEmbedding.isClosed_range
    rintro _ ⟨x, rfl⟩
    exact ⟨i x, eg x⟩

/-- Two sequences that settle give the same point of a completion exactly if the distance between their
`n`th terms goes to `0`. -/
theorem IsCompletion.same_iff {i : X → Y} (h : IsCompletion i) {u v : ℕ → X} (hu : CauchySeq u)
    (hv : CauchySeq v) :
    (∃ p, Tendsto (fun n => i (u n)) atTop (𝓝 p) ∧ Tendsto (fun n => i (v n)) atTop (𝓝 p)) ↔
      Tendsto (fun n => dist (u n) (v n)) atTop (𝓝 0) := by
  have := h.complete
  constructor
  · rintro ⟨p, h1, h2⟩
    simpa [h.isometry.dist_eq] using h1.dist h2
  · intro h0
    obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete (h.isometry.uniformContinuous.comp_cauchySeq hu)
    obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete (h.isometry.uniformContinuous.comp_cauchySeq hv)
    have h1 := hp.dist hq
    simp only [Function.comp_apply, h.isometry.dist_eq] at h1
    obtain rfl := dist_eq_zero.1 (tendsto_nhds_unique h1 h0)
    exact ⟨p, hp, hq⟩

end General

/-! ### Which points are added? -/

/-- Every completion of the set `S` of real numbers, with the usual distance, has exactly `n` points that
are not points of `S`. -/
def Adds.{u} (S : Set ℝ) (n : ℕ) : Prop :=
  ∀ (Y : Type u) [MetricSpace Y] (i : S → Y), IsCompletion i → (range i)ᶜ.encard = n

/-- The completion adds as many points as the closure on the line has besides those of `S`. -/
theorem adds_of_missing.{u} {S : Set ℝ} {n : ℕ} (h : (closure S \ S).encard = n) : Adds.{u} S n := by
  intro Y _ i hi
  obtain ⟨g, ig, eg, rg⟩ := hi.model (isometry_subtypeVal (s := S))
  rw [← h, ← ig.injective.encard_image]
  congr 1
  rw [Subtype.range_coe] at rg
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨rg ▸ mem_range_self y, fun hS => hy ⟨⟨g y, hS⟩, ig.injective (eg _)⟩⟩
  · rintro ⟨hx, hS⟩
    obtain ⟨y, rfl⟩ := rg.symm ▸ hx
    refine ⟨y, ?_, rfl⟩
    rintro ⟨s, rfl⟩
    exact hS (eg s ▸ s.2)

theorem recip_lim : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem missing_int : closure (range ((↑) : ℤ → ℝ)) \ range ((↑) : ℤ → ℝ) = ∅ := by
  rw [Int.isClosedEmbedding_coe_real.isClosed_range.closure_eq, sdiff_self]

theorem missing_nat : closure (range ((↑) : ℕ → ℝ)) \ range ((↑) : ℕ → ℝ) = ∅ := by
  rw [Nat.isClosedEmbedding_coe_real.isClosed_range.closure_eq, sdiff_self]

theorem missing_Ioo : closure (Ioo (0 : ℝ) 1) \ Ioo 0 1 = {0, 1} := by
  rw [closure_Ioo zero_ne_one, Icc_sdiff_Ioo_same zero_le_one]

theorem missing_recip : closure (range fun n : ℕ => (1 : ℝ) / (n + 1)) \
    range (fun n : ℕ => (1 : ℝ) / (n + 1)) = {0} := by
  have hc : IsClosed (insert (0 : ℝ) (range fun n : ℕ => (1 : ℝ) / (n + 1))) :=
    recip_lim.isCompact_insert_range.isClosed
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    exact (closure_minimal (subset_insert _ _) hc h1).resolve_right h2
  · rintro rfl
    refine ⟨mem_closure_of_tendsto recip_lim (Eventually.of_forall mem_range_self), ?_⟩
    rintro ⟨n, hn⟩
    exact (Nat.one_div_pos_of_nat (α := ℝ) (n := n)).ne' hn

theorem missing_zero : closure {x : ℝ | x ≠ 0} \ {x | x ≠ 0} = {0} := by
  have : closure {x : ℝ | x ≠ 0} = univ := (dense_compl_singleton (0 : ℝ)).closure_eq
  rw [this]
  ext x
  simp

/-- Drill `dev.ana.near.completion.the-horizon/how-many-are-added`. The completion adds `0` points to the
whole numbers (with or without the negative ones), `2` to the numbers `0 < x < 1`, `1` to
`1, ½, ⅓, …`, and `1` to the numbers `x ≠ 0`. A sequence of whole numbers that settles stands still from
some place on. The limits on the line that are not in the three other sets are exactly `0` and `1`, `0`, and `0`. In every completion
of the numbers `x ≠ 0` there is one new point to which all sequences lead that go to `0` on the line, such
as `1, ½, ⅓, …` from the right and `-1, -½, -⅓, …` from the left. -/
theorem how_many_are_added.{u} :
    (Adds.{u} (range ((↑) : ℤ → ℝ)) 0 ∧ Adds.{u} (range ((↑) : ℕ → ℝ)) 0 ∧
      Adds.{u} (Ioo 0 1) 2 ∧ Adds.{u} (range fun n : ℕ => (1 : ℝ) / (n + 1)) 1 ∧
      Adds.{u} {x | x ≠ 0} 1) ∧
    (∀ x : ℕ → ℤ, CauchySeq x → ∃ N, ∀ n ≥ N, x n = x N) ∧
    (closure (Ioo (0 : ℝ) 1) \ Ioo 0 1 = {0, 1} ∧
      closure (range fun n : ℕ => (1 : ℝ) / (n + 1)) \ range (fun n : ℕ => (1 : ℝ) / (n + 1)) = {0} ∧
      closure {x : ℝ | x ≠ 0} \ {x | x ≠ 0} = {0}) ∧
    (∀ (Y : Type u) [MetricSpace Y] (i : {x : ℝ | x ≠ 0} → Y), IsCompletion i →
      ∃ p ∉ range i, ∀ u : ℕ → {x : ℝ | x ≠ 0}, Tendsto (fun n => (u n : ℝ)) atTop (𝓝 0) →
        Tendsto (fun n => i (u n)) atTop (𝓝 p)) ∧
    (Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => -((1 : ℝ) / (n + 1))) atTop (𝓝 0) ∧
      ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) ∧ -((1 : ℝ) / (n + 1)) < 0) := by
  refine ⟨⟨adds_of_missing ?_, adds_of_missing ?_, adds_of_missing ?_, adds_of_missing ?_,
    adds_of_missing ?_⟩, fun x hx => ?_, ⟨missing_Ioo, missing_recip, missing_zero⟩,
    fun Y _ i hi => ?_, recip_lim, by simpa using recip_lim.neg, fun n => ?_⟩
  · simp [missing_int]
  · simp [missing_nat]
  · rw [missing_Ioo, encard_pair zero_ne_one]; rfl
  · rw [missing_recip, encard_singleton]; rfl
  · simp [missing_zero]
  · obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hx 1 one_pos
    refine ⟨N, fun n hn => ?_⟩
    have := hN n hn
    rw [Int.dist_eq] at this
    have h1 : |x n - x N| < 1 := by exact_mod_cast this
    exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 h1)
  · obtain ⟨g, ig, eg, rg⟩ := hi.model (isometry_subtypeVal (s := {x : ℝ | x ≠ 0}))
    have h0 : (0 : ℝ) ∈ range g := by
      rw [rg, Subtype.range_coe]
      have h : (0 : ℝ) ∈ closure {x : ℝ | x ≠ 0} \ {x | x ≠ 0} := by rw [missing_zero]; rfl
      exact h.1
    obtain ⟨p, hp⟩ := h0
    refine ⟨p, ?_, fun u hu => ?_⟩
    · rintro ⟨s, rfl⟩
      exact s.2 ((eg s).symm.trans hp)
    · rw [ig.isEmbedding.tendsto_nhds_iff, hp]
      simpa only [Function.comp_def, eg] using hu
  · have := Nat.one_div_pos_of_nat (α := ℝ) (n := n)
    exact ⟨this, neg_lt_zero.2 this⟩

/-- `√2` rounded down to `n` digits after the point: `1, 1.4, 1.41, 1.414, …`. -/
noncomputable def down (n : ℕ) : ℚ := ⌊√2 * 10 ^ n⌋ / 10 ^ n

/-- `√2` rounded up to `n` digits after the point: `2, 1.5, 1.42, 1.415, …`. -/
noncomputable def up (n : ℕ) : ℚ := ⌈√2 * 10 ^ n⌉ / 10 ^ n

theorem sqrt_two_bounds : (1.41421 : ℝ) < √2 ∧ √2 < 1.41422 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩

theorem down_values : down 0 = 1 ∧ down 1 = 1.4 ∧ down 2 = 1.41 ∧ down 3 = 1.414 ∧
    down 5 = 1.41421 := by
  obtain ⟨h1, h2⟩ := sqrt_two_bounds
  have key : ∀ (n : ℕ) (k : ℤ), (k : ℝ) ≤ √2 * 10 ^ n → √2 * 10 ^ n < k + 1 →
      down n = k / 10 ^ n := fun n k a b => by rw [down, Int.floor_eq_iff.2 ⟨a, b⟩]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [key 0 1 (by norm_num) (by norm_num)]; norm_num
  · rw [key 1 14 (by norm_num; linarith) (by norm_num; linarith)]; norm_num
  · rw [key 2 141 (by norm_num; linarith) (by norm_num; linarith)]; norm_num
  · rw [key 3 1414 (by norm_num; linarith) (by norm_num; linarith)]; norm_num
  · rw [key 5 141421 (by norm_num; linarith) (by norm_num; linarith)]; norm_num

/-- `√2 · 10ⁿ` is never a whole number, so rounding it up gives one more than rounding it down, and the two
decimals differ by `1/10ⁿ`. -/
theorem up_sub_down (n : ℕ) : up n - down n = 1 / 10 ^ n := by
  have irr : Irrational (√2 * 10 ^ n) := by
    have := irrational_sqrt_two.mul_natCast (m := 10 ^ n) (by positivity)
    simpa using this
  have h : ⌈√2 * 10 ^ n⌉ = ⌊√2 * 10 ^ n⌋ + 1 := by
    rw [Int.ceil_eq_iff]
    push_cast
    refine ⟨?_, (Int.lt_floor_add_one _).le⟩
    rw [add_sub_cancel_right]
    exact lt_of_le_of_ne (Int.floor_le _) (irr.ne_int _).symm
  rw [up, down, h]
  push_cast
  ring

theorem tenth_lim : Tendsto (fun n : ℕ => (1 : ℝ) / 10 ^ n) atTop (𝓝 0) := by
  simpa using tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 10 : ℝ)) (by norm_num) (by norm_num)

theorem down_lim : Tendsto (fun n => (down n : ℝ)) atTop (𝓝 √2) := by
  have h : ∀ n, √2 - 1 / 10 ^ n ≤ (down n : ℝ) ∧ (down n : ℝ) ≤ √2 := fun n => by
    have h10 : (0 : ℝ) < 10 ^ n := by positivity
    have e : (down n : ℝ) = ⌊√2 * 10 ^ n⌋ / 10 ^ n := by simp [down]
    rw [e, le_div_iff₀ h10, div_le_iff₀ h10, sub_mul, one_div, inv_mul_cancel₀ h10.ne']
    exact ⟨(Int.sub_one_lt_floor _).le, Int.floor_le _⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds (fun n => (h n).1)
    fun n => (h n).2
  simpa using tendsto_const_nhds.sub tenth_lim

theorem up_lim : Tendsto (fun n => (up n : ℝ)) atTop (𝓝 √2) := by
  have h : ∀ n, (up n : ℝ) = down n + 1 / 10 ^ n := fun n => by
    have := congrArg ((↑) : ℚ → ℝ) (up_sub_down n)
    push_cast at this
    linarith
  simp only [h]
  simpa using down_lim.add tenth_lim

/-- Drill `dev.ana.near.completion.the-horizon/same-place`. In every completion of the fractions, with the
usual distance, the decimals `1, 1.4, 1.41, 1.414, …` of `√2` lead to a new point `p`. The decimals rounded
up (option 0) and every second of the terms (option 2) lead to the same point. The negative numbers
(option 1) lead to a new point different from `p`, and `1.414, 1.414, …` (option 3) to the old point
`1.414`. The decimals rounded up and down with `n` digits after the point differ by `1/10ⁿ`; the
negative numbers keep at least the distance `2`. In every completion of every metric space two sequences that
settle give the same point exactly if the distance between their `n`th terms goes to `0`. -/
theorem same_place :
    (∀ (Y : Type*) [MetricSpace Y] (i : ℚ → Y), IsCompletion i →
      ∃ p ∉ range i, Tendsto (fun n => i (down n)) atTop (𝓝 p) ∧
        Tendsto (fun n => i (up n)) atTop (𝓝 p) ∧
        (¬ Tendsto (fun n => i (-down n)) atTop (𝓝 p) ∧
          ∃ q ∉ range i, q ≠ p ∧ Tendsto (fun n => i (-down n)) atTop (𝓝 q)) ∧
        Tendsto (fun n => i (down (2 * n + 1))) atTop (𝓝 p) ∧
        (¬ Tendsto (fun _ : ℕ => i 1.414) atTop (𝓝 p) ∧
          Tendsto (fun _ : ℕ => i 1.414) atTop (𝓝 (i 1.414)))) ∧
    ((down 0 = 1 ∧ down 1 = 1.4 ∧ down 2 = 1.41 ∧ down 3 = 1.414 ∧ down 5 = 1.41421) ∧
      up 0 = 2 ∧ up 1 = 1.5 ∧ up 2 = 1.42 ∧ up 3 = 1.415) ∧
    (∀ n, up n - down n = 1 / 10 ^ n) ∧ (∀ n, 2 ≤ dist (-down n) (down n)) ∧
    (∀ (X Y : Type*) [MetricSpace X] [MetricSpace Y] (i : X → Y), IsCompletion i →
      ∀ u v : ℕ → X, CauchySeq u → CauchySeq v →
        ((∃ p, Tendsto (fun n => i (u n)) atTop (𝓝 p) ∧ Tendsto (fun n => i (v n)) atTop (𝓝 p)) ↔
          Tendsto (fun n => dist (u n) (v n)) atTop (𝓝 0))) := by
  have cast_iso : Isometry ((↑) : ℚ → ℝ) := Isometry.of_dist_eq fun a b => (Rat.dist_eq a b).symm
  refine ⟨fun Y _ i hi => ?_, ⟨down_values, ?_⟩, up_sub_down, fun n => ?_,
    fun X Y _ _ i hi u v hu hv => hi.same_iff hu hv⟩
  · obtain ⟨g, ig, eg, rg⟩ := hi.model cast_iso
    have onto : ∀ x, ∃ y, g y = x := fun x => by
      have : x ∈ range g := by rw [rg, Rat.denseRange_cast.closure_range]; trivial
      exact this
    have lead : ∀ (u : ℕ → ℚ) (y : Y), Tendsto (fun n => i (u n)) atTop (𝓝 y) ↔
        Tendsto (fun n => (u n : ℝ)) atTop (𝓝 (g y)) := fun u y => by
      rw [ig.isEmbedding.tendsto_nhds_iff]
      simp only [Function.comp_def, eg]
    have new : ∀ y, Irrational (g y) → y ∉ range i := by
      rintro _ h ⟨r, rfl⟩
      exact h ⟨r, (eg r).symm⟩
    obtain ⟨p, hp⟩ := onto √2
    obtain ⟨q, hq⟩ := onto (-√2)
    have pn : p ∉ range i := new p (hp ▸ irrational_sqrt_two)
    have qp : q ≠ p := by
      rintro rfl
      have : (0 : ℝ) < √2 := by positivity
      linarith
    have negq : Tendsto (fun n => i (-down n)) atTop (𝓝 q) := by
      rw [lead, hq]; push_cast; exact down_lim.neg
    refine ⟨p, pn, (lead _ _).2 (hp ▸ down_lim), (lead _ _).2 (hp ▸ up_lim),
      ⟨fun h => qp (tendsto_nhds_unique negq h), q, new q (hq ▸ irrational_sqrt_two.neg), qp, negq⟩,
      ?_, fun h => pn ⟨1.414, tendsto_nhds_unique tendsto_const_nhds h⟩, tendsto_const_nhds⟩
    rw [lead, hp]
    exact down_lim.comp (tendsto_atTop_mono (fun n => (by omega : n ≤ 2 * n + 1)) tendsto_id)
  · obtain ⟨h0, h1, h2, h3, _⟩ := down_values
    have e : ∀ n, up n = down n + 1 / 10 ^ n := fun n => by rw [← up_sub_down]; ring
    rw [e, e, e, e, h0, h1, h2, h3]
    norm_num
  · have h1 : (1 : ℝ) ≤ down n := by
      have e : (down n : ℝ) = ⌊√2 * 10 ^ n⌋ / 10 ^ n := by simp [down]
      have h10 : (0 : ℝ) < 10 ^ n := by positivity
      rw [e, le_div_iff₀ h10, one_mul]
      have : (10 ^ n : ℤ) ≤ ⌊√2 * 10 ^ n⌋ := by
        rw [Int.le_floor]
        push_cast
        nlinarith [sqrt_two_bounds.1]
      exact_mod_cast this
    rw [Rat.dist_eq, abs_sub_comm]
    push_cast
    exact le_trans (by linarith) (le_abs_self _)

/-- In some metric space there are a sequence that settles and points `a`, `b` with the distance `v`, such
that the distances of the terms from `a` go to `3` and those from `b` go to `5`. -/
def Possible.{u} (v : ℝ) : Prop :=
  ∃ (X : Type u) (_ : MetricSpace X) (x : ℕ → X) (a b : X), CauchySeq x ∧
    Tendsto (fun n => dist (x n) a) atTop (𝓝 3) ∧ Tendsto (fun n => dist (x n) b) atTop (𝓝 5) ∧
    dist a b = v

/-- Drill `dev.ana.near.completion.the-horizon/from-the-limit`. In every metric space with such a sequence `d(a, b)` lies
between `2` and `8`. So `1` (option 0) and `9` (option 3) are impossible, and `2` (option 1) and `8` (option 2) are
possible: on the line take a sequence that goes to `0`, `a = 3`, and `b = 5` or `b = -5`. In every
completion the sequence has a limit, with the distance `3` from `a` and `5` from `b`. -/
theorem from_the_limit.{u} :
    (¬ Possible.{u} 1 ∧ Possible.{0} 2 ∧ Possible.{0} 8 ∧ ¬ Possible.{u} 9) ∧
    (∀ v, Possible.{u} v → 2 ≤ v ∧ v ≤ 8) ∧
    (∀ (X Y : Type u) [MetricSpace X] [MetricSpace Y] (i : X → Y), IsCompletion i →
      ∀ (x : ℕ → X) (a b : X), CauchySeq x → Tendsto (fun n => dist (x n) a) atTop (𝓝 3) →
        Tendsto (fun n => dist (x n) b) atTop (𝓝 5) →
        ∃ p, Tendsto (fun n => i (x n)) atTop (𝓝 p) ∧ dist p (i a) = 3 ∧ dist p (i b) = 5) ∧
    (∀ x : ℕ → ℝ, Tendsto x atTop (𝓝 0) →
      Tendsto (fun n => dist (x n) 3) atTop (𝓝 3) ∧ Tendsto (fun n => dist (x n) 5) atTop (𝓝 5) ∧
      Tendsto (fun n => dist (x n) (-5)) atTop (𝓝 5)) ∧
    (dist (3 : ℝ) 5 = 2 ∧ dist (3 : ℝ) (-5) = 8) := by
  have bound : ∀ v, Possible.{u} v → 2 ≤ v ∧ v ≤ 8 := by
    rintro v ⟨X, _, x, a, b, -, ha, hb, rfl⟩
    constructor
    · refine le_of_tendsto' (f := fun n => dist (x n) b - dist (x n) a) (x := atTop) ?_ fun n => ?_
      · convert hb.sub ha using 2; norm_num
      · linarith [dist_triangle (x n) a b]
    · refine ge_of_tendsto' (f := fun n => dist (x n) a + dist (x n) b) (x := atTop) ?_ fun n => ?_
      · convert ha.add hb using 2; norm_num
      · exact dist_triangle_left a b (x n)
  have line : ∀ x : ℕ → ℝ, Tendsto x atTop (𝓝 0) →
      Tendsto (fun n => dist (x n) 3) atTop (𝓝 3) ∧ Tendsto (fun n => dist (x n) 5) atTop (𝓝 5) ∧
      Tendsto (fun n => dist (x n) (-5)) atTop (𝓝 5) := fun x hx => by
    refine ⟨?_, ?_, ?_⟩
    · simpa [Real.dist_eq] using hx.dist (tendsto_const_nhds (x := (3 : ℝ)))
    · simpa [Real.dist_eq] using hx.dist (tendsto_const_nhds (x := (5 : ℝ)))
    · simpa [Real.dist_eq] using hx.dist (tendsto_const_nhds (x := (-5 : ℝ)))
  have d2 : dist (3 : ℝ) 5 = 2 := by rw [Real.dist_eq]; norm_num
  have d8 : dist (3 : ℝ) (-5) = 8 := by rw [Real.dist_eq]; norm_num
  obtain ⟨l3, l5, l5'⟩ := line _ recip_lim
  refine ⟨⟨fun h => ?_, ⟨ℝ, _, _, 3, 5, recip_lim.cauchySeq, l3, l5, d2⟩,
    ⟨ℝ, _, _, 3, -5, recip_lim.cauchySeq, l3, l5', d8⟩, fun h => ?_⟩, bound,
    fun X Y _ _ i hi x a b hx ha hb => ?_, line, d2, d8⟩
  · have := (bound _ h).1; norm_num at this
  · have := (bound _ h).2; norm_num at this
  · have := hi.complete
    obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete (hi.isometry.uniformContinuous.comp_cauchySeq hx)
    have hp' : Tendsto (fun n => i (x n)) atTop (𝓝 p) := hp
    refine ⟨p, hp', ?_, ?_⟩
    · have := hp'.dist (tendsto_const_nhds (x := i a))
      simp only [hi.isometry.dist_eq] at this
      exact tendsto_nhds_unique this ha
    · have := hp'.dist (tendsto_const_nhds (x := i b))
      simp only [hi.isometry.dist_eq] at this
      exact tendsto_nhds_unique this hb

/-! ### To the missing points -/

/-- The function `f`, looked at for `0 < x < 1`, can be continued to a continuous function for
`0 ≤ x ≤ 1`. -/
def CanBeContinued (f : ℝ → ℝ) : Prop :=
  ∃ F : ℝ → ℝ, ContinuousOn F (Icc 0 1) ∧ ∀ x ∈ Ioo (0 : ℝ) 1, F x = f x

/-- If `f` can be continued, there is one value to which `f` goes along every way to `0`. -/
theorem CanBeContinued.value {f : ℝ → ℝ} (h : CanBeContinued f) :
    ∃ c, ∀ u : ℕ → ℝ, (∀ n, u n ∈ Ioo (0 : ℝ) 1) → Tendsto u atTop (𝓝 0) →
      Tendsto (fun n => f (u n)) atTop (𝓝 c) := by
  obtain ⟨F, cF, hF⟩ := h
  refine ⟨F 0, fun u hu h0 => ?_⟩
  have h1 : Tendsto u atTop (𝓝[Icc 0 1] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨h0, Eventually.of_forall fun n => Ioo_subset_Icc_self (hu n)⟩
  have h2 := (cF 0 (left_mem_Icc.2 zero_le_one)).tendsto.comp h1
  simpa only [Function.comp_def, fun n => hF _ (hu n)] using h2

/-- The places `1/(2π(n+1) + c)`, at which `sin(1/x) = sin c`, used for `c ≥ -2`. -/
noncomputable def way (c : ℝ) (n : ℕ) : ℝ := 1 / (c + (n + 1 : ℕ) * (2 * Real.pi))

theorem way_spec {c : ℝ} (hc : -2 ≤ c) :
    (∀ n, way c n ∈ Ioo (0 : ℝ) 1) ∧ Tendsto (way c) atTop (𝓝 0) ∧
      ∀ n, Real.sin (1 / way c n) = Real.sin c := by
  have big : ∀ n : ℕ, (n : ℝ) + 1 < c + (n + 1 : ℕ) * (2 * Real.pi) := fun n => by
    push_cast
    nlinarith [Real.pi_gt_three, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have pos : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => by positivity
  refine ⟨fun n => ⟨one_div_pos.2 ((pos n).trans (big n)), ?_⟩, ?_, fun n => ?_⟩
  · rw [way, div_lt_one ((pos n).trans (big n))]
    linarith [big n, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  · exact squeeze_zero (fun n => (one_div_pos.2 ((pos n).trans (big n))).le)
      (fun n => one_div_le_one_div_of_le (pos n) (big n).le) recip_lim
  · rw [way, one_div_one_div, Real.sin_add_nat_mul_two_pi]

/-- Drill `dev.ana.near.completion.the-horizon/which-extend`. All four formulas give continuous functions for
`0 < x < 1`. `x²` and `√x` can be continued to `0 ≤ x ≤ 1`, by the same formulas; `1/x` and `sin(1/x)`
cannot. Near `0` the values of `1/x` exceed every bound. `sin(1/x)` lies between `-1` and `1` and takes both
values as near to `0` as one likes. The last part is the advice of the pile: a function that can be continued
has one limit along all ways to `0`. -/
theorem which_extend :
    (ContinuousOn (fun x : ℝ => x ^ 2) (Ioo 0 1) ∧ ContinuousOn (fun x : ℝ => √x) (Ioo 0 1) ∧
      ContinuousOn (fun x : ℝ => 1 / x) (Ioo 0 1) ∧
      ContinuousOn (fun x : ℝ => Real.sin (1 / x)) (Ioo 0 1)) ∧
    (CanBeContinued (fun x => x ^ 2) ∧ CanBeContinued (fun x => √x) ∧
      ¬ CanBeContinued (fun x => 1 / x) ∧ ¬ CanBeContinued fun x => Real.sin (1 / x)) ∧
    (ContinuousOn (fun x : ℝ => x ^ 2) (Icc 0 1) ∧ ContinuousOn (fun x : ℝ => √x) (Icc 0 1)) ∧
    (∀ B : ℝ, ∃ δ > 0, ∀ x, 0 < x → x < δ → B < 1 / x) ∧
    (∀ x : ℝ, |Real.sin (1 / x)| ≤ 1) ∧
    (∀ δ > 0, (∃ x : ℝ, 0 < x ∧ x < δ ∧ Real.sin (1 / x) = 1) ∧
      ∃ x : ℝ, 0 < x ∧ x < δ ∧ Real.sin (1 / x) = -1) ∧
    (∀ f, CanBeContinued f → ∃ c, ∀ u : ℕ → ℝ, (∀ n, u n ∈ Ioo (0 : ℝ) 1) →
      Tendsto u atTop (𝓝 0) → Tendsto (fun n => f (u n)) atTop (𝓝 c)) := by
  have inv : ContinuousOn (fun x : ℝ => 1 / x) (Ioo 0 1) :=
    continuousOn_const.div continuousOn_id fun x hx => hx.1.ne'
  have hsq : Continuous fun x : ℝ => x ^ 2 := by fun_prop
  have grow : ∀ B : ℝ, ∃ δ > 0, ∀ x, 0 < x → x < δ → B < 1 / x := fun B => by
    refine ⟨1 / (|B| + 1), by positivity, fun x h0 hx => ?_⟩
    have := (lt_one_div h0 (by positivity)).1 hx
    linarith [le_abs_self B]
  obtain ⟨a1, a2, a3⟩ := way_spec (c := Real.pi / 2) (by linarith [Real.pi_pos])
  obtain ⟨b1, b2, b3⟩ := way_spec (c := -(Real.pi / 2)) (by linarith [Real.pi_lt_four])
  rw [Real.sin_pi_div_two] at a3
  rw [Real.sin_neg, Real.sin_pi_div_two] at b3
  refine ⟨⟨hsq.continuousOn, Real.continuous_sqrt.continuousOn, inv,
    Real.continuous_sin.comp_continuousOn inv⟩, ⟨⟨_, hsq.continuousOn, fun _ _ => rfl⟩,
    ⟨_, Real.continuous_sqrt.continuousOn, fun _ _ => rfl⟩, fun h => ?_, fun h => ?_⟩,
    ⟨hsq.continuousOn, Real.continuous_sqrt.continuousOn⟩, grow,
    fun x => Real.abs_sin_le_one _, fun δ hδ => ⟨?_, ?_⟩, fun f hf => hf.value⟩
  · obtain ⟨c, hc⟩ := h.value
    obtain ⟨δ, hδ, hB⟩ := grow (c + 1)
    have h1 := (hc _ a1 a2).eventually_lt_const (lt_add_one c)
    obtain ⟨n, h2, h3⟩ := (h1.and (a2.eventually_lt_const hδ)).exists
    exact (hB _ (a1 n).1 h3).not_gt h2
  · obtain ⟨c, hc⟩ := h.value
    have h1 := hc _ a1 a2
    have h2 := hc _ b1 b2
    simp only [a3] at h1
    simp only [b3] at h2
    have e1 := tendsto_nhds_unique h1 tendsto_const_nhds
    have e2 := tendsto_nhds_unique h2 tendsto_const_nhds
    linarith
  · obtain ⟨n, hn⟩ := (a2.eventually_lt_const hδ).exists
    exact ⟨_, (a1 n).1, hn, a3 n⟩
  · obtain ⟨n, hn⟩ := (b2.eventually_lt_const hδ).exists
    exact ⟨_, (b1 n).1, hn, b3 n⟩

/-- Drill `dev.ana.near.completion.the-horizon/decided-by-fractions`. There is a continuous function with
`f(r) = r⁴ + 1` for every fraction `r`, and every such function has `f(√2) = 5`. Fractions come as close to
`√2` as one likes, and along each sequence of fractions that goes to `√2` the values `rₙ⁴ + 1` converge to
`f(√2)` and to `(√2)⁴ + 1 = 5`. -/
theorem decided_by_fractions :
    (∀ f : ℝ → ℝ, Continuous f → (∀ r : ℚ, f r = (r : ℝ) ^ 4 + 1) → f √2 = 5) ∧
    (∃ f : ℝ → ℝ, Continuous f ∧ ∀ r : ℚ, f r = (r : ℝ) ^ 4 + 1) ∧
    (∃ r : ℕ → ℚ, Tendsto (fun n => (r n : ℝ)) atTop (𝓝 √2)) ∧
    (∀ f : ℝ → ℝ, Continuous f → (∀ r : ℚ, f r = (r : ℝ) ^ 4 + 1) →
      ∀ r : ℕ → ℚ, Tendsto (fun n => (r n : ℝ)) atTop (𝓝 √2) →
        Tendsto (fun n => (r n : ℝ) ^ 4 + 1) atTop (𝓝 (f √2)) ∧
        Tendsto (fun n => (r n : ℝ) ^ 4 + 1) atTop (𝓝 (√2 ^ 4 + 1))) ∧
    √2 ^ 4 + 1 = 5 := by
  have val : √2 ^ 4 + 1 = 5 := by
    have : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [show √2 ^ 4 = (√2 ^ 2) ^ 2 by ring, this]; norm_num
  have both : ∀ f : ℝ → ℝ, Continuous f → (∀ r : ℚ, f r = (r : ℝ) ^ 4 + 1) →
      ∀ r : ℕ → ℚ, Tendsto (fun n => (r n : ℝ)) atTop (𝓝 √2) →
        Tendsto (fun n => (r n : ℝ) ^ 4 + 1) atTop (𝓝 (f √2)) ∧
        Tendsto (fun n => (r n : ℝ) ^ 4 + 1) atTop (𝓝 (√2 ^ 4 + 1)) := fun f cf hf r hr => by
    refine ⟨?_, (hr.pow 4).add_const 1⟩
    simpa only [Function.comp_def, hf] using (cf.tendsto √2).comp hr
  refine ⟨fun f cf hf => ?_, ⟨fun x => x ^ 4 + 1, by fun_prop, fun _ => rfl⟩, ⟨down, down_lim⟩,
    both, val⟩
  obtain ⟨h1, h2⟩ := both f cf hf down down_lim
  rw [tendsto_nhds_unique h1 h2, val]

/-! ### At least one, at most one -/

/-- Drill `dev.ana.near.completion.the-horizon/too-much-room`. `X` is the one point `0`, and `i` sends it to
`0` on the real line. For every map `f` from `X` to a complete space `Z` the map that sends the whole line to
`f(0)` is continuous and continues `f`. But the line is not a completion of `X`: the line is complete, `i`
keeps distances, but `0` alone is not dense. No other map from `X` to the line is a completion either.
For `f = i` the identity and the map that is `0` everywhere are two different continuations. `X` is complete
and is its own completion. -/
theorem too_much_room (i : ({0} : Set ℝ) → ℝ) (hi : i ⟨0, rfl⟩ = 0) :
    (∀ (Z : Type*) [MetricSpace Z] [CompleteSpace Z] (f : ({0} : Set ℝ) → Z),
      Continuous (fun _ : ℝ => f ⟨0, rfl⟩) ∧ ∃ F : ℝ → Z, Continuous F ∧ F (i ⟨0, rfl⟩) = f ⟨0, rfl⟩) ∧
    ¬ IsCompletion i ∧
    (CompleteSpace ℝ ∧ Isometry i ∧ ¬ DenseRange i) ∧
    (∀ j : ({0} : Set ℝ) → ℝ, ¬ IsCompletion j) ∧
    ((Continuous (id : ℝ → ℝ) ∧ id (i ⟨0, rfl⟩) = i ⟨0, rfl⟩) ∧
      (Continuous (fun _ : ℝ => (0 : ℝ)) ∧ (fun _ : ℝ => (0 : ℝ)) (i ⟨0, rfl⟩) = i ⟨0, rfl⟩) ∧
      (id : ℝ → ℝ) ≠ fun _ => 0) ∧
    (CompleteSpace ({0} : Set ℝ) ∧ IsCompletion (id : ({0} : Set ℝ) → ({0} : Set ℝ))) := by
  have nd : ∀ j : ({0} : Set ℝ) → ℝ, ¬ DenseRange j := fun j h => by
    have hc : IsClosed (range j) := (finite_range j).isClosed
    have h1 : range j = univ := hc.closure_eq ▸ h.closure_range
    have h2 : (range j).Finite := finite_range j
    rw [h1] at h2
    exact infinite_univ h2
  have cX : CompleteSpace ({0} : Set ℝ) := isClosed_singleton.completeSpace_coe
  refine ⟨fun Z _ _ f => ⟨continuous_const, _, continuous_const, rfl⟩, fun h => nd i h.dense,
    ⟨inferInstance, isometry_subsingleton, nd i⟩, fun j h => nd j h.dense,
    ⟨⟨continuous_id, rfl⟩, ⟨continuous_const, hi.symm⟩, fun h => ?_⟩, cX, cX, isometry_id,
    denseRange_id⟩
  exact one_ne_zero (congrFun h 1)

/-! ### What passes to the limit? -/

/-- In each completion of the numbers `0 < x < 1` there are two new points with the distance `1`: the limits
of the sequences that go to `0` and to `1` on the line. -/
theorem interval_ends (Y : Type*) [MetricSpace Y] (i : Ioo (0 : ℝ) 1 → Y) (hi : IsCompletion i) :
    ∃ p ∉ range i, ∃ q ∉ range i,
      (∀ u : ℕ → Ioo (0 : ℝ) 1, Tendsto (fun n => (u n : ℝ)) atTop (𝓝 0) →
        Tendsto (fun n => i (u n)) atTop (𝓝 p)) ∧
      (∀ u : ℕ → Ioo (0 : ℝ) 1, Tendsto (fun n => (u n : ℝ)) atTop (𝓝 1) →
        Tendsto (fun n => i (u n)) atTop (𝓝 q)) ∧ dist p q = 1 := by
  obtain ⟨g, ig, eg, rg⟩ := hi.model (isometry_subtypeVal (s := Ioo (0 : ℝ) 1))
  rw [Subtype.range_coe, closure_Ioo zero_ne_one] at rg
  obtain ⟨p, hp⟩ : (0 : ℝ) ∈ range g := rg ▸ left_mem_Icc.2 zero_le_one
  obtain ⟨q, hq⟩ : (1 : ℝ) ∈ range g := rg ▸ right_mem_Icc.2 zero_le_one
  refine ⟨p, ?_, q, ?_, fun u hu => ?_, fun u hu => ?_, ?_⟩
  · rintro ⟨s, rfl⟩
    exact s.2.1.ne' ((eg s).symm.trans hp)
  · rintro ⟨s, rfl⟩
    exact s.2.2.ne ((eg s).symm.trans hq)
  · rw [ig.isEmbedding.tendsto_nhds_iff, hp]
    simpa only [Function.comp_def, eg] using hu
  · rw [ig.isEmbedding.tendsto_nhds_iff, hq]
    simpa only [Function.comp_def, eg] using hu
  · rw [← ig.dist_eq, hp, hq, Real.dist_eq]
    norm_num

/-- In each completion of the fractions some distance is not a fraction. -/
theorem irrational_distance (Y : Type*) [MetricSpace Y] (i : ℚ → Y) (hi : IsCompletion i) :
    ∃ p q : Y, Irrational (dist p q) := by
  obtain ⟨g, ig, -, rg⟩ := hi.model (j := ((↑) : ℚ → ℝ))
    (Isometry.of_dist_eq fun a b => (Rat.dist_eq a b).symm)
  rw [Rat.denseRange_cast.closure_range] at rg
  obtain ⟨p, hp⟩ : √2 ∈ range g := rg ▸ mem_univ _
  obtain ⟨q, hq⟩ : (0 : ℝ) ∈ range g := rg ▸ mem_univ _
  refine ⟨p, q, ?_⟩
  rw [← ig.dist_eq, hp, hq, Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact irrational_sqrt_two

/-- Drill `dev.ana.near.completion.the-horizon/what-survives`. For every metric space and each of its
completions, `d(x, y) ≤ 1` for all points (option 0) and the inequality `d(x, z) ≤ max(d(x, y), d(y, z))` for
all points (option 2) remain true. `d(x, y) < 1` (option 1) and "all distances are fractions" (option 3)
need not. In the numbers `0 < x < 1` all distances are less than `1`, but in each completion there are two new
points, the limits of all sequences that go to `0` and to `1`, with the distance `1`. All distances of
fractions are fractions, and in each completion of the fractions some distance is not. The last part is the
rule behind it: the distance of two limits is the limit of the distances, and is at most `1` if these are. -/
theorem what_survives :
    ((∀ (X Y : Type*) [MetricSpace X] [MetricSpace Y] (i : X → Y), IsCompletion i →
        (∀ x y : X, dist x y ≤ 1) → ∀ x y : Y, dist x y ≤ 1) ∧
      (¬ ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] (i : X → Y), IsCompletion i →
        (∀ x y : X, dist x y < 1) → ∀ x y : Y, dist x y < 1) ∧
      (∀ (X Y : Type*) [MetricSpace X] [MetricSpace Y] (i : X → Y), IsCompletion i →
        (∀ x y z : X, dist x z ≤ max (dist x y) (dist y z)) →
          ∀ x y z : Y, dist x z ≤ max (dist x y) (dist y z)) ∧
      ¬ ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] (i : X → Y), IsCompletion i →
        (∀ x y : X, ∃ r : ℚ, dist x y = r) → ∀ x y : Y, ∃ r : ℚ, dist x y = r) ∧
    ((∀ x y : Ioo (0 : ℝ) 1, dist x y < 1) ∧
      ∀ (Y : Type*) [MetricSpace Y] (i : Ioo (0 : ℝ) 1 → Y), IsCompletion i →
        ∃ p ∉ range i, ∃ q ∉ range i,
          (∀ u : ℕ → Ioo (0 : ℝ) 1, Tendsto (fun n => (u n : ℝ)) atTop (𝓝 0) →
            Tendsto (fun n => i (u n)) atTop (𝓝 p)) ∧
          (∀ u : ℕ → Ioo (0 : ℝ) 1, Tendsto (fun n => (u n : ℝ)) atTop (𝓝 1) →
            Tendsto (fun n => i (u n)) atTop (𝓝 q)) ∧ dist p q = 1) ∧
    ((∀ x y : ℚ, ∃ r : ℚ, dist x y = r) ∧
      ∀ (Y : Type*) [MetricSpace Y] (i : ℚ → Y), IsCompletion i →
        ∃ p q : Y, Irrational (dist p q)) ∧
    (∀ (Y : Type*) [MetricSpace Y] (x y : ℕ → Y) (p q : Y), Tendsto x atTop (𝓝 p) →
      Tendsto y atTop (𝓝 q) → Tendsto (fun n => dist (x n) (y n)) atTop (𝓝 (dist p q)) ∧
        ((∀ n, dist (x n) (y n) ≤ 1) → dist p q ≤ 1)) := by
  have small : ∀ x y : Ioo (0 : ℝ) 1, dist x y < 1 := fun x y => by
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
    constructor <;> linarith [x.2.1, x.2.2, y.2.1, y.2.2]
  have frac : ∀ x y : ℚ, ∃ r : ℚ, dist x y = r := fun x y => ⟨|x - y|, by
    rw [Rat.dist_eq]; push_cast; rfl⟩
  refine ⟨⟨fun X Y _ _ i hi h x y => ?_, fun h => ?_, fun X Y _ _ i hi h x y z => ?_, fun h => ?_⟩,
    ⟨small, interval_ends⟩, ⟨frac, irrational_distance⟩,
    fun Y _ x y p q hx hy => ⟨hx.dist hy, le_of_tendsto' (hx.dist hy)⟩⟩
  · refine hi.dense.induction_on₂ (p := fun x y => dist x y ≤ 1)
      (isClosed_le continuous_dist continuous_const) (fun a b => ?_) x y
    rw [hi.isometry.dist_eq]
    exact h a b
  · obtain ⟨p, -, q, -, -, -, hpq⟩ := interval_ends _ _ (exists_completion (Ioo (0 : ℝ) 1))
    exact (h _ _ _ (exists_completion _) small p q).ne hpq
  · refine hi.dense.induction_on₃ (p := fun x y z => dist x z ≤ max (dist x y) (dist y z))
      (isClosed_le (by fun_prop) (by fun_prop)) (fun a b c => ?_) x y z
    simp only [hi.isometry.dist_eq]
    exact h a b c
  · obtain ⟨p, q, hpq⟩ := irrational_distance _ _ (exists_completion ℚ)
    obtain ⟨r, hr⟩ := h _ _ _ (exists_completion ℚ) frac p q
    exact hpq ⟨r, hr.symm⟩

end Arche.Drills.Items.TheHorizon
