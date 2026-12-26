import Arche.Lessons.Next.N4Finite.Induction
import Mathlib.Topology.Algebra.Field

/-!
A closed set in the plane whose shadow is not closed, the tube lemma proved by induction on a compact
set, and the greatest value of a continuous function of a parameter and an answer.
-/

namespace Arche.Lessons.Next.N4Finite.Tube
set_option linter.dupNamespace false
open Set Filter Topology
open Arche.Lessons.Next.N4Finite.Induction

/-! ### A solution that runs away -/

section Runaway

/-- The pairs with `a x = 1`. -/
def C : Set (ℝ × ℝ) := {p | p.1 * p.2 = 1}

theorem C_closed : IsClosed C :=
  isClosed_singleton.preimage (continuous_fst.mul continuous_snd)

theorem shadow : Prod.fst '' C = {a : ℝ | a ≠ 0} := by
  ext a
  constructor
  · rintro ⟨⟨a, x⟩, h, rfl⟩ (h0 : a = 0)
    change a * x = 1 at h
    simp [h0] at h
  · intro (h : a ≠ 0)
    exact ⟨(a, 1 / a), mul_one_div_cancel h, rfl⟩

theorem shadow_not_closed : ¬ IsClosed (Prod.fst '' C) := by
  rw [shadow]
  intro h
  have ht : Tendsto (fun n : ℕ => ((1 : ℝ) / 10) ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  exact h.mem_of_tendsto ht (Eventually.of_forall fun n => by
    change ((1 : ℝ) / 10) ^ (n + 1) ≠ 0; positivity) rfl

/-- With `-10 ≤ x ≤ 10` the good parameters are those with `|a| ≥ 1/10`. -/
theorem bounded_shadow :
    {a : ℝ | ∃ x, -10 ≤ x ∧ x ≤ 10 ∧ a * x = 1} = {a | 1 / 10 ≤ |a|} := by
  ext a
  constructor
  · rintro ⟨x, h1, h2, h⟩
    have hx : |x| ≤ 10 := abs_le.2 ⟨h1, h2⟩
    have he : 1 = |a| * |x| := by rw [← abs_mul, h, abs_one]
    have := mul_le_mul_of_nonneg_left hx (abs_nonneg a)
    change 1 / 10 ≤ |a|
    linarith
  · intro (h : 1 / 10 ≤ |a|)
    have ha : 0 < |a| := by linarith
    have hb : |1 / a| ≤ 10 := by
      rw [abs_div, abs_one, div_le_iff₀ ha]; linarith
    exact ⟨1 / a, (abs_le.1 hb).1, (abs_le.1 hb).2, mul_one_div_cancel (abs_pos.1 ha)⟩

/-- With `-10 < x < 10` the good parameters are those with `|a| > 1/10`. -/
theorem open_shadow :
    {a : ℝ | ∃ x, -10 < x ∧ x < 10 ∧ a * x = 1} = {a | 1 / 10 < |a|} := by
  ext a
  constructor
  · rintro ⟨x, h1, h2, h⟩
    have hx : |x| < 10 := abs_lt.2 ⟨h1, h2⟩
    have he : 1 = |a| * |x| := by rw [← abs_mul, h, abs_one]
    have ha : 0 < |a| := abs_pos.2 (by rintro rfl; simp at h)
    have := mul_lt_mul_of_pos_left hx ha
    change 1 / 10 < |a|
    linarith
  · intro (h : 1 / 10 < |a|)
    have ha : 0 < |a| := by linarith
    have hb : |1 / a| < 10 := by
      rw [abs_div, abs_one, div_lt_iff₀ ha]; linarith
    exact ⟨1 / a, (abs_lt.1 hb).1, (abs_lt.1 hb).2, mul_one_div_cancel (abs_pos.1 ha)⟩

theorem open_shadow_not_closed : ¬ IsClosed {a : ℝ | 1 / 10 < |a|} := by
  intro h
  have ht : Tendsto (fun n : ℕ => (1 : ℝ) / 10 + (1 / 10) ^ (n + 1)) atTop (𝓝 (1 / 10 + 0)) :=
    tendsto_const_nhds.add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1))
  have : (1 : ℝ) / 10 + 0 ∈ {a : ℝ | 1 / 10 < |a|} :=
    h.mem_of_tendsto ht (Eventually.of_forall fun n => by
      have hp : (0 : ℝ) < (1 / 10) ^ (n + 1) := by positivity
      change 1 / 10 < |1 / 10 + (1 / 10 : ℝ) ^ (n + 1)|
      rw [abs_of_pos (by positivity)]
      linarith)
  norm_num [abs_of_pos] at this

/-- `top.finite.eg-runaway`. The set `ax = 1` is closed and its projection `a ≠ 0` is not; for
`a = 1/10, 1/100, …` the only solutions are `10, 100, …`, they grow beyond all bounds, and for `a = 0`
there is none. With `-10 ≤ x ≤ 10` the parameters are `|a| ≥ 1/10`, a smaller and closed set. With
`-10 < x < 10` they are `|a| > 1/10`, not closed, and the solutions tend to the missing `10`. -/
theorem runaway :
    (IsClosed C ∧ Prod.fst '' C = {a : ℝ | a ≠ 0} ∧ ¬ IsClosed (Prod.fst '' C) ∧
      (∀ (n : ℕ) (x : ℝ), (((1 : ℝ) / 10) ^ (n + 1), x) ∈ C ↔ x = 10 ^ (n + 1)) ∧
      Tendsto (fun n : ℕ => (10 : ℝ) ^ (n + 1)) atTop atTop ∧ ∀ x : ℝ, (0, x) ∉ C) ∧
    ({a : ℝ | ∃ x, -10 ≤ x ∧ x ≤ 10 ∧ a * x = 1} = {a | 1 / 10 ≤ |a|} ∧
      IsClosed {a : ℝ | 1 / 10 ≤ |a|} ∧ {a : ℝ | 1 / 10 ≤ |a|} ⊂ {a | a ≠ 0}) ∧
    ({a : ℝ | ∃ x, -10 < x ∧ x < 10 ∧ a * x = 1} = {a | 1 / 10 < |a|} ∧
      ¬ IsClosed {a : ℝ | 1 / 10 < |a|} ∧
      (∀ a x : ℝ, a * x = 1 → x = 1 / a) ∧
      Tendsto (fun a : ℝ => 1 / a) (𝓝[>] (1 / 10)) (𝓝 10)) := by
  refine ⟨⟨C_closed, shadow, shadow_not_closed, fun n x => ?_, ?_, fun x h => ?_⟩,
    ⟨bounded_shadow, isClosed_le continuous_const continuous_abs, ?_, ?_⟩,
    ⟨open_shadow, open_shadow_not_closed, fun a x h => ?_, ?_⟩⟩
  · have h10 : ((1 : ℝ) / 10) ^ (n + 1) * 10 ^ (n + 1) = 1 := by rw [← mul_pow]; norm_num
    constructor
    · intro (h : ((1 : ℝ) / 10) ^ (n + 1) * x = 1)
      exact mul_left_cancel₀ (by positivity) (h.trans h10.symm)
    · rintro rfl
      exact h10
  · exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).comp (tendsto_add_atTop_nat 1)
  · change (0 : ℝ) * x = 1 at h
    simp at h
  · rintro a (h : 1 / 10 ≤ |a|) (rfl : a = 0)
    norm_num at h
  · intro h
    have : (1 : ℝ) / 20 ∈ {a : ℝ | 1 / 10 ≤ |a|} := h (by norm_num : (1 : ℝ) / 20 ≠ 0)
    norm_num [abs_of_pos] at this
  · exact eq_one_div_of_mul_eq_one_right h
  · have : Tendsto (fun a : ℝ => 1 / a) (𝓝 (1 / 10)) (𝓝 (1 / (1 / 10))) :=
      tendsto_const_nhds.div tendsto_id (by norm_num)
    rw [one_div_one_div] at this
    exact this.mono_left nhdsWithin_le_nhds

end Runaway

/-! ### The tube lemma -/

section TubeLemma
variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]

/-- A set `A` is good if one neighbourhood of `z` serves for all of it. -/
def Good (O : Set (X × Z)) (z : Z) : Set (Set X) :=
  {A | ∃ (V : Set X) (W : Set Z), IsOpen V ∧ IsOpen W ∧ A ⊆ V ∧ z ∈ W ∧ V ×ˢ W ⊆ O}

/-- Step 1: the good sets form an ideal. -/
theorem good_isIdeal (O : Set (X × Z)) (z : Z) : IsIdeal (Good O z) where
  empty := ⟨∅, univ, isOpen_empty, isOpen_univ, empty_subset _, mem_univ z, by simp⟩
  subset := fun ⟨V, W, hV, hW, hB, hz, hO⟩ hAB => ⟨V, W, hV, hW, hAB.trans hB, hz, hO⟩
  union := by
    rintro A A' ⟨V, W, hV, hW, hA, hz, hO⟩ ⟨V', W', hV', hW', hA', hz', hO'⟩
    refine ⟨V ∪ V', W ∩ W', hV.union hV', hW.inter hW', union_subset_union hA hA', ⟨hz, hz'⟩, ?_⟩
    rintro ⟨x, w⟩ ⟨hx | hx, hw, hw'⟩
    exacts [hO ⟨hx, hw⟩, hO' ⟨hx, hw'⟩]

/-- `top.family.tube.proof-by-induction`: an open set that contains `K × {z}`, with `K` compact,
contains `V × W` for open sets `V ⊇ K` and `W ∋ z`. -/
theorem tube {K : Set X} (hK : IsCompact K) (z : Z) {O : Set (X × Z)} (hO : IsOpen O)
    (h : K ×ˢ {z} ⊆ O) :
    ∃ (V : Set X) (W : Set Z), IsOpen V ∧ IsOpen W ∧ K ⊆ V ∧ z ∈ W ∧ V ×ˢ W ⊆ O := by
  have step2 : ∀ x ∈ K, ∃ V ∈ Good O z, IsOpen V ∧ x ∈ V := by
    intro x hx
    obtain ⟨V, W, hV, hW, hxV, hzW, hVW⟩ := isOpen_prod_iff.1 hO x z (h ⟨hx, rfl⟩)
    exact ⟨V, ⟨V, W, hV, hW, subset_rfl, hzW, hVW⟩, hV, hxV⟩
  -- Step 3
  exact (compact_iff_induction K).1 hK (Good O z) (good_isIdeal O z) step2

end TubeLemma

/-! ### Does the best answer vary continuously? -/

section BestAnswer
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y]

/-- Step 1: a continuous function on a nonempty compact space has a largest value. -/
theorem exists_largest {g : Y → ℝ} (hg : Continuous g) : ∃ z, ∀ y, g y ≤ g z := by
  by_contra hno
  push Not at hno
  have hP : IsIdeal {A : Set Y | ∃ z, ∀ y ∈ A, g y < g z} :=
    { empty := ⟨Classical.arbitrary Y, fun _ h => h.elim⟩
      subset := fun ⟨z, h⟩ hAB => ⟨z, fun y hy => h y (hAB hy)⟩
      union := by
        rintro A A' ⟨z, h⟩ ⟨z', h'⟩
        rcases le_total (g z) (g z') with hz | hz
        · exact ⟨z', fun y hy => hy.elim (fun hy => (h y hy).trans_le hz) (h' y)⟩
        · exact ⟨z, fun y hy => hy.elim (h y) (fun hy => (h' y hy).trans_le hz)⟩ }
  obtain ⟨z, hz⟩ := induction_univ hP fun y => by
    obtain ⟨z, hz⟩ := hno y
    exact ⟨{y | g y < g z}, ⟨z, fun _ h => h⟩, isOpen_lt hg continuous_const, hz⟩
  exact lt_irrefl _ (hz z (mem_univ z))

omit [Nonempty Y] in
/-- Step 2: the greatest value is a continuous function of the parameter. -/
theorem greatest_continuous {f : X × Y → ℝ} (hf : Continuous f) {M : X → ℝ}
    (hM : ∀ x, IsGreatest (range fun y => f (x, y)) (M x)) : Continuous M := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  -- the bound from below, by one best answer
  obtain ⟨y₀, hy₀⟩ := (hM x₀).1
  have hy₀ : f (x₀, y₀) = M x₀ := hy₀
  have hW₁ : IsOpen {x | M x₀ - ε < f (x, y₀)} :=
    isOpen_lt continuous_const (hf.comp (continuous_id.prodMk continuous_const))
  -- the bound from above, by a tube around `Y × {x₀}`
  have hO : IsOpen {p : Y × X | f (p.2, p.1) < M x₀ + ε} :=
    isOpen_lt (hf.comp continuous_swap) continuous_const
  obtain ⟨V, W₂, -, hW₂, hV, hx₂, hVW⟩ := tube isCompact_univ x₀ hO (by
    rintro ⟨y, x⟩ ⟨-, rfl : x = x₀⟩
    have : f (x, y) ≤ M x := (hM x).2 ⟨y, rfl⟩
    change f (x, y) < M x + ε
    linarith)
  filter_upwards [hW₁.mem_nhds (show M x₀ - ε < f (x₀, y₀) by linarith), hW₂.mem_nhds hx₂]
    with x h₁ h₂
  have h₁ : M x₀ - ε < f (x, y₀) := h₁
  have hlow : f (x, y₀) ≤ M x := (hM x).2 ⟨y₀, rfl⟩
  obtain ⟨y, hy⟩ := (hM x).1
  have hy : f (x, y) = M x := hy
  have hup : f (x, y) < M x₀ + ε := hVW (show (y, x) ∈ V ×ˢ W₂ from ⟨hV (mem_univ y), h₂⟩)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

omit [CompactSpace Y] [Nonempty Y] in
/-- Step 3: the pairs with a best answer form a closed set. -/
theorem best_closed {f : X × Y → ℝ} (hf : Continuous f) {M : X → ℝ} (hM : Continuous M) :
    IsClosed {p : X × Y | f p = M p.1} := by
  have h : IsClosed ((fun p : X × Y => f p - M p.1) ⁻¹' {0}) :=
    isClosed_singleton.preimage (hf.sub (hM.comp continuous_fst))
  have e : {p : X × Y | f p = M p.1} = (fun p : X × Y => f p - M p.1) ⁻¹' {0} := by
    ext p; simp [sub_eq_zero]
  rwa [e]

omit [Nonempty Y] in
/-- `top.tube.projection`, from the tube lemma: the projection along a compact factor is closed. -/
theorem projection_closed {E : Set (X × Y)} (hE : IsClosed E) : IsClosed (Prod.fst '' E) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x₀ hx₀
  have hO : IsOpen {p : Y × X | (p.2, p.1) ∉ E} := (hE.preimage continuous_swap).isOpen_compl
  obtain ⟨V, W, -, hW, hV, hx, hVW⟩ := tube isCompact_univ x₀ hO (by
    rintro ⟨y, x⟩ ⟨-, rfl : x = x₀⟩ h
    exact hx₀ ⟨(x, y), h, rfl⟩)
  filter_upwards [hW.mem_nhds hx]
  rintro _ hxW ⟨⟨x, y⟩, h, rfl⟩
  exact hVW (show (y, x) ∈ V ×ˢ W from ⟨hV (mem_univ y), hxW⟩) h

omit [Nonempty Y] in
/-- Step 5: if every parameter has exactly one best answer, this answer is a continuous function. -/
theorem single_best_continuous {f : X × Y → ℝ} {M : X → ℝ}
    (hE : IsClosed {p : X × Y | f p = M p.1}) {b : X → Y}
    (hb : ∀ x y, f (x, y) = M x ↔ y = b x) : Continuous b := by
  refine continuous_iff_isClosed.2 fun F hF => ?_
  have e : b ⁻¹' F = Prod.fst '' ({p : X × Y | p.2 ∈ F} ∩ {p | f p = M p.1}) := by
    ext x
    constructor
    · intro hx
      exact ⟨(x, b x), ⟨hx, (hb x (b x)).2 rfl⟩, rfl⟩
    · rintro ⟨⟨x, y⟩, ⟨hy, h⟩, rfl⟩
      have hy : y ∈ F := hy
      rw [(hb x y).1 h] at hy
      exact hy
  rw [e]
  exact projection_closed ((hF.preimage continuous_snd).inter hE)

/-- The interval `[-1, 1]`. -/
abbrev J := Icc (-1 : ℝ) 1
def pos : J := ⟨1, by norm_num, by norm_num⟩
def neg : J := ⟨-1, by norm_num, by norm_num⟩

/-- In (d) the greatest value is `|x|`. -/
theorem greatest_abs (x : J) : IsGreatest (range fun y : J => (x : ℝ) * y) |(x : ℝ)| := by
  constructor
  · rcases le_total 0 (x : ℝ) with h | h
    · exact ⟨pos, by simp [pos, abs_of_nonneg h]⟩
    · exact ⟨neg, by simp [neg, abs_of_nonpos h]⟩
  · rintro _ ⟨y, rfl⟩
    calc (x : ℝ) * y ≤ |(x : ℝ) * y| := le_abs_self _
      _ = |(x : ℝ)| * |(y : ℝ)| := abs_mul _ _
      _ ≤ |(x : ℝ)| * 1 := mul_le_mul_of_nonneg_left (abs_le.2 y.2) (abs_nonneg _)
      _ = |(x : ℝ)| := mul_one _

theorem best_of_pos {x y : J} (hx : 0 < (x : ℝ)) : (x : ℝ) * y = |(x : ℝ)| ↔ y = pos := by
  rw [abs_of_pos hx, mul_eq_left₀ hx.ne', Subtype.ext_iff]; rfl

theorem best_of_neg {x y : J} (hx : (x : ℝ) < 0) : (x : ℝ) * y = |(x : ℝ)| ↔ y = neg := by
  rw [abs_of_neg hx, ← mul_neg_one, mul_right_inj' hx.ne, Subtype.ext_iff]; rfl

/-- The points `1/(n+1)` of `[-1, 1]`, and their negatives. -/
noncomputable def near (n : ℕ) : J :=
  ⟨1 / ((n : ℝ) + 1), by linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := n)], by
    rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]⟩
noncomputable def nearNeg (n : ℕ) : J :=
  ⟨-(1 / ((n : ℝ) + 1)), by linarith [(near n).2.2, show ((near n : J) : ℝ) = 1 / ((n : ℝ) + 1) from rfl],
    by linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := n)]⟩
def origin : J := ⟨0, by norm_num, by norm_num⟩

theorem near_tendsto : Tendsto near atTop (𝓝 origin) :=
  tendsto_subtype_rng.2 tendsto_one_div_add_atTop_nhds_zero_nat

theorem nearNeg_tendsto : Tendsto nearNeg atTop (𝓝 origin) := by
  refine tendsto_subtype_rng.2 ?_
  have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
  rwa [neg_zero] at this

/-- Step 4: no best answer is a continuous function of the parameter. -/
theorem no_continuous_choice :
    ¬ ∃ b : J → J, Continuous b ∧ ∀ x : J, (x : ℝ) * b x = |(x : ℝ)| := by
  rintro ⟨b, hb, h⟩
  have h1 : ∀ n, b (near n) = pos := fun n =>
    (best_of_pos (Nat.one_div_pos_of_nat (α := ℝ) (n := n))).1 (h _)
  have h2 : ∀ n, b (nearNeg n) = neg := fun n =>
    (best_of_neg (neg_lt_zero.2 (Nat.one_div_pos_of_nat (α := ℝ) (n := n)))).1 (h _)
  have t1 : Tendsto (fun n => b (near n)) atTop (𝓝 (b origin)) :=
    (hb.tendsto origin).comp near_tendsto
  have t2 : Tendsto (fun n => b (nearNeg n)) atTop (𝓝 (b origin)) :=
    (hb.tendsto origin).comp nearNeg_tendsto
  simp only [h1] at t1
  simp only [h2] at t2
  have e : pos = neg :=
    (tendsto_nhds_unique t1 tendsto_const_nhds).symm.trans (tendsto_nhds_unique t2 tendsto_const_nhds)
  have := congrArg Subtype.val e
  norm_num [pos, neg] at this

/-- `x.top.finite.best-answer.solution`: (a) a continuous function on `Y` has a largest value;
(b), (c) the greatest value `M` exists and is continuous, and the pairs with a best answer are closed;
(d) for `f(x,y) = xy` on `[-1,1]` the greatest value is `|x|`, the only best answer is `1` for `x > 0`
and `-1` for `x < 0`, at `0` all are best, and no continuous function gives a best answer. The pairs
with a best answer are two horizontal segments and a vertical one; (e) for general `X`, `Y` and `f`,
if every `x` has exactly one best answer `b x`, then `b` is continuous. -/
theorem best_answer :
    (∀ (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y],
      (∀ g : Y → ℝ, Continuous g → ∃ z, ∀ y, g y ≤ g z) ∧
      ∀ f : X × Y → ℝ, Continuous f →
        ∃ M : X → ℝ, (∀ x, IsGreatest (range fun y => f (x, y)) (M x)) ∧ Continuous M ∧
          IsClosed {p : X × Y | f p = M p.1} ∧
          ∀ b : X → Y, (∀ x y, f (x, y) = M x ↔ y = b x) → Continuous b) ∧
    (∀ x : J, IsGreatest (range fun y : J => (x : ℝ) * y) |(x : ℝ)|) ∧
    (∀ x y : J, 0 < (x : ℝ) → ((x : ℝ) * y = |(x : ℝ)| ↔ y = pos)) ∧
    (∀ x y : J, (x : ℝ) < 0 → ((x : ℝ) * y = |(x : ℝ)| ↔ y = neg)) ∧
    {p : J × J | (p.1 : ℝ) * p.2 = |(p.1 : ℝ)|} =
      {p | 0 ≤ (p.1 : ℝ) ∧ p.2 = pos} ∪ {p | (p.1 : ℝ) ≤ 0 ∧ p.2 = neg} ∪ {p | (p.1 : ℝ) = 0} ∧
    ¬ ∃ b : J → J, Continuous b ∧ ∀ x : J, (x : ℝ) * b x = |(x : ℝ)| := by
  refine ⟨fun X Y _ _ _ _ => ⟨fun g hg => exists_largest hg, fun f hf => ?_⟩, greatest_abs,
    fun x y hx => best_of_pos hx, fun x y hx => best_of_neg hx, ?_, no_continuous_choice⟩
  · have hex : ∀ x, ∃ z, ∀ y, f (x, y) ≤ f (x, z) := fun x =>
      exists_largest (hf.comp (continuous_const.prodMk continuous_id))
    choose z hz using hex
    have hM : ∀ x, IsGreatest (range fun y => f (x, y)) (f (x, z x)) := fun x =>
      ⟨⟨z x, rfl⟩, by rintro _ ⟨y, rfl⟩; exact hz x y⟩
    have hc := greatest_continuous hf hM
    have hE := best_closed hf hc
    exact ⟨_, hM, hc, hE, fun b hb => single_best_continuous hE hb⟩
  · ext ⟨x, y⟩
    simp only [mem_ofPred_eq, mem_union]
    rcases lt_trichotomy (x : ℝ) 0 with h | h | h
    · rw [best_of_neg h]; simp [h.ne, h.le, h.not_ge]
    · simp [h]
    · rw [best_of_pos h]; simp [h.ne', h.le, h.not_ge]

end BestAnswer

end Arche.Lessons.Next.N4Finite.Tube
