import Arche.Lessons.CompactSpaces.Extension

/-!
# The completion and uniformly continuous maps

A completion of a metric space `X` is a complete metric space `Y` with a map `i : X → Y` that
preserves distances and has a dense range. No particular model of the completion is used.
The theorem on extension from a dense subset (`top.compact.extension`) is imported.
-/

open Set Filter Topology

namespace Arche.Lessons.First.W5Near.Completion

universe u v w u' v' u'' v''

section Arrows

variable {X : Type u} {Y : Type v} {Z : Type w} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

/-- Step 1. Regard `f` as a map on the subset `i(X)` and extend it from there. -/
theorem exists_extension [CompleteSpace Z] {i : X → Y} (hi : Isometry i) (hd : DenseRange i)
    {f : X → Z} (hf : UniformContinuous f) :
    ∃ F : Y → Z, Continuous F ∧ F ∘ i = f ∧ UniformContinuous F ∧
      ∀ G : Y → Z, Continuous G → G ∘ i = f → G = F := by
  -- The map `i(x) ↦ f(x)` is well defined, because `i` is injective.
  let g : range i → Z := fun p => f p.2.choose
  have hg (x : X) : g ⟨i x, x, rfl⟩ = f x :=
    congrArg f (hi.injective (⟨x, rfl⟩ : ∃ a, i a = i x).choose_spec)
  -- It is uniformly continuous, because `i` preserves distances.
  have ug : UniformContinuous g := by
    refine Metric.uniformContinuous_iff.mpr fun ε he => ?_
    obtain ⟨δ, hp, hδ⟩ := Metric.uniformContinuous_iff.mp hf ε he
    refine ⟨δ, hp, ?_⟩
    rintro ⟨_, x, rfl⟩ ⟨_, x', rfl⟩ h
    rw [hg, hg]
    exact hδ (by rwa [Subtype.dist_eq, hi.dist_eq] at h)
  have dg : DenseRange (Subtype.val : range i → Y) := by
    rw [DenseRange, Subtype.range_coe]; exact hd
  obtain ⟨F, cF, eF, uF, ucF, _⟩ :=
    CompactSpaces.Extension.extend (isometry_subtypeVal (s := range i)) dg ug
  refine ⟨F, cF, ?_, ucF, fun G cG eG => uF G cG ?_⟩
  · funext x
    exact (congrFun eF ⟨i x, x, rfl⟩).trans (hg x)
  · funext ⟨_, x, rfl⟩
    exact (congrFun eG x).trans (hg x).symm

/-- Step 2. The inequality for the constant `L` passes to the limit. -/
theorem lipschitz_extension {i : X → Y} (hi : Isometry i) (hd : DenseRange i)
    {f : X → Z} {F : Y → Z} (cF : Continuous F) (eF : F ∘ i = f) {L : ℝ}
    (hL : ∀ x x', dist (f x) (f x') ≤ L * dist x x') (y y' : Y) :
    dist (F y) (F y') ≤ L * dist y y' := by
  have approx (y : Y) : ∃ x : ℕ → X, Tendsto (fun n => i (x n)) atTop (𝓝 y) := by
    obtain ⟨u, hu, hy⟩ := mem_closure_iff_seq_limit.mp (hd y)
    choose x hx using hu
    exact ⟨x, by simpa only [hx] using hy⟩
  obtain ⟨x, hx⟩ := approx y
  obtain ⟨x', hx'⟩ := approx y'
  refine le_of_tendsto_of_tendsto' (((cF.tendsto y).comp hx).dist ((cF.tendsto y').comp hx'))
    ((hx.dist hx').const_mul L) fun n => ?_
  calc dist (F (i (x n))) (F (i (x' n))) = dist (f (x n)) (f (x' n)) := by rw [← eF]; rfl
    _ ≤ L * dist (x n) (x' n) := hL _ _
    _ = L * dist (i (x n)) (i (x' n)) := by rw [hi.dist_eq]

/-- Step 3. If the property holds for all complete `Z`, then `i(X)` is dense: compare `Y` with
the closure `Y₀` of `i(X)`. -/
theorem dense_of_property [CompleteSpace Y] {i : X → Y} (hi : Isometry i)
    (H : ∀ (Z : Type v) [MetricSpace Z] [CompleteSpace Z] (f : X → Z), Isometry f →
      ∃! F : Y → Z, Continuous F ∧ F ∘ i = f) : DenseRange i := by
  let Y₀ : Set Y := closure (range i)
  have : CompleteSpace Y₀ := isClosed_closure.completeSpace_coe
  let i₀ : X → Y₀ := fun x => ⟨i x, subset_closure ⟨x, rfl⟩⟩
  have hi₀ : Isometry i₀ := Isometry.of_dist_eq fun x x' => hi.dist_eq x x'
  obtain ⟨r, ⟨cr, er⟩, _⟩ := H Y₀ i₀ hi₀
  -- `r`, regarded as a map to `Y`, and the identity both extend `i`.
  have er' : (fun y => (r y : Y)) ∘ i = i := by
    funext x
    exact congrArg Subtype.val (congrFun er x)
  have hr : (fun y => (r y : Y)) = id :=
    (H Y i hi).unique ⟨continuous_subtypeVal.comp cr, er'⟩ ⟨continuous_id, rfl⟩
  intro y
  have hy : (r y : Y) = y := congrFun hr y
  exact hy ▸ (r y).2

end Arrows

/-- Certifies `ana.near.completion-arrows.proof`. The map `i` preserves distances and `Y` is
complete. The three parts are (a), (b) and (c) of the statement. -/
theorem completionArrows {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    [CompleteSpace Y] {i : X → Y} (hi : Isometry i) :
    -- (a)
    (DenseRange i → ∀ (Z : Type w) [MetricSpace Z] [CompleteSpace Z] (f : X → Z),
      UniformContinuous f →
        (∃! F : Y → Z, Continuous F ∧ F ∘ i = f) ∧
        ∀ F : Y → Z, Continuous F → F ∘ i = f → UniformContinuous F ∧
          ∀ L : ℝ, (∀ x x', dist (f x) (f x') ≤ L * dist x x') →
            ∀ y y', dist (F y) (F y') ≤ L * dist y y') ∧
    -- (b)
    ((∀ (Z : Type v) [MetricSpace Z] [CompleteSpace Z] (f : X → Z), Isometry f →
        ∃! F : Y → Z, Continuous F ∧ F ∘ i = f) → DenseRange i) ∧
    -- (c)
    (DenseRange i →
      (∀ G : Y → Y, Continuous G ∧ G ∘ i = i ∘ id ↔ G = id) ∧
      ∀ (X' : Type u') (Y' : Type v') [MetricSpace X'] [MetricSpace Y'] [CompleteSpace Y']
        (i' : X' → Y'), Isometry i' → DenseRange i' →
        ∀ f : X → X', UniformContinuous f →
          (∃! F : Y → Y', Continuous F ∧ F ∘ i = i' ∘ f) ∧
          ∀ (X'' : Type u'') (Y'' : Type v'') [MetricSpace X''] [MetricSpace Y'']
            [CompleteSpace Y''] (i'' : X'' → Y''), Isometry i'' → DenseRange i'' →
            ∀ g : X' → X'', UniformContinuous g →
            ∀ (F : Y → Y') (G : Y' → Y'') (H : Y → Y''),
              Continuous F ∧ F ∘ i = i' ∘ f → Continuous G ∧ G ∘ i' = i'' ∘ g →
              Continuous H ∧ H ∘ i = i'' ∘ (g ∘ f) → H = G ∘ F) := by
  refine ⟨fun hd Z _ _ f hf => ?_, dense_of_property hi, fun hd => ⟨fun G => ?_, ?_⟩⟩
  · obtain ⟨F, cF, eF, ucF, uF⟩ := exists_extension hi hd hf
    refine ⟨⟨F, ⟨cF, eF⟩, fun G hG => uF G hG.1 hG.2⟩, fun G cG eG => ⟨?_, fun L hL => ?_⟩⟩
    · rw [uF G cG eG]; exact ucF
    · exact lipschitz_extension hi hd cG eG hL
  -- Step 4. Existence and uniqueness come from Step 1 for `i' ∘ f`.
  · obtain ⟨F, _, _, _, uF⟩ := exists_extension hi hd hi.uniformContinuous
    constructor
    · rintro ⟨cG, eG⟩
      exact (uF G cG eG).trans (uF id continuous_id rfl).symm
    · rintro rfl
      exact ⟨continuous_id, rfl⟩
  · intro X' Y' _ _ _ i' hi' _ f hf
    obtain ⟨F₁, cF₁, eF₁, _, uF₁⟩ := exists_extension hi hd (hi'.uniformContinuous.comp hf)
    refine ⟨⟨F₁, ⟨cF₁, eF₁⟩, fun G hG => uF₁ G hG.1 hG.2⟩, ?_⟩
    rintro X'' Y'' _ _ _ i'' hi'' _ g hg F G H ⟨cF, eF⟩ ⟨cG, eG⟩ ⟨cH, eH⟩
    obtain ⟨K, _, _, _, uK⟩ :=
      exists_extension hi hd (hi''.uniformContinuous.comp (hg.comp hf))
    have e : (G ∘ F) ∘ i = i'' ∘ (g ∘ f) := by
      rw [Function.comp_assoc, eF, ← Function.comp_assoc, eG, Function.comp_assoc]
    exact (uK H cH eH).trans (uK (G ∘ F) (cG.comp cF) e).symm

/-! ## Bounded continuous functions need not extend -/

/-- The claim refuted by the witness, for spaces in the lowest universe. -/
def ExtendsBounded : Prop :=
  ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] [CompleteSpace Y] (i : X → Y),
    Isometry i → DenseRange i → ∀ f : X → ℝ, Continuous f → (∃ C, ∀ x, |f x| ≤ C) →
      ∃ F : Y → ℝ, Continuous F ∧ ∀ x, F (i x) = f x

/-- The function of the witness: `1` if `x > 0` and `x² > 2`, and `0` otherwise. -/
noncomputable def jump (x : ℚ) : ℝ := if 0 < x ∧ 2 < x ^ 2 then 1 else 0

theorem not_root_two (x : ℚ) : (x : ℝ) ≠ √2 := fun h => irrational_sqrt_two ⟨x, h⟩

theorem jump_right {x : ℚ} (h : √2 < x) : jump x = 1 := by
  have h0 : (0 : ℝ) < x := (Real.sqrt_nonneg 2).trans_lt h
  have h2 : (2 : ℝ) < (x : ℝ) ^ 2 := (Real.sqrt_lt' h0).mp h
  exact ite_eq_left ⟨by exact_mod_cast h0, by exact_mod_cast h2⟩

theorem jump_left {x : ℚ} (h : (x : ℝ) < √2) : jump x = 0 := by
  refine ite_eq_right fun ⟨h0, h2⟩ => h.not_gt ?_
  exact (Real.sqrt_lt' (by exact_mod_cast h0)).mpr (by exact_mod_cast h2)

/-- Within the distance `|x - √2|` of `x` the function has one value. -/
theorem jump_near {x y : ℚ} (h : |(y : ℝ) - x| < |(x : ℝ) - √2|) : jump y = jump x := by
  rcases lt_or_gt_of_ne (not_root_two x) with hx | hx
  · rw [abs_of_neg (sub_neg.mpr hx)] at h
    rw [jump_left hx, jump_left (by linarith [(abs_lt.mp h).2])]
  · rw [abs_of_pos (sub_pos.mpr hx)] at h
    rw [jump_right hx, jump_right (by linarith [(abs_lt.mp h).1])]

theorem jump_continuous : Continuous jump := by
  refine Metric.continuous_iff.mpr fun x ε he => ?_
  refine ⟨|(x : ℝ) - √2|, abs_pos.mpr (sub_ne_zero.mpr (not_root_two x)), fun y hy => ?_⟩
  rw [Rat.dist_eq] at hy
  rwa [jump_near hy, dist_self]

theorem dense_rat : DenseRange (fun x : ℚ => (x : ℝ)) := Rat.denseRange_cast

/-- Rational numbers `aₙ < √2 < bₙ` that converge to `√2`. -/
theorem two_sides : ∃ a b : ℕ → ℚ, (∀ n, (a n : ℝ) < √2) ∧ (∀ n, √2 < (b n : ℝ)) ∧
    Tendsto (fun n => (a n : ℝ)) atTop (𝓝 √2) ∧ Tendsto (fun n => (b n : ℝ)) atTop (𝓝 √2) := by
  have pos (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  choose a ha ha' using fun n : ℕ => exists_rat_btwn (sub_lt_self √2 (pos n))
  choose b hb hb' using fun n : ℕ => exists_rat_btwn (lt_add_of_pos_right √2 (pos n))
  have z := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine ⟨a, b, ha', hb, ?_, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using z.const_sub √2)
      tendsto_const_nhds (fun n => (ha n).le) fun n => (ha' n).le
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using z.const_add √2) (fun n => (hb n).le) fun n => (hb' n).le

theorem no_extension : ¬∃ F : ℝ → ℝ, Continuous F ∧ ∀ x : ℚ, F x = jump x := by
  rintro ⟨F, cF, eF⟩
  obtain ⟨a, b, ha, hb, la, lb⟩ := two_sides
  have h0 : F √2 = 0 := tendsto_nhds_unique ((cF.tendsto _).comp la) (by
    simp only [Function.comp_def, eF, jump_left (ha _)]; exact tendsto_const_nhds)
  have h1 : F √2 = 1 := tendsto_nhds_unique ((cF.tendsto _).comp lb) (by
    simp only [Function.comp_def, eF, jump_right (hb _)]; exact tendsto_const_nhds)
  exact zero_ne_one (h0.symm.trans h1)

/-- The values along a rational sequence with the limit `√2` need not converge: take the `aₙ`
at the even places and the `bₙ` at the odd ones. -/
theorem no_limit : ∃ x : ℕ → ℚ, Tendsto (fun n => (x n : ℝ)) atTop (𝓝 √2) ∧
    ¬∃ l, Tendsto (fun n => jump (x n)) atTop (𝓝 l) := by
  obtain ⟨a, b, ha, hb, la, lb⟩ := two_sides
  refine ⟨fun n => if Even n then a n else b n, ?_, ?_⟩
  · have : (fun n => (((if Even n then a n else b n : ℚ)) : ℝ)) =
        fun n => if Even n then (a n : ℝ) else (b n : ℝ) := by
      funext n; split_ifs <;> rfl
    rw [this]
    exact la.if' lb
  · rintro ⟨l, hl⟩
    have even : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
      tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id
    have odd : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
      tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id
    have h0 : l = 0 := tendsto_nhds_unique (hl.comp even) (by
      simp [Function.comp_def, jump_left (ha _)])
    have h1 : l = 1 := tendsto_nhds_unique (hl.comp odd) (by
      simp [Function.comp_def, jump_right (hb _)])
    exact zero_ne_one (h0.symm.trans h1)

/-- A number `δ` that served for all rational `x` would be smaller than all distances
`|x - √2|`. -/
theorem delta_small {δ : ℝ} (H : ∀ x y : ℚ, dist x y < δ → dist (jump x) (jump y) < 1) (x : ℚ) :
    δ < |(x : ℝ) - √2| := by
  by_contra hx
  push Not at hx
  -- Choose a rational point `z` closer to `√2`, and then a point `y` on the other side.
  have key (z y : ℚ) (hz : (z : ℝ) < √2) (hy : √2 < y) (h : (y : ℝ) - z < δ) : False := by
    have := H z y (by rw [Rat.dist_eq, abs_lt]; constructor <;> linarith)
    rw [jump_left hz, jump_right hy] at this
    norm_num at this
  rcases lt_or_gt_of_ne (not_root_two x) with h | h
  · rw [abs_of_neg (sub_neg.mpr h)] at hx
    obtain ⟨z, h1, h2⟩ := exists_rat_btwn h
    obtain ⟨y, h3, h4⟩ := exists_rat_btwn (show √2 < z + δ by linarith)
    exact key z y h2 h3 (by linarith)
  · rw [abs_of_pos (sub_pos.mpr h)] at hx
    obtain ⟨y, h1, h2⟩ := exists_rat_btwn h
    obtain ⟨z, h3, h4⟩ := exists_rat_btwn (show (y : ℝ) - δ < √2 by linarith)
    exact key z y h4 h1 (by linarith)

/-- So no single `δ` serves for all points of `ℚ`. -/
theorem no_delta : ¬∃ δ > 0, ∀ x y : ℚ, dist x y < δ → dist (jump x) (jump y) < 1 := by
  rintro ⟨δ, hp, H⟩
  obtain ⟨x, h1, h2⟩ := exists_rat_btwn (sub_lt_self √2 hp)
  have := delta_small H x
  rw [abs_of_neg (sub_neg.mpr h2)] at this
  linarith

/-- Certifies `ana.near.false-extends.witness`: the construction, the negation of the claim, the
statements about where the argument breaks, and what is true instead. -/
theorem falseExtends :
    -- `ℝ` is a completion of `ℚ`
    ((∀ x y : ℚ, dist x y = |(x : ℝ) - y|) ∧ CompleteSpace ℝ ∧
      Isometry (fun x : ℚ => (x : ℝ)) ∧ DenseRange (fun x : ℚ => (x : ℝ))) ∧
    -- `f` is bounded and continuous, and has no continuous extension
    ((∀ x, |jump x| ≤ 1) ∧ Continuous jump ∧
      ¬∃ F : ℝ → ℝ, Continuous F ∧ ∀ x : ℚ, F x = jump x) ∧
    ¬ExtendsBounded ∧
    -- where the argument breaks
    ((∀ x : ℚ, (x : ℝ) ≠ √2) ∧
      (∃ x : ℕ → ℚ, Tendsto (fun n => (x n : ℝ)) atTop (𝓝 √2) ∧
        ¬∃ l, Tendsto (fun n => jump (x n)) atTop (𝓝 l)) ∧
      (∀ δ : ℝ, (∀ x y : ℚ, dist x y < δ → dist (jump x) (jump y) < 1) →
        ∀ x : ℚ, δ < |(x : ℝ) - √2|) ∧
      ¬∃ δ > 0, ∀ x y : ℚ, dist x y < δ → dist (jump x) (jump y) < 1) ∧
    -- what is true
    (∀ (X : Type u) (Y : Type v) (Z : Type w) [MetricSpace X] [MetricSpace Y] [CompleteSpace Y]
      [MetricSpace Z] [CompleteSpace Z] (i : X → Y), Isometry i → DenseRange i →
      ∀ f : X → Z, UniformContinuous f → ∃ F : Y → Z, Continuous F ∧ ∀ x, F (i x) = f x) := by
  have iso : Isometry (fun x : ℚ => (x : ℝ)) := Isometry.of_dist_eq fun x y => rfl
  have bound (x : ℚ) : |jump x| ≤ 1 := by
    unfold jump; split_ifs <;> simp
  refine ⟨⟨Rat.dist_eq, inferInstance, iso, dense_rat⟩, ⟨bound, jump_continuous, no_extension⟩,
    fun H => no_extension (H ℚ ℝ _ iso dense_rat jump jump_continuous ⟨1, bound⟩),
    ⟨not_root_two, no_limit, fun _ => delta_small, no_delta⟩, ?_⟩
  intro X Y Z _ _ _ _ _ i hi hd f hf
  obtain ⟨F, ⟨cF, eF⟩, _⟩ := ((completionArrows.{u, v, w, 0, 0, 0, 0} hi).1 hd Z f hf).1
  exact ⟨F, cF, congrFun eF⟩

end Arche.Lessons.First.W5Near.Completion
