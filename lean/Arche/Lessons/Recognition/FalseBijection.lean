import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic

open Set Topology

universe u

namespace Arche.Lessons.Recognition.FalseBijection

/-- The union of the intervals `(3n, 3n+1)` and the points `3n+2`. -/
def X : Set ℝ := (⋃ n : ℕ, Ioo (3 * n : ℝ) (3 * n + 1)) ∪ range fun n : ℕ => (3 * n + 2 : ℝ)

/-- The same set with the point `1` in place of the point `2`. -/
def Y : Set ℝ := insert 1 (X \ {2})

/-! ### The spaces -/

lemma mem_X {x : ℝ} : x ∈ X ↔ ∃ n : ℕ, (3 * n < x ∧ x < 3 * n + 1) ∨ x = 3 * n + 2 := by
  simp only [X, mem_union, mem_iUnion, mem_Ioo, mem_range, exists_or, eq_comm]

/-- Between `3n+1` and `3n+3` only the point `3n+2` belongs to `X`. -/
lemma gap (n : ℕ) {x : ℝ} (h₁ : 3 * n + 1 ≤ x) (h₂ : x ≤ 3 * n + 3) (h : x ≠ 3 * n + 2) :
    x ∉ X := by
  rw [mem_X]
  rintro ⟨m, ⟨h₃, h₄⟩ | rfl⟩
  · have : m < n + 1 := by
      have : (m : ℝ) < n + 1 := by linarith
      exact_mod_cast this
    have : n < m := by
      have : (n : ℝ) < m := by linarith
      exact_mod_cast this
    omega
  · have : m < n + 1 := by
      have : (m : ℝ) < n + 1 := by linarith
      exact_mod_cast this
    have : n < m + 1 := by
      have : (n : ℝ) < m + 1 := by linarith
      exact_mod_cast this
    exact h (by rw [show m = n by omega])

lemma pos {x : ℝ} (h : x ∈ X) : 0 < x := by
  obtain ⟨n, h | h⟩ := mem_X.mp h <;> have := n.cast_nonneg (α := ℝ) <;> linarith [h]

lemma one_notMem : (1 : ℝ) ∉ X := gap 0 (by norm_num) (by norm_num) (by norm_num)
lemma three_notMem : (3 : ℝ) ∉ X := gap 0 (by norm_num) (by norm_num) (by norm_num)

lemma low_mem {x : ℝ} (h₀ : 0 < x) (h₁ : x < 1) : x ∈ X :=
  mem_X.mpr ⟨0, Or.inl ⟨by simpa using h₀, by simpa using h₁⟩⟩

lemma two_mem : (2 : ℝ) ∈ X := mem_X.mpr ⟨0, Or.inr (by norm_num)⟩

/-- `X` consists of `(0,1)` and a part from `2` on. -/
lemma X_cases {x : ℝ} (h : x ∈ X) : x < 1 ∨ 2 ≤ x := by
  by_contra! k
  exact gap 0 (by simpa using k.1) (by simpa using k.2.le.trans (by norm_num))
    (by simpa using k.2.ne) h

lemma shift_mem {x : ℝ} (h : x ∈ X) : x + 3 ∈ X := by
  obtain ⟨n, ⟨h₁, h₂⟩ | rfl⟩ := mem_X.mp h
  · exact mem_X.mpr ⟨n + 1, Or.inl ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
  · exact mem_X.mpr ⟨n + 1, Or.inr (by push_cast; ring)⟩

/-- `Y` consists of `(0,1]`, `(3,4)` and a part from `5` on, which is a copy of the part of `X` from
`2` on. -/
lemma Y_cases {y : ℝ} (h : y ∈ Y) :
    (0 < y ∧ y ≤ 1) ∨ (3 < y ∧ y < 4) ∨ (5 ≤ y ∧ y - 3 ∈ X) := by
  rcases h with rfl | ⟨h, ne⟩
  · exact Or.inl ⟨one_pos, le_rfl⟩
  obtain ⟨n, h⟩ := mem_X.mp h
  match n with
  | 0 =>
    rcases h with ⟨h₁, h₂⟩ | h
    · exact Or.inl ⟨by simpa using h₁, by simpa using h₂.le⟩
    · exact absurd (by simpa using h) ne
  | 1 =>
    rcases h with ⟨h₁, h₂⟩ | h
    · exact Or.inr (Or.inl ⟨by simpa using h₁, by norm_num at h₂; exact h₂⟩)
    · refine Or.inr (Or.inr ⟨by rw [h]; norm_num, mem_X.mpr ⟨0, Or.inr ?_⟩⟩)
      rw [h]; norm_num
  | n + 2 =>
    have := n.cast_nonneg (α := ℝ)
    push_cast at h
    refine Or.inr (Or.inr ⟨by rcases h with h | h <;> linarith [h],
      mem_X.mpr ⟨n + 1, h.imp (fun h => ?_) fun h => ?_⟩⟩)
    · push_cast; exact ⟨by linarith [h.1], by linarith [h.2]⟩
    · push_cast; linarith

/-! ### From X to Y -/

/-- The point `2` goes to `1`, every other point stays. -/
noncomputable def f (x : ℝ) : ℝ := if x = 2 then 1 else x

lemma f_two : f 2 = 1 := ite_eq_left rfl
lemma f_ne {x : ℝ} (h : x ≠ 2) : f x = x := ite_eq_right h

lemma f_bijOn : BijOn f X Y := by
  refine ⟨fun x hx => ?_, fun x hx y hy e => ?_, ?_⟩
  · by_cases h : x = 2
    · rw [h, f_two]; exact mem_insert _ _
    · rw [f_ne h]; exact Or.inr ⟨hx, h⟩
  · by_cases h : x = 2 <;> by_cases k : y = 2
    · rw [h, k]
    · rw [h, f_two, f_ne k] at e
      exact absurd (e ▸ hy) one_notMem
    · rw [k, f_two, f_ne h] at e
      exact absurd (e ▸ hx) one_notMem
    · rwa [f_ne h, f_ne k] at e
  · rintro y (rfl | ⟨hy, ne⟩)
    · exact ⟨2, two_mem, f_two⟩
    · exact ⟨y, hy, f_ne ne⟩

/-- `2` is an isolated point of `X`. -/
lemma isolated {x : ℝ} (hx : x ∈ X) (h : x ∈ Ioo (1 : ℝ) 3) : x = 2 := by
  by_contra ne
  exact gap 0 (by simpa using h.1.le) (by simpa using h.2.le) (by simpa using ne) hx

lemma f_continuousOn : ContinuousOn f X := by
  intro x _
  by_cases h : x = 2
  · subst h
    have e : f =ᶠ[𝓝[X] 2] fun _ => 1 := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by norm_num : (1 : ℝ) < 2)
          (by norm_num : (2 : ℝ) < 3))] with y hy hy'
      rw [isolated hy hy', f_two]
    exact continuousWithinAt_const.congr_of_eventuallyEq e f_two
  · have e : f =ᶠ[𝓝 x] id := by
      filter_upwards [isOpen_compl_singleton.mem_nhds h] with y hy
      exact f_ne hy
    exact (continuousAt_id.congr e.symm).continuousWithinAt

/-! ### From Y to X -/

/-- The three parts of the second map. -/
noncomputable def g (x : ℝ) : ℝ := if x < 2 then x / 2 else if x < 9 / 2 then (x - 2) / 2 else x - 3

lemma g_low {x : ℝ} (h : x < 2) : g x = x / 2 := ite_eq_left h
lemma g_mid {x : ℝ} (h₁ : 2 ≤ x) (h₂ : x < 9 / 2) : g x = (x - 2) / 2 :=
  (ite_eq_right h₁.not_gt).trans (ite_eq_left h₂)
lemma g_high {x : ℝ} (h : 9 / 2 ≤ x) : g x = x - 3 :=
  (ite_eq_right (by linarith)).trans (ite_eq_right h.not_gt)

lemma g_bijOn : BijOn g Y X := by
  refine ⟨fun y hy => ?_, fun x hx y hy e => ?_, fun x hx => ?_⟩
  · rcases Y_cases hy with h | h | h
    · rw [g_low (by linarith [h.2])]
      exact low_mem (by linarith [h.1]) (by linarith [h.2])
    · rw [g_mid (by linarith [h.1]) (by linarith [h.2])]
      exact low_mem (by linarith [h.1]) (by linarith [h.2])
    · rw [g_high (by linarith [h.1])]; exact h.2
  · rcases Y_cases hx with h | h | h <;> rcases Y_cases hy with k | k | k <;>
      obtain ⟨h₁, h₂⟩ := h <;> obtain ⟨k₁, k₂⟩ := k <;>
      first
        | rw [g_low (by linarith)] at e
        | rw [g_mid (by linarith) (by linarith)] at e
        | rw [g_high (by linarith)] at e
    all_goals
      first
        | rw [g_low (by linarith)] at e
        | rw [g_mid (by linarith) (by linarith)] at e
        | rw [g_high (by linarith)] at e
    all_goals linarith
  · rcases X_cases hx with h | h
    · have h₀ := pos hx
      rcases le_or_gt x (1 / 2) with k | k
      · refine ⟨2 * x, ?_, by rw [g_low (by linarith)]; ring⟩
        rcases k.eq_or_lt with rfl | k
        · exact Or.inl (by norm_num)
        · exact Or.inr ⟨low_mem (by linarith) (by linarith), by
            intro e; have : 2 * x = 2 := e; linarith⟩
      · refine ⟨2 * x + 2, Or.inr ⟨mem_X.mpr ⟨1, Or.inl ⟨?_, ?_⟩⟩, ?_⟩, ?_⟩
        · push_cast; linarith
        · push_cast; linarith
        · intro e; have : 2 * x + 2 = 2 := e; linarith
        · rw [g_mid (by linarith) (by linarith)]; ring
    · refine ⟨x + 3, Or.inr ⟨shift_mem hx, ?_⟩, by rw [g_high (by linarith)]; ring⟩
      intro e; have : x + 3 = 2 := e; linarith

/-- The parts are defined on open sets. -/
lemma g_continuousOn : ContinuousOn g Y := by
  intro y hy
  apply ContinuousAt.continuousWithinAt
  rcases Y_cases hy with h | h | h
  · have e : g =ᶠ[𝓝 y] fun x => x / 2 := by
      filter_upwards [Iio_mem_nhds (by linarith [h.2] : y < 2)] with x hx using g_low hx
    exact ContinuousAt.congr (by fun_prop) e.symm
  · have e : g =ᶠ[𝓝 y] fun x => (x - 2) / 2 := by
      filter_upwards [Ioo_mem_nhds (by linarith [h.1] : 2 < y) (by linarith [h.2] : y < 9 / 2)]
        with x hx using g_mid hx.1.le hx.2
    exact ContinuousAt.congr (by fun_prop) e.symm
  · have e : g =ᶠ[𝓝 y] fun x => x - 3 := by
      filter_upwards [Ioi_mem_nhds (by linarith [h.1] : 9 / 2 < y)] with x hx using g_high hx.le
    exact ContinuousAt.congr (by fun_prop) e.symm

/-! ### They are not homeomorphic -/

/-- Between two points of a connected subset there is no gap. -/
lemma no_gap {Z : Set ℝ} {C : Set Z} (hC : IsPreconnected C) {p q : Z} (hp : p ∈ C) (hq : q ∈ C)
    {t : ℝ} (h₁ : p ≤ t) (h₂ : t ≤ q) : t ∈ Subtype.val '' C :=
  (hC.image _ continuous_subtypeVal.continuousOn).Icc_subset ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ ⟨h₁, h₂⟩

lemma no_gap' {Z : Set ℝ} {C : Set Z} (hC : IsPreconnected C) {p q : Z} (hp : p ∈ C) (hq : q ∈ C)
    {t : ℝ} (h₁ : p ≤ t) (h₂ : t ≤ q) : t ∈ Z := by
  obtain ⟨z, -, rfl⟩ := no_gap hC hp hq h₁ h₂
  exact z.2

/-- An interval in `Z` that contains `p` lies in the largest connected subset that contains `p`. -/
lemma interval_subset {Z J : Set ℝ} (hJ : IsPreconnected J) (sub : J ⊆ Z) {p : Z}
    (hp : (p : ℝ) ∈ J) : J ⊆ Subtype.val '' connectedComponent p := by
  have e : Subtype.val '' (Subtype.val ⁻¹' J : Set Z) = J := by
    rw [Subtype.image_preimage_coe, inter_eq_right.mpr sub]
  have con : IsPreconnected (Subtype.val ⁻¹' J : Set Z) :=
    IsInducing.subtypeVal.isPreconnected_image.mp (e.symm ▸ hJ)
  rw [← e]
  exact image_mono (con.subset_connectedComponent hp)

/-- The largest connected subsets of `X` are open intervals and single points. -/
lemma component_X (p : X) : connectedComponent p = {p} ∨
    ∃ n : ℕ, Subtype.val '' connectedComponent p = Ioo (3 * n : ℝ) (3 * n + 1) := by
  have con := isPreconnected_connectedComponent (x := p)
  have self := mem_connectedComponent (x := p)
  obtain ⟨n, ⟨h₁, h₂⟩ | h⟩ := mem_X.mp p.2
  · refine Or.inr ⟨n, Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨q, hq, rfl⟩
      constructor
      · by_contra! k
        have := no_gap' con hq self k h₁.le
        match n with
        | 0 => exact absurd (pos this) (by simp)
        | n + 1 =>
          push_cast at h₁ k this
          exact gap n (by linarith) (by linarith) (by intro e; linarith) this
      · by_contra! k
        exact gap n le_rfl (by linarith) (by intro e; linarith) (no_gap' con self hq h₂.le k)
    · exact interval_subset isPreconnected_Ioo
        (fun x hx => mem_X.mpr ⟨n, Or.inl hx⟩) ⟨h₁, h₂⟩
  · refine Or.inl (Subset.antisymm (fun q hq => ?_) (singleton_subset_iff.mpr self))
    by_contra ne
    rcases lt_or_gt_of_ne (fun e => ne (Subtype.ext e) : (q : ℝ) ≠ p) with k | k
    · have hm : max (q : ℝ) (3 * n + 1) < 3 * n + 2 := max_lt (h ▸ k) (by linarith)
      exact gap n (le_max_right _ _) (by linarith) hm.ne
        (no_gap' con hq self (le_max_left _ _) (by rw [h]; exact hm.le))
    · have hm : 3 * n + 2 < min (q : ℝ) (3 * n + 3) := lt_min (h ▸ k) (by linarith)
      exact gap n (by linarith) (min_le_right _ _) hm.ne'
        (no_gap' con self hq (by rw [h]; exact hm.le) (min_le_left _ _))

/-- The point `1` of `Y`. -/
def one : Y := ⟨1, mem_insert _ _⟩

/-- The largest connected subset of `Y` that contains `1` is `(0,1]`. -/
lemma component_Y : Subtype.val '' connectedComponent one = Ioc (0 : ℝ) 1 := by
  have con := isPreconnected_connectedComponent (x := one)
  have self := mem_connectedComponent (x := one)
  apply Subset.antisymm
  · rintro _ ⟨q, hq, rfl⟩
    rcases Y_cases q.2 with h | h
    · exact h
    · have big : (3 : ℝ) ≤ q := by rcases h with h | h <;> linarith [h.1]
      have : (3 : ℝ) ∈ Y := no_gap' con self hq (by change (1 : ℝ) ≤ 3; norm_num) big
      rcases this with h | h
      · norm_num at h
      · exact absurd h.1 three_notMem
  · refine interval_subset isPreconnected_Ioc (fun x hx => ?_) ⟨one_pos, le_rfl⟩
    rcases hx.2.eq_or_lt with h | h
    · exact Or.inl h
    · exact Or.inr ⟨low_mem hx.1 h, by intro e; have : x = 2 := e; linarith⟩

/-- Without the point `1` this subset is still connected. -/
lemma component_Y_minus : IsPreconnected (connectedComponent one \ {one}) := by
  apply IsInducing.subtypeVal.isPreconnected_image.mp
  rw [image_sdiff Subtype.val_injective, component_Y, image_singleton]
  have : Ioc (0 : ℝ) 1 \ {(one : ℝ)} = Ioo 0 1 := Ioc_sdiff_right
  rw [this]; exact isPreconnected_Ioo

/-- If one removes a point from an open interval, the rest is not connected. -/
lemma component_X_minus (p : X) (h : IsPreconnected (connectedComponent p \ {p})) :
    connectedComponent p = {p} := by
  rcases component_X p with k | ⟨n, k⟩
  · exact k
  have hp : (p : ℝ) ∈ Ioo (3 * n : ℝ) (3 * n + 1) := k ▸ ⟨p, mem_connectedComponent, rfl⟩
  obtain ⟨u, hu₁, hu₂⟩ := exists_between hp.1
  obtain ⟨v, hv₁, hv₂⟩ := exists_between hp.2
  obtain ⟨u, hu, rfl⟩ : u ∈ Subtype.val '' connectedComponent p :=
    k ▸ ⟨hu₁, hu₂.trans hp.2⟩
  obtain ⟨v, hv, rfl⟩ : v ∈ Subtype.val '' connectedComponent p :=
    k ▸ ⟨hp.1.trans hv₁, hv₂⟩
  obtain ⟨z, hz, e⟩ := no_gap h ⟨hu, fun e => hu₂.ne (congrArg Subtype.val e)⟩
    ⟨hv, fun e => hv₁.ne' (congrArg Subtype.val e)⟩ hu₂.le hv₁.le
  exact absurd (Subtype.ext e) hz.2

lemma image_component {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (h : A ≃ₜ B)
    (a : A) : h '' connectedComponent a = connectedComponent (h a) := by
  refine (h.continuous.image_connectedComponent_subset a).antisymm fun b hb => ?_
  refine ⟨h.symm b, ?_, h.apply_symm_apply b⟩
  have := h.symm.continuous.image_connectedComponent_subset (h a) ⟨b, hb, rfl⟩
  rwa [h.symm_apply_apply] at this

lemma not_homeomorphic : ¬ Nonempty (X ≃ₜ Y) := by
  rintro ⟨h⟩
  let k : Y ≃ₜ X := h.symm
  have minus : IsPreconnected (connectedComponent (k one) \ {k one}) := by
    rw [← image_component, ← image_singleton, ← image_sdiff k.injective]
    exact component_Y_minus.image k k.continuous.continuousOn
  have single := component_X_minus _ minus
  -- but `(0,1]` has more than one point
  obtain ⟨z, hz, e⟩ : (1 / 2 : ℝ) ∈ Subtype.val '' connectedComponent one := by
    rw [component_Y]; constructor <;> norm_num
  have : k z ∈ connectedComponent (k one) := image_component k one ▸ ⟨z, hz, rfl⟩
  rw [single] at this
  have : z = one := k.injective this
  rw [this] at e
  change (1 : ℝ) = 1 / 2 at e
  norm_num at e

/-- top.characterisations.false-bijection.witness. The two maps are continuous bijections between
the subspaces `X` and `Y` of the line, which are not homeomorphic. So the claim that two metrizable
spaces with continuous bijections in both directions are homeomorphic is false. -/
theorem falseBijection :
    (∃ F : X → Y, Continuous F ∧ Function.Bijective F ∧
      ∀ x : X, (F x : ℝ) = if (x : ℝ) = 2 then 1 else (x : ℝ)) ∧
    (∃ G : Y → X, Continuous G ∧ Function.Bijective G ∧
      ∀ y : Y, ((y : ℝ) ≤ 1 → (G y : ℝ) = y / 2) ∧
        (3 < (y : ℝ) → (y : ℝ) < 4 → (G y : ℝ) = (y - 2) / 2) ∧
        (5 ≤ (y : ℝ) → (G y : ℝ) = y - 3)) ∧
    ¬ Nonempty (X ≃ₜ Y) ∧
    ¬ ∀ (A B : Type u) [TopologicalSpace A] [TopologicalSpace B]
      [TopologicalSpace.MetrizableSpace A] [TopologicalSpace.MetrizableSpace B], (∃ F : A → B, Continuous F ∧ Function.Bijective F) →
      (∃ G : B → A, Continuous G ∧ Function.Bijective G) → Nonempty (A ≃ₜ B) := by
  have F : ∃ F : X → Y, Continuous F ∧ Function.Bijective F ∧
      ∀ x : X, (F x : ℝ) = if (x : ℝ) = 2 then 1 else (x : ℝ) :=
    ⟨f_bijOn.mapsTo.restrict, f_continuousOn.mapsToRestrict f_bijOn.mapsTo, f_bijOn.bijective,
      fun _ => rfl⟩
  have G : ∃ G : Y → X, Continuous G ∧ Function.Bijective G ∧
      ∀ y : Y, ((y : ℝ) ≤ 1 → (G y : ℝ) = y / 2) ∧
        (3 < (y : ℝ) → (y : ℝ) < 4 → (G y : ℝ) = (y - 2) / 2) ∧
        (5 ≤ (y : ℝ) → (G y : ℝ) = y - 3) :=
    ⟨g_bijOn.mapsTo.restrict, g_continuousOn.mapsToRestrict g_bijOn.mapsTo, g_bijOn.bijective,
      fun _ => ⟨fun h => g_low (by linarith), fun h k => g_mid (by linarith) (by linarith),
        fun h => g_high (by linarith)⟩⟩
  refine ⟨F, G, not_homeomorphic, fun claim => ?_⟩
  obtain ⟨F, cF, bF, -⟩ := F
  obtain ⟨G, cG, bG, -⟩ := G
  -- copies of the two spaces in the given universe
  let a : ULift.{u} X ≃ₜ X := Homeomorph.ulift
  let b : ULift.{u} Y ≃ₜ Y := Homeomorph.ulift
  have := a.isEmbedding.metrizableSpace
  have := b.isEmbedding.metrizableSpace
  obtain ⟨h⟩ := claim (ULift.{u} X) (ULift.{u} Y)
    ⟨b.symm ∘ F ∘ a, b.symm.continuous.comp (cF.comp a.continuous),
      b.symm.bijective.comp (bF.comp a.bijective)⟩
    ⟨a.symm ∘ G ∘ b, a.symm.continuous.comp (cG.comp b.continuous),
      a.symm.bijective.comp (bG.comp b.bijective)⟩
  exact not_homeomorphic ⟨a.symm.trans (h.trans b)⟩

end Arche.Lessons.Recognition.FalseBijection
