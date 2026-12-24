import Arche.Lessons.CoveringDimension.Inductive
import Arche.Lessons.CoveringDimension.Lebesgue
import Arche.Lessons.Simplicial.Brouwer

/-!
# Dimension and walls

Certifies `top.dimension.walls.proof`. The condition `dim X ≤ n` is `CovLE X (n + 1)`.
-/

noncomputable section
namespace Arche.Lessons.CoveringDimension.Walls
open Set Basic Shared Topology

/-- Condition (b): between `n + 1` pairs of disjoint closed sets there are walls
`L i = X ∖ (V i ∪ W i)` without a common point. -/
def HasWalls (n : ℕ) (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ A B : Fin (n + 1) → Set X, (∀ i, IsClosed (A i)) → (∀ i, IsClosed (B i)) →
    (∀ i, A i ∩ B i = ∅) → ∃ V W : Fin (n + 1) → Set X, (∀ i, IsOpen (V i)) ∧
      (∀ i, IsOpen (W i)) ∧ (∀ i, A i ⊆ V i) ∧ (∀ i, B i ⊆ W i) ∧ (∀ i, V i ∩ W i = ∅) ∧
      ⋂ i, (V i ∪ W i)ᶜ = ∅

variable {X : Type*} [MetricSpace X] {n : ℕ}

/-- Step 1. The wall with the number `i` avoids the part with the number `i`. -/
theorem walls_of_covLE [TopologicalSpace.SeparableSpace X] (h : CovLE X (n + 1)) :
    HasWalls n X := by
  obtain ⟨Z, hZ, hd⟩ := (((Inductive.inductive_dimension X).1 n).out 1 3).1 h
  intro A B hA hB hAB
  choose V W hV hW hVW hAV hBW hZi _ using fun i => Separation.separation (hA i) (hB i)
    (disjoint_iff_inter_eq_empty.2 (hAB i)) (hd i)
  refine ⟨V, W, hV, hW, hAV, hBW, fun i => disjoint_iff_inter_eq_empty.1 (hVW i),
    eq_empty_of_forall_notMem fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hZ ▸ mem_univ x)
  exact mem_iInter.1 hx i (hZi i hi)

/-- Step 2, with the indices `some 0, …, some n` and `none` for the last one. -/
theorem shrink_option (h : HasWalls n X) {U : Option (Fin (n + 1)) → Set X}
    (hU : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i) :
    ∃ G : Option (Fin (n + 1)) → Set X, IsShrinking U G ∧ ∀ x, ∃ i, x ∉ G i := by
  obtain ⟨F, hF, hFU⟩ := Shrinking.smaller hU hc
  obtain ⟨V, W, hV, hW, hAV, hBW, hVW, hL⟩ := h (fun i => closure (F (some i)))
    (fun i => (U (some i))ᶜ) (fun i => isClosed_closure) (fun i => (hU _).isClosed_compl)
    fun i => eq_empty_of_forall_notMem fun x hx => hx.2 (hFU _ hx.1)
  have hVW' : ∀ i x, x ∈ V i → x ∉ W i := fun i x h1 h2 =>
    (hVW i ▸ (⟨h1, h2⟩ : x ∈ V i ∩ W i) : x ∈ (∅ : Set X))
  refine ⟨fun i => i.elim (U none ∩ ⋃ j, W j) V, ⟨?_, fun x => ?_, ?_⟩, fun x => ?_⟩
  · rintro (_ | i)
    exacts [(hU _).inter (isOpen_iUnion hW), hV i]
  · by_cases hx : ∃ i, x ∈ V i
    · obtain ⟨i, hi⟩ := hx
      exact ⟨some i, hi⟩
    push Not at hx
    obtain ⟨_ | i, hi⟩ := hF.cover x
    · -- `x` is not on all walls, so it is in some `W i`
      have : ∃ i, x ∈ W i := by
        by_contra! hn
        have : x ∈ ⋂ i, (V i ∪ W i)ᶜ := mem_iInter.2 fun i hi => hi.elim (hx i) (hn i)
        rw [hL] at this
        exact this
      exact ⟨none, hF.sub _ hi, mem_iUnion.2 this⟩
    · exact absurd (hAV i (subset_closure hi)) (hx i)
  · rintro (_ | i)
    · exact inter_subset_left
    · intro x hx
      by_contra hn
      exact hVW' i x hx (hBW i hn)
  · by_contra! hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hx none).2
    exact hVW' i x (hx (some i)) hi

/-- Step 2 for any list of `n + 2` sets. -/
theorem shrink_card (h : HasWalls n X) {κ : Type*} [Fintype κ] (hκ : Fintype.card κ = n + 2)
    {U : κ → Set X} (hU : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i) :
    ∃ G : κ → Set X, IsShrinking U G ∧ ∀ x, ∃ i, x ∉ G i := by
  let e : κ ≃ Option (Fin (n + 1)) := Fintype.equivOfCardEq (by simp [hκ])
  obtain ⟨G, hG, hn⟩ := shrink_option h (U := fun i => U (e.symm i)) (fun i => hU _) fun x => by
    obtain ⟨i, hi⟩ := hc x
    exact ⟨e i, by simpa using hi⟩
  refine ⟨fun i => G (e i), ⟨fun i => hG.isOpen _, fun x => ?_, fun i => ?_⟩, fun x => ?_⟩
  · obtain ⟨i, hi⟩ := hG.cover x
    exact ⟨e.symm i, by simpa using hi⟩
  · simpa using hG.sub (e i)
  · obtain ⟨i, hi⟩ := hn x
    exact ⟨e.symm i, by simpa using hi⟩

/-- Step 3 for one set `J` of `n + 2` indices: afterwards no point is in all sets with an index
in `J`. -/
theorem shrink_one (h : HasWalls n X) {ι : Type*} {U : ι → Set X} (hU : ∀ i, IsOpen (U i))
    (hc : ∀ x, ∃ i, x ∈ U i) (J : Finset ι) (hJ : J.card = n + 2) :
    ∃ V : ι → Set X, IsShrinking U V ∧ ∀ x, ∃ i ∈ J, x ∉ V i := by
  classical
  obtain ⟨l, hl⟩ : J.Nonempty := Finset.card_pos.1 (by omega)
  -- the sets `U j`, and `U l` together with all sets outside of `J`
  obtain ⟨G, hG, hn⟩ := shrink_card h (κ := J) (by simpa using hJ)
    (U := fun j => if j.1 = l then U l ∪ ⋃ (i) (_ : i ∉ J), U i else U j)
    (fun j => by
      split_ifs
      · exact (hU l).union (isOpen_iUnion fun i => isOpen_iUnion fun _ => hU i)
      · exact hU j) fun x => by
      obtain ⟨i, hi⟩ := hc x
      by_cases hiJ : i ∈ J
      · refine ⟨⟨i, hiJ⟩, ?_⟩
        dsimp only
        split_ifs with hil
        · exact Or.inl (hil ▸ hi)
        · exact hi
      · refine ⟨⟨l, hl⟩, ?_⟩
        rw [ite_eq_left rfl]
        exact Or.inr (mem_iUnion₂.2 ⟨i, hiJ, hi⟩)
  refine ⟨fun i => if hi : i ∈ J then G ⟨i, hi⟩ ∩ U i else U i, ⟨fun i => ?_, fun x => ?_,
    fun i => ?_⟩, fun x => ?_⟩
  · split_ifs with hi
    exacts [(hG.isOpen _).inter (hU i), hU i]
  · obtain ⟨⟨j, hj⟩, hx⟩ := hG.cover x
    by_cases hxj : x ∈ U j
    · exact ⟨j, by rw [dite_eq_left hj]; exact ⟨hx, hxj⟩⟩
    · have hs := hG.sub _ hx
      dsimp only at hs
      split_ifs at hs with hjl
      · rcases hs with hs | hs
        · exact absurd (hjl ▸ hs) hxj
        · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hs
          exact ⟨i, by rw [dite_eq_right hi]; exact hxi⟩
      · exact absurd hs hxj
  · split_ifs
    exacts [inter_subset_right, subset_rfl]
  · obtain ⟨⟨j, hj⟩, hx⟩ := hn x
    exact ⟨j, hj, by beta_reduce; rw [dite_eq_left hj]; exact fun h => hx h.1⟩

/-- Step 3. Do this for all `J`, one after the other. -/
theorem covLE_of_walls (h : HasWalls n X) : CovLE X (n + 1) := by
  classical
  intro k U hU hc
  have key : ∀ P : Finset (Finset (Fin k)), (∀ J ∈ P, J.card = n + 2) →
      ∃ V : Fin k → Set X, IsShrinking U V ∧ ∀ J ∈ P, ∀ x, ∃ i ∈ J, x ∉ V i := by
    intro P
    induction P using Finset.induction_on with
    | empty => exact fun _ => ⟨U, ⟨hU, hc, fun _ => subset_rfl⟩, by simp⟩
    | insert J P _ ih =>
      intro hP
      obtain ⟨V, hV, hn⟩ := ih fun J hJ => hP J (Finset.mem_insert_of_mem hJ)
      obtain ⟨V', hV', hn'⟩ := shrink_one h hV.isOpen hV.cover J (hP J (Finset.mem_insert_self _ _))
      refine ⟨V', ⟨hV'.isOpen, hV'.cover, fun i => (hV'.sub i).trans (hV.sub i)⟩, ?_⟩
      intro K hK x
      rcases Finset.mem_insert.1 hK with rfl | hK
      · exact hn' x
      · obtain ⟨i, hi, hx⟩ := hn K hK x
        exact ⟨i, hi, fun h => hx (hV'.sub i h)⟩
  obtain ⟨V, hV, hn⟩ := key (Finset.powersetCard (n + 2) Finset.univ) fun J hJ =>
    (Finset.mem_powersetCard.1 hJ).2
  exact ⟨V, hV, ordLE_iff_finset.2 fun J hJ x =>
    hn J (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hJ⟩) x⟩

/-- The signed distance from a wall is continuous, positive on `V`, negative on `W`. -/
theorem signed_distance {V W : Set X} (hV : IsOpen V) (hW : IsOpen W) (hVW : V ∩ W = ∅) :
    ∃ h : X → ℝ, Continuous h ∧ (∀ x ∈ V, 0 < h x) ∧ (∀ x ∈ W, h x < 0) ∧
      ∀ x, h x = 0 → x ∈ (V ∪ W)ᶜ := by
  classical
  let L : Set X := (V ∪ W)ᶜ
  have hL : IsClosed L := (hV.union hW).isClosed_compl
  let h : X → ℝ := fun x => if x ∈ V then dst L x else if x ∈ W then - dst L x else 0
  have dVW : ∀ x ∈ W, x ∉ V := fun x h2 h1 =>
    (hVW ▸ (⟨h1, h2⟩ : x ∈ V ∩ W) : x ∈ (∅ : Set X))
  have eV : ∀ x ∈ V, h x = dst L x := fun x hx => ite_eq_left hx
  have eW : ∀ x ∈ W, h x = - dst L x := fun x hx => by
    simp only [h]; rw [ite_eq_right (dVW x hx), ite_eq_left hx]
  have eL : ∀ x ∈ L, h x = 0 := fun x hx => by
    simp only [h]; rw [ite_eq_right fun h => hx (Or.inl h), ite_eq_right fun h => hx (Or.inr h)]
  have pos : ∀ x ∉ L, 0 < dst L x := fun x hx => dst_pos.2 (by rwa [hL.closure_eq])
  have pV : ∀ x ∈ V, 0 < h x := fun x hx => by
    rw [eV x hx]; exact pos x fun h => h (Or.inl hx)
  have pW : ∀ x ∈ W, h x < 0 := fun x hx => by
    rw [eW x hx, neg_lt_zero]; exact pos x fun h => h (Or.inr hx)
  have habs : ∀ x, |h x| = dst L x := fun x => by
    by_cases h1 : x ∈ V
    · rw [eV x h1, abs_of_nonneg (dst_nonneg _ _)]
    by_cases h2 : x ∈ W
    · rw [eW x h2, abs_neg, abs_of_nonneg (dst_nonneg _ _)]
    have hx : x ∈ L := fun h => h.elim h1 h2
    rw [eL x hx, abs_zero, dst_eq_zero.2 (subset_closure hx)]
  refine ⟨h, continuous_iff_continuousAt.2 fun x => ?_, pV, pW, fun x hx h' => ?_⟩
  · by_cases h1 : x ∈ V
    · exact (dst_continuous L).continuousAt.congr
        (Filter.eventually_of_mem (hV.mem_nhds h1) fun y hy => (eV y hy).symm)
    by_cases h2 : x ∈ W
    · exact (dst_continuous L).neg.continuousAt.congr
        (Filter.eventually_of_mem (hW.mem_nhds h2) fun y hy => (eW y hy).symm)
    have hx : x ∈ L := fun h => h.elim h1 h2
    rw [ContinuousAt, eL x hx]
    refine (tendsto_zero_iff_abs_tendsto_zero _).2 ?_
    have := (dst_continuous L).tendsto x
    rw [dst_eq_zero.2 (subset_closure hx)] at this
    exact this.congr fun y => (habs y).symm
  · rcases h' with h' | h'
    · exact (pV x h').ne' hx
    · exact (pW x h').ne hx

/-- Brouwer's theorem for the cube `[0,1]^N`. -/
theorem cube_brouwer {N : ℕ} (f : Lebesgue.Cube N → Lebesgue.Cube N) (hf : Continuous f) :
    ∃ x, f x = x := by
  obtain ⟨e⟩ := Lebesgue.exists_homeomorph (a := fun _ : Fin N => (0 : ℝ)) (b := fun _ => 1)
    fun _ => one_pos
  obtain ⟨y, hy⟩ := Simplicial.Brouwer.brouwer (C := Icc (fun _ : Fin N => (0 : ℝ)) fun _ => 1)
    (nonempty_Icc.2 fun _ => zero_le_one) isCompact_Icc (convex_Icc _ _)
    (fun y => e (f (e.symm y))) (e.continuous.comp (hf.comp e.symm.continuous))
  exact ⟨e.symm y, by rw [e.eq_symm_apply]; exact hy⟩

/-- Step 4. All walls between opposite faces of a cube have a common point. -/
theorem cube_walls {V W : Fin (n + 1) → Set (Lebesgue.Cube (n + 1))} (hV : ∀ i, IsOpen (V i))
    (hW : ∀ i, IsOpen (W i)) (hA : ∀ i, {x | x i = 0} ⊆ V i) (hB : ∀ i, {x | x i = 1} ⊆ W i)
    (hVW : ∀ i, V i ∩ W i = ∅) : (⋂ i, (V i ∪ W i)ᶜ).Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  choose h hc hp hm hz using fun i => signed_distance (hV i) (hW i) (hVW i)
  -- `M x` is the maximum of the `|h i x|`
  let M : Lebesgue.Cube (n + 1) → ℝ := fun x => ‖fun i => h i x‖
  have Mc : Continuous M := (continuous_pi hc).norm
  have hM : ∀ i x, |h i x| ≤ M x := fun i x => norm_le_pi_norm (fun i => h i x) i
  have Mpos : ∀ x, 0 < M x := fun x => by
    refine norm_pos_iff.2 fun h0 => ?_
    have : x ∈ ⋂ i, (V i ∪ W i)ᶜ := mem_iInter.2 fun i => hz i x (congrFun h0 i)
    rw [hne] at this
    exact this
  let f : Lebesgue.Cube (n + 1) → Lebesgue.Cube (n + 1) := fun x i =>
    ⟨1 / 2 * (1 + h i x / M x), by
      have h1 := abs_le.1 (hM i x)
      have h2 : -1 ≤ h i x / M x := by rw [le_div_iff₀ (Mpos x)]; linarith [h1.1]
      have h3 : h i x / M x ≤ 1 := by rw [div_le_iff₀ (Mpos x)]; linarith [h1.2]
      constructor <;> linarith⟩
  have fc : Continuous f := continuous_pi fun i => Continuous.subtype_mk
    (continuous_const.mul (continuous_const.add ((hc i).div Mc fun x => (Mpos x).ne'))) _
  obtain ⟨x, hx⟩ := cube_brouwer f fc
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => |h i x|
  have hMi : M x = |h i x| := le_antisymm
    ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun j => hi j) (hM i x)
  have hxi : (x i : ℝ) = 1 / 2 * (1 + h i x / M x) := by rw [← congrFun hx i]
  rcases abs_choice (h i x) with ha | ha
  · -- `h i x = M x`, so `x i = 1`
    rw [← ha, ← hMi, div_self (Mpos x).ne'] at hxi
    have h1 : x i = 1 := Subtype.ext (by rw [hxi]; norm_num)
    have := hm i x (hB i h1)
    linarith [Mpos x]
  · have h2 : h i x = - M x := by linarith
    rw [h2, neg_div, div_self (Mpos x).ne'] at hxi
    have h1 : x i = 0 := Subtype.ext (by rw [hxi]; norm_num)
    have := hp i x (hA i h1)
    linarith [Mpos x]

/-- `top.dimension.walls.proof`. For a separable metric space `X` and `n ≥ 0`, `dim X ≤ n`
(that is `CovLE X (n + 1)`) if and only if between any `n + 1` pairs of disjoint closed sets
there are walls without a common point. In the cube `[0,1]^(n+1)` all walls between the `n + 1`
pairs of opposite faces have a common point, so condition (b) fails for it. -/
theorem walls (n : ℕ) :
    (∀ (X : Type*) [MetricSpace X] [TopologicalSpace.SeparableSpace X],
      CovLE X (n + 1) ↔ HasWalls n X) ∧
    (∀ V W : Fin (n + 1) → Set (Lebesgue.Cube (n + 1)), (∀ i, IsOpen (V i)) →
      (∀ i, IsOpen (W i)) → (∀ i, {x | x i = 0} ⊆ V i) → (∀ i, {x | x i = 1} ⊆ W i) →
      (∀ i, V i ∩ W i = ∅) → (⋂ i, (V i ∪ W i)ᶜ).Nonempty) ∧
    ¬ HasWalls n (Lebesgue.Cube (n + 1)) := by
  refine ⟨fun X _ _ => ⟨walls_of_covLE, covLE_of_walls⟩,
    fun V W hV hW hA hB h => cube_walls hV hW hA hB h, fun h => ?_⟩
  obtain ⟨V, W, hV, hW, hA, hB, hVW, he⟩ := h (fun i => {x | x i = 0}) (fun i => {x | x i = 1})
    (fun i => isClosed_eq (continuous_apply i) continuous_const)
    (fun i => isClosed_eq (continuous_apply i) continuous_const)
    fun i => eq_empty_of_forall_notMem fun x hx => zero_ne_one (hx.1.symm.trans hx.2)
  exact (cube_walls hV hW hA hB hVW).ne_empty he

end Arche.Lessons.CoveringDimension.Walls
