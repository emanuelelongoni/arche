import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! The components and the path components of a space, and when they are open. -/

namespace Arche.Lessons.Next.N4Pieces.Components

open Set Topology

section General

variable {X : Type*} [TopologicalSpace X]

/-- The union of all connected subsets that contain `x`. -/
def C (x : X) : Set X := ⋃₀ {A | IsConnected A ∧ x ∈ A}

/-- The set of all points to which a path leads from `x`. -/
def P (x : X) : Set X := {y | ∃ γ : C(unitInterval, X), γ 0 = x ∧ γ 1 = y}

/-- The set `C x` is the one that Mathlib calls the connected component of `x`. -/
lemma C_eq (x : X) : C x = connectedComponent x := by
  apply subset_antisymm
  · exact sUnion_subset fun A hA => hA.1.isPreconnected.subset_connectedComponent hA.2
  · exact subset_sUnion_of_mem ⟨isConnected_connectedComponent, mem_connectedComponent⟩

/-! Step 1 -/

lemma mem_C (x : X) : x ∈ C x := ⟨{x}, ⟨isConnected_singleton, rfl⟩, rfl⟩

lemma C_connected (x : X) : IsConnected (C x) :=
  ⟨⟨x, mem_C x⟩, isPreconnected_sUnion x _ (fun _ hA => hA.2) fun _ hA => hA.1.isPreconnected⟩

lemma subset_C {x : X} {A : Set X} (hA : IsConnected A) (hx : x ∈ A) : A ⊆ C x :=
  subset_sUnion_of_mem ⟨hA, hx⟩

lemma C_closed (x : X) : IsClosed (C x) :=
  isClosed_of_closure_subset (subset_C (C_connected x).closure (subset_closure (mem_C x)))

lemma C_eq_of_mem {x z : X} (hz : z ∈ C x) : C x = C z := by
  have h : C x ⊆ C z := subset_C (C_connected x) hz
  exact h.antisymm (subset_C (C_connected z) (h (mem_C x)))

lemma C_divide (x y : X) : C x = C y ∨ Disjoint (C x) (C y) := by
  rw [or_iff_not_imp_right, not_disjoint_iff]
  rintro ⟨z, hx, hy⟩
  exact (C_eq_of_mem hx).trans (C_eq_of_mem hy).symm

/-! Step 2 -/

lemma mem_P {x y : X} : y ∈ P x ↔ Joined x y :=
  ⟨fun ⟨γ, h0, h1⟩ => ⟨⟨γ, h0, h1⟩⟩, fun ⟨γ⟩ => ⟨γ.toContinuousMap, γ.source, γ.target⟩⟩

lemma self_mem_P (x : X) : x ∈ P x := mem_P.2 (Joined.refl x)

lemma P_eq_of_mem {x z : X} (hz : z ∈ P x) : P x = P z := by
  rw [mem_P] at hz
  ext y
  rw [mem_P, mem_P]
  exact ⟨fun h => hz.symm.trans h, fun h => hz.trans h⟩

lemma P_divide (x y : X) : P x = P y ∨ Disjoint (P x) (P y) := by
  rw [or_iff_not_imp_right, not_disjoint_iff]
  rintro ⟨z, hx, hy⟩
  exact (P_eq_of_mem hx).trans (P_eq_of_mem hy).symm

/-- A path that starts at `x` stays in `P x`: each of its points is reached by a part of it. -/
lemma P_pathConnected (x : X) : IsPathConnected (P x) := by
  refine ⟨x, self_mem_P x, fun {y} hy => ?_⟩
  obtain ⟨γ, h0, h1⟩ := hy
  refine ⟨⟨γ, h0, h1⟩, fun t => ?_⟩
  refine ⟨⟨fun s => γ (t * s), by fun_prop⟩, ?_, ?_⟩
  · simp [h0]
  · simp

lemma P_subset_C (x : X) : P x ⊆ C x :=
  subset_C (P_pathConnected x).isConnected (self_mem_P x)

/-! Step 3 -/

/-- Every point has a path connected neighbourhood. -/
def Walkable (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ W ∈ 𝓝 x, IsPathConnected W

lemma P_open (h : Walkable X) (x : X) : IsOpen (P x) := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  obtain ⟨W, hW, hp⟩ := h y
  refine Filter.mem_of_superset hW fun w hw => ?_
  exact mem_P.2 ((mem_P.1 hy).trans (hp.joinedIn y (mem_of_mem_nhds hW) w hw).joined)

lemma P_compl_open (h : Walkable X) (x : X) : IsOpen (P x)ᶜ := by
  have : (P x)ᶜ = ⋃ y ∈ (P x)ᶜ, P y := by
    ext z
    simp only [mem_iUnion, exists_prop]
    refine ⟨fun hz => ⟨z, hz, self_mem_P z⟩, ?_⟩
    rintro ⟨y, hy, hz⟩ hzx
    exact hy ((P_eq_of_mem hzx).trans (P_eq_of_mem hz).symm ▸ self_mem_P y)
  rw [this]
  exact isOpen_biUnion fun y _ => P_open h y

lemma P_eq_C (h : Walkable X) (x : X) : P x = C x := by
  refine (P_subset_C x).antisymm fun z hz => ?_
  by_contra hn
  obtain ⟨w, -, h1, h2⟩ := (C_connected x).isPreconnected _ _ (P_open h x) (P_compl_open h x)
    (fun w _ => em _) ⟨x, mem_C x, self_mem_P x⟩ ⟨z, hz, hn⟩
  exact h2 h1

lemma C_open (h : Walkable X) (x : X) : IsOpen (C x) := P_eq_C h x ▸ P_open h x

lemma open_iff (h : Walkable X) (U : Set X) :
    IsOpen U ↔ ∀ x, IsOpen (Subtype.val ⁻¹' U : Set (C x)) := by
  refine ⟨fun hU x => hU.preimage continuous_subtypeVal, fun hU => ?_⟩
  have : U = ⋃ x, (Subtype.val '' (Subtype.val ⁻¹' U : Set (C x)) : Set X) := by
    ext z
    simp only [Subtype.image_preimage_coe, mem_iUnion, mem_inter_iff]
    exact ⟨fun hz => ⟨z, mem_C z, hz⟩, fun ⟨_, _, hz⟩ => hz⟩
  rw [this]
  exact isOpen_iUnion fun x => (C_open h x).isOpenMap_subtypeVal _ (hU x)

/-- The sets `V i` are the components, there are as many as indices, and the components are open and
path connected. -/
abbrev ArePieces {ι : Type*} (V : ι → Set X) : Prop :=
  (∀ i, ∀ x ∈ V i, connectedComponent x = V i) ∧
    Nat.card (ConnectedComponents X) = Nat.card ι ∧
    ∀ x : X, IsOpen (connectedComponent x) ∧
      ∀ y ∈ connectedComponent x, JoinedIn (connectedComponent x) x y

/-- Not a part of the statement, but used by the atoms that count components: a space that is the
union of finitely many disjoint open path connected sets has these as its components. -/
theorem pieces {ι : Type*} [Finite ι] (V : ι → Set X) (ho : ∀ i, IsOpen (V i))
    (hp : ∀ i, IsPathConnected (V i)) (hd : ∀ x i j, x ∈ V i → x ∈ V j → i = j)
    (hc : ∀ x, ∃ i, x ∈ V i) : ArePieces V := by
  -- the complement of a piece is the union of the others
  have hcl : ∀ i, IsOpen (V i)ᶜ := fun i => by
    have : (V i)ᶜ = ⋃ j ∈ {j | j ≠ i}, V j := by
      ext z
      simp only [mem_iUnion, exists_prop, mem_ofPred_eq, mem_compl_iff]
      constructor
      · intro hz
        obtain ⟨j, hj⟩ := hc z
        exact ⟨j, fun e => hz (e ▸ hj), hj⟩
      · rintro ⟨j, hji, hj⟩ hz
        exact hji (hd z j i hj hz)
    rw [this]
    exact isOpen_biUnion fun j _ => ho j
  have h1 : ∀ i, ∀ x ∈ V i, connectedComponent x = V i := fun i x hx => by
    refine Subset.antisymm (fun z hz => ?_)
      ((hp i).isConnected.isPreconnected.subset_connectedComponent hx)
    by_contra hn
    obtain ⟨w, -, h1, h2⟩ := isPreconnected_connectedComponent _ _ (ho i) (hcl i)
      (fun w _ => em _) ⟨x, mem_connectedComponent, hx⟩ ⟨z, hz, hn⟩
    exact h2 h1
  refine ⟨h1, ?_, fun x => ?_⟩
  · choose p hp' using fun i => (hp i).nonempty
    refine (Nat.card_congr (Equiv.ofBijective
      (fun i => (p i : ConnectedComponents X)) ⟨fun i j hij => ?_, fun c => ?_⟩)).symm
    · have := ConnectedComponents.coe_eq_coe.1 hij
      rw [h1 i _ (hp' i), h1 j _ (hp' j)] at this
      exact hd _ i j (hp' i) (this ▸ hp' i)
    · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      obtain ⟨i, hi⟩ := hc x
      exact ⟨i, ConnectedComponents.coe_eq_coe.2 (by rw [h1 i _ (hp' i), h1 i _ hi])⟩
  · obtain ⟨i, hi⟩ := hc x
    rw [h1 i x hi]
    exact ⟨ho i, fun y hy => (hp i).joinedIn x hi y hy⟩

end General

/-! Step 4 -/

/-- Around each point of an open set there is a ball, and segments join the points of a ball. -/
lemma walkable_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}
    (hU : IsOpen U) : Walkable U := by
  rintro ⟨x, hx⟩
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hU x hx
  have hp : IsPathConnected (Metric.ball x r) :=
    (convex_ball x r).isPathConnected ⟨x, Metric.mem_ball_self hr⟩
  exact ⟨Subtype.val ⁻¹' Metric.ball x r,
    (Metric.isOpen_ball.preimage continuous_subtypeVal).mem_nhds (Metric.mem_ball_self hr),
    hp.preimage_coe hb⟩

/-- A nonempty open interval, bounded or not. -/
def OpenInterval (A : Set ℝ) : Prop :=
  (∃ a b, a < b ∧ A = Ioo a b) ∨ (∃ a, A = Ioi a) ∨ (∃ b, A = Iio b) ∨ A = univ

/-- A nonempty connected open set of real numbers contains with two numbers all between them, and
it has no least and no greatest element. So it is an open interval. -/
lemma openInterval {A : Set ℝ} (hA : IsConnected A) (ho : IsOpen A) : OpenInterval A := by
  have hb : ∀ {a c b}, a ∈ A → b ∈ A → a ≤ c → c ≤ b → c ∈ A := fun ha hb h1 h2 =>
    (isPreconnected_iff_ordConnected.1 hA.isPreconnected).out ha hb ⟨h1, h2⟩
  have lo : BddBelow A → ∀ x, sInf A < x → ∃ a ∈ A, a < x := fun _ x hx =>
    exists_lt_of_csInf_lt hA.nonempty hx
  have hi : BddAbove A → ∀ x, x < sSup A → ∃ a ∈ A, x < a := fun _ x hx =>
    exists_lt_of_lt_csSup hA.nonempty hx
  have lo' : BddBelow A → A ⊆ Ioi (sInf A) := fun h => by
    rw [← interior_Ici, ← ho.interior_eq]
    exact interior_mono (by rw [ho.interior_eq]; exact fun x hx => csInf_le h hx)
  have hi' : BddAbove A → A ⊆ Iio (sSup A) := fun h => by
    rw [← interior_Iic, ← ho.interior_eq]
    exact interior_mono (by rw [ho.interior_eq]; exact fun x hx => le_csSup h hx)
  by_cases h1 : BddBelow A <;> by_cases h2 : BddAbove A
  · obtain ⟨z, hz⟩ := hA.nonempty
    refine Or.inl ⟨sInf A, sSup A, (lo' h1 hz).trans (hi' h2 hz), ?_⟩
    refine Subset.antisymm (fun x hx => ⟨lo' h1 hx, hi' h2 hx⟩) fun x hx => ?_
    obtain ⟨a, ha, hax⟩ := lo h1 x hx.1
    obtain ⟨b, hb', hxb⟩ := hi h2 x hx.2
    exact hb ha hb' hax.le hxb.le
  · refine Or.inr (Or.inl ⟨sInf A, Subset.antisymm (lo' h1) fun x hx => ?_⟩)
    obtain ⟨a, ha, hax⟩ := lo h1 x hx
    obtain ⟨b, hb', hxb⟩ := not_bddAbove_iff.1 h2 x
    exact hb ha hb' hax.le hxb.le
  · refine Or.inr (Or.inr (Or.inl ⟨sSup A, Subset.antisymm (hi' h2) fun x hx => ?_⟩))
    obtain ⟨a, ha, hax⟩ := not_bddBelow_iff.1 h1 x
    obtain ⟨b, hb', hxb⟩ := hi h2 x hx
    exact hb ha hb' hax.le hxb.le
  · refine Or.inr (Or.inr (Or.inr (eq_univ_of_forall fun x => ?_)))
    obtain ⟨a, ha, hax⟩ := not_bddBelow_iff.1 h1 x
    obtain ⟨b, hb', hxb⟩ := not_bddAbove_iff.1 h2 x
    exact hb ha hb' hax.le hxb.le

/-- Different components of an open set of the line contain different rational numbers. -/
lemma line {U : Set ℝ} (hU : IsOpen U) :
    ∃ F : Set (Set ℝ), F = range (fun x : U => ((↑) '' C x : Set ℝ)) ∧ F.Countable ∧
      F.PairwiseDisjoint id ∧ (∀ A ∈ F, A.Nonempty ∧ OpenInterval A) ∧ ⋃₀ F = U := by
  have hw := walkable_open hU
  have hop : ∀ x : U, IsOpen ((↑) '' C x : Set ℝ) := fun x =>
    hU.isOpenMap_subtypeVal _ (C_open hw x)
  have hdis : (range (fun x : U => ((↑) '' C x : Set ℝ))).PairwiseDisjoint id := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne
    rcases C_divide x y with h | h
    · exact absurd (by simp only [h]) hne
    · exact (disjoint_image_iff Subtype.val_injective).2 h
  refine ⟨_, rfl, ?_, hdis, ?_, ?_⟩
  · have hq : ∀ A : range (fun x : U => ((↑) '' C x : Set ℝ)), ∃ q : ℚ, (q : ℝ) ∈ A.1 := by
      rintro ⟨_, x, rfl⟩
      exact Rat.denseRange_cast.exists_mem_open (hop x) ⟨x, x, mem_C x, rfl⟩
    choose q hq using hq
    refine countable_coe_iff.1 (Function.Injective.countable (f := q) fun A B hAB => ?_)
    by_contra hne
    exact disjoint_left.1 (hdis A.2 B.2 fun h => hne (Subtype.ext h)) (hq A) (hAB ▸ hq B)
  · rintro _ ⟨x, rfl⟩
    exact ⟨⟨x, x, mem_C x, rfl⟩,
      openInterval ((C_connected x).image _ continuous_subtypeVal.continuousOn) (hop x)⟩
  · ext z
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, y, -, rfl⟩
      exact y.2
    · exact fun hz => ⟨_, ⟨⟨z, hz⟩, rfl⟩, ⟨z, hz⟩, mem_C _, rfl⟩

/-- top.connected.components.proof. Parts (a) to (d), with `C x` the union of the connected subsets
that contain `x` and `P x` the set of the points that paths reach from `x`. -/
theorem components :
    (∀ (X : Type*) [TopologicalSpace X],
      -- (a)
      (∀ x : X, x ∈ C x ∧ IsConnected (C x) ∧ IsClosed (C x) ∧
        ∀ A : Set X, IsConnected A → x ∈ A → A ⊆ C x) ∧
      (∀ x y : X, C x = C y ∨ Disjoint (C x) (C y)) ∧
      -- (b)
      (∀ x : X, x ∈ P x ∧ IsPathConnected (P x) ∧ P x ⊆ C x) ∧
      (∀ x y : X, P x = P y ∨ Disjoint (P x) (P y)) ∧
      -- (c)
      ((∀ x : X, ∃ W ∈ 𝓝 x, IsPathConnected W) →
        (∀ x : X, P x = C x ∧ IsOpen (C x)) ∧
        ∀ U : Set X, IsOpen U ↔ ∀ x, IsOpen (Subtype.val ⁻¹' U : Set (C x)))) ∧
    -- (d)
    (∀ (n : ℕ) (U : Set (EuclideanSpace ℝ (Fin n))), IsOpen U → ∀ x : U,
      IsOpen ((↑) '' C x : Set (EuclideanSpace ℝ (Fin n))) ∧
      ∀ y ∈ C x, ∀ z ∈ C x, JoinedIn (C x) y z) ∧
    (∀ U : Set ℝ, IsOpen U →
      ∃ F : Set (Set ℝ), F = range (fun x : U => ((↑) '' C x : Set ℝ)) ∧ F.Countable ∧
        F.PairwiseDisjoint id ∧ (∀ A ∈ F, A.Nonempty ∧ OpenInterval A) ∧ ⋃₀ F = U ∧
        (U = ∅ → F = ∅)) := by
  refine ⟨fun X _ => ⟨fun x => ⟨mem_C x, C_connected x, C_closed x, fun A => subset_C⟩, C_divide,
    fun x => ⟨self_mem_P x, P_pathConnected x, P_subset_C x⟩, P_divide,
    fun h => ⟨fun x => ⟨P_eq_C h x, C_open h x⟩, open_iff h⟩⟩, fun n U hU x => ?_, fun U hU => ?_⟩
  · have hw := walkable_open hU
    refine ⟨hU.isOpenMap_subtypeVal _ (C_open hw x), ?_⟩
    rw [← P_eq_C hw x]
    exact fun y hy z hz => (P_pathConnected x).joinedIn y hy z hz
  · obtain ⟨F, h0, h1, h2, h3, h4⟩ := line hU
    refine ⟨F, h0, h1, h2, h3, h4, fun he => ?_⟩
    subst he
    rw [h0, range_eq_empty_iff]
    infer_instance

end Arche.Lessons.Next.N4Pieces.Components
