import Arche.Developments.ArrowsBetween.Claim1
import Arche.Lessons.First.W4Topology.ThreePoints

set_option autoImplicit false

namespace Arche.Developments.ArrowsBetween.Claim3

/-!
Certificate for the claim `m3` of `dev.top.nearness.preorders.arrows-between-points`, stated in
"Twenty-nine". The three points `1, 2, 3` are `0, 1, 2` here.

The topologies are counted by the tables of their relations. The kernel goes through the tables.
`Spec t x y` says that every open set that contains `x` contains `y` (in the text `x ≤ y`).
-/

open Set Topology Arche.Lessons.First.W4Topology Preorders ThreePoints

/-- Some open set contains exactly one of the two points. -/
def ToldApart {X : Type*} (t : TopologicalSpace X) (x y : X) : Prop :=
  ∃ U, IsOpen[t] U ∧ Xor (x ∈ U) (y ∈ U)

/-- The class of `x`: all `y` with `x ≤ y` and `y ≤ x`. -/
def classOf {X : Type*} (t : TopologicalSpace X) (x : X) : Set X := {y | Spec t x y ∧ Spec t y x}

/-- The number of classes. -/
noncomputable def numClasses {X : Type*} (t : TopologicalSpace X) : ℕ := (range (classOf t)).ncard

/-- The number of pairs `x ≠ y` with `x ≤ y`. -/
noncomputable def numPairs {X : Type*} (t : TopologicalSpace X) : ℕ :=
  {p : X × X | p.1 ≠ p.2 ∧ Spec t p.1 p.2}.ncard

/-- The table is reflexive and transitive. -/
abbrev PreTab {n : ℕ} (r : Fin n → Fin n → Bool) : Prop :=
  (∀ x, r x x = true) ∧ ∀ x y z, r x y = true → r y z = true → r x z = true

/-- Topologies on `n` points are the same as tables of preorders. -/
noncomputable def tab (n : ℕ) :
    {r : Fin n → Fin n → Bool // PreTab r} ≃ TopologicalSpace (Fin n) where
  toFun r := upTop fun x y => r.1 x y = true
  invFun t := by
    classical
    exact ⟨fun x y => decide (Spec t x y), by simpa [PreTab, IsPre] using spec_isPre t⟩
  left_inv r := by
    apply Subtype.ext
    funext x y
    have h : Spec (upTop fun x y => r.1 x y = true) = _ := spec_upTop r.2
    simp [h]
  right_inv t := by
    simpa using upTop_spec (interClosed_of_finite t)

theorem spec_tab {n : ℕ} (r : {r : Fin n → Fin n → Bool // PreTab r}) (x y : Fin n) :
    Spec (tab n r) x y ↔ r.1 x y = true :=
  iff_of_eq (congrFun (congrFun (spec_upTop (r := fun x y => r.1 x y = true) r.2) x) y)

theorem toldApart_iff {X : Type*} (t : TopologicalSpace X) (x y : X) :
    ToldApart t x y ↔ ¬ (Spec t x y ∧ Spec t y x) := by
  rw [spec_both_iff, not_not, ToldApart]

/-- Counting topologies by counting tables. -/
theorem count {n k : ℕ} {P : TopologicalSpace (Fin n) → Prop} (Q : (Fin n → Fin n → Bool) → Prop)
    [DecidablePred Q] (h : ∀ r, P (tab n r) ↔ Q r.1)
    (hk : Fintype.card {r : Fin n → Fin n → Bool // PreTab r ∧ Q r} = k) :
    Nat.card {t // P t} = k := by
  have e : {r : {r : Fin n → Fin n → Bool // PreTab r} // Q r.1} ≃ {t // P t} :=
    (tab n).subtypeEquiv fun r => (h r).symm
  rw [← Nat.card_congr e, Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter PreTab Q),
    Nat.card_eq_fintype_card, hk]

theorem numPairs_tab (r : {r : Tab // PreTab r}) : numPairs (tab 3 r) = strict r.1 := by
  unfold numPairs strict
  rw [← ncard_coe_finset]
  congr 1
  ext p
  simp [spec_tab]

theorem classOf_tab (r : {r : Tab // PreTab r}) (x : Fin 3) :
    classOf (tab 3 r) x = (cls r.1 x : Set (Fin 3)) := by
  ext y
  simp [classOf, cls, spec_tab]

theorem numClasses_tab (r : {r : Tab // PreTab r}) : numClasses (tab 3 r) = classes r.1 := by
  unfold numClasses classes
  have h : range (classOf (tab 3 r)) =
      (fun F : Finset (Fin 3) => (F : Set (Fin 3))) '' ↑(Finset.univ.image (cls r.1)) := by
    ext S
    simp [classOf_tab]
  rw [h, ncard_image_of_injective _ Finset.coe_injective, ncard_coe_finset]

theorem classOf_eq_singleton (r : {r : Tab // PreTab r}) (a : Fin 3) :
    classOf (tab 3 r) a = {a} ↔ cls r.1 a = {a} := by
  rw [classOf_tab, ← Finset.coe_singleton, Finset.coe_inj]

/-- Any two points are told apart exactly if there are three classes. -/
theorem allApart_tab (r : {r : Tab // PreTab r}) :
    (∀ x y, x ≠ y → ToldApart (tab 3 r) x y) ↔ classes r.1 = 3 := by
  rw [classes_eq_three_iff r.1 r.2]
  simp only [toldApart_iff, spec_tab]
  exact ⟨fun h x y hxy hyx => by_contra fun hne => h x y hne ⟨hxy, hyx⟩,
    fun h x y hne hxy => hne (h x y hxy.1 hxy.2)⟩

/-- The spaces have the same shape: some renaming of the points carries open sets to open sets, both
ways. -/
def SameShape (t s : TopologicalSpace (Fin 3)) : Prop :=
  ∃ σ : Equiv.Perm (Fin 3), ∀ U, IsOpen[t] (σ ⁻¹' U) ↔ IsOpen[s] U

/-- For tables. -/
abbrev SameTab (r q : Tab) : Prop := ∃ σ : Equiv.Perm (Fin 3), ∀ x y, r x y = q (σ x) (σ y)

theorem sameShape_tab (r q : {r : Tab // PreTab r}) :
    SameShape (tab 3 r) (tab 3 q) ↔ SameTab r.1 q.1 := by
  refine exists_congr fun σ => ⟨fun h x y => ?_, fun h U => ?_⟩
  · rw [Bool.eq_iff_iff, ← spec_tab r, ← spec_tab q]
    constructor
    · intro hxy U hU hx
      exact hxy _ ((h U).2 hU) hx
    · intro hxy V hV hx
      have hV' : σ ⁻¹' (σ.symm ⁻¹' V) = V := by ext z; simp
      have := hxy (σ.symm ⁻¹' V) ((h _).1 (by rw [hV']; exact hV)) (by simpa using hx)
      simpa using this
  · change IsUp _ _ ↔ IsUp _ _
    constructor
    · intro hU x y hx hxy
      have := hU (σ.symm x) (σ.symm y) (by simpa using hx) (by change r.1 _ _ = true; rw [h]; simpa using hxy)
      simpa using this
    · intro hU x y hx hxy
      exact hU (σ x) (σ y) hx (by change q.1 _ _ = true; rw [← h]; exact hxy)

/-- One table for each of the nine shapes, in the order of the margin figure. -/
def shape (i : Fin 9) : Tab := fun x y =>
  decide (x = y) || decide ((x, y) ∈ (![[], [(0, 1)], [(0, 1), (0, 2)], [(0, 2), (1, 2)],
    [(0, 1), (1, 2), (0, 2)], [(1, 2), (2, 1)], [(0, 1), (0, 2), (1, 2), (2, 1)],
    [(1, 0), (2, 0), (1, 2), (2, 1)],
    [(0, 1), (1, 0), (0, 2), (2, 0), (1, 2), (2, 1)]] i : List (Fin 3 × Fin 3)))

theorem shape_pre : ∀ i, PreTab (shape i) := by decide +kernel

theorem shape_unique : ∀ r : Tab, PreTab r → ∃ i, SameTab r (shape i) ∧
    ∀ j, SameTab r (shape j) → j = i := by decide +kernel

theorem shape_count : ∀ i, Fintype.card {r : Tab // PreTab r ∧ SameTab r (shape i)} =
    ![1, 6, 3, 3, 6, 3, 3, 3, 1] i := by decide +kernel

/-- The claim `m3`, and the nine shapes of the margin figure. -/
theorem certificate :
    Nat.card (TopologicalSpace (Fin 3)) = 29 ∧
    -- any two points are told apart by an open set exactly if the relation is a partial order
    (∀ t : TopologicalSpace (Fin 3), (∀ x y, x ≠ y → ToldApart t x y) ↔
      ∀ x y, Spec t x y → Spec t y x → x = y) ∧
    -- this is so for 19, and it means that there are three classes
    Nat.card {t : TopologicalSpace (Fin 3) // ∀ x y, x ≠ y → ToldApart t x y} = 19 ∧
    (∀ t : TopologicalSpace (Fin 3), (∀ x y, x ≠ y → ToldApart t x y) ↔ numClasses t = 3) ∧
    -- of these 1, 6, 6, 6 have exactly 0, 1, 2, 3 pairs
    Nat.card {t : TopologicalSpace (Fin 3) // (∀ x y, x ≠ y → ToldApart t x y) ∧
      numPairs t = 0} = 1 ∧
    Nat.card {t : TopologicalSpace (Fin 3) // (∀ x y, x ≠ y → ToldApart t x y) ∧
      numPairs t = 1} = 6 ∧
    Nat.card {t : TopologicalSpace (Fin 3) // (∀ x y, x ≠ y → ToldApart t x y) ∧
      numPairs t = 2} = 6 ∧
    Nat.card {t : TopologicalSpace (Fin 3) // (∀ x y, x ≠ y → ToldApart t x y) ∧
      numPairs t = 3} = 6 ∧
    -- with three pairs all points are comparable
    (∀ t : TopologicalSpace (Fin 3), (∀ x y, x ≠ y → ToldApart t x y) → numPairs t = 3 →
      ∀ x y, Spec t x y ∨ Spec t y x) ∧
    -- with two pairs, a point is below both others, or above both others
    Nat.card {t : TopologicalSpace (Fin 3) // ((∀ x y, x ≠ y → ToldApart t x y) ∧
      numPairs t = 2) ∧ ∃ a, ∀ y, Spec t a y} = 3 ∧
    Nat.card {t : TopologicalSpace (Fin 3) // ((∀ x y, x ≠ y → ToldApart t x y) ∧
      numPairs t = 2) ∧ ∃ a, ∀ y, Spec t y a} = 3 ∧
    -- two classes: a single point below the pair, above it, or incomparable
    Nat.card {t : TopologicalSpace (Fin 3) // numClasses t = 2} = 9 ∧
    Nat.card {t : TopologicalSpace (Fin 3) // numClasses t = 2 ∧ ∃ a, classOf t a = {a} ∧
      ∀ y, Spec t a y} = 3 ∧
    Nat.card {t : TopologicalSpace (Fin 3) // numClasses t = 2 ∧ ∃ a, classOf t a = {a} ∧
      ∀ y, Spec t y a} = 3 ∧
    Nat.card {t : TopologicalSpace (Fin 3) // numClasses t = 2 ∧ ∃ a, classOf t a = {a} ∧
      ∀ y, y ≠ a → ¬ Spec t a y ∧ ¬ Spec t y a} = 3 ∧
    -- one class: only the empty set and the whole are open
    Nat.card {t : TopologicalSpace (Fin 3) // numClasses t = 1} = 1 ∧
    (∀ t : TopologicalSpace (Fin 3), numClasses t = 1 ↔ ∀ U, IsOpen[t] U ↔ U = ∅ ∨ U = univ) ∧
    -- nine shapes, with the numbers of the figure
    (∃ s : Fin 9 → TopologicalSpace (Fin 3), (∀ t, ∃! i, SameShape t (s i)) ∧
      ∀ i, Nat.card {t // SameShape t (s i)} = ![1, 6, 3, 3, 6, 3, 3, 3, 1] i) := by
  have indiscrete (t : TopologicalSpace (Fin 3)) :
      numClasses t = 1 ↔ ∀ U, IsOpen[t] U ↔ U = ∅ ∨ U = univ := by
    obtain ⟨r, rfl⟩ := (tab 3).surjective t
    have h1 : classes r.1 = 1 ↔ r.1 = fun _ _ => true := by
      rw [← one_class.1 r.1]
      exact ⟨fun h => ⟨r.2, h⟩, fun h => h.2⟩
    rw [numClasses_tab, h1]
    constructor
    · intro h U
      constructor
      · intro hU
        refine U.eq_empty_or_nonempty.imp_right fun ⟨x, hx⟩ => eq_univ_of_forall fun y => ?_
        exact (spec_tab r x y).2 (by rw [h]) U hU hx
      · rintro (rfl | rfl)
        · exact @isOpen_empty _ (tab 3 r)
        · exact @isOpen_univ _ (tab 3 r)
    · intro h
      funext x y
      refine (spec_tab r x y).1 fun U hU hx => ?_
      rcases (h U).1 hU with rfl | rfl
      · exact hx.elim
      · trivial
  refine ⟨three_points.2.2.2.2.2.1, fun t => ?_, count (fun r => classes r = 3) allApart_tab ?_,
    fun t => ?_,
    count (fun r => classes r = 3 ∧ strict r = 0)
      (fun r => by rw [allApart_tab, numPairs_tab]) three_classes.1,
    count (fun r => classes r = 3 ∧ strict r = 1)
      (fun r => by rw [allApart_tab, numPairs_tab]) three_classes.2.1,
    count (fun r => classes r = 3 ∧ strict r = 2)
      (fun r => by rw [allApart_tab, numPairs_tab]) three_classes.2.2.2.2.1,
    count (fun r => classes r = 3 ∧ strict r = 3)
      (fun r => by rw [allApart_tab, numPairs_tab]) ?_,
    fun t => ?_,
    count (fun r => (classes r = 3 ∧ strict r = 2) ∧ Bottom r)
      (fun r => by simp only [allApart_tab, numPairs_tab, spec_tab]) ?_,
    count (fun r => (classes r = 3 ∧ strict r = 2) ∧ Top r)
      (fun r => by simp only [allApart_tab, numPairs_tab, spec_tab]) ?_,
    count (fun r => classes r = 2) (fun r => by rw [numClasses_tab]) two_classes.2,
    count (fun r => classes r = 2 ∧ ∃ a, cls r a = {a} ∧ ∀ y, r a y = true)
      (fun r => by simp only [numClasses_tab, classOf_eq_singleton, spec_tab]) ?_,
    count (fun r => classes r = 2 ∧ ∃ a, cls r a = {a} ∧ ∀ y, r y a = true)
      (fun r => by simp only [numClasses_tab, classOf_eq_singleton, spec_tab]) ?_,
    count (fun r => classes r = 2 ∧ ∃ a, cls r a = {a} ∧
        ∀ y, y ≠ a → ¬ r a y = true ∧ ¬ r y a = true)
      (fun r => by simp only [numClasses_tab, classOf_eq_singleton, spec_tab]) ?_,
    count (fun r => classes r = 1) (fun r => by rw [numClasses_tab]) one_class.2, indiscrete,
    fun i => tab 3 ⟨shape i, shape_pre i⟩, fun t => ?_, fun i => ?_⟩
  · simp only [toldApart_iff]
    exact ⟨fun h x y hxy hyx => by_contra fun hne => h x y hne ⟨hxy, hyx⟩,
      fun h x y hne hxy => hne (h x y hxy.1 hxy.2)⟩
  · exact three_classes.2.2.2.2.2.2
  · obtain ⟨r, rfl⟩ := (tab 3).surjective t
    rw [allApart_tab, numClasses_tab]
  · decide +kernel
  · obtain ⟨r, rfl⟩ := (tab 3).surjective t
    rw [allApart_tab, numPairs_tab]
    simp only [spec_tab]
    have h : ∀ r : Tab, PreTab r → classes r = 3 → strict r = 3 →
        ∀ x y, r x y = true ∨ r y x = true := by decide +kernel
    exact h r.1 r.2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · obtain ⟨r, rfl⟩ := (tab 3).surjective t
    obtain ⟨i, hi, hu⟩ := shape_unique r.1 r.2
    exact ⟨i, (sameShape_tab r _).2 hi, fun j hj => hu j ((sameShape_tab r _).1 hj)⟩
  · exact count (fun r => SameTab r (shape i)) (fun r => sameShape_tab r _) (shape_count i)

end Arche.Developments.ArrowsBetween.Claim3
