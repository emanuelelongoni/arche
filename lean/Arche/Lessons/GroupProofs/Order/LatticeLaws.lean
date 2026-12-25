import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Lattice
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic

/-!
# Lattices as orders and as algebras, the lattice inequalities, and intersection-closed families
-/

namespace Arche.Lessons.GroupProofs.Order.LatticeLaws

universe u
variable {L : Type u}

/-! ## The two descriptions of a lattice -/

/-- `m` and `j` give the infimum and the supremum of every two elements. -/
def MeetJoin (P : PartialOrder L) (m j : L → L → L) : Prop :=
  ∀ x y : L, IsGLB {x, y} (m x y) ∧ IsLUB {x, y} (j x y)

/-- The laws (L1), (L2), (L3) for two operations. -/
structure Laws (m j : L → L → L) : Prop where
  comm_m : ∀ x y, m x y = m y x
  comm_j : ∀ x y, j x y = j y x
  assoc_m : ∀ x y z, m (m x y) z = m x (m y z)
  assoc_j : ∀ x y z, j (j x y) z = j x (j y z)
  absorb_m : ∀ x y, m x (j x y) = x
  absorb_j : ∀ x y, j x (m x y) = x

/-- Exchanging the two operations turns the laws into themselves. -/
lemma Laws.swap {m j : L → L → L} (h : Laws m j) : Laws j m :=
  ⟨h.comm_j, h.comm_m, h.assoc_j, h.assoc_m, h.absorb_j, h.absorb_m⟩

/-- In the dual order meet and join exchange places. -/
lemma MeetJoin.swap {P : PartialOrder L} {m j : L → L → L} (h : MeetJoin P m j) :
    MeetJoin (L := Lᵒᵈ) inferInstance j m := fun x y => ⟨(h x y).2, (h x y).1⟩

section FromOrder
variable [P : PartialOrder L] {m j : L → L → L}

lemma triple_meet (h : MeetJoin P m j) (x y z : L) : IsGLB {x, y, z} (m (m x y) z) := by
  have low := (h (m x y) z).1
  have a : m (m x y) z ≤ m x y := low.1 (by simp)
  constructor
  · rintro t (rfl | rfl | rfl)
    · exact a.trans ((h t y).1.1 (by simp))
    · exact a.trans ((h x t).1.1 (by simp))
    · exact low.1 (by simp)
  · intro t ht
    have txy : t ≤ m x y := (h x y).1.2 (by
      rintro s (rfl | rfl)
      · exact ht (by simp)
      · exact ht (by simp))
    apply low.2
    rintro s (rfl | rfl)
    · exact txy
    · exact ht (by simp)

/-- The laws for the meet, and the order read from it. -/
lemma meet_laws (h : MeetJoin P m j) :
    (∀ x y, m x y = m y x) ∧ (∀ x y z, m (m x y) z = m x (m y z)) ∧
    (∀ x y, x ≤ y ↔ m x y = x) := by
  have comm (x y : L) : m x y = m y x := by
    have := (h y x).1
    rw [Set.pair_comm] at this
    exact (h x y).1.unique this
  refine ⟨comm, fun x y z => ?_, fun x y => ⟨fun le => ?_, fun e => ?_⟩⟩
  · have other := triple_meet h z y x
    rw [show ({z, y, x} : Set L) = {x, y, z} by ext; simp; tauto, comm (m z y) x, comm z y] at other
    exact (triple_meet h x y z).unique other
  · refine (h x y).1.unique ⟨?_, fun t ht => ht (by simp)⟩
    rintro s (rfl | rfl)
    · exact le_rfl
    · exact le
  · rw [← e]
    exact (h x y).1.1 (by simp)

/-- Statement 1. -/
lemma laws_of_order (h : MeetJoin P m j) :
    Laws m j ∧ ∀ x y, (x ≤ y ↔ m x y = x) ∧ (x ≤ y ↔ j x y = y) := by
  obtain ⟨cm, am, om⟩ := meet_laws h
  obtain ⟨cj, aj, oj'⟩ := meet_laws (L := Lᵒᵈ) h.swap
  have oj (x y : L) : x ≤ y ↔ j x y = y := by
    rw [show j x y = j y x from cj x y]
    exact oj' y x
  refine ⟨⟨cm, cj, am, aj, fun x y => ?_, fun x y => ?_⟩, fun x y => ⟨om x y, oj x y⟩⟩
  · exact (om _ _).mp ((h x y).2.1 (by simp))
  · rw [show j x (m x y) = j (m x y) x from cj _ _]
    exact (oj _ _).mp ((h x y).1.1 (by simp))

end FromOrder

section FromLaws
variable {m j : L → L → L}

lemma Laws.idem (h : Laws m j) (x : L) : m x x = x := by
  have e : j x (m x x) = x := h.absorb_j x x
  calc m x x = m x (j x (m x x)) := by rw [e]
    _ = x := h.absorb_m x _

lemma Laws.meet_iff_join (h : Laws m j) (x y : L) : m x y = x ↔ j x y = y := by
  constructor
  · intro e
    calc j x y = j (m x y) y := by rw [e]
      _ = j y (m y x) := by rw [h.comm_j, h.comm_m]
      _ = y := h.absorb_j y x
  · intro e
    calc m x y = m x (j x y) := by rw [e]
      _ = x := h.absorb_m x y

/-- The order of statement 2: `x ≤ y` when `x ∧ y = x`. -/
@[instance_reducible]
def Laws.order (h : Laws m j) : PartialOrder L where
  le x y := m x y = x
  le_refl := h.idem
  le_antisymm x y hxy hyx := by
    calc x = m x y := hxy.symm
      _ = m y x := h.comm_m x y
      _ = y := hyx
  le_trans x y z hxy hyz := by
    calc m x z = m (m x y) z := by rw [show m x y = x from hxy]
      _ = m x (m y z) := h.assoc_m x y z
      _ = m x y := by rw [show m y z = y from hyz]
      _ = x := hxy

lemma Laws.order_meetJoin (h : Laws m j) : MeetJoin h.order m j := by
  let _ := h.order
  have le_iff (x y : L) : x ≤ y ↔ m x y = x := Iff.rfl
  have le_iff' (x y : L) : x ≤ y ↔ j x y = y := h.meet_iff_join x y
  refine fun x y => ⟨⟨?_, fun t ht => ?_⟩, ⟨?_, fun t ht => ?_⟩⟩
  · rintro s (rfl | rfl)
    · rw [le_iff, h.comm_m, ← h.assoc_m, h.idem]
    · rw [le_iff, h.assoc_m, h.idem]
  · have tx : m t x = t := ht (by simp)
    have ty : m t y = t := ht (by simp)
    rw [le_iff, ← h.assoc_m, tx, ty]
  · rintro s (rfl | rfl)
    · rw [le_iff', ← h.assoc_j, h.swap.idem]
    · rw [le_iff', h.comm_j, h.assoc_j, h.swap.idem]
  · have xt : j x t = t := (le_iff' x t).mp (ht (by simp))
    have yt : j y t = t := (le_iff' y t).mp (ht (by simp))
    rw [le_iff', h.assoc_j, yt, xt]

end FromLaws

/-- `grp.order.lattice.proof-order-to-operations-and-back`: the laws hold because both sides are the
infimum (supremum) of one set; from the laws the axioms of an order and of infimum and supremum are
checked one at a time; the two passages undo each other because infima and suprema are unique. -/
theorem lattice_two_descriptions (L : Type u) :
    -- 1
    (∀ (P : PartialOrder L) (m j : L → L → L), MeetJoin P m j →
      Laws m j ∧ ∀ x y, (x ≤ y ↔ m x y = x) ∧ (x ≤ y ↔ j x y = y)) ∧
    -- 2
    (∀ m j : L → L → L, Laws m j →
      (∀ x, m x x = x ∧ j x x = x) ∧ (∀ x y, m x y = x ↔ j x y = y) ∧
      ∃ P : PartialOrder L, (∀ x y, P.le x y ↔ m x y = x) ∧ MeetJoin P m j) ∧
    -- 3
    (∀ (P : PartialOrder L) (m j : L → L → L), MeetJoin P m j →
      ∀ P' : PartialOrder L, (∀ x y, P'.le x y ↔ m x y = x) → P' = P) ∧
    (∀ m j : L → L → L, Laws m j →
      ∀ P : PartialOrder L, (∀ x y, P.le x y ↔ m x y = x) →
        ∀ m' j' : L → L → L, MeetJoin P m' j' → m' = m ∧ j' = j) ∧
    -- the dual
    (∀ (P : PartialOrder L) (m j : L → L → L), MeetJoin P m j →
      MeetJoin (L := Lᵒᵈ) inferInstance j m) ∧
    (∀ m j : L → L → L, Laws m j → Laws j m) := by
  refine ⟨fun P m j h => laws_of_order h,
    fun m j h => ⟨fun x => ⟨h.idem x, h.swap.idem x⟩, h.meet_iff_join,
      h.order, fun _ _ => Iff.rfl, h.order_meetJoin⟩,
    fun P m j h P' h' => ?_, fun m j h P hP m' j' h' => ?_,
    fun P m j h => h.swap, fun m j h => h.swap⟩
  · exact PartialOrder.ext fun x y =>
      (h' x y).trans ((@laws_of_order L P m j h).2 x y).1.symm
  · obtain rfl : P = h.order := PartialOrder.ext fun x y => hP x y
    let _ := h.order
    exact ⟨funext₂ fun x y => (h' x y).1.unique (h.order_meetJoin x y).1,
      funext₂ fun x y => (h' x y).2.unique (h.order_meetJoin x y).2⟩

/-! ## The inequalities -/

lemma meet_mono [Lattice L] {x y : L} (z : L) (h : x ≤ y) : x ⊓ z ≤ y ⊓ z :=
  le_inf (inf_le_left.trans h) inf_le_right

lemma distributive_inequality [Lattice L] (x y z : L) : (x ⊓ y) ⊔ (x ⊓ z) ≤ x ⊓ (y ⊔ z) :=
  sup_le (le_inf inf_le_left (inf_le_right.trans le_sup_left))
    (le_inf inf_le_left (inf_le_right.trans le_sup_right))

/-- `grp.order.lattice-inequalities.proof-test-against-the-bound`: a join is tested on the two
joined elements and a meet on the two elements met; the dual inequalities are taken in `Lᵒᵈ`. -/
theorem lattice_inequalities (L : Type u) [Lattice L] :
    (∀ x y z : L, x ≤ y → x ⊓ z ≤ y ⊓ z ∧ x ⊔ z ≤ y ⊔ z) ∧
    (∀ x y x' y' : L, x ≤ x' → y ≤ y' → x ⊓ y ≤ x' ⊓ y' ∧ x ⊔ y ≤ x' ⊔ y') ∧
    (∀ x y z : L, (x ⊓ y) ⊔ (x ⊓ z) ≤ x ⊓ (y ⊔ z) ∧ x ⊔ (y ⊓ z) ≤ (x ⊔ y) ⊓ (x ⊔ z)) ∧
    (∀ x y z : L, x ≤ z → x ⊔ (y ⊓ z) ≤ (x ⊔ y) ⊓ z) := by
  have one (x y z : L) (h : x ≤ y) : x ⊓ z ≤ y ⊓ z ∧ x ⊔ z ≤ y ⊔ z :=
    ⟨meet_mono z h, meet_mono (L := Lᵒᵈ) z h⟩
  refine ⟨one, fun x y x' y' hx hy => ⟨?_, ?_⟩,
    fun x y z => ⟨distributive_inequality x y z, distributive_inequality (L := Lᵒᵈ) x y z⟩,
    fun x y z h => ?_⟩
  · calc x ⊓ y ≤ x' ⊓ y := (one _ _ _ hx).1
      _ = y ⊓ x' := inf_comm _ _
      _ ≤ y' ⊓ x' := (one _ _ _ hy).1
      _ = x' ⊓ y' := inf_comm _ _
  · calc x ⊔ y ≤ x' ⊔ y := (one _ _ _ hx).2
      _ = y ⊔ x' := sup_comm _ _
      _ ≤ y' ⊔ x' := (one _ _ _ hy).2
      _ = x' ⊔ y' := sup_comm _ _
  · exact sup_le (le_inf le_sup_left h) (le_inf (inf_le_left.trans le_sup_right) inf_le_right)

/-! ## Intersection-closed families -/

/-- The intersection of every subfamily, the empty one included (it is the whole set), is a member. -/
def IntersectionClosed {X : Type u} (F : Set (Set X)) : Prop := ∀ G ⊆ F, ⋂₀ G ∈ F

/-- `grp.order.intersection-structure.proof-infima-are-intersections`: the intersection of a
subfamily is its infimum, and the supremum is the infimum of the upper bounds. The members of `F` form
the poset `F` (a subtype of `Set X`), ordered by inclusion. -/
theorem intersection_structure {X : Type u} (F : Set (Set X)) :
    (IntersectionClosed F ↔ Set.univ ∈ F ∧ ∀ G ⊆ F, G.Nonempty → ⋂₀ G ∈ F) ∧
    (F.Finite → Set.univ ∈ F → (∀ C ∈ F, ∀ D ∈ F, C ∩ D ∈ F) → IntersectionClosed F) ∧
    (IntersectionClosed F →
      -- 1
      (∀ G : Set F, (∃ i : F, (i : Set X) = ⋂₀ (Subtype.val '' G) ∧ IsGLB G i) ∧
        (∃ s : F, (s : Set X) = ⋂₀ {C | C ∈ F ∧ ⋃₀ (Subtype.val '' G) ⊆ C} ∧ IsLUB G s) ∧
        IsLeast {C | C ∈ F ∧ ⋃₀ (Subtype.val '' G) ⊆ C}
          (⋂₀ {C | C ∈ F ∧ ⋃₀ (Subtype.val '' G) ⊆ C})) ∧
      -- 2
      IsLeast F (⋂₀ F) ∧ IsGreatest F Set.univ ∧
      -- 3
      (∀ A : Set X, IsLeast {C | C ∈ F ∧ A ⊆ C} (⋂₀ {C | C ∈ F ∧ A ⊆ C}))) := by
  refine ⟨⟨fun h => ⟨?_, fun G hG _ => h G hG⟩, fun h G hG => ?_⟩, fun fin top two G hG => ?_,
    fun h => ?_⟩
  · have := h ∅ (Set.empty_subset F)
    rwa [Set.sInter_empty] at this
  · rcases G.eq_empty_or_nonempty with rfl | ne
    · rw [Set.sInter_empty]
      exact h.1
    · exact h.2 G hG ne
  · -- a finite intersection is reached two sets at a time
    induction G, fin.subset hG using Set.Finite.induction_on with
    | empty => rwa [Set.sInter_empty]
    | @insert C G _ _ ih =>
      rw [Set.sInter_insert]
      exact two C (hG (Set.mem_insert C G)) _ (ih ((Set.subset_insert C G).trans hG))
  · -- infima are intersections
    have inf (G : Set F) : ∃ i : F, (i : Set X) = ⋂₀ (Subtype.val '' G) ∧ IsGLB G i := by
      have mem : ⋂₀ (Subtype.val '' G) ∈ F := h _ (by rintro _ ⟨C, _, rfl⟩; exact C.2)
      refine ⟨⟨_, mem⟩, rfl, fun C hC => ?_, fun C hC => ?_⟩
      · exact Set.sInter_subset_of_mem ⟨C, hC, rfl⟩
      · rintro x hx _ ⟨D, hD, rfl⟩
        exact hC hD hx
    have least (A : Set X) : IsLeast {C | C ∈ F ∧ A ⊆ C} (⋂₀ {C | C ∈ F ∧ A ⊆ C}) :=
      ⟨⟨h _ fun C hC => hC.1, fun a ha C hC => hC.2 ha⟩, fun C hC => Set.sInter_subset_of_mem hC⟩
    refine ⟨fun G => ⟨inf G, ?_, least _⟩, ?_, ?_, least⟩
    · -- the supremum is the infimum of the upper bounds
      obtain ⟨s, hs, glb⟩ := inf (upperBounds G)
      refine ⟨s, hs.trans (congrArg Set.sInter ?_), isGLB_upperBounds.mp glb⟩
      ext C
      constructor
      · rintro ⟨D, hD, rfl⟩
        refine ⟨D.2, ?_⟩
        rintro x ⟨_, ⟨E, hE, rfl⟩, hx⟩
        exact hD hE hx
      · rintro ⟨hC, sub⟩
        exact ⟨⟨C, hC⟩, fun E hE x hx => sub ⟨E, ⟨E, hE, rfl⟩, hx⟩, rfl⟩
    · exact ⟨h F subset_rfl, fun C hC => Set.sInter_subset_of_mem hC⟩
    · refine ⟨?_, fun C _ => Set.subset_univ C⟩
      have := h ∅ (Set.empty_subset F)
      rwa [Set.sInter_empty] at this

end Arche.Lessons.GroupProofs.Order.LatticeLaws
