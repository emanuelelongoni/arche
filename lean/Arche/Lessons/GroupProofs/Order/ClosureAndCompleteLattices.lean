import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic

/-!
# Complete lattices, closure operators and algebraic closure operators

Suprema from infima, the correspondence between closure operators and families closed under
intersection, and the three descriptions of an algebraic closure operator.
-/

namespace Arche.Lessons.GroupProofs.Order.ClosureAndCompleteLattices

/-! ### Complete lattices -/

/-- Every subset, the empty one included, has a supremum and an infimum. -/
def IsComplete (P : Type*) [PartialOrder P] : Prop :=
  ∀ S : Set P, (∃ a, IsLUB S a) ∧ ∃ a, IsGLB S a

/-- The infimum of the set of upper bounds of `S` is the supremum of `S`. -/
theorem isLUB_of_isGLB_upperBounds {P : Type*} [PartialOrder P] {S : Set P} {s : P}
    (hs : IsGLB (upperBounds S) s) : IsLUB S s := by
  constructor
  · intro x hx
    -- `x` is a lower bound of the set of upper bounds
    have hxU : x ∈ lowerBounds (upperBounds S) := fun u hu => hu hx
    exact hs.2 hxU
  · exact fun u hu => hs.1 hu

/-- Statement 1 for every poset, so that it can be applied to the dual. -/
theorem complete_of_infima {P : Type*} [PartialOrder P] (h : ∀ S : Set P, ∃ a, IsGLB S a) :
    IsComplete P ∧ ∀ (S : Set P) (s : P), IsGLB (upperBounds S) s ↔ IsLUB S s := by
  refine ⟨fun S => ⟨?_, h S⟩, fun S s => ⟨isLUB_of_isGLB_upperBounds, fun hs => ?_⟩⟩
  · obtain ⟨s, hs⟩ := h (upperBounds S)
    exact ⟨s, isLUB_of_isGLB_upperBounds hs⟩
  · obtain ⟨t, ht⟩ := h (upperBounds S)
    rwa [← (isLUB_of_isGLB_upperBounds ht).unique hs]

/-- Atom `grp.order.complete-lattice.proof-join-is-the-meet-of-the-upper-bounds`.
Statement 1 is proved as in the prose, statement 2 is statement 1 for the dual poset, and
statement 3 reads off the suprema and infima of pairs, of the empty set and of the whole poset. -/
theorem complete_lattices (P : Type*) [PartialOrder P] :
    ((∀ S : Set P, ∃ a, IsGLB S a) →
      IsComplete P ∧ ∀ (S : Set P) (s : P), IsGLB (upperBounds S) s ↔ IsLUB S s) ∧
    ((∀ S : Set P, ∃ a, IsLUB S a) →
      IsComplete P ∧ ∀ (S : Set P) (s : P), IsLUB (lowerBounds S) s ↔ IsGLB S s) ∧
    (IsComplete P →
      (∀ a b : P, (∃ s, IsLUB {a, b} s) ∧ ∃ i, IsGLB {a, b} i) ∧
      (∃ b : P, IsLeast Set.univ b ∧ IsLUB ∅ b ∧ IsGLB Set.univ b) ∧
      (∃ t : P, IsGreatest Set.univ t ∧ IsGLB ∅ t ∧ IsLUB Set.univ t) ∧ Nonempty P) := by
  refine ⟨complete_of_infima, fun h => ?_, fun h => ?_⟩
  · obtain ⟨h1, h2⟩ := complete_of_infima (P := Pᵒᵈ) h
    exact ⟨fun S => ⟨(h1 S).2, (h1 S).1⟩, h2⟩
  · have hbot : ∃ b : P, IsLeast Set.univ b ∧ IsLUB ∅ b ∧ IsGLB Set.univ b := by
      obtain ⟨b, hb⟩ := (h ∅).1
      have hU : upperBounds (∅ : Set P) = Set.univ :=
        Set.eq_univ_of_forall fun x s hs => absurd hs (Set.notMem_empty s)
      have hl : IsLeast Set.univ b := hU ▸ hb
      -- the infimum of `P` is a least element too, and there is only one
      obtain ⟨m, hm⟩ := (h Set.univ).2
      have hml : IsLeast Set.univ m := ⟨trivial, hm.1⟩
      exact ⟨b, hl, hb, hml.unique hl ▸ hm⟩
    have htop : ∃ t : P, IsGreatest Set.univ t ∧ IsGLB ∅ t ∧ IsLUB Set.univ t := by
      obtain ⟨t, ht⟩ := (h ∅).2
      have hU : lowerBounds (∅ : Set P) = Set.univ :=
        Set.eq_univ_of_forall fun x s hs => absurd hs (Set.notMem_empty s)
      have hl : IsGreatest Set.univ t := hU ▸ ht
      obtain ⟨m, hm⟩ := (h Set.univ).1
      have hml : IsGreatest Set.univ m := ⟨trivial, hm.1⟩
      exact ⟨t, hl, ht, hml.unique hl ▸ hm⟩
    exact ⟨fun a b => h {a, b}, hbot, htop, ⟨hbot.choose⟩⟩

/-! ### Closure operators -/

/-- The three laws (C1), (C2), (C3) on a poset. -/
def IsClosureOp {P : Type*} [PartialOrder P] (c : P → P) : Prop :=
  (∀ x, x ≤ c x) ∧ (∀ x y, x ≤ y → c x ≤ c y) ∧ ∀ x, c (c x) = c x

/-- An interior operator: `i x ≤ x`, order-preserving, idempotent. -/
def IsInteriorOp {P : Type*} [PartialOrder P] (i : P → P) : Prop :=
  (∀ x, i x ≤ x) ∧ (∀ x y, x ≤ y → i x ≤ i y) ∧ ∀ x, i (i x) = i x

/-- An interior operator is a closure operator on the dual poset. -/
theorem isInteriorOp_iff_dual {P : Type*} [PartialOrder P] (i : P → P) :
    IsInteriorOp i ↔
      IsClosureOp (P := Pᵒᵈ) (fun x => OrderDual.toDual (i (OrderDual.ofDual x))) :=
  ⟨fun h => ⟨h.1, fun x y hxy => h.2.1 y x hxy, h.2.2⟩,
    fun h => ⟨h.1, fun x y hxy => h.2.1 y x hxy, h.2.2⟩⟩

/-- The closed elements. -/
def closeds {P : Type*} (c : P → P) : Set P := {x | c x = x}

/-- `M` contains the infimum of each of its subsets, the empty one included. -/
def InfClosed' {L : Type*} [CompleteLattice L] (M : Set L) : Prop := ∀ S ⊆ M, sInf S ∈ M

/-- `M` contains the supremum of each of its subsets, the empty one included. -/
def SupClosed' {L : Type*} [CompleteLattice L] (M : Set L) : Prop := ∀ S ⊆ M, sSup S ∈ M

/-- The operator `x ↦ ⋀ {m ∈ M | x ≤ m}`. -/
def opOf {L : Type*} [CompleteLattice L] (M : Set L) (x : L) : L := sInf {m | m ∈ M ∧ x ≤ m}

section Lattice

variable {L : Type*} [CompleteLattice L]

/-- Statement 1, first half. -/
theorem closeds_infClosed {c : L → L} (hc : IsClosureOp c) : InfClosed' (closeds c) := by
  intro G hG
  refine le_antisymm (le_sInf fun C hC => ?_) (hc.1 _)
  calc c (sInf G) ≤ c C := hc.2.1 _ _ (sInf_le hC)
    _ = C := hG hC

/-- `c x` is the least closed element above `x`. -/
theorem isLeast_closed {c : L → L} (hc : IsClosureOp c) (x : L) :
    IsLeast {m | m ∈ closeds c ∧ x ≤ m} (c x) :=
  ⟨⟨hc.2.2 x, hc.1 x⟩, fun _ hm => (hc.2.1 _ _ hm.2).trans hm.1.le⟩

/-- Statement 1, second half. -/
theorem eq_opOf_closeds {c : L → L} (hc : IsClosureOp c) (x : L) : c x = opOf (closeds c) x :=
  le_antisymm (le_sInf fun _ hm => (isLeast_closed hc x).2 hm) (sInf_le (isLeast_closed hc x).1)

/-- `opOf M x` is the least member of `M` above `x`. -/
theorem isLeast_opOf {M : Set L} (hM : InfClosed' M) (x : L) :
    IsLeast {m | m ∈ M ∧ x ≤ m} (opOf M x) :=
  ⟨⟨hM _ fun _ h => h.1, le_sInf fun _ h => h.2⟩, fun _ h => sInf_le h⟩

/-- Statement 2, the closed elements. -/
theorem closeds_opOf {M : Set L} (hM : InfClosed' M) : closeds (opOf M) = M := by
  ext x
  constructor
  · intro h
    have := (isLeast_opOf hM x).1.1
    rwa [show opOf M x = x from h] at this
  · intro h
    exact le_antisymm ((isLeast_opOf hM x).2 ⟨h, le_rfl⟩) (isLeast_opOf hM x).1.2

/-- Statement 2, the three laws. -/
theorem isClosureOp_opOf {M : Set L} (hM : InfClosed' M) : IsClosureOp (opOf M) := by
  refine ⟨fun x => (isLeast_opOf hM x).1.2, fun x y hxy => ?_, fun x => ?_⟩
  · exact sInf_le_sInf fun m hm => ⟨hm.1, hxy.trans hm.2⟩
  · have h : opOf M x ∈ closeds (opOf M) := by
      rw [closeds_opOf hM]
      exact (isLeast_opOf hM x).1.1
    exact h

/-- Statement 3: the two passages undo each other. -/
def correspondence : {c : L → L // IsClosureOp c} ≃ {M : Set L // InfClosed' M} where
  toFun c := ⟨closeds c.1, closeds_infClosed c.2⟩
  invFun M := ⟨opOf M.1, isClosureOp_opOf M.2⟩
  left_inv c := Subtype.ext (funext fun x => (eq_opOf_closeds c.2 x).symm)
  right_inv M := Subtype.ext (closeds_opOf M.2)

/-- Statement 4: the join of `G` among the closed elements is the closure of its supremum. -/
theorem join_of_closeds {c : L → L} (hc : IsClosureOp c) (G : Set (closeds c)) :
    IsLUB G ⟨c (sSup (Subtype.val '' G)), hc.2.2 _⟩ := by
  constructor
  · intro C hC
    exact (le_sSup (Set.mem_image_of_mem _ hC)).trans (hc.1 _)
  · intro D hD
    refine (isLeast_closed hc _).2 ⟨D.2, sSup_le ?_⟩
    rintro _ ⟨C, hC, rfl⟩
    exact hD hC

end Lattice

/-- Statements 1 to 4 and the correspondence on a complete lattice `L`. -/
def LatticeClaim (L : Type*) [CompleteLattice L] : Prop :=
  (∀ c : L → L, IsClosureOp c → InfClosed' (closeds c) ∧
    ∀ x, c x = sInf {m | m ∈ closeds c ∧ x ≤ m} ∧ IsLeast {m | m ∈ closeds c ∧ x ≤ m} (c x)) ∧
  (∀ M : Set L, InfClosed' M →
    IsClosureOp (fun x => sInf {m | m ∈ M ∧ x ≤ m}) ∧
      closeds (fun x => sInf {m | m ∈ M ∧ x ≤ m}) = M) ∧
  (∃ e : {c : L → L // IsClosureOp c} ≃ {M : Set L // InfClosed' M},
    (∀ c, (e c).1 = {x | c.1 x = x}) ∧
      ∀ M, (e.symm M).1 = fun x => sInf {m | m ∈ M.1 ∧ x ≤ m}) ∧
  (∀ (c : L → L) (hc : IsClosureOp c) (G : Set (closeds c)),
    IsLUB G ⟨c (sSup (Subtype.val '' G)), hc.2.2 _⟩)

theorem latticeClaim (L : Type*) [CompleteLattice L] : LatticeClaim L :=
  ⟨fun _ hc => ⟨closeds_infClosed hc, fun x => ⟨eq_opOf_closeds hc x, isLeast_closed hc x⟩⟩,
    fun _ hM => ⟨isClosureOp_opOf hM, closeds_opOf hM⟩,
    ⟨correspondence, fun _ => rfl, fun _ => rfl⟩, fun _ hc G => join_of_closeds hc G⟩

/-- Atom `grp.order.closure-operator.proof-closed-sets-and-back`.
The first four conjuncts are statements 1 to 4 for subsets of a set `X`, written with
intersections and unions. The fifth is the same for every complete lattice, and the last is the
correspondence for interior operators, obtained from the dual lattice. The arguments are those of
the prose, carried out once in a complete lattice, as its statement 5 says they can be. -/
theorem closure_operators :
    (∀ (X : Type*) (c : Set X → Set X), IsClosureOp c →
      (∀ G ⊆ closeds c, ⋂₀ G ∈ closeds c) ∧
      ∀ A, c A = ⋂₀ {C | C ∈ closeds c ∧ A ⊆ C} ∧ IsLeast {C | C ∈ closeds c ∧ A ⊆ C} (c A)) ∧
    (∀ (X : Type*) (F : Set (Set X)), (∀ G ⊆ F, ⋂₀ G ∈ F) →
      IsClosureOp (fun A => ⋂₀ {C | C ∈ F ∧ A ⊆ C}) ∧
        closeds (fun A => ⋂₀ {C | C ∈ F ∧ A ⊆ C}) = F) ∧
    (∀ X : Type*, ∃ e : {c : Set X → Set X // IsClosureOp c} ≃
        {F : Set (Set X) // ∀ G ⊆ F, ⋂₀ G ∈ F},
      (∀ c, (e c).1 = {A | c.1 A = A}) ∧ ∀ F, (e.symm F).1 = fun A => ⋂₀ {C | C ∈ F.1 ∧ A ⊆ C}) ∧
    (∀ (X : Type*) (c : Set X → Set X) (hc : IsClosureOp c) (G : Set (closeds c)),
      IsLUB G ⟨c (⋃₀ (Subtype.val '' G)), hc.2.2 _⟩) ∧
    (∀ (L : Type*) [CompleteLattice L], LatticeClaim L) ∧
    (∀ (P : Type*) [PartialOrder P] (i : P → P), IsInteriorOp i ↔
      IsClosureOp (P := Pᵒᵈ) (fun x => OrderDual.toDual (i (OrderDual.ofDual x)))) ∧
    (∀ (L : Type*) [CompleteLattice L],
      ∃ e : {i : L → L // IsInteriorOp i} ≃ {M : Set L // SupClosed' M},
        (∀ i, (e i).1 = {x | i.1 x = x}) ∧
          ∀ M, (e.symm M).1 = fun x => sSup {m | m ∈ M.1 ∧ m ≤ x}) := by
  refine ⟨fun X c hc => (latticeClaim (Set X)).1 c hc, fun X F hF => (latticeClaim (Set X)).2.1 F hF,
    fun X => (latticeClaim (Set X)).2.2.1, fun X c hc G => (latticeClaim (Set X)).2.2.2 c hc G,
    fun L _ => latticeClaim L, fun P _ i => isInteriorOp_iff_dual i, fun L _ => ?_⟩
  let d : {i : L → L // IsInteriorOp i} ≃ {c : Lᵒᵈ → Lᵒᵈ // IsClosureOp c} :=
    { toFun := fun i => ⟨fun x => OrderDual.toDual (i.1 (OrderDual.ofDual x)),
        (isInteriorOp_iff_dual i.1).mp i.2⟩
      invFun := fun c => ⟨fun x => OrderDual.ofDual (c.1 (OrderDual.toDual x)),
        (isInteriorOp_iff_dual _).mpr c.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨d.trans (correspondence (L := Lᵒᵈ)), fun _ => rfl, fun _ => rfl⟩

/-! ### Algebraic closure operators -/

section Algebraic

variable {X : Type*}

/-- `c A` is the union of the `c F` for the finite `F ⊆ A`. -/
def IsAlgebraicOp (c : Set X → Set X) : Prop :=
  ∀ A, c A = ⋃₀ {B | ∃ F ⊆ A, F.Finite ∧ B = c F}

/-- A non-empty family in which any two members lie in a common member. -/
def IsDirectedFamily (D : Set (Set X)) : Prop :=
  D.Nonempty ∧ ∀ A ∈ D, ∀ B ∈ D, ∃ C ∈ D, A ⊆ C ∧ B ⊆ C

/-- `B` is closed under the finitary rules `(F, x)` of `R`. -/
def RuleClosed (R : Set (Finset X × X)) (B : Set X) : Prop :=
  ∀ r ∈ R, (r.1 : Set X) ⊆ B → r.2 ∈ B

/-- Every non-empty chain of subsets is directed. -/
theorem directed_of_chain {D : Set (Set X)} (hne : D.Nonempty) (hD : IsChain (· ⊆ ·) D) :
    IsDirectedFamily D := by
  refine ⟨hne, fun A hA B hB => ?_⟩
  rcases hD.total hA hB with h | h
  · exact ⟨B, hB, h, subset_rfl⟩
  · exact ⟨A, hA, subset_rfl, h⟩

/-- A finite subset of the union of a directed family lies in one member. -/
theorem finite_in_one_member {D : Set (Set X)} (hD : IsDirectedFamily D) {F : Set X}
    (hF : F.Finite) : F ⊆ ⋃₀ D → ∃ C ∈ D, F ⊆ C := by
  induction F, hF using Set.Finite.induction_on with
  | empty => exact fun _ => ⟨hD.1.some, hD.1.some_mem, Set.empty_subset _⟩
  | insert _ _ ih =>
    intro h
    obtain ⟨C, hC, hFC⟩ := ih ((Set.subset_insert _ _).trans h)
    obtain ⟨C', hC', ha⟩ := h (Set.mem_insert _ _)
    obtain ⟨E, hE, h1, h2⟩ := hD.2 C hC C' hC'
    exact ⟨E, hE, Set.insert_subset (h2 ha) (hFC.trans h1)⟩

/-- The closures of the finite subsets of `A` form a directed family. -/
theorem finite_closures_directed {c : Set X → Set X} (hc : IsClosureOp c) (A : Set X) :
    IsDirectedFamily {B | ∃ F ⊆ A, F.Finite ∧ B = c F} := by
  refine ⟨⟨c ∅, ∅, Set.empty_subset _, Set.finite_empty, rfl⟩, ?_⟩
  rintro _ ⟨F, hFA, hF, rfl⟩ _ ⟨F', hFA', hF', rfl⟩
  exact ⟨c (F ∪ F'), ⟨F ∪ F', Set.union_subset hFA hFA', hF.union hF', rfl⟩,
    hc.2.1 _ _ Set.subset_union_left, hc.2.1 _ _ Set.subset_union_right⟩

/-- The inclusion that every closure operator has, by (C2). -/
theorem finite_closures_le {c : Set X → Set X} (hc : IsClosureOp c) (A : Set X) :
    ⋃₀ {B | ∃ F ⊆ A, F.Finite ∧ B = c F} ⊆ c A := by
  rintro x ⟨_, ⟨F, hFA, -, rfl⟩, hx⟩
  exact hc.2.1 _ _ hFA hx

/-- Atom `grp.order.algebraic-closure-operator.proof-finite-subsets-form-a-directed-family`.
Chains are directed; (a), (b) and (c) are equivalent; and each of them implies (d). The
implications are proved as in the prose: (a) to (b), (b) to (a), (a) to (c), (c) to (a), and
(b) to (d). -/
theorem algebraic_closure_operators (X : Type*) :
    (∀ D : Set (Set X), D.Nonempty → IsChain (· ⊆ ·) D → IsDirectedFamily D) ∧
    ∀ c : Set X → Set X, IsClosureOp c →
      (IsAlgebraicOp c ↔ ∀ D, IsDirectedFamily D → (∀ C ∈ D, c C = C) → c (⋃₀ D) = ⋃₀ D) ∧
      (IsAlgebraicOp c ↔ ∃ R : Set (Finset X × X), ∀ B, RuleClosed R B ↔ c B = B) ∧
      (IsAlgebraicOp c → ∀ D : Set (Set X), D.Nonempty → IsChain (· ⊆ ·) D →
        (∀ C ∈ D, c C = C) → c (⋃₀ D) = ⋃₀ D) := by
  refine ⟨fun D => directed_of_chain, fun c hc => ?_⟩
  have ab : IsAlgebraicOp c →
      ∀ D, IsDirectedFamily D → (∀ C ∈ D, c C = C) → c (⋃₀ D) = ⋃₀ D := by
    intro ha D hD hcl
    refine Set.Subset.antisymm (fun x hx => ?_) (hc.1 _)
    rw [ha] at hx
    obtain ⟨_, ⟨F, hFU, hF, rfl⟩, hx⟩ := hx
    obtain ⟨C, hC, hFC⟩ := finite_in_one_member hD hF hFU
    exact ⟨C, hC, hcl C hC ▸ hc.2.1 _ _ hFC hx⟩
  have ba : (∀ D, IsDirectedFamily D → (∀ C ∈ D, c C = C) → c (⋃₀ D) = ⋃₀ D) →
      IsAlgebraicOp c := by
    intro hb A
    refine Set.Subset.antisymm ?_ (finite_closures_le hc A)
    have hV := hb _ (finite_closures_directed hc A) (by
      rintro _ ⟨F, -, -, rfl⟩
      exact hc.2.2 F)
    rw [← hV]
    refine hc.2.1 _ _ fun a ha => ?_
    exact ⟨c {a}, ⟨{a}, Set.singleton_subset_iff.mpr ha, Set.finite_singleton a, rfl⟩,
      hc.1 {a} rfl⟩
  have ac : IsAlgebraicOp c → ∃ R : Set (Finset X × X), ∀ B, RuleClosed R B ↔ c B = B := by
    intro ha
    refine ⟨{r | r.2 ∈ c r.1}, fun B => ⟨fun h => ?_, fun h r hr hrB => ?_⟩⟩
    · refine Set.Subset.antisymm ?_ (hc.1 B)
      rw [ha]
      rintro x ⟨_, ⟨F, hFB, hF, rfl⟩, hx⟩
      exact h (hF.toFinset, x) (by simpa using hx) (by simpa using hFB)
    · rw [← h]
      exact hc.2.1 _ _ hrB hr
  have ca : (∃ R : Set (Finset X × X), ∀ B, RuleClosed R B ↔ c B = B) → IsAlgebraicOp c := by
    rintro ⟨R, hR⟩ A
    refine Set.Subset.antisymm ?_ (finite_closures_le hc A)
    -- the union of the finite closures contains `A` and is closed under the rules
    have hV : c (⋃₀ {B | ∃ F ⊆ A, F.Finite ∧ B = c F}) = ⋃₀ {B | ∃ F ⊆ A, F.Finite ∧ B = c F} := by
      rw [← hR]
      intro r hr hrV
      obtain ⟨_, ⟨F, hFA, hF, rfl⟩, h⟩ :=
        finite_in_one_member (finite_closures_directed hc A) r.1.finite_toSet hrV
      exact ⟨c F, ⟨F, hFA, hF, rfl⟩, (hR (c F)).mpr (hc.2.2 F) r hr h⟩
    rw [← hV]
    refine hc.2.1 _ _ fun a ha => ?_
    exact ⟨c {a}, ⟨{a}, Set.singleton_subset_iff.mpr ha, Set.finite_singleton a, rfl⟩,
      hc.1 {a} rfl⟩
  exact ⟨⟨ab, ba⟩, ⟨ac, ca⟩, fun ha D hne hD => ab ha D (directed_of_chain hne hD)⟩

end Algebraic

end Arche.Lessons.GroupProofs.Order.ClosureAndCompleteLattices
