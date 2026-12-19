import Arche.Lessons.Foundations.OrderIsomorphismBounds
import Arche.Lessons.Foundations.Subgroups
import Arche.Lessons.Foundations.GeneratedSubgroup

set_option autoImplicit false

namespace Arche.Lessons.Foundations.SubgroupMeets

open OrderIsomorphismBounds

universe u v

section Families

variable {X : Type u} (I : Set (Set X)) (closed : ∀ F ⊆ I, ⋂₀ F ∈ I)

include closed in
/-- grp.foundations.intersection-closed-family-is-complete-lattice.proof-intersect-the-upper-bounds, meet. -/
lemma meet (F : Set I) :
    ∃ m : I, (m : Set X) = ⋂₀ (Subtype.val '' F) ∧ IsGLB F m := by
  have sub : Subtype.val '' F ⊆ I := by
    rintro _ ⟨A, _, rfl⟩
    exact A.property
  refine ⟨⟨_, closed _ sub⟩, rfl, ?_, ?_⟩
  · intro A hA x hx
    exact Set.mem_sInter.mp hx A.val ⟨A, hA, rfl⟩
  · intro B hB x hx
    apply Set.mem_sInter.mpr
    rintro _ ⟨A, hA, rfl⟩
    exact hB hA hx

include closed in
/-- grp.foundations.intersection-closed-family-is-complete-lattice.proof-intersect-the-upper-bounds, meet for the empty family. -/
lemma empty_meet : ∃ m : I, (m : Set X) = Set.univ ∧ IsGLB (∅ : Set I) m := by
  obtain ⟨m, e, h⟩ := meet I closed ∅
  exact ⟨m, by simpa using e, h⟩

include closed in
/-- grp.foundations.intersection-closed-family-is-complete-lattice.proof-intersect-the-upper-bounds, join. -/
lemma join (F : Set I) :
    ∃ j : I, (j : Set X) = ⋂₀ {A | A ∈ I ∧ ⋃₀ (Subtype.val '' F) ⊆ A} ∧
      IsLUB F j ∧ ⋃₀ (Subtype.val '' F) ⊆ (j : Set X) := by
  let U := {A | A ∈ I ∧ ⋃₀ (Subtype.val '' F) ⊆ A}
  have bound (A : I) : A ∈ upperBounds F ↔ ⋃₀ (Subtype.val '' F) ⊆ A.val := by
    constructor
    · intro h x hx
      obtain ⟨_, ⟨B, hB, rfl⟩, hxB⟩ := Set.mem_sUnion.mp hx
      exact h hB hxB
    · intro h B hB x hx
      exact h (Set.mem_sUnion.mpr ⟨B.val, ⟨B, hB, rfl⟩, hx⟩)
  obtain ⟨m, e, _⟩ := empty_meet I closed
  have _whole : Set.univ ∈ U := ⟨e ▸ m.property, Set.subset_univ _⟩
  let j : I := ⟨⋂₀ U, closed U (fun _ h => h.1)⟩
  have contains : ⋃₀ (Subtype.val '' F) ⊆ j.val :=
    fun _ hx => Set.mem_sInter.mpr fun _ h => h.2 hx
  refine ⟨j, rfl, ⟨(bound j).mpr contains, ?_⟩, contains⟩
  intro A hA x hx
  exact Set.mem_sInter.mp hx A.val ⟨A.property, (bound A).mp hA⟩

/-- grp.foundations.intersection-closed-family-is-complete-lattice.proof-intersect-the-upper-bounds, union. -/
lemma union (F : Set I) (j : I)
    (e : j.val = ⋂₀ {A | A ∈ I ∧ ⋃₀ (Subtype.val '' F) ⊆ A})
    (h : ⋃₀ (Subtype.val '' F) ⊆ j.val) :
    j.val = ⋃₀ (Subtype.val '' F) ↔ ⋃₀ (Subtype.val '' F) ∈ I := by
  refine Iff.symm ⟨fun hu => Set.Subset.antisymm ?_ h, fun eq => eq ▸ j.property⟩
  rw [e]
  exact fun _ hx => Set.mem_sInter.mp hx _ ⟨hu, Set.Subset.rfl⟩

include closed in
/-- grp.foundations.intersection-closed-family-is-complete-lattice.proof-intersect-the-upper-bounds, extremes. -/
lemma extremes :
    (∃ m : I, (m : Set X) = Set.univ ∧ IsGLB (∅ : Set I) m ∧ IsGreatest Set.univ m) ∧
    (∃ b : I, (b : Set X) = ⋂₀ I ∧ IsLeast Set.univ b) := by
  obtain ⟨m, e, h⟩ := empty_meet I closed
  refine ⟨⟨m, e, h, Set.mem_univ _, ?_⟩,
    ⟨⟨_, closed I Set.Subset.rfl⟩, rfl, Set.mem_univ _, ?_⟩⟩
  · intro A _
    show A.val ⊆ m.val
    rw [e]
    exact Set.subset_univ _
  · intro A _ x hx
    exact Set.mem_sInter.mp hx _ A.property

include closed in
/-- grp.foundations.intersection-closed-family-is-complete-lattice.proof-intersect-the-upper-bounds, meet through extremes. -/
theorem intersection_family :
    IsCompleteLatticeOrder I ∧
    (∀ F : Set I,
      (∃ m : I, (m : Set X) = ⋂₀ (Subtype.val '' F) ∧ IsGLB F m) ∧
      (∃ j : I, (j : Set X) = ⋂₀ {A | A ∈ I ∧ ⋃₀ (Subtype.val '' F) ⊆ A} ∧ IsLUB F j ∧
        ⋃₀ (Subtype.val '' F) ⊆ (j : Set X) ∧
        ((j : Set X) = ⋃₀ (Subtype.val '' F) ↔ ⋃₀ (Subtype.val '' F) ∈ I))) ∧
    (∃ m : I, (m : Set X) = Set.univ ∧ IsGLB (∅ : Set I) m ∧ IsGreatest Set.univ m) ∧
    (∃ b : I, (b : Set X) = ⋂₀ I ∧ IsLeast Set.univ b) := by
  have ends := extremes I closed
  obtain ⟨t, _⟩ := ends.1
  refine ⟨⟨⟨t⟩, ?_⟩, ?_, ends⟩
  · intro F
    obtain ⟨m, _, hm⟩ := meet I closed F
    obtain ⟨j, _, hj, _⟩ := join I closed F
    exact ⟨⟨j, hj⟩, m, hm⟩
  · intro F
    obtain ⟨j, e, hj, h⟩ := join I closed F
    exact ⟨meet I closed F, j, e, hj, h, union I F j e h⟩

end Families

/-- grp.foundations.intersection-closed-family-is-complete-lattice.proof-intersect-the-upper-bounds, closing poset argument. -/
theorem meets_suffice {P : Type u} [PartialOrder P] (h : ∀ S : Set P, ∃ m, IsGLB S m) :
    IsCompleteLatticeOrder P ∧ ∀ (S : Set P) (m : P), IsGLB (upperBounds S) m → IsLUB S m := by
  have step (S : Set P) (m : P) (hm : IsGLB (upperBounds S) m) : IsLUB S m :=
    ⟨fun _ hs => hm.2 (fun _ hu => hu hs), hm.1⟩
  obtain ⟨t, _⟩ := h ∅
  refine ⟨⟨⟨t⟩, ?_⟩, step⟩
  intro S
  obtain ⟨m, hm⟩ := h (upperBounds S)
  exact ⟨⟨m, step S m hm⟩, h S⟩

variable {G : Type u} [Group G]

/-- grp.foundations.intersection-of-subgroups.proof-test-in-each-member, test. -/
lemma test {ι : Type v} (H : ι → Subgroup G) :
    ∃ D : Subgroup G, (D : Set G) = {x | ∀ i, x ∈ H i} ∧
      (IsEmpty ι → (D : Set G) = Set.univ) := by
  let S := {x | ∀ i, x ∈ H i}
  have one : (1 : G) ∈ S := fun i => (H i).one_mem
  have check : ∀ a ∈ S, ∀ b ∈ S, a * b⁻¹ ∈ S := by
    intro a ha b hb i
    exact ((Subgroups.subgroupOneStep _).mp ⟨H i, rfl⟩).2 a (ha i) b (hb i)
  obtain ⟨D, e⟩ := (Subgroups.subgroupOneStep S).mpr ⟨⟨1, one⟩, check⟩
  refine ⟨D, e, fun h => ?_⟩
  rw [e]
  exact Set.eq_univ_of_forall fun _ i => (h.false i).elim

/-- grp.foundations.intersection-of-subgroups.proof-test-in-each-member, smallest. -/
lemma smallest (S : Set G) : ∃ D : Subgroup G,
    (D : Set G) = ⋂₀ {s | ∃ K : Subgroup G, (K : Set G) = s ∧ S ⊆ s} ∧
    S ⊆ D ∧ ∀ K : Subgroup G, S ⊆ K → D ≤ K := by
  let F := {K : Subgroup G | S ⊆ K}
  obtain ⟨T, _, ht⟩ := test (G := G) (fun i : Empty => nomatch i)
  have _inhabited : F.Nonempty := by
    refine ⟨T, ?_⟩
    change S ⊆ (T : Set G)
    rw [ht inferInstance]
    exact Set.subset_univ _
  obtain ⟨D, e, _⟩ := test (fun K : F => K.val)
  refine ⟨D, ?_, ?_, ?_⟩
  · rw [e]
    ext x
    rw [Set.mem_sInter]
    constructor
    · rintro hx _ ⟨K, rfl, hK⟩
      exact hx ⟨K, hK⟩
    · intro hx K
      exact hx _ ⟨K.val, rfl, K.property⟩
  · rw [e]
    exact fun _ hx K => K.property hx
  · intro K hK x hx
    have h : x ∈ (D : Set G) := hx
    rw [e] at h
    exact h ⟨K, hK⟩

/-- grp.foundations.intersection-of-subgroups.proof-test-in-each-member, test through singleton. -/
theorem intersection_of_subgroups :
    (∀ {ι : Type v} (H : ι → Subgroup G),
      ∃ D : Subgroup G, (D : Set G) = {x | ∀ i, x ∈ H i} ∧ (IsEmpty ι → (D : Set G) = Set.univ)) ∧
    (∀ S : Set G, ∃ D : Subgroup G,
      (D : Set G) = ⋂₀ {s | ∃ K : Subgroup G, (K : Set G) = s ∧ S ⊆ s} ∧
      S ⊆ D ∧ ∀ K : Subgroup G, S ⊆ K → D ≤ K) ∧
    (∀ a : G, ⋂₀ {s : Set G | ∃ K : Subgroup G, (K : Set G) = s ∧ {a} ⊆ s} =
      Set.range fun n : ℤ => a ^ n) := by
  refine ⟨fun H => test H, smallest, ?_⟩
  intro a
  obtain ⟨D, e, hD, least⟩ := smallest ({a} : Set G)
  obtain ⟨P, hp⟩ := Subgroups.powersOneStep a
  have ha : a ∈ (P : Set G) := by
    rw [hp]
    exact ⟨1, zpow_one a⟩
  rw [← e]
  refine Set.Subset.antisymm ?_ ?_
  · rw [← hp]
    exact least P (Set.singleton_subset_iff.mpr ha)
  · rintro _ ⟨n, rfl⟩
    exact Subgroups.powersSmallest a D (hD rfl) n

/-- grp.foundations.intersection-of-subgroups.proof-test-in-each-member, separate tests after singleton. -/
theorem separate_tests (F : Set (Subgroup G)) :
    ∃ D : Subgroup G, (D : Set G) = {x | ∀ K ∈ F, x ∈ K} := by
  apply (Subgroups.subgroupNonemptyAlternative _).mpr
  refine ⟨⟨1, fun K _ => K.one_mem⟩, ?_, ?_⟩
  · intro a ha b hb K hK
    exact K.mul_mem (ha K hK) (hb K hK)
  · intro a ha K hK
    exact K.inv_mem (ha K hK)

/-- grp.foundations.subgroups-form-a-complete-lattice.proof-apply-the-intersection-theorem, closure family. -/
def Sub (G : Type u) [Group G] : Set (Set G) :=
  {s | ∃ K : Subgroup G, (K : Set G) = s}

/-- grp.foundations.subgroups-form-a-complete-lattice.proof-apply-the-intersection-theorem, closure. -/
lemma closure_step : ∀ F ⊆ Sub G, ⋂₀ F ∈ Sub G := by
  intro F hF
  obtain ⟨D, e, _⟩ := test (fun K : {K : Subgroup G | (K : Set G) ∈ F} => K.val)
  refine ⟨D, e.trans ?_⟩
  ext x
  rw [Set.mem_sInter]
  constructor
  · intro h s hs
    obtain ⟨K, rfl⟩ := hF hs
    exact h ⟨K, hs⟩
  · exact fun h K => h _ K.property

/-- grp.foundations.subgroups-form-a-complete-lattice.proof-apply-the-intersection-theorem, closure applied to the range, then meet and join. -/
lemma indexed {ι : Type v} (H : ι → Subgroup G) :
      (∃ m : Subgroup G, (m : Set G) = ⋂ i, (H i : Set G) ∧ IsGLB (Set.range H) m) ∧
      (∃ j : Subgroup G, IsLUB (Set.range H) j ∧
        (j : Set G) = ⋂₀ {s | ∃ K : Subgroup G, (K : Set G) = s ∧ ∀ i, (H i : Set G) ⊆ s} ∧
        j = Subgroup.closure (⋃ i, (H i : Set G)) ∧
        (j : Set G) = {x | ∃ l : List G, (∀ a ∈ l, ∃ i, a ∈ H i) ∧ l.prod = x}) := by
  let c : Subgroup G → Sub G := fun K => ⟨K, K, rfl⟩
  let F := Set.range fun i => c (H i)
  obtain ⟨⟨M, em, lm⟩, ⟨J, ej, uj, _, _⟩⟩ :=
    (intersection_family (Sub G) closure_step).2.1 F
  have meet_step : ∃ m : Subgroup G, (m : Set G) = ⋂ i, (H i : Set G) ∧
      IsGLB (Set.range H) m := by
    obtain ⟨m, hm⟩ := M.property
    have eq : c m = M := Subtype.ext hm
    rw [← eq] at lm
    refine ⟨m, hm.trans (em.trans ?_), ?_, ?_⟩
    · ext x
      rw [Set.mem_sInter, Set.mem_iInter]
      constructor
      · exact fun h i => h _ ⟨c (H i), ⟨i, rfl⟩, rfl⟩
      · rintro h _ ⟨_, ⟨i, rfl⟩, rfl⟩
        exact h i
    · rintro _ ⟨i, rfl⟩
      exact @lm.1 (c (H i)) ⟨i, rfl⟩
    · intro K hK
      refine @lm.2 (c K) ?_
      rintro _ ⟨i, rfl⟩
      exact hK (a := H i) ⟨i, rfl⟩
  refine ⟨meet_step, ?_⟩
  obtain ⟨j, hj⟩ := J.property
  have eq : c j = J := Subtype.ext hj
  rw [← eq] at uj
  have bound : IsLUB (Set.range H) j := by
    constructor
    · rintro _ ⟨i, rfl⟩
      exact @uj.1 (c (H i)) ⟨i, rfl⟩
    · intro K hK
      refine @uj.2 (c K) ?_
      rintro _ ⟨i, rfl⟩
      exact hK (a := H i) ⟨i, rfl⟩
  have above (s : Set G) : ⋃₀ (Subtype.val '' F) ⊆ s ↔ ∀ i, (H i : Set G) ⊆ s := by
    constructor
    · intro h i x hx
      exact h (Set.mem_sUnion.mpr ⟨_, ⟨c (H i), ⟨i, rfl⟩, rfl⟩, hx⟩)
    · intro h x hx
      obtain ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, hi⟩ := Set.mem_sUnion.mp hx
      exact h i hi
  have inter : (j : Set G) =
      ⋂₀ {s | ∃ K : Subgroup G, (K : Set G) = s ∧ ∀ i, (H i : Set G) ⊆ s} := by
    refine hj.trans (ej.trans (congrArg Set.sInter ?_))
    ext s
    simp only [Set.mem_ofPred_eq, Sub, exists_and_right]
    exact and_congr_right fun _ => above s
  have generated : j = Subgroup.closure (⋃ i, (H i : Set G)) := by
    ext x
    rw [Subgroup.mem_closure]
    change x ∈ (j : Set G) ↔ _
    rw [inter, Set.mem_sInter]
    constructor
    · intro h K hK
      exact h _ ⟨K, rfl, Set.iUnion_subset_iff.mp hK⟩
    · rintro h _ ⟨K, rfl, hK⟩
      exact h K (Set.iUnion_subset hK)
  refine ⟨j, bound, inter, generated, ?_⟩
  have products := GeneratedSubgroup.joinIsProducts H
  rw [Subgroup.iSup_eq_closure] at products
  rw [generated]
  exact products

/-- grp.foundations.subgroups-form-a-complete-lattice.proof-apply-the-intersection-theorem, closure through pairs. -/
theorem subgroup_lattice :
    IsCompleteLatticeOrder (Subgroup G) ∧
    (∀ {ι : Type v} (H : ι → Subgroup G),
      (∃ m : Subgroup G, (m : Set G) = ⋂ i, (H i : Set G) ∧ IsGLB (Set.range H) m) ∧
      (∃ j : Subgroup G, IsLUB (Set.range H) j ∧
        (j : Set G) = ⋂₀ {s | ∃ K : Subgroup G, (K : Set G) = s ∧ ∀ i, (H i : Set G) ⊆ s} ∧
        j = Subgroup.closure (⋃ i, (H i : Set G)) ∧
        (j : Set G) = {x | ∃ l : List G, (∀ a ∈ l, ∃ i, a ∈ H i) ∧ l.prod = x})) ∧
    (∃ t : Subgroup G, (t : Set G) = Set.univ ∧ IsGreatest Set.univ t ∧ IsGLB (∅ : Set (Subgroup G)) t) ∧
    (∃ b : Subgroup G, (b : Set G) = {1} ∧ IsLeast Set.univ b ∧ IsLUB (∅ : Set (Subgroup G)) b) ∧
    (∀ H K : Subgroup G,
      (∃ m : Subgroup G, (m : Set G) = (H : Set G) ∩ K ∧ IsGLB {H, K} m) ∧
      (∃ j : Subgroup G, j = Subgroup.closure ((H : Set G) ∪ K) ∧ IsLUB {H, K} j ∧
        ((j : Set G) = (H : Set G) ∪ K → H ≤ K ∨ K ≤ H))) := by
  -- Extremes from the same family theorem.
  obtain ⟨⟨T, et, _, gt⟩, ⟨B, eb, lb⟩⟩ :=
    (intersection_family (Sub G) closure_step).2.2
  obtain ⟨t, ht⟩ := T.property
  obtain ⟨b, hb⟩ := B.property
  have greatest : IsGreatest Set.univ t := by
    refine ⟨Set.mem_univ _, ?_⟩
    intro K _
    change (K : Set G) ⊆ (t : Set G)
    rw [ht]
    exact @gt.2 ⟨K, K, rfl⟩ (Set.mem_univ _)
  have least : IsLeast Set.univ b := by
    refine ⟨Set.mem_univ _, ?_⟩
    intro K _
    change (b : Set G) ⊆ (K : Set G)
    rw [hb]
    exact @lb.2 ⟨K, K, rfl⟩ (Set.mem_univ _)
  have identity : (b : Set G) = {1} := by
    rw [hb, eb]
    have trivialSub : ({1} : Set G) ∈ Sub G := by
      apply (Subgroups.subgroupOneStep _).mpr
      refine ⟨⟨1, rfl⟩, ?_⟩
      simp
    refine Set.Subset.antisymm (fun _ hx => Set.mem_sInter.mp hx _ trivialSub) ?_
    apply Set.singleton_subset_iff.mpr
    apply Set.mem_sInter.mpr
    rintro _ ⟨K, rfl⟩
    exact K.one_mem
  have complete : IsCompleteLatticeOrder (Subgroup G) := by
    refine ⟨⟨t⟩, ?_⟩
    intro S
    obtain ⟨⟨m, _, hm⟩, ⟨j, hj, _⟩⟩ := indexed (fun K : S => K.val)
    have e : Set.range (fun K : S => K.val) = S := by
      ext K
      exact ⟨by rintro ⟨L, rfl⟩; exact L.property, fun h => ⟨⟨K, h⟩, rfl⟩⟩
    rw [e] at hm hj
    exact ⟨⟨j, hj⟩, m, hm⟩
  refine ⟨complete, fun H => indexed H,
    ⟨t, ht.trans et, greatest, fun _ h => h.elim, fun _ _ => greatest.2 (Set.mem_univ _)⟩,
    ⟨b, identity, least, fun _ h => h.elim, fun _ _ => least.2 (Set.mem_univ _)⟩, ?_⟩
  -- Pairs are the two values of a Boolean family.
  intro H K
  let f : Bool → Subgroup G := fun i => if i then K else H
  obtain ⟨⟨m, em, hm⟩, ⟨j, hj, _, ej, _⟩⟩ := indexed f
  have range_eq : Set.range f = {H, K} := by
    ext L
    simp [f, eq_comm]
  rw [range_eq] at hm hj
  refine ⟨⟨m, em.trans ?_, hm⟩, j, ej.trans ?_, hj,
    fun h => (Subgroups.subgroupUnionIff H K).mp ⟨j, h⟩⟩
  · ext x
    simp [f]
  · congr 1
    ext x
    simp [f]

end Arche.Lessons.Foundations.SubgroupMeets
