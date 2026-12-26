import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-!
# Subgroups: the identity, the tests, and the complete lattice

A subgroup is taken in the sense of the lesson: a subset that is a group under the restricted
product. The tests show that this is the same as Mathlib's closure conditions.
-/

namespace Arche.Lessons.GroupProofs.Foundations.SubgroupTestsAndJoins

variable {G : Type*} [Group G]

/-- `H ≤ G` as the lesson defines it: `H` carries a group structure whose product is the product
of `G`. In particular `H` is closed under the product. -/
def IsSubgroupOf (H : Set G) : Prop :=
  ∃ _ : Group H, ∀ x y : H, ((x * y : H) : G) = (x : G) * (y : G)

/-- Atom `grp.foundations.subgroup-identity.proof-idempotent-is-identity`.
The identity `f` of `H` satisfies `ff = f = fe` in `G`, so `f = e` by cancellation; the inverse in
`H` is then a left inverse in `G`. -/
theorem identity_and_inverses (H : Set G) [Group H]
    (hmul : ∀ x y : H, ((x * y : H) : G) = (x : G) * (y : G)) :
    ((1 : H) : G) = 1 ∧ ∀ h : H, ((h⁻¹ : H) : G) = (h : G)⁻¹ := by
  have hone : ((1 : H) : G) = 1 := by
    have hff : ((1 : H) : G) * ((1 : H) : G) = ((1 : H) : G) * 1 := by
      rw [← hmul, mul_one, mul_one]
    exact mul_left_cancel hff
  refine ⟨hone, fun h => ?_⟩
  have hleft : ((h⁻¹ : H) : G) * (h : G) = 1 := by rw [← hmul, inv_mul_cancel, hone]
  exact eq_inv_of_mul_eq_one_left hleft

/-- Atom `grp.foundations.subgroup-tests.proof-tests-are-equivalent`.
The implications are those of the prose: 1 to 2 to 3 to 4 to 2 to 1, and the test with `a⁻¹b`
beside them. -/
theorem subgroup_tests (H : Set G) :
    List.TFAE [
      IsSubgroupOf H,
      (1 : G) ∈ H ∧ ∀ a ∈ H, ∀ b ∈ H, a * b ∈ H ∧ a⁻¹ ∈ H,
      H.Nonempty ∧ ∀ a ∈ H, ∀ b ∈ H, a * b ∈ H ∧ a⁻¹ ∈ H,
      H.Nonempty ∧ ∀ a ∈ H, ∀ b ∈ H, a * b⁻¹ ∈ H,
      H.Nonempty ∧ ∀ a ∈ H, ∀ b ∈ H, a⁻¹ * b ∈ H,
      ∃ K : Subgroup G, (K : Set G) = H] ∧
    ((∀ a ∈ (∅ : Set G), ∀ b ∈ (∅ : Set G),
        a * b ∈ (∅ : Set G) ∧ a⁻¹ ∈ (∅ : Set G) ∧ a * b⁻¹ ∈ (∅ : Set G) ∧ a⁻¹ * b ∈ (∅ : Set G)) ∧
      ¬ IsSubgroupOf (∅ : Set G)) := by
  constructor
  · tfae_have 1 → 2 := by
      rintro ⟨inst, hmul⟩
      obtain ⟨hone, hinv⟩ := identity_and_inverses H hmul
      refine ⟨hone ▸ (1 : H).2, fun a ha b hb => ⟨?_, ?_⟩⟩
      · exact hmul ⟨a, ha⟩ ⟨b, hb⟩ ▸ (⟨a, ha⟩ * ⟨b, hb⟩ : H).2
      · exact hinv ⟨a, ha⟩ ▸ (⟨a, ha⟩⁻¹ : H).2
    tfae_have 2 → 3 := fun h => ⟨⟨1, h.1⟩, h.2⟩
    tfae_have 3 → 4 := fun h => ⟨h.1, fun a ha b hb => (h.2 a ha b⁻¹ (h.2 b hb b hb).2).1⟩
    tfae_have 4 → 2 := by
      rintro ⟨⟨a, ha⟩, h⟩
      have hone : (1 : G) ∈ H := mul_inv_cancel a ▸ h a ha a ha
      have hinv : ∀ b ∈ H, b⁻¹ ∈ H := fun b hb => one_mul b⁻¹ ▸ h 1 hone b hb
      refine ⟨hone, fun a ha b hb => ⟨?_, hinv a ha⟩⟩
      have := h a ha b⁻¹ (hinv b hb)
      rwa [inv_inv] at this
    tfae_have 2 → 1 := by
      rintro ⟨hone, h⟩
      refine ⟨{ mul := fun x y => ⟨x.1 * y.1, (h _ x.2 _ y.2).1⟩
                one := ⟨1, hone⟩
                inv := fun x => ⟨x.1⁻¹, (h _ x.2 _ x.2).2⟩
                mul_assoc := fun x y z => Subtype.ext (mul_assoc x.1 y.1 z.1)
                one_mul := fun x => Subtype.ext (one_mul x.1)
                mul_one := fun x => Subtype.ext (mul_one x.1)
                inv_mul_cancel := fun x => Subtype.ext (inv_mul_cancel x.1) }, fun x y => rfl⟩
    tfae_have 5 → 2 := by
      rintro ⟨⟨a, ha⟩, h⟩
      have hone : (1 : G) ∈ H := inv_mul_cancel a ▸ h a ha a ha
      have hinv : ∀ b ∈ H, b⁻¹ ∈ H := fun b hb => mul_one b⁻¹ ▸ h b hb 1 hone
      refine ⟨hone, fun a ha b hb => ⟨?_, hinv a ha⟩⟩
      have := h a⁻¹ (hinv a ha) b hb
      rwa [inv_inv] at this
    tfae_have 2 → 5 := fun h =>
      ⟨⟨1, h.1⟩, fun a ha b hb => (h.2 a⁻¹ (h.2 a ha a ha).2 b hb).1⟩
    tfae_have 2 → 6 := fun h =>
      ⟨{ carrier := H
         mul_mem' := fun ha hb => (h.2 _ ha _ hb).1
         one_mem' := h.1
         inv_mem' := fun ha => (h.2 _ ha _ ha).2 }, rfl⟩
    tfae_have 6 → 2 := by
      rintro ⟨K, rfl⟩
      exact ⟨K.one_mem, fun a ha b hb => ⟨K.mul_mem ha hb, K.inv_mem ha⟩⟩
    tfae_finish
  · refine ⟨fun a ha => ha.elim, ?_⟩
    rintro ⟨inst, -⟩
    exact (1 : (∅ : Set G)).2

/-! ### The complete lattice of subgroups -/

/-- The products `u₁ u₂ ⋯ uₙ`, `n ≥ 0`, of elements of the subgroups `H i`. -/
def products {ι : Type*} (H : ι → Subgroup G) : Set G :=
  {x | ∃ l : List G, (∀ u ∈ l, u ∈ ⋃ i, (H i : Set G)) ∧ l.prod = x}

/-- The products form a subgroup. -/
def productSubgroup {ι : Type*} (H : ι → Subgroup G) : Subgroup G where
  carrier := products H
  one_mem' := ⟨[], by simp, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨l, hl, rfl⟩ ⟨l', hl', rfl⟩
    refine ⟨l ++ l', fun u hu => ?_, List.prod_append⟩
    exact (List.mem_append.mp hu).elim (hl u) (hl' u)
  inv_mem' := by
    rintro _ ⟨l, hl, rfl⟩
    refine ⟨(l.map (·⁻¹)).reverse, fun u hu => ?_, (List.prod_inv_reverse l).symm⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hu)
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hl v hv)
    exact Set.mem_iUnion.mpr ⟨i, (H i).inv_mem hi⟩

/-- The intersection of a family of subgroups, the whole group for the empty family. -/
def intersection {ι : Type*} (H : ι → Subgroup G) : Subgroup G where
  carrier := ⋂ i, (H i : Set G)
  one_mem' := Set.mem_iInter.mpr fun i => (H i).one_mem
  mul_mem' := fun ha hb => Set.mem_iInter.mpr fun i =>
    (H i).mul_mem (Set.mem_iInter.mp ha i) (Set.mem_iInter.mp hb i)
  inv_mem' := fun ha => Set.mem_iInter.mpr fun i => (H i).inv_mem (Set.mem_iInter.mp ha i)

theorem isGLB_intersection {ι : Type*} (H : ι → Subgroup G) :
    IsGLB (Set.range H) (intersection H) := by
  constructor
  · rintro _ ⟨i, rfl⟩ x hx
    exact Set.mem_iInter.mp hx i
  · intro K hK x hx
    exact Set.mem_iInter.mpr fun i => hK ⟨i, rfl⟩ hx

/-- A subgroup that contains every `H i` contains every product. -/
theorem productSubgroup_le {ι : Type*} (H : ι → Subgroup G) (K : Subgroup G)
    (hK : ∀ i, H i ≤ K) : productSubgroup H ≤ K := by
  rintro _ ⟨l, hl, rfl⟩
  refine K.list_prod_mem fun u hu => ?_
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hl u hu)
  exact hK i hi

theorem le_productSubgroup {ι : Type*} (H : ι → Subgroup G) (i : ι) : H i ≤ productSubgroup H :=
  fun x hx => ⟨[x], by simpa using ⟨i, hx⟩, by simp⟩

theorem isLUB_productSubgroup {ι : Type*} (H : ι → Subgroup G) :
    IsLUB (Set.range H) (productSubgroup H) := by
  constructor
  · rintro _ ⟨i, rfl⟩
    exact le_productSubgroup H i
  · intro K hK
    exact productSubgroup_le H K fun i => hK ⟨i, rfl⟩

/-- The smallest subgroup that contains the union is the subgroup generated by it. -/
theorem productSubgroup_eq_closure {ι : Type*} (H : ι → Subgroup G) :
    productSubgroup H = Subgroup.closure (⋃ i, (H i : Set G)) := by
  apply le_antisymm
  · exact productSubgroup_le H _ fun i x hx =>
      Subgroup.subset_closure (Set.mem_iUnion.mpr ⟨i, hx⟩)
  · rw [Subgroup.closure_le]
    exact Set.iUnion_subset fun i => le_productSubgroup H i

/-- Atom `grp.foundations.subgroups-form-a-complete-lattice.proof-build-the-join-from-products`.
The intersection is checked to be the greatest lower bound, and the set of products to be a
subgroup and the least upper bound. -/
theorem complete_lattice (G : Type*) [Group G] :
    (∀ S : Set (Subgroup G), (∃ D, IsGLB S D) ∧ ∃ W, IsLUB S W) ∧
    (∀ (ι : Type*) (H : ι → Subgroup G),
      (∃ D : Subgroup G, (D : Set G) = ⋂ i, (H i : Set G) ∧ IsGLB (Set.range H) D ∧
        ⨅ i, H i = D) ∧
      IsLUB (Set.range H) (Subgroup.closure (⋃ i, (H i : Set G))) ∧
      ⨆ i, H i = Subgroup.closure (⋃ i, (H i : Set G)) ∧
      (Subgroup.closure (⋃ i, (H i : Set G)) : Set G) =
        ⋂ K ∈ {K : Subgroup G | ∀ i, H i ≤ K}, (K : Set G) ∧
      (Subgroup.closure (⋃ i, (H i : Set G)) : Set G) = products H ∧
      (IsEmpty ι → (⋂ i, (H i : Set G)) = Set.univ ∧ products H = {1})) ∧
    (IsLeast Set.univ (⊥ : Subgroup G) ∧ ((⊥ : Subgroup G) : Set G) = {1} ∧
      IsGreatest Set.univ (⊤ : Subgroup G) ∧ ((⊤ : Subgroup G) : Set G) = Set.univ) ∧
    (∀ H K : Subgroup G,
      (∃ D : Subgroup G, (D : Set G) = (H : Set G) ∩ K ∧ IsGLB {H, K} D ∧ H ⊓ K = D) ∧
      IsLUB {H, K} (Subgroup.closure ((H : Set G) ∪ K)) ∧
      H ⊔ K = Subgroup.closure ((H : Set G) ∪ K) ∧
      (((H ⊔ K : Subgroup G) : Set G) = (H : Set G) ∪ K ↔ H ≤ K ∨ K ≤ H)) := by
  refine ⟨fun S => ?_, fun ι H => ?_, ?_, fun H K => ?_⟩
  · have h1 := isGLB_intersection (fun K : S => (K : Subgroup G))
    have h2 := isLUB_productSubgroup (fun K : S => (K : Subgroup G))
    rw [Subtype.range_coe] at h1 h2
    exact ⟨⟨_, h1⟩, _, h2⟩
  · have hW := isLUB_productSubgroup H
    refine ⟨⟨intersection H, rfl, isGLB_intersection H, (isGLB_intersection H).iInf_eq⟩, ?_⟩
    rw [← productSubgroup_eq_closure]
    refine ⟨hW, hW.iSup_eq, ?_, rfl, fun hι => ⟨Set.iInter_of_empty _, ?_⟩⟩
    · apply Set.Subset.antisymm
      · exact Set.subset_iInter₂ fun K hK => productSubgroup_le H K hK
      · exact Set.biInter_subset_of_mem
          (show productSubgroup H ∈ {K : Subgroup G | ∀ i, H i ≤ K} from le_productSubgroup H)
    · ext x
      constructor
      · rintro ⟨l, hl, rfl⟩
        have : l = [] := List.eq_nil_iff_forall_not_mem.mpr fun u hu => by
          obtain ⟨i, -⟩ := Set.mem_iUnion.mp (hl u hu)
          exact hι.elim i
        rw [this]; rfl
      · rintro rfl
        exact (productSubgroup H).one_mem
  · refine ⟨⟨trivial, fun K _ x hx => ?_⟩, rfl, ⟨trivial, fun K _ x _ => trivial⟩, rfl⟩
    rw [show x = 1 from hx]
    exact K.one_mem
  · let F : Bool → Subgroup G := fun i => if i then K else H
    have hF : Set.range F = {H, K} := by
      rw [Bool.range_eq]; simp [F]
    have hI : (⋂ i, (F i : Set G)) = (H : Set G) ∩ K := by
      ext x; simp [F]
    have hU : (⋃ i, (F i : Set G)) = (H : Set G) ∪ K := by
      ext x; simp [F]
    have h1 := isGLB_intersection F
    have h2 := isLUB_productSubgroup F
    rw [hF] at h1 h2
    rw [productSubgroup_eq_closure, hU] at h2
    have h3 : H ⊔ K = Subgroup.closure ((H : Set G) ∪ K) := isLUB_pair.unique h2
    refine ⟨⟨intersection F, hI, h1, isGLB_pair.unique h1⟩, h2, h3, ?_, ?_⟩
    · intro hun
      by_contra hcon
      obtain ⟨h12, h21⟩ := not_or.mp hcon
      obtain ⟨x, hx, hxK⟩ := not_le_iff_exists_mem_notMem.mp h12
      obtain ⟨y, hy, hyH⟩ := not_le_iff_exists_mem_notMem.mp h21
      have hxy : x * y ∈ ((H ⊔ K : Subgroup G) : Set G) :=
        mul_mem (Subgroup.mem_sup_left hx) (Subgroup.mem_sup_right hy)
      rw [hun] at hxy
      rcases hxy with h | h
      · exact hyH ((H.mul_mem_cancel_left hx).mp h)
      · exact hxK ((K.mul_mem_cancel_right hy).mp h)
    · rintro (h | h)
      · rw [sup_eq_right.mpr h]; exact (Set.union_eq_right.mpr h).symm
      · rw [sup_eq_left.mpr h]; exact (Set.union_eq_left.mpr h).symm

end Arche.Lessons.GroupProofs.Foundations.SubgroupTestsAndJoins
