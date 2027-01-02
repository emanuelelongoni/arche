import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Conj
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.ProductsDirect2.CentreOnFactors

open scoped commutatorElement

variable {G H : Type*} [Group G] [Group H]

/-- Part 1: a pair commutes with `(g, h)` exactly when its entries commute with `g` and `h`. -/
theorem centralizer_entrywise (g : G) (h : H) :
    Subgroup.centralizer {(g, h)} =
      (Subgroup.centralizer {g}).prod (Subgroup.centralizer {h}) := by
  ext p
  rw [Subgroup.mem_prod, Subgroup.mem_centralizer_singleton_iff,
    Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff]
  exact Prod.ext_iff

/-- Part 2: conjugacy of pairs is conjugacy in each entry. -/
theorem isConj_pair (g x : G) (h y : H) : IsConj (g, h) (x, y) ↔ IsConj g x ∧ IsConj h y := by
  simp only [isConj_iff]
  constructor
  · rintro ⟨⟨a, b⟩, hab⟩
    exact ⟨⟨a, congrArg Prod.fst hab⟩, ⟨b, congrArg Prod.snd hab⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨(a, b), Prod.ext ha hb⟩

/-- Part 2: the class of a pair, as a set, is the product of the classes of its entries. -/
theorem class_pair (g : G) (h : H) :
    conjugatesOf (g, h) = conjugatesOf g ×ˢ conjugatesOf h :=
  Set.ext fun p => isConj_pair g p.1 h p.2

/-- Part 2: different pairs of classes have different products, since classes are not empty. -/
theorem class_pair_injective {g g' : G} {h h' : H}
    (eq : conjugatesOf g ×ˢ conjugatesOf h = conjugatesOf g' ×ˢ conjugatesOf h') :
    conjugatesOf g = conjugatesOf g' ∧ conjugatesOf h = conjugatesOf h' := by
  have ng (a : G) : (conjugatesOf a).Nonempty := ⟨a, mem_conjugatesOf_self⟩
  have nh (a : H) : (conjugatesOf a).Nonempty := ⟨a, mem_conjugatesOf_self⟩
  constructor
  · rw [← Set.fst_image_prod (conjugatesOf g) (nh h), eq, Set.fst_image_prod _ (nh h')]
  · rw [← Set.snd_image_prod (ng g) (conjugatesOf h), eq, Set.snd_image_prod (ng g')]

/-- Part 2: the classes of `G × H` correspond to the pairs of classes. -/
theorem classes_bijective : Function.Bijective fun C : ConjClasses (G × H) =>
    (C.map (MonoidHom.fst G H), C.map (MonoidHom.snd G H)) := by
  constructor
  · intro C D
    obtain ⟨⟨g, h⟩, rfl⟩ := C.exists_rep
    obtain ⟨⟨x, y⟩, rfl⟩ := D.exists_rep
    intro eq
    exact ConjClasses.mk_eq_mk_iff_isConj.mpr ((isConj_pair g x h y).mpr
      ⟨ConjClasses.mk_eq_mk_iff_isConj.mp (congrArg Prod.fst eq),
        ConjClasses.mk_eq_mk_iff_isConj.mp (congrArg Prod.snd eq)⟩)
  · rintro ⟨C, D⟩
    obtain ⟨g, rfl⟩ := C.exists_rep
    obtain ⟨h, rfl⟩ := D.exists_rep
    exact ⟨ConjClasses.mk (g, h), rfl⟩

/-- Part 3: an element is central as soon as it commutes with `G × 1` and `1 × H`. -/
theorem center_iff_factors (p : G × H) : p ∈ Subgroup.center (G × H) ↔
    (∀ x : G, (x, (1 : H)) * p = p * (x, 1)) ∧ ∀ y : H, ((1 : G), y) * p = p * (1, y) := by
  rw [Subgroup.mem_center_iff]
  refine ⟨fun hp => ⟨fun x => hp _, fun y => hp _⟩, fun hp q => ?_⟩
  have split : q = (q.1, 1) * (1, q.2) := by simp
  calc q * p = (q.1, 1) * ((1, q.2) * p) := by rw [← mul_assoc, ← split]
    _ = ((q.1, 1) * p) * (1, q.2) := by rw [hp.2, mul_assoc]
    _ = p * q := by rw [hp.1, mul_assoc, ← split]

theorem center_entrywise :
    Subgroup.center (G × H) = (Subgroup.center G).prod (Subgroup.center H) := by
  ext ⟨g, h⟩
  rw [center_iff_factors, Subgroup.mem_prod, Subgroup.mem_center_iff, Subgroup.mem_center_iff]
  simp only [Prod.mk_mul_mk, one_mul, mul_one, Prod.mk.injEq, and_true, true_and]

/-- Part 4: the commutators of `G × H` are the pairs of commutators. -/
theorem commutatorSet_pair :
    commutatorSet (G × H) = commutatorSet G ×ˢ commutatorSet H := by
  ext ⟨s, t⟩
  simp only [Set.mem_prod, mem_commutatorSet_iff]
  constructor
  · rintro ⟨⟨g, h⟩, ⟨x, y⟩, eq⟩
    exact ⟨⟨g, x, congrArg Prod.fst eq⟩, ⟨h, y, congrArg Prod.snd eq⟩⟩
  · rintro ⟨⟨g, x, hs⟩, ⟨h, y, ht⟩⟩
    exact ⟨(g, h), (x, y), Prod.ext hs ht⟩

/-- Part 4: the derived subgroup of the product. -/
theorem commutator_pair : commutator (G × H) = (commutator G).prod (commutator H) := by
  rw [commutator_eq_closure (G × H), commutatorSet_pair]
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    rw [commutator_eq_closure G, commutator_eq_closure H]
    exact ⟨Subgroup.subset_closure hs, Subgroup.subset_closure ht⟩
  · set D := Subgroup.closure (commutatorSet G ×ˢ commutatorSet H)
    have left : (commutator G).map (MonoidHom.inl G H) ≤ D := by
      rw [commutator_eq_closure, MonoidHom.map_closure, Subgroup.closure_le]
      rintro _ ⟨s, hs, rfl⟩
      exact Subgroup.subset_closure ⟨hs, one_mem_commutatorSet H⟩
    have right : (commutator H).map (MonoidHom.inr G H) ≤ D := by
      rw [commutator_eq_closure, MonoidHom.map_closure, Subgroup.closure_le]
      rintro _ ⟨t, ht, rfl⟩
      exact Subgroup.subset_closure ⟨one_mem_commutatorSet G, ht⟩
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    have product := D.mul_mem (left ⟨s, hs, rfl⟩) (right ⟨t, ht, rfl⟩)
    simpa using product

/-- `grp.products.centre-of-product.proof-test-against-each-factor`: centralisers, conjugacy
classes, centre and commutators of a direct product of two groups. -/
theorem centre_of_product :
    -- 1. centralisers
    (∀ (g : G) (h : H), Subgroup.centralizer {(g, h)} =
      (Subgroup.centralizer {g}).prod (Subgroup.centralizer {h})) ∧
    -- 2. the class of a pair, distinct pairs of classes, and the number of classes
    (∀ (g : G) (h : H), conjugatesOf (g, h) = conjugatesOf g ×ˢ conjugatesOf h) ∧
    (∀ (g g' : G) (h h' : H),
      conjugatesOf g ×ˢ conjugatesOf h = conjugatesOf g' ×ˢ conjugatesOf h' →
        conjugatesOf g = conjugatesOf g' ∧ conjugatesOf h = conjugatesOf h') ∧
    Nat.card (ConjClasses (G × H)) = Nat.card (ConjClasses G) * Nat.card (ConjClasses H) ∧
    -- 3. the centre
    Subgroup.center (G × H) = (Subgroup.center G).prod (Subgroup.center H) ∧
    -- 4. commutators and the derived subgroup
    (∀ (g x : G) (h y : H), ⁅(g, h), (x, y)⁆ = (⁅g, x⁆, ⁅h, y⁆)) ∧
    commutatorSet (G × H) = commutatorSet G ×ˢ commutatorSet H ∧
    commutator (G × H) = (commutator G).prod (commutator H) :=
  ⟨centralizer_entrywise, class_pair, fun _ _ _ _ => class_pair_injective,
    by rw [← Nat.card_prod, Nat.card_eq_of_bijective _ classes_bijective],
    center_entrywise, fun _ _ _ _ => rfl, commutatorSet_pair, commutator_pair⟩

end Arche.Lessons.GroupProofs.ProductsDirect2.CentreOnFactors
