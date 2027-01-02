import Arche.Lessons.Next.N9Extensions.SharedGroups
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! `mod.glue.among-groups.proof`: extensions of modules among the central extensions. -/

noncomputable section

namespace Arche.Lessons.Next.N9Extensions.AmongGroups

open Function Multiplicative Arche.Lessons.LowDegree.BaerSum SharedGroups
open Arche.Lessons.Homological.BaerSum (Extension)
open scoped DirectSum

universe u v w

/-- For the trivial action a bilinear map is a normalised cocycle. -/
def bilinear {Q : Type u} {A : Type v} [AddCommGroup Q] [AddCommGroup A] (b : Q →+ Q →+ A) :
    Z2 (Up Q) A :=
  ⟨fun x y => b (toAdd (α := Q) x) (toAdd (α := Q) y),
    fun x => ⟨(DFunLike.congr_fun (map_zero b) _ :), map_zero (b (toAdd (α := Q) x))⟩, fun x y z => by
      change b (toAdd (α := Q) y) (toAdd (α := Q) z) +
          b (toAdd (α := Q) x) (toAdd (α := Q) y + toAdd (α := Q) z) =
        b (toAdd (α := Q) x) (toAdd (α := Q) y) +
          b (toAdd (α := Q) x + toAdd (α := Q) y) (toAdd (α := Q) z)
      rw [map_add, map_add, AddMonoidHom.add_apply]
      abel⟩

theorem skew_bilinear {Q : Type u} {A : Type v} [AddCommGroup Q] [AddCommGroup A]
    (b : Q →+ Q →+ A) (x y : Q) :
    (skew (QuotientAddGroup.mk (bilinear b) : H Q A)).1 x y = b x y - b y x := rfl

/-- `β(rg, sg) = rs β(g, g) = 0`: on a cyclic group every alternating map is `0`. The statement is
for two elements of `Q` that come from one cyclic group `C`. -/
theorem cyclic {Q : Type u} {A : Type v} [AddCommGroup Q] [AddCommGroup A] {C : Type*}
    [AddCommGroup C] [IsAddCyclic C] (j : C →+ Q) (β : Alt Q A) (a b : C) :
    β.1 (j a) (j b) = 0 := by
  obtain ⟨g, hg⟩ := IsAddCyclic.exists_generator (α := C)
  obtain ⟨r, rfl⟩ := hg a
  obtain ⟨s, rfl⟩ := hg b
  change β.1 (j (r • g)) (j (s • g)) = 0
  rw [map_zsmul, map_zsmul, map_zsmul, map_zsmul, AddMonoidHom.zsmul_apply, β.2, smul_zero,
    smul_zero]

section Half

variable {Q : Type u} {A : Type v} [AddCommGroup Q] [AddCommGroup A] {ι : Type*} [LinearOrder ι]
  {C : ι → Type*} [∀ i, AddCommGroup (C i)] (e : Q ≃+ ⨁ i, C i)

/-- The summand `C i` in `Q`. -/
def summand (i : ι) : C i →+ Q := e.symm.toAddMonoidHom.comp (DirectSum.of C i)

/-- The component `x_i`, as an element of `Q`. -/
def comp (x : Q) (i : ι) : Q := summand e i (e x i)

/-- The bilinear map of `half` on the direct sum. -/
def core (β : Q →+ Q →+ A) : (⨁ i, C i) →+ (⨁ i, C i) →+ A :=
  DirectSum.toAddMonoid fun i => AddMonoidHom.flip (DirectSum.toAddMonoid fun j =>
    if j < i then (β.comp (summand e i)).flip.comp (summand e j) else 0)

/-- The bilinear map `f(x, y) = ∑_{i > j} β(x_i, y_j)`; the formula is `half_apply`. -/
def half (β : Q →+ Q →+ A) : Q →+ Q →+ A :=
  AddMonoidHom.mk' (fun x => (core e β (e x)).comp e.toAddMonoidHom) fun x y => by
    ext z
    change core e β (e (x + y)) (e z) = core e β (e x) (e z) + core e β (e y) (e z)
    rw [map_add, map_add]
    rfl

/-- An element is the finite sum of its components. -/
theorem sum_comp (x : Q) : ∃ S : Finset ι, ∀ T, S ⊆ T → e x = ∑ i ∈ T, DirectSum.of C i (e x i) := by
  classical
  refine ⟨(e x).support, fun T h => ?_⟩
  rw [← Finset.sum_subset h]
  · exact (DirectSum.sum_support_of (e x)).symm
  · intro i _ hi
    rw [DFinsupp.notMem_support_iff.mp hi, map_zero]

theorem sum_comp' {x : Q} {T : Finset ι} (h : e x = ∑ i ∈ T, DirectSum.of C i (e x i)) :
    x = ∑ i ∈ T, comp e x i := by
  apply e.injective
  rw [map_sum]
  exact h.trans (Finset.sum_congr rfl fun i _ => (e.apply_symm_apply _).symm)

/-- For a finite set `T` of indices that contains those of the components of `x` and `y`. -/
theorem half_apply (β : Q →+ Q →+ A) {x y : Q} {T : Finset ι}
    (hx : e x = ∑ i ∈ T, DirectSum.of C i (e x i)) (hy : e y = ∑ i ∈ T, DirectSum.of C i (e y i)) :
    half e β x y = ∑ i ∈ T, ∑ j ∈ T, if j < i then β (comp e x i) (comp e y j) else 0 := by
  change core e β (e x) (e y) = _
  rw [hx, map_sum, AddMonoidHom.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [core, DirectSum.toAddMonoid_of, AddMonoidHom.flip_apply, hy, map_sum,
    AddMonoidHom.finsetSum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [DirectSum.toAddMonoid_of]
  split_ifs <;> rfl

/-- Step 3. If the summands are cyclic, `f(x, y) - f(y, x) = β(x, y)`. -/
theorem half_skew [∀ i, IsAddCyclic (C i)] (β : Alt Q A) (x y : Q) :
    half e β.1 x y - half e β.1 y x = β.1 x y := by
  classical
  obtain ⟨S, hS⟩ := sum_comp e x
  obtain ⟨S', hS'⟩ := sum_comp e y
  have hx := hS (S ∪ S') Finset.subset_union_left
  have hy := hS' (S ∪ S') Finset.subset_union_right
  -- The second sum with the names of the indices exchanged, by `β(y, x) = -β(x, y)`.
  have second : half e β.1 y x = ∑ i ∈ S ∪ S', ∑ j ∈ S ∪ S',
      if i < j then -β.1 (comp e x i) (comp e y j) else 0 := by
    rw [half_apply e β.1 hy hx, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Alt.swap β (comp e x i)]
  have all : β.1 x y = ∑ i ∈ S ∪ S', ∑ j ∈ S ∪ S', β.1 (comp e x i) (comp e y j) := by
    conv_lhs => rw [sum_comp' e hx, sum_comp' e hy, map_sum β.1, AddMonoidHom.finsetSum_apply]
    exact Finset.sum_congr rfl fun i _ => map_sum _ _ _
  rw [half_apply e β.1 hx hy, second, all, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | rfl | h
  · rw [ite_eq_right h.not_gt, ite_eq_left h, zero_sub, neg_neg]
  · -- Both components lie in one cyclic group.
    rw [ite_eq_right (lt_irrefl i), ite_eq_right (lt_irrefl i), sub_zero]
    exact (cyclic (summand e i) β _ _).symm
  · rw [ite_eq_left h, ite_eq_right h.not_gt, sub_zero]

end Half

/-- Step 3: part (b). -/
theorem surjective {Q : Type u} {A : Type v} [AddCommGroup Q] [AddCommGroup A] {ι : Type*}
    {C : ι → Type*} [∀ i, AddCommGroup (C i)] [∀ i, IsAddCyclic (C i)] (e : Q ≃+ ⨁ i, C i) :
    Surjective (skew (Q := Q) (A := A)) := by
  classical
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  intro β
  refine ⟨QuotientAddGroup.mk (bilinear (half e β.1)), ?_⟩
  ext x y
  exact half_skew e β x y

/-- `mod.glue.among-groups.proof`. The group `Q` acts trivially on `A`. (a) The class of an extension
of `ℤ`-modules goes to its class as an extension of groups; this is an injective homomorphism, and
its image is the kernel of the homomorphism `skew`, which sends the class of `f` to
`f(x, y) - f(y, x)`. (b) If `Q` is a direct sum of cyclic groups, `skew` is surjective. (c) If `Q`
and `A` are finite, so are the three groups, and `|H²| = |Ext| · |Alt|`. -/
theorem among_groups (Q A : Type w) [AddCommGroup Q] [AddCommGroup A] :
    ((∀ S : Extension ℤ A Q, toH Q A ⟦S⟧ = cls (toGroup S)) ∧ Injective (toH Q A) ∧
      (∀ (f : Z2 (Up Q) A) (x y : Q), (skew (QuotientAddGroup.mk f : H Q A)).1 x y =
        f.1 (up x) (up y) - f.1 (up y) (up x)) ∧
      (toH Q A).range = (skew (Q := Q) (A := A)).ker) ∧
    (∀ (ι : Type u) (C : ι → Type v) [∀ i, AddCommGroup (C i)] [∀ i, IsAddCyclic (C i)],
      Nonempty (Q ≃+ ⨁ i, C i) → Surjective (skew (Q := Q) (A := A))) ∧
    (Finite Q → Finite A → Finite (H Q A) ∧ Finite (Ext Q A) ∧ Finite (Alt Q A) ∧
      Nat.card (H Q A) = Nat.card (Ext Q A) * Nat.card (Alt Q A)) := by
  refine ⟨⟨toH_mk, toH_injective, skew_mk, range_toH⟩, fun ι C _ _ ⟨e⟩ => surjective e,
    fun _ _ => ?_⟩
  -- Step 4.
  obtain ⟨ι, _, p, -, n, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite Q
  have sur : Surjective (skew (Q := Q) (A := A)) := surjective e
  have : Finite (Up Q) := ‹Finite Q›
  have : Finite (H Q A) := Quotient.finite _
  refine ⟨this, Finite.of_injective _ toH_injective, Finite.of_surjective _ sur, ?_⟩
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (skew (Q := Q) (A := A)).ker, mul_comm,
    ← range_toH, ← Nat.card_congr (AddMonoidHom.ofInjective toH_injective).toEquiv, range_toH,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective _ sur).toEquiv]

end Arche.Lessons.Next.N9Extensions.AmongGroups
