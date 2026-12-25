import Arche.Lessons.GroupProofs.FreePresentations1.Shared
import Mathlib.Algebra.Group.Submonoid.BigOperators

/-!
# Consequences of relators: products of conjugates form the normal closure
-/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreePresentations1.ConjugateProducts

open FreePresentations2.Shared FreeWords1.FreeEquivalence Shared Relation
open FreeGroup (invRev)

universe u

variable {X : Type u}

/-! ### In any group: the set `C` of products of conjugates -/

section
variable {F : Type*} [Group F]

/-- `g r^ε g⁻¹`. -/
def conjugate (t : F × F × Bool) : F := t.1 * cond t.2.2 t.2.1 t.2.1⁻¹ * t.1⁻¹

/-- The set `C` of the products of `k ≥ 0` elements `g r^ε g⁻¹` with `r ∈ T` is a subgroup. -/
def C (T : Set F) : Subgroup F where
  carrier := {x | ∃ L : List (F × F × Bool), (∀ t ∈ L, t.2.1 ∈ T) ∧ x = (L.map conjugate).prod}
  one_mem' := ⟨[], by simp⟩
  mul_mem' := by
    rintro _ _ ⟨L, hL, rfl⟩ ⟨M, hM, rfl⟩
    exact ⟨L ++ M, fun t ht => (List.mem_append.1 ht).elim (hL t) (hM t), by simp⟩
  inv_mem' := by
    rintro _ ⟨L, hL, rfl⟩
    refine ⟨(L.map fun t => (t.1, t.2.1, !t.2.2)).reverse, fun t ht => ?_, ?_⟩
    · obtain ⟨t', ht', rfl⟩ := List.mem_map.1 (List.mem_reverse.1 ht)
      exact hL t' ht'
    · rw [List.prod_inv_reverse, List.map_reverse, List.map_map, List.map_map]
      congr 3
      funext ⟨g, r, ε⟩
      cases ε <;> simp [conjugate, mul_assoc]

/-- `C` is normal. -/
lemma C_normal (T : Set F) : (C T).Normal := by
  refine ⟨?_⟩
  rintro _ ⟨L, hL, rfl⟩ h
  refine ⟨L.map fun t => (h * t.1, t.2), fun t ht => ?_, ?_⟩
  · obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
    exact hL t' ht'
  · rw [← MulAut.conj_apply, map_list_prod, List.map_map, List.map_map]
    congr 2
    funext ⟨g, r, ε⟩
    simp [conjugate, mul_assoc]

/-- `C` contains `T` and lies in every normal subgroup that contains `T`: it is the normal closure. -/
lemma C_eq (T : Set F) : C T = Subgroup.normalClosure T := by
  apply le_antisymm
  · rintro _ ⟨L, hL, rfl⟩
    refine list_prod_mem fun x hx => ?_
    obtain ⟨⟨g, r, ε⟩, ht, rfl⟩ := List.mem_map.1 hx
    have hr := Subgroup.subset_normalClosure (hL _ ht)
    refine Subgroup.normalClosure_normal.conj_mem _ ?_ g
    cases ε
    exacts [inv_mem hr, hr]
  · have := C_normal T
    refine Subgroup.normalClosure_le_normal fun r hr => ⟨[(1, r, true)], by simpa using hr, ?_⟩
    simp [conjugate]

end

variable {R : Set (Word X)}

/-- In the free group the word `u₁ r₁^ε₁ u₁⁻¹ ⋯` is the product of the conjugates. -/
lemma mk_blocks (L : List (Word X × Word X × Bool)) : FreeGroup.mk (blocks L) =
    (L.map fun t => conjugate (FreeGroup.mk t.1, FreeGroup.mk t.2.1, t.2.2)).prod := by
  induction L with
  | nil => rfl
  | cons t L ih =>
    obtain ⟨u, r, ε⟩ := t
    have : blocks ((u, r, ε) :: L) = (u ++ sgn r ε ++ invRev u) ++ blocks L := rfl
    rw [this, ← FreeGroup.mul_mk, ih, List.map_cons, List.prod_cons, ← FreeGroup.mul_mk,
      ← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
    cases ε
    · simp only [conjugate, sgn, Bool.cond_false, FreeGroup.inv_mk]
    · simp only [conjugate, sgn, Bool.cond_true]

/-- Condition 2 says that the reduced form of `w` lies in `C`. -/
lemma isProduct_iff {w : Word X} : IsProduct R w ↔ FreeGroup.mk w ∈ C (FreeGroup.mk '' R) := by
  constructor
  · rintro ⟨L, hL, e⟩
    refine ⟨L.map fun t => (FreeGroup.mk t.1, FreeGroup.mk t.2.1, t.2.2), fun t ht => ?_, ?_⟩
    · obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
      exact ⟨_, hL t' ht', rfl⟩
    · rw [freeEq_iff_mk.1 e, mk_blocks, List.map_map]; rfl
  · rintro ⟨L, hL, e⟩
    have (L : List (FreeGroup X × FreeGroup X × Bool)) (hL : ∀ t ∈ L, t.2.1 ∈ FreeGroup.mk '' R) :
        ∃ M : List (Word X × Word X × Bool), (∀ t ∈ M, t.2.1 ∈ R) ∧
          M.map (fun t => (FreeGroup.mk t.1, FreeGroup.mk t.2.1, t.2.2)) = L := by
      induction L with
      | nil => exact ⟨[], by simp, rfl⟩
      | cons t L ih =>
        obtain ⟨M, hM, rfl⟩ := ih fun t ht => hL t (List.mem_cons_of_mem _ ht)
        obtain ⟨g, r, ε⟩ := t
        obtain ⟨r, hr, rfl⟩ := hL _ List.mem_cons_self
        obtain ⟨u, rfl⟩ := Quot.exists_rep g
        refine ⟨(u, r, ε) :: M, fun t ht => ?_, rfl⟩
        rcases List.mem_cons.1 ht with rfl | ht
        exacts [hr, hM t ht]
    obtain ⟨M, hM, rfl⟩ := this L hL
    refine ⟨M, hM, freeEq_iff_mk.2 ?_⟩
    rw [e, mk_blocks, List.map_map]; rfl

/-- (2) implies (3): moves build the word from the empty word, one block at a time. -/
lemma moves_blocks (L : List (Word X × Word X × Bool)) (hL : ∀ t ∈ L, t.2.1 ∈ R) :
    Moves R [] (blocks L) := by
  induction L using List.reverseRecOn with
  | nil => exact .refl
  | append_singleton L t ih =>
    have ih := ih fun t ht => hL t (List.mem_append_left _ ht)
    have hr : t.2.1 ∈ R := hL t (by simp)
    obtain ⟨u, r, ε⟩ := t
    have e : blocks (L ++ [(u, r, ε)]) = blocks L ++ (u ++ sgn r ε ++ invRev u) := by
      simp [blocks]
    rw [e]
    -- insert `u u⁻¹`, then `r^ε` in the middle
    have h₁ : Moves R (blocks L) (blocks L ++ (u ++ invRev u)) := by
      simpa using ((moves_mul_inv (R := R) u).context (blocks L) []).symm
    have h₂ : Ins R (blocks L ++ (u ++ invRev u)) (blocks L ++ (u ++ sgn r ε ++ invRev u)) := by
      cases ε
      · simpa [sgn] using Ins.relInv (blocks L ++ u) (invRev u) r hr
      · simpa [sgn] using Ins.rel (blocks L ++ u) (invRev u) r hr
    exact (ih.trans h₁).tail (.inl h₂)

/-- The equivalences: (3) ⇒ (1) ⇔ (2) ⇒ (3). -/
lemma equivalent (R : Set (Word X)) (w : Word X) :
    List.TFAE [bar R w = 1, IsProduct R w, Moves R w []] := by
  tfae_have 3 → 1 := fun h => h.bar_eq
  tfae_have 1 ↔ 2 := by rw [isProduct_iff, C_eq, bar_eq_one]
  tfae_have 2 → 3 := by
    rintro ⟨L, hL, e⟩
    exact ((moves_blocks L hL).trans (moves_of_freeEq (freeEq_iff.2 e.symm))).symm
  tfae_finish

/-- grp.free.consequence-of-relations.proof-products-of-conjugates-form-the-normal-closure.
For every set `R` of relators the three conditions are equivalent and (a), (b) hold; for every set `E`
of relations, read as relators, (c) holds. -/
theorem consequences :
    (∀ R : Set (Word X), Consequences R) ∧ ∀ E : Set (Word X × Word X), Relations E :=
  ⟨fun R => consequences_of (equivalent R),
    fun E => relations_of (consequences_of (equivalent (relators E))).same_value⟩

end Arche.Lessons.GroupProofs.FreePresentations1.ConjugateProducts
