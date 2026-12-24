import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Scalar

set_option autoImplicit false

open Pointwise

namespace Arche.Developments.ProductFormulaWithoutFiniteness.Check03

/-!
Certificate for the check `dev.grp.cosets.product-formula.without-finiteness.check-03`.

In `S₃ = Equiv.Perm (Fin 3)` (the point labelled `1` is `0 : Fin 3`, so `(1 2) = swap 0 1` and
`(1 3) = swap 0 2`) take `H₁₂ = {e, (1 2)}`, `K₁₃ = {e, (1 3)}` and `A₃ = alternatingGroup`.

"The number of left cosets of `K` not contained in `HK`" is formalised on the quotient
`G ⧸ K`: it is `Nat.card {q : G ⧸ K // ¬ ∃ h ∈ H, (h : G ⧸ K) = q}`, the number of cosets that
no element of `H` reaches. The general lemma `coset_subset_iff` links this to the pointwise
statement: for `g : G`, the coset `g • K` is contained in `H * K` exactly when `gK = hK` for some
`h ∈ H`. The general lemma `uncovered_card_add_relIndex` says that this count plus
`[H : H ∩ K]` is `[G : K]` whenever `[G : K] ≠ 0`. The table entries then follow from the
values of the indices in `S₃`, which are computed by `decide` and by the order of `S₃`.
-/

/-! ### General statements -/

/-- A left coset `gK` is contained in `HK` exactly when `gK = hK` for some `h ∈ H`. -/
theorem coset_subset_iff {G : Type} [Group G] (H K : Subgroup G) (g : G) :
    g • (K : Set G) ⊆ (H : Set G) * (K : Set G) ↔ ∃ h ∈ H, (h : G ⧸ K) = (g : G ⧸ K) := by
  constructor
  · intro hsub
    have hg : g ∈ (H : Set G) * (K : Set G) :=
      hsub ⟨1, K.one_mem, by simp⟩
    obtain ⟨h, hh, k, hk, rfl⟩ := Set.mem_mul.mp hg
    refine ⟨h, hh, ?_⟩
    rw [QuotientGroup.eq]
    simpa using K.inv_mem hk
  · rintro ⟨h, hh, e⟩ x ⟨y, hy, rfl⟩
    have hk : h⁻¹ * g ∈ K := QuotientGroup.eq.mp e
    refine Set.mem_mul.mpr ⟨h, hh, h⁻¹ * (g * y), ?_, by simp⟩
    have : h⁻¹ * (g * y) = (h⁻¹ * g) * y := by simp [mul_assoc]
    rw [this]
    exact K.mul_mem hk hy

/-- Sending `hK` (for `h ∈ H`, taken up to `H ∩ K`) to the coset `hK` of `K` is injective. -/
def reach {G : Type} [Group G] (H K : Subgroup G) : (H ⧸ (H ⊓ K).subgroupOf H) → G ⧸ K :=
  Quotient.map' (fun h : H => h.val) (by
    intro x y h
    exact QuotientGroup.leftRel_apply.mpr ((QuotientGroup.leftRel_apply.mp h).2))

theorem reach_injective {G : Type} [Group G] (H K : Subgroup G) :
    Function.Injective (reach H K) := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro h k eq
  exact QuotientGroup.eq.mpr ⟨H.mul_mem (H.inv_mem h.property) k.property, QuotientGroup.eq.mp eq⟩

theorem range_reach {G : Type} [Group G] (H K : Subgroup G) :
    Set.range (reach H K) = {q : G ⧸ K | ∃ h ∈ H, (h : G ⧸ K) = q} := by
  ext q
  constructor
  · rintro ⟨x, rfl⟩
    induction x using Quotient.inductionOn' with
    | _ h => exact ⟨h.val, h.property, rfl⟩
  · rintro ⟨h, hh, rfl⟩
    exact ⟨((⟨h, hh⟩ : H) : H ⧸ (H ⊓ K).subgroupOf H), rfl⟩

/-- The number of cosets of `K` that no element of `H` reaches, plus `[H : H ∩ K]`, is
`[G : K]`, provided `[G : K]` is finite. -/
theorem uncovered_card_add_relIndex {G : Type} [Group G] (H K : Subgroup G) (fk : K.index ≠ 0) :
    Nat.card {q : G ⧸ K // ¬ ∃ h ∈ H, (h : G ⧸ K) = q} + (H ⊓ K).relIndex H = K.index := by
  have hfin : Finite (G ⧸ K) := Subgroup.index_ne_zero_iff_finite.mp fk
  have h2 : (Set.range (reach H K)).ncard = (H ⊓ K).relIndex H := by
    rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective (reach_injective H K)]
    rfl
  have h3 := Set.ncard_add_ncard_compl (Set.range (reach H K))
  have h4 : Nat.card {q : G ⧸ K // ¬ ∃ h ∈ H, (h : G ⧸ K) = q} =
      (Set.range (reach H K))ᶜ.ncard := by
    rw [← Nat.card_coe_set_eq]
    have : (Set.range (reach H K))ᶜ = {q : G ⧸ K | ¬ ∃ h ∈ H, (h : G ⧸ K) = q} := by
      rw [← Set.compl_ofPred, range_reach]
    rw [this]
    rfl
  rw [h4, ← h2, add_comm]
  exact h3

/-! ### The subgroups of `S₃` -/

/-- The subgroup `{1, s}` of a symmetric group on three letters, for an involution `s`. -/
def pairGroup (s : Equiv.Perm (Fin 3)) (hs : s * s = 1) : Subgroup (Equiv.Perm (Fin 3)) where
  carrier := {x | x = 1 ∨ x = s}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl)
    · simp
    · simp
    · simp
    · exact Or.inl hs
  inv_mem' := by
    rintro a (rfl | rfl)
    · simp
    · exact Or.inr (inv_eq_of_mul_eq_one_right hs)

/-- `H = {e, (1 2)}`. -/
def H12 : Subgroup (Equiv.Perm (Fin 3)) :=
  pairGroup (Equiv.swap 0 1) (by decide)

/-- `K = {e, (1 3)}`. -/
def K13 : Subgroup (Equiv.Perm (Fin 3)) :=
  pairGroup (Equiv.swap 0 2) (by decide)

theorem mem_H12 (x : Equiv.Perm (Fin 3)) : x ∈ H12 ↔ x = 1 ∨ x = Equiv.swap 0 1 := Iff.rfl
theorem mem_K13 (x : Equiv.Perm (Fin 3)) : x ∈ K13 ↔ x = 1 ∨ x = Equiv.swap 0 2 := Iff.rfl

instance : DecidablePred (· ∈ H12) := fun x => decidable_of_iff _ (mem_H12 x).symm
instance : DecidablePred (· ∈ K13) := fun x => decidable_of_iff _ (mem_K13 x).symm

theorem card_perm : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
  rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]; rfl

theorem card_H12 : Nat.card H12 = 2 := by
  rw [Nat.card_eq_fintype_card]; decide

theorem card_K13 : Nat.card K13 = 2 := by
  rw [Nat.card_eq_fintype_card]; decide

theorem card_A3 : Nat.card (alternatingGroup (Fin 3)) = 3 := by
  have h := two_mul_nat_card_alternatingGroup (α := Fin 3)
  rw [card_perm] at h
  omega

theorem index_K13 : K13.index = 3 := by
  have h := K13.index_mul_card
  rw [card_K13, card_perm] at h
  omega

theorem H12_inf_K13 : H12 ⊓ K13 = ⊥ := by
  ext x
  rw [Subgroup.mem_inf, mem_H12, mem_K13, Subgroup.mem_bot]
  constructor
  · rintro ⟨h1 | h1, h2 | h2⟩
    · exact h1
    · exact h1
    · exact h2
    · exact absurd (h1.symm.trans h2) (by decide)
  · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩

theorem A3_inf_K13 : alternatingGroup (Fin 3) ⊓ K13 = ⊥ := by
  ext x
  rw [Subgroup.mem_inf, mem_K13, Subgroup.mem_bot, Equiv.Perm.mem_alternatingGroup]
  constructor
  · rintro ⟨h1, h2 | rfl⟩
    · exact h2
    · exact absurd h1 (by decide)
  · rintro rfl; exact ⟨by simp, Or.inl rfl⟩

/-! ### Row 1: `H = {e, (1 2)}`, `K = {e, (1 3)}` -/

theorem row1_relIndex : (H12 ⊓ K13).relIndex H12 = 2 := by
  rw [H12_inf_K13, Subgroup.relIndex_bot_left, card_H12]

theorem row1_uncovered : Nat.card {q : Equiv.Perm (Fin 3) ⧸ K13 // ¬ ∃ h ∈ H12, (h : _ ⧸ K13) = q} = 1 := by
  have h := uncovered_card_add_relIndex H12 K13 (by rw [index_K13]; norm_num)
  rw [row1_relIndex, index_K13] at h
  omega

/-- `HK` has exactly four elements. -/
theorem row1_product_card :
    ((H12 : Set (Equiv.Perm (Fin 3))) * (K13 : Set (Equiv.Perm (Fin 3)))).ncard = 4 := by
  have hset : (H12 : Set (Equiv.Perm (Fin 3))) * (K13 : Set (Equiv.Perm (Fin 3))) =
      ↑(Finset.univ.filter (fun x : Equiv.Perm (Fin 3) =>
        ∃ a ∈ H12, ∃ b ∈ K13, a * b = x)) := by
    ext x
    simp only [Set.mem_mul, SetLike.mem_coe, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq]
  rw [hset, Set.ncard_coe_finset]
  decide

/-! ### Row 2: `H = A₃`, `K = {e, (1 3)}` -/

theorem row2_relIndex : (alternatingGroup (Fin 3) ⊓ K13).relIndex (alternatingGroup (Fin 3)) = 3 := by
  rw [A3_inf_K13, Subgroup.relIndex_bot_left, card_A3]

theorem row2_uncovered :
    Nat.card {q : Equiv.Perm (Fin 3) ⧸ K13 //
      ¬ ∃ h ∈ alternatingGroup (Fin 3), (h : _ ⧸ K13) = q} = 0 := by
  have h := uncovered_card_add_relIndex (alternatingGroup (Fin 3)) K13
    (by rw [index_K13]; norm_num)
  rw [row2_relIndex, index_K13] at h
  omega

/-- `A₃ K = S₃`: the count of cosets outside `A₃ K` is zero, and the index equality of the
Poincaré lesson turns that into equality of sets. -/
theorem row2_product :
    (alternatingGroup (Fin 3) : Set (Equiv.Perm (Fin 3))) * (K13 : Set (Equiv.Perm (Fin 3))) =
      Set.univ := by
  apply Set.eq_univ_of_forall
  intro g
  have hempty : IsEmpty {q : Equiv.Perm (Fin 3) ⧸ K13 //
      ¬ ∃ h ∈ alternatingGroup (Fin 3), (h : _ ⧸ K13) = q} := by
    have hfin : Finite {q : Equiv.Perm (Fin 3) ⧸ K13 //
        ¬ ∃ h ∈ alternatingGroup (Fin 3), (h : _ ⧸ K13) = q} := inferInstance
    have := row2_uncovered
    rw [Nat.card_eq_zero] at this
    rcases this with h | h
    · exact h
    · exact absurd h (not_infinite_iff_finite.mpr hfin)
  by_contra hg
  refine hempty.false ⟨(g : Equiv.Perm (Fin 3) ⧸ K13), ?_⟩
  rintro ⟨h, hh, e⟩
  apply hg
  have hk : h⁻¹ * g ∈ K13 := QuotientGroup.eq.mp e
  exact Set.mem_mul.mpr ⟨h, hh, h⁻¹ * g, hk, by simp⟩

/-- All checks. -/
theorem certificate :
    (∀ (G : Type) [Group G] (H K : Subgroup G) (g : G),
      g • (K : Set G) ⊆ (H : Set G) * (K : Set G) ↔ ∃ h ∈ H, (h : G ⧸ K) = (g : G ⧸ K)) ∧
    (∀ (G : Type) [Group G] (H K : Subgroup G), K.index ≠ 0 →
      Nat.card {q : G ⧸ K // ¬ ∃ h ∈ H, (h : G ⧸ K) = q} + (H ⊓ K).relIndex H = K.index) ∧
    ((H12 ⊓ K13).relIndex H12 = 2 ∧ K13.index = 3 ∧
      Nat.card {q : Equiv.Perm (Fin 3) ⧸ K13 // ¬ ∃ h ∈ H12, (h : _ ⧸ K13) = q} = 1 ∧
      ((H12 : Set (Equiv.Perm (Fin 3))) * (K13 : Set (Equiv.Perm (Fin 3)))).ncard = 4) ∧
    ((alternatingGroup (Fin 3) ⊓ K13).relIndex (alternatingGroup (Fin 3)) = 3 ∧ K13.index = 3 ∧
      Nat.card {q : Equiv.Perm (Fin 3) ⧸ K13 //
        ¬ ∃ h ∈ alternatingGroup (Fin 3), (h : _ ⧸ K13) = q} = 0 ∧
      (alternatingGroup (Fin 3) : Set (Equiv.Perm (Fin 3))) * (K13 : Set (Equiv.Perm (Fin 3))) =
        Set.univ) :=
  ⟨fun _ _ H K g => coset_subset_iff H K g, fun _ _ H K fk => uncovered_card_add_relIndex H K fk,
   ⟨row1_relIndex, index_K13, row1_uncovered, row1_product_card⟩,
   ⟨row2_relIndex, index_K13, row2_uncovered, row2_product⟩⟩

end Arche.Developments.ProductFormulaWithoutFiniteness.Check03
