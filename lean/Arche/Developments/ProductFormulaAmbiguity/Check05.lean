import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Scalar

set_option autoImplicit false

open Pointwise

namespace Arche.Developments.ProductFormulaAmbiguity.Check05

/-!
Certificate for the check `dev.grp.cosets.product-formula.ambiguity.check-05`.

For subgroups `H`, `K` of a group `G` and `h, h' ∈ H`, the left cosets `hK` and `h'K` are
equal exactly when `h⁻¹h'` lies in `H ∩ K`, so the number of distinct cosets `hK` with `h ∈ H`
is `[H : H ∩ K]`. Cosets are stated as pointwise translates `h • (K : Set G)`; the
index `[H : H ∩ K]` is Mathlib's `K.relIndex H`, the index of `K ⊓ H` in `H`.
-/

/-- Coset equality for any `h, h'` : `hK = h'K` iff `h⁻¹h' ∈ K`. -/
theorem coset_eq_iff {G : Type} [Group G] (K : Subgroup G) (h h' : G) :
    h • (K : Set G) = h' • (K : Set G) ↔ h⁻¹ * h' ∈ K := by
  constructor
  · intro e
    have : h' ∈ h • (K : Set G) := by
      rw [e]; exact ⟨1, K.one_mem, by simp⟩
    obtain ⟨k, hk, rfl⟩ := this
    simpa using hk
  · intro m
    ext x
    simp only [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, SetLike.mem_coe]
    constructor
    · intro hx
      have := K.mul_mem (K.inv_mem m) hx
      simpa [mul_assoc] using this
    · intro hx
      have := K.mul_mem m hx
      simpa [mul_assoc] using this

/-- Blank 1, correct option `H ∩ K`: for `h, h' ∈ H`, `hK = h'K` iff `h⁻¹h' ∈ H ⊓ K`. -/
theorem blank1 {G : Type} [Group G] (H K : Subgroup G) (h h' : G) (hh : h ∈ H) (hh' : h' ∈ H) :
    h • (K : Set G) = h' • (K : Set G) ↔ h⁻¹ * h' ∈ H ⊓ K := by
  rw [coset_eq_iff]
  exact ⟨fun m => ⟨H.mul_mem (H.inv_mem hh) hh', m⟩, fun m => m.2⟩

/-- Blank 2, correct option `[H : H ∩ K]`: the number of distinct cosets `hK`, `h ∈ H`,
is `K.relIndex H`, the index of `K ⊓ H` in `H`. -/
theorem blank2 {G : Type} [Group G] (H K : Subgroup G) :
    Nat.card (Set.range (fun h : H => (h : G) • (K : Set G))) = K.relIndex H := by
  classical
  let f : H → Set G := fun h => (h : G) • (K : Set G)
  have key : ∀ a b : H, f a = f b ↔ (a⁻¹ * b : H) ∈ K.subgroupOf H := by
    intro a b
    simp only [f]
    rw [coset_eq_iff]
    rfl
  let g : H ⧸ K.subgroupOf H → Set G :=
    Quotient.lift f (fun a b hab => (key a b).2 (by
      have := (QuotientGroup.leftRel_apply (s := K.subgroupOf H)).1 hab
      exact this))
  have ginj : Function.Injective g := by
    intro x y
    refine Quotient.inductionOn₂ x y (fun a b hg => ?_)
    exact Quotient.sound ((QuotientGroup.leftRel_apply (s := K.subgroupOf H)).2 ((key a b).1 hg))
  have hrange : Set.range g = Set.range f := by
    ext s
    constructor
    · rintro ⟨q, rfl⟩
      induction q using Quotient.inductionOn with
      | _ a => exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨(a : H ⧸ K.subgroupOf H), rfl⟩
  have : Nat.card (Set.range f) = Nat.card (H ⧸ K.subgroupOf H) := by
    rw [← hrange]
    exact Nat.card_range_of_injective ginj
  exact this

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

theorem swap01_mem_H : Equiv.swap (0 : Fin 3) 1 ∈ H12 := Or.inr rfl

theorem swap01_not_mem_K : Equiv.swap (0 : Fin 3) 1 ∉ K13 := by
  rw [mem_K13]; decide

/-- Blank 1, wrong option `H`: refuted in `S₃` with `H = {e,(1 2)}`, `K = {e,(1 3)}`,
`h = e`, `h' = (1 2)`. -/
theorem blank1_not_H :
    ¬ ∀ (H K : Subgroup (Equiv.Perm (Fin 3))) (h h' : Equiv.Perm (Fin 3)), h ∈ H → h' ∈ H →
      (h • (K : Set (Equiv.Perm (Fin 3))) = h' • (K : Set (Equiv.Perm (Fin 3))) ↔
        h⁻¹ * h' ∈ H) := by
  intro hall
  have := hall H12 K13 1 (Equiv.swap 0 1) H12.one_mem swap01_mem_H
  rw [coset_eq_iff] at this
  simp only [inv_one, one_mul] at this
  exact swap01_not_mem_K (this.2 swap01_mem_H)

/-- Blank 1, wrong option `HK`: same witness; `h⁻¹h' = (1 2) = (1 2)·e ∈ HK` but `hK ≠ h'K`. -/
theorem blank1_not_HK :
    ¬ ∀ (H K : Subgroup (Equiv.Perm (Fin 3))) (h h' : Equiv.Perm (Fin 3)), h ∈ H → h' ∈ H →
      (h • (K : Set (Equiv.Perm (Fin 3))) = h' • (K : Set (Equiv.Perm (Fin 3))) ↔
        h⁻¹ * h' ∈ (H : Set (Equiv.Perm (Fin 3))) * (K : Set (Equiv.Perm (Fin 3)))) := by
  intro hall
  have := hall H12 K13 1 (Equiv.swap 0 1) H12.one_mem swap01_mem_H
  rw [coset_eq_iff] at this
  simp only [inv_one, one_mul] at this
  refine swap01_not_mem_K (this.2 ?_)
  exact ⟨Equiv.swap 0 1, swap01_mem_H, 1, K13.one_mem, by simp⟩

/-- Blank 1, wrong option `{e}`: `H = K = A₃`, `h = e`, `h' = (1 2 3)`; the cosets agree
but `h⁻¹h' ≠ 1`. -/
theorem blank1_not_trivial :
    ¬ ∀ (H K : Subgroup (Equiv.Perm (Fin 3))) (h h' : Equiv.Perm (Fin 3)), h ∈ H → h' ∈ H →
      (h • (K : Set (Equiv.Perm (Fin 3))) = h' • (K : Set (Equiv.Perm (Fin 3))) ↔
        h⁻¹ * h' = 1) := by
  intro hall
  have hmem : finRotate 3 ∈ alternatingGroup (Fin 3) := by
    rw [Equiv.Perm.mem_alternatingGroup]; decide
  have := hall (alternatingGroup (Fin 3)) (alternatingGroup (Fin 3)) 1 (finRotate 3)
    (one_mem _) hmem
  rw [coset_eq_iff] at this
  simp only [inv_one, one_mul] at this
  have h1 := this.1 hmem
  have : finRotate 3 ≠ 1 := by decide
  exact this h1

/-- Blank 2, wrong options: with `H = K = A₃` in `S₃` the number of cosets is `1`, while
`|H| = 3`, `[G : K] = 2` and `|H ∩ K| = 3`. -/
theorem blank2_wrong_options :
    Nat.card (Set.range (fun h : alternatingGroup (Fin 3) =>
        (h : Equiv.Perm (Fin 3)) • (alternatingGroup (Fin 3) : Set (Equiv.Perm (Fin 3))))) = 1 ∧
      Nat.card (alternatingGroup (Fin 3)) = 3 ∧
      (alternatingGroup (Fin 3)).index = 2 ∧
      Nat.card ↥(alternatingGroup (Fin 3) ⊓ alternatingGroup (Fin 3)) = 3 := by
  have h6 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]; rfl
  have hcard : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    have h := two_mul_nat_card_alternatingGroup (α := Fin 3)
    rw [h6] at h
    omega
  refine ⟨?_, hcard, ?_, ?_⟩
  · rw [blank2]; exact Subgroup.relIndex_self _
  · have h := (alternatingGroup (Fin 3)).index_mul_card
    rw [hcard, h6] at h
    omega
  · rw [inf_idem]; exact hcard

/-- All checks: the correct options are correct in general, the wrong options are wrong. -/
theorem certificate :
    (∀ (G : Type) [Group G] (H K : Subgroup G) (h h' : G), h ∈ H → h' ∈ H →
      (h • (K : Set G) = h' • (K : Set G) ↔ h⁻¹ * h' ∈ H ⊓ K)) ∧
    (∀ (G : Type) [Group G] (H K : Subgroup G),
      Nat.card (Set.range (fun h : H => (h : G) • (K : Set G))) = K.relIndex H) ∧
    (¬ ∀ (H K : Subgroup (Equiv.Perm (Fin 3))) (h h' : Equiv.Perm (Fin 3)), h ∈ H → h' ∈ H →
      (h • (K : Set (Equiv.Perm (Fin 3))) = h' • (K : Set (Equiv.Perm (Fin 3))) ↔
        h⁻¹ * h' ∈ H)) ∧
    (¬ ∀ (H K : Subgroup (Equiv.Perm (Fin 3))) (h h' : Equiv.Perm (Fin 3)), h ∈ H → h' ∈ H →
      (h • (K : Set (Equiv.Perm (Fin 3))) = h' • (K : Set (Equiv.Perm (Fin 3))) ↔
        h⁻¹ * h' ∈ (H : Set (Equiv.Perm (Fin 3))) * (K : Set (Equiv.Perm (Fin 3))))) ∧
    (¬ ∀ (H K : Subgroup (Equiv.Perm (Fin 3))) (h h' : Equiv.Perm (Fin 3)), h ∈ H → h' ∈ H →
      (h • (K : Set (Equiv.Perm (Fin 3))) = h' • (K : Set (Equiv.Perm (Fin 3))) ↔
        h⁻¹ * h' = 1)) ∧
    (Nat.card (Set.range (fun h : alternatingGroup (Fin 3) =>
        (h : Equiv.Perm (Fin 3)) • (alternatingGroup (Fin 3) : Set (Equiv.Perm (Fin 3))))) = 1 ∧
      Nat.card (alternatingGroup (Fin 3)) = 3 ∧
      (alternatingGroup (Fin 3)).index = 2 ∧
      Nat.card ↥(alternatingGroup (Fin 3) ⊓ alternatingGroup (Fin 3)) = 3) :=
  ⟨fun _ _ H K h h' hh hh' => blank1 H K h h' hh hh',
   fun _ _ H K => blank2 H K,
   blank1_not_H, blank1_not_HK, blank1_not_trivial, blank2_wrong_options⟩

end Arche.Developments.ProductFormulaAmbiguity.Check05
