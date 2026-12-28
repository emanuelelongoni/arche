import Mathlib

set_option autoImplicit false

/-! `grp.permutations.order-of-sn`: the symmetric group on `n` points has `n!` elements, by
choosing the images one at a time and by the cosets of the stabiliser of a point. -/

namespace Arche.Lessons.CertFour.PermSign.OrderOfSn

open Equiv Equiv.Perm Finset
open scoped Nat

/-! ### Choose the images one at a time -/

/-- A list of `i + 1` distinct points is a list of `i` distinct points and a point outside it, for
which there are `n - i` choices. -/
lemma one_more_entry (n i : ℕ) :
    Nat.card (Fin (i + 1) ↪ Fin n) = Nat.card (Fin i ↪ Fin n) * (n - i) := by
  classical
  have choices : ∀ e : Fin i ↪ Fin n, Nat.card {x : Fin n // x ∉ Set.range e} = n - i := by
    intro e
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (fun x => x ∈ Set.range e),
      Fintype.card_fin]
    congr 1
    exact (Fintype.card_congr (Equiv.ofInjective e e.injective)).symm.trans (Fintype.card_fin i)
  rw [Nat.card_congr (Equiv.embeddingFinSucc i (Fin n)), Nat.card_sigma,
    sum_congr rfl fun e _ => choices e, sum_const, smul_eq_mul, card_univ, Nat.card_eq_fintype_card]

/-- The number of lists of `i` distinct points is `n (n-1) ⋯ (n-i+1)`. -/
lemma lists (n i : ℕ) : Nat.card (Fin i ↪ Fin n) = ∏ j ∈ range i, (n - j) := by
  induction i with
  | zero => simp
  | succ i ih => rw [one_more_entry, ih, prod_range_succ]

/-- A permutation is a list of `n` distinct points: an injective map from a finite set to itself is
onto. -/
noncomputable def oneLineNotation (n : ℕ) : Perm (Fin n) ≃ (Fin n ↪ Fin n) :=
  Equiv.ofBijective Equiv.toEmbedding
    ⟨fun σ τ h => Equiv.ext fun i => DFunLike.congr_fun h i, fun e =>
      ⟨Equiv.ofBijective e ⟨e.injective, Finite.surjective_of_injective e.injective⟩, by ext; rfl⟩⟩

/-- Source: grp.permutations.order-of-sn.proof-choose-images-one-at-a-time. -/
theorem byChoosingImages (n : ℕ) (_ : 1 ≤ n) : Nat.card (Perm (Fin n)) = n ! := by
  rw [Nat.card_congr (oneLineNotation n), lists]
  have : ∀ m : ℕ, ∏ j ∈ range m, (m - j) = m ! := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [prod_range_succ', Nat.sub_zero, Nat.factorial_succ, ← ih, mul_comm]
      congr 1
      exact prod_congr rfl fun j _ => by omega
  exact this n

/-! ### Cosets of the stabiliser of a point -/

/-- The permutations that fix the last point. -/
def H (n : ℕ) : Subgroup (Perm (Fin (n + 1))) where
  carrier := {σ | σ (Fin.last n) = Fin.last n}
  one_mem' := rfl
  mul_mem' {σ τ} hσ hτ := by
    change σ (τ (Fin.last n)) = _
    rw [show τ (Fin.last n) = _ from hτ]; exact hσ
  inv_mem' {σ} hσ := (inv_eq_iff_eq).mpr (show σ (Fin.last n) = _ from hσ).symm

lemma mem_H {n : ℕ} {σ : Perm (Fin (n + 1))} : σ ∈ H n ↔ σ (Fin.last n) = Fin.last n := Iff.rfl

/-- An element of `H` permutes the other points. -/
lemma stays {n : ℕ} {σ : Perm (Fin (n + 1))} (h : σ ∈ H n) (x : Fin (n + 1)) :
    σ x ≠ Fin.last n ↔ x ≠ Fin.last n := by
  refine not_congr ⟨fun e => σ.injective (e.trans (mem_H.mp h).symm), fun e => by rw [e]; exact h⟩

/-- `H` is isomorphic to the group of the permutations of the other points: restrict, and extend by
fixing the last point. -/
def restriction (n : ℕ) : H n ≃* Perm {x : Fin (n + 1) // x ≠ Fin.last n} where
  toFun σ := σ.val.subtypePerm (stays σ.property)
  invFun ρ := ⟨ofSubtype ρ,
    ofSubtype_apply_of_not_mem (p := fun x => x ≠ Fin.last n) ρ (not_not.mpr rfl)⟩
  left_inv σ := by
    apply Subtype.ext
    ext1 x
    change ofSubtype (σ.val.subtypePerm _) x = σ.val x
    by_cases h : x = Fin.last n
    · rw [h, ofSubtype_apply_of_not_mem (p := fun x => x ≠ Fin.last n) _ (not_not.mpr rfl)]
      exact (mem_H.mp σ.property).symm
    · rw [ofSubtype_apply_of_mem (p := fun x => x ≠ Fin.last n) _ h]; rfl
  right_inv ρ := by
    ext x
    exact congrArg Fin.val (ofSubtype_apply_coe ρ x)
  map_mul' σ τ := by ext x; rfl

/-- The other points are numbered by `Fin n`. -/
def others (n : ℕ) : Fin n ≃ {x : Fin (n + 1) // x ≠ Fin.last n} where
  toFun i := ⟨i.castSucc, Fin.castSucc_ne_last i⟩
  invFun x := x.val.castPred x.property
  left_inv i := by simp
  right_inv x := by simp

lemma card_H (n : ℕ) : Nat.card (H n) = Nat.card (Perm (Fin n)) :=
  Nat.card_congr ((restriction n).toEquiv.trans (others n).symm.permCongr)

open scoped Pointwise in
/-- The left coset of `τ` is the set of the permutations that send the last point where `τ` does. -/
lemma coset (n : ℕ) (τ : Perm (Fin (n + 1))) :
    τ • (H n : Set (Perm (Fin (n + 1)))) = {σ | σ (Fin.last n) = τ (Fin.last n)} := by
  ext σ
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  change τ⁻¹ (σ (Fin.last n)) = Fin.last n ↔ _
  rw [inv_eq_iff_eq]; rfl

/-- The left cosets correspond to the points, so the index is `n + 1`. -/
lemma index_H (n : ℕ) : (H n).index = n + 1 := by
  let f : Perm (Fin (n + 1)) ⧸ H n → Fin (n + 1) :=
    Quotient.lift (fun σ => σ (Fin.last n)) fun σ τ h => by
      have k : (σ⁻¹ * τ) (Fin.last n) = Fin.last n := QuotientGroup.leftRel_apply.mp h
      exact (inv_eq_iff_eq.mp k).symm
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨σ⟩ ⟨τ⟩ h
      refine Quotient.sound (QuotientGroup.leftRel_apply.mpr ?_)
      exact inv_eq_iff_eq.mpr (show σ (Fin.last n) = τ (Fin.last n) from h).symm
    · intro i
      exact ⟨QuotientGroup.mk (swap i (Fin.last n)), swap_apply_right i (Fin.last n)⟩
  rw [Subgroup.index, Nat.card_congr (Equiv.ofBijective f bij), Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- Source: grp.permutations.order-of-sn.proof-cosets-of-the-point-stabiliser. -/
theorem byCosets (n : ℕ) (hn : 1 ≤ n) : Nat.card (Perm (Fin n)) = n ! := by
  induction n, hn using Nat.le_induction with
  | base => exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩
  | succ n _ ih =>
    rw [← Subgroup.index_mul_card (H n), index_H, card_H, ih, Nat.factorial_succ]

end Arche.Lessons.CertFour.PermSign.OrderOfSn
