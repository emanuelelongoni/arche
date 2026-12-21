import Mathlib
import Arche.Lessons.Cosets.Poincare

set_option autoImplicit false

open Pointwise

namespace Arche.Developments.ProductFormulaWithoutFiniteness.Check06

/-!
Certificate for the check `dev.grp.cosets.product-formula.without-finiteness.check-06`.

For every group `G`, finite or not, with `[G : H] = 3` and `[G : K] = 5`: `[G : H ∩ K] = 15`,
`[H : H ∩ K] = 5`, the number of distinct left cosets `hK` with `h ∈ H` is `5`, and `HK = G`.
The hypotheses are satisfied in `ℤ` by `3ℤ` and `5ℤ`, and there the wrong options of both
blanks are shown to be wrong.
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

/-- The number of distinct cosets `hK`, `h ∈ H`,
is `K.relIndex H`, the index of `K ⊓ H` in `H`. -/
theorem cosetCount {G : Type} [Group G] (H K : Subgroup G) :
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


/-- General statement for all groups, with no finiteness assumption on `G`. -/
theorem general (G : Type) [Group G] (H K : Subgroup G) (hH : H.index = 3) (hK : K.index = 5) :
    (H ⊓ K).index = 15 ∧ (H ⊓ K).relIndex H = 5 ∧
      Nat.card (Set.range (fun h : H => (h : G) • (K : Set G))) = 5 ∧
      (H : Set G) * (K : Set G) = Set.univ := by
  have cop : H.index.Coprime K.index := by rw [hH, hK]; norm_num
  have fh : H.index ≠ 0 := by rw [hH]; norm_num
  have fk : K.index ≠ 0 := by rw [hK]; norm_num
  have a := Arche.Lessons.Cosets.Poincare.exercise06CoprimeIndex H K fh fk cop
  have b := Arche.Lessons.Cosets.Poincare.poincareCoprimeByRelativeIndex H K fh fk cop
  have c : (H ⊓ K).relIndex H = 5 := b.1.trans hK
  refine ⟨?_, c, ?_, a.2⟩
  · rw [a.1, hH, hK]
  · rw [cosetCount]
    exact (Subgroup.inf_relIndex_left H K).symm.trans c

open AddSubgroup in
/-- The instance `3ℤ`, `5ℤ` in `ℤ`, with every wrong option refuted. -/
theorem instance_int :
    (zmultiples (3 : ℤ)).index = 3 ∧ (zmultiples (5 : ℤ)).index = 5 ∧
      zmultiples (3 : ℤ) ⊓ zmultiples 5 = zmultiples 15 ∧
      (zmultiples (3 : ℤ) ⊓ zmultiples 5).index = 15 ∧
      (∀ r : ℤ, ∃ a ∈ zmultiples (3 : ℤ), a - r ∈ zmultiples (5 : ℤ)) ∧
      (zmultiples (3 : ℤ) ⊓ zmultiples 5).index ≠ 5 ∧
      (zmultiples (3 : ℤ) ⊓ zmultiples 5).index ≠ 3 ∧
      (zmultiples (3 : ℤ) ⊓ zmultiples 5).index ≠ 1 ∧
      (zmultiples (3 : ℤ) ⊓ zmultiples 5).relIndex (zmultiples 3) = 5 ∧
      (zmultiples (3 : ℤ) ⊓ zmultiples 5).relIndex (zmultiples 3) ≠ 3 ∧
      (zmultiples (3 : ℤ) ⊓ zmultiples 5).relIndex (zmultiples 3) ≠ 1 ∧
      (zmultiples (3 : ℤ) ⊓ zmultiples 5).relIndex (zmultiples 3) ≠ 15 := by
  have h3 : (zmultiples (3 : ℤ)).index = 3 := by simp [Int.index_zmultiples]
  have h5 : (zmultiples (5 : ℤ)).index = 5 := by simp [Int.index_zmultiples]
  have hinf : zmultiples (3 : ℤ) ⊓ zmultiples 5 = zmultiples 15 := by
    ext x
    simp only [AddSubgroup.mem_inf, Int.mem_zmultiples_iff]
    omega
  have h15 : (zmultiples (3 : ℤ) ⊓ zmultiples 5).index = 15 := by
    rw [hinf]; simp [Int.index_zmultiples]
  have hrel : (zmultiples (3 : ℤ) ⊓ zmultiples 5).relIndex (zmultiples 3) = 5 := by
    have t := AddSubgroup.relIndex_mul_index
      (inf_le_left : zmultiples (3 : ℤ) ⊓ zmultiples 5 ≤ zmultiples 3)
    rw [h15, h3] at t
    omega
  refine ⟨h3, h5, hinf, h15, ?_, ?_, ?_, ?_, hrel, ?_, ?_, ?_⟩
  · intro r
    refine ⟨3 * (2 * r), ⟨2 * r, by simp only [smul_eq_mul]; ring⟩, ?_⟩
    exact ⟨r, by simp only [smul_eq_mul]; ring⟩
  all_goals omega

/-- All claims: the general statement for every group, and the instance in `ℤ`. -/
theorem certificate :
    (∀ (G : Type) [Group G] (H K : Subgroup G), H.index = 3 → K.index = 5 →
      (H ⊓ K).index = 15 ∧ (H ⊓ K).relIndex H = 5 ∧
        Nat.card (Set.range (fun h : H => (h : G) • (K : Set G))) = 5 ∧
        (H : Set G) * (K : Set G) = Set.univ) ∧
    ((AddSubgroup.zmultiples (3 : ℤ)).index = 3 ∧ (AddSubgroup.zmultiples (5 : ℤ)).index = 5 ∧
      AddSubgroup.zmultiples (3 : ℤ) ⊓ AddSubgroup.zmultiples 5 = AddSubgroup.zmultiples 15 ∧
      (AddSubgroup.zmultiples (3 : ℤ) ⊓ AddSubgroup.zmultiples 5).index = 15 ∧
      (∀ r : ℤ, ∃ a ∈ AddSubgroup.zmultiples (3 : ℤ), a - r ∈ AddSubgroup.zmultiples (5 : ℤ)) ∧
      (AddSubgroup.zmultiples (3 : ℤ) ⊓ AddSubgroup.zmultiples 5).index ≠ 5 ∧
      (AddSubgroup.zmultiples (3 : ℤ) ⊓ AddSubgroup.zmultiples 5).index ≠ 3 ∧
      (AddSubgroup.zmultiples (3 : ℤ) ⊓ AddSubgroup.zmultiples 5).index ≠ 1 ∧
      (AddSubgroup.zmultiples (3 : ℤ) ⊓ AddSubgroup.zmultiples 5).relIndex
        (AddSubgroup.zmultiples 3) = 5 ∧
      (AddSubgroup.zmultiples (3 : ℤ) ⊓ AddSubgroup.zmultiples 5).relIndex
        (AddSubgroup.zmultiples 3) ≠ 3 ∧
      (AddSubgroup.zmultiples (3 : ℤ) ⊓ AddSubgroup.zmultiples 5).relIndex
        (AddSubgroup.zmultiples 3) ≠ 1 ∧
      (AddSubgroup.zmultiples (3 : ℤ) ⊓ AddSubgroup.zmultiples 5).relIndex
        (AddSubgroup.zmultiples 3) ≠ 15) :=
  ⟨fun G _ H K hH hK => general G H K hH hK, instance_int⟩

end Arche.Developments.ProductFormulaWithoutFiniteness.Check06
