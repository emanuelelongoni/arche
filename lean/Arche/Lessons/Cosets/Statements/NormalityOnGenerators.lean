import Mathlib

namespace Arche.Lessons.Cosets.Statements.NormalityOnGenerators

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

private def normalityConjugation (g x : G) : G := g * x * g⁻¹
private def normalityImage (g : G) (s : Set G) : Set G := normalityConjugation g '' s

private theorem normalityConjugationOne (x : G) : normalityConjugation 1 x = x := by
  simp [normalityConjugation]

private theorem normalityConjugationProduct (g h x : G) :
    normalityConjugation (g * h) x = normalityConjugation g (normalityConjugation h x) := by
  unfold normalityConjugation
  group

private theorem normalityImageOne (S : Set G) : normalityImage 1 S = S := by
  unfold normalityImage
  rw [show normalityConjugation (1 : G) = id from funext normalityConjugationOne, Set.image_id]

private theorem normalityImageProduct (g h : G) (S : Set G) :
    normalityImage (g * h) S = normalityImage g (normalityImage h S) := by
  simp only [normalityImage, Set.image_image]
  congr 1
  funext x
  exact normalityConjugationProduct g h x

private theorem conjugationInclusionsGiveEquality {H : Subgroup G} {g : G}
    (forward : normalityImage g (H : Set G) ⊆ H)
    (backward : normalityImage g⁻¹ (H : Set G) ⊆ H) :
    normalityImage g (H : Set G) = H := by
  have reverse := Set.image_mono (f := normalityConjugation g) backward
  change normalityImage g (normalityImage g⁻¹ (H : Set G)) ⊆ normalityImage g (H : Set G) at reverse
  rw [← normalityImageProduct, mul_inv_cancel, normalityImageOne] at reverse
  exact Set.Subset.antisymm forward reverse

private abbrev subgroupConjugate (g : G) (H : Subgroup G) : Subgroup G :=
  H.map (MulAut.conj g).toMonoidHom

private theorem containsConjugateOfGenerated (S : Set G) (g : G)
    (test : ∀ s ∈ S, normalityConjugation g s ∈ closure S) :
    normalityImage g (closure S : Set G) ⊆ closure S := by
  change (closure S).map (MulAut.conj g).toMonoidHom ≤ closure S
  rw [MonoidHom.map_closure, Subgroup.closure_le]
  rintro _ ⟨s, hs, rfl⟩
  exact test s hs

private def normalizingConjugators (H : Subgroup G) : Subgroup G where
  carrier := {g | normalityImage g (H : Set G) = H}
  one_mem' := normalityImageOne (H : Set G)
  mul_mem' := by
    intro x y hx hy
    change normalityImage (x * y) (H : Set G) = H
    change normalityImage x (H : Set G) = H at hx
    change normalityImage y (H : Set G) = H at hy
    rw [normalityImageProduct, hy, hx]
  inv_mem' := by
    intro x hx
    change normalityImage x (H : Set G) = H at hx
    change normalityImage x⁻¹ (H : Set G) = H
    conv_lhs => rw [← hx, ← normalityImageProduct, inv_mul_cancel, normalityImageOne]

private theorem normalOfGeneratorsNormalize (H : Subgroup G) (T : Set G) (gen : closure T = ⊤)
    (test : ∀ t ∈ T, normalityImage t (H : Set G) = H) : H.Normal := by
  have large : closure T ≤ normalizingConjugators H := (Subgroup.closure_le _).mpr test
  rw [gen] at large
  constructor
  intro x hx g
  have eq : normalityImage g (H : Set G) = H :=
    large (mem_top g : g ∈ (⊤ : Subgroup G))
  change normalityConjugation g x ∈ (H : Set G)
  rw [← eq]
  exact ⟨x, hx, rfl⟩

private theorem normalityOnGeneratorsByNormalizer (S T : Set G) (gen : closure T = ⊤) :
    (closure S).Normal ↔
      ∀ t ∈ T, ∀ s ∈ S, normalityConjugation t s ∈ closure S ∧ normalityConjugation t⁻¹ s ∈ closure S := by
  constructor
  · intro hn t _ s hs
    exact ⟨hn.conj_mem s (subset_closure hs) t, hn.conj_mem s (subset_closure hs) t⁻¹⟩
  · intro test
    apply normalOfGeneratorsNormalize (closure S) T gen
    intro t ht
    exact conjugationInclusionsGiveEquality
      (containsConjugateOfGenerated S t (fun s hs => (test t ht s hs).1))
      (containsConjugateOfGenerated S t⁻¹ (fun s hs => (test t ht s hs).2))

private theorem preservingProduct (H : Subgroup G) {g h : G}
    (pg : normalityImage g (H : Set G) ⊆ H) (ph : normalityImage h (H : Set G) ⊆ H) :
    normalityImage (g * h) (H : Set G) ⊆ H := by
  rw [normalityImageProduct]
  exact (Set.image_mono ph).trans pg

private theorem normalityOnGeneratorsByPositiveWords (S T : Set G) (gen : closure T = ⊤)
    (test : ∀ t ∈ T, ∀ s ∈ S, normalityConjugation t s ∈ closure S)
    (back : ∀ t ∈ T, ∃ word : List G, (∀ a ∈ word, a ∈ T) ∧ word.prod = t⁻¹) :
    (closure S).Normal := by
  apply (normalityOnGeneratorsByNormalizer S T gen).mpr
  have forward (t : G) (ht : t ∈ T) :=
    containsConjugateOfGenerated S t (test t ht)
  have everyWord (word : List G) (letters : ∀ a ∈ word, a ∈ T) :
      normalityImage word.prod (closure S : Set G) ⊆ closure S := by
    induction word with
    | nil =>
      rw [List.prod_nil, normalityImageOne]
    | cons a word ih =>
      rw [List.prod_cons]
      exact preservingProduct (closure S) (forward a (letters a (by simp)))
        (ih fun b hb => letters b (List.mem_cons_of_mem _ hb))
  intro t ht s hs
  obtain ⟨word, letters, prod⟩ := back t ht
  exact ⟨test t ht s hs, prod ▸ everyWord word letters ⟨s, subset_closure hs, rfl⟩⟩

private theorem normalityOnGeneratorsWithFiniteOrder (S T : Set G) (gen : closure T = ⊤)
    (test : ∀ t ∈ T, ∀ s ∈ S, normalityConjugation t s ∈ closure S)
    (orders : ∀ t ∈ T, IsOfFinOrder t) : (closure S).Normal := by
  apply normalityOnGeneratorsByPositiveWords S T gen test
  intro t ht
  have positive : 0 < orderOf t := (orders t ht).orderOf_pos
  refine ⟨List.replicate (orderOf t - 1) t, ?_, ?_⟩
  · intro a ha
    obtain rfl := List.eq_of_mem_replicate ha
    exact ht
  · rw [List.prod_replicate]
    apply (inv_eq_of_mul_eq_one_right ?_).symm
    rw [← pow_succ', Nat.sub_add_cancel positive, pow_orderOf_eq_one]

private theorem normalityOnGeneratorsWithInverses (S T : Set G) (gen : closure T = ⊤)
    (test : ∀ t ∈ T, ∀ s ∈ S, normalityConjugation t s ∈ closure S)
    (back : ∀ t ∈ T, t⁻¹ ∈ T) : (closure S).Normal := by
  apply normalityOnGeneratorsByPositiveWords S T gen test
  intro t ht
  exact ⟨[t⁻¹], by simpa using back t ht, by simp⟩

private theorem subgroupConjugateCard (g : G) (H : Subgroup G) :
    Nat.card (subgroupConjugate g H) = Nat.card H :=
  Nat.card_congr (H.equivMapOfInjective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective).symm.toEquiv

private theorem normalityOnGeneratorsOfFiniteSubgroup (S T : Set G) [Finite (closure S)]
    (gen : closure T = ⊤) (test : ∀ t ∈ T, ∀ s ∈ S, normalityConjugation t s ∈ closure S) :
    (closure S).Normal := by
  apply normalOfGeneratorsNormalize (closure S) T gen
  intro t ht
  have inc : subgroupConjugate t (closure S) ≤ closure S :=
    containsConjugateOfGenerated S t (test t ht)
  have eq := Subgroup.eq_of_le_of_card_ge inc (subgroupConjugateCard t (closure S)).ge
  exact congrArg (fun H : Subgroup G => (H : Set G)) eq

private theorem normalityOnGeneratorsOfFiniteIndex (S T : Set G)
    (idx : (closure S).index ≠ 0) (gen : closure T = ⊤)
    (test : ∀ t ∈ T, ∀ s ∈ S, normalityConjugation t s ∈ closure S) : (closure S).Normal := by
  apply normalOfGeneratorsNormalize (closure S) T gen
  intro t ht
  have inc : subgroupConjugate t (closure S) ≤ closure S :=
    containsConjugateOfGenerated S t (test t ht)
  have tower := relIndex_mul_index inc
  have mapped : (subgroupConjugate t (closure S)).index = (closure S).index :=
    (closure S).index_map_equiv (MulAut.conj t)
  rw [mapped] at tower
  have re : (subgroupConjugate t (closure S)).relIndex (closure S) = 1 :=
    Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero idx) (tower.trans (one_mul _).symm)
  exact congrArg (fun H : Subgroup G => (H : Set G)) (le_antisymm inc (relIndex_eq_one.mp re))

/-- Source: grp.cosets.normality-on-generators. -/
theorem normalityOnGenerators (S T : Set G) (generates : closure T = ⊤) :
    let N := closure S
    (N.Normal ↔ ∀ t ∈ T, ∀ s ∈ S, t * s * t⁻¹ ∈ N ∧ t⁻¹ * s * t ∈ N) ∧
    ((∀ t ∈ T, ∀ s ∈ S, t * s * t⁻¹ ∈ N) →
      ((∀ t ∈ T, ∃ w : List G, (∀ a ∈ w, a ∈ T) ∧ w.prod = t⁻¹) → N.Normal) ∧
      ((∀ t ∈ T, IsOfFinOrder t) → N.Normal) ∧
      ((∀ t ∈ T, t⁻¹ ∈ T) → N.Normal) ∧
      (Finite G → N.Normal) ∧ (Finite N → N.Normal) ∧
      (Finite (G ⧸ N) → N.Normal)) := by
  refine ⟨?_, ?_⟩
  · simpa only [normalityConjugation, inv_inv] using normalityOnGeneratorsByNormalizer S T generates
  · intro test
    refine ⟨normalityOnGeneratorsByPositiveWords S T generates test,
      normalityOnGeneratorsWithFiniteOrder S T generates test,
      normalityOnGeneratorsWithInverses S T generates test, ?_, ?_, ?_⟩
    · intro h
      let : Finite G := h
      exact normalityOnGeneratorsWithFiniteOrder S T generates test
        (fun t _ => isOfFinOrder_of_finite t)
    · intro h
      let : Finite (closure S) := h
      exact normalityOnGeneratorsOfFiniteSubgroup S T generates test
    · intro h
      exact normalityOnGeneratorsOfFiniteIndex S T
        (index_ne_zero_iff_finite.mpr h) generates test

end Arche.Lessons.Cosets.Statements.NormalityOnGenerators
