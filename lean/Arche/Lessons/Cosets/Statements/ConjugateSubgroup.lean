import Mathlib

namespace Arche.Lessons.Cosets.Statements.ConjugateSubgroup

open scoped Cardinal Pointwise

variable {G : Type*} [Group G]

abbrev conjugateSet (g : G) (X : Set G) : Set G := MulAut.conj g '' X

abbrev leftCosets (H : Subgroup G) : Set (Set G) :=
  Set.range fun a : G => {a} * (H : Set G)

private theorem translates (g a : G) (H : Subgroup G) :
    conjugateSet g ({a} * (H : Set G)) =
      {g * a * g⁻¹} * (H.map (MulAut.conj g).toMonoidHom : Set G) := by
  rw [conjugateSet, Set.image_mul (MulAut.conj g), Set.image_singleton]
  rfl

private theorem compose (g k : G) (X : Set G) :
    conjugateSet g (conjugateSet k X) = conjugateSet (g * k) X := by
  simp only [conjugateSet, Set.image_image]
  congr 1
  funext x
  simp [mul_assoc]

private theorem identity (X : Set G) : conjugateSet (1 : G) X = X := by
  have heq : (MulAut.conj (1 : G) : G → G) = id := by
    funext x
    simp
  rw [conjugateSet, heq, Set.image_id]

/-- Source: grp.cosets.conjugate-subgroup. Index is the cardinality of the type of left cosets. -/
theorem conjugateSubgroup (g : G) (H : Subgroup G) :
    (∃ K : Subgroup G,
      (K : Set G) = (fun x => g * x * g⁻¹) '' (H : Set G) ∧
      (∃ e : H ≃* K, ∀ h : H, (e h : G) = g * h * g⁻¹) ∧
      #(↥K) = #(↥H) ∧
      (∃ e : ↥(leftCosets H) ≃ ↥(leftCosets K),
        (∀ X : leftCosets H, (e X : Set G) = conjugateSet g X) ∧
        ∀ a : G, (e ⟨{a} * (H : Set G), a, rfl⟩ : Set G) =
          {g * a * g⁻¹} * (K : Set G)) ∧
      #(↥(leftCosets K)) = #(↥(leftCosets H)) ∧
      (∀ (n : ℕ) (a : Fin n → G),
        Function.Bijective (fun i => (⟨{a i} * (H : Set G), a i, rfl⟩ : leftCosets H)) →
        Function.Bijective (fun i =>
          (⟨{g * a i * g⁻¹} * (K : Set G), g * a i * g⁻¹, rfl⟩ : leftCosets K)))) ∧
    Equivalence (fun H K : Subgroup G => ∃ a : G, (K : Set G) = conjugateSet a H) := by
  constructor
  · let f := MulAut.conj g
    let K := H.map f.toMonoidHom
    let toCoset : ↥(leftCosets H) → ↥(leftCosets K) := fun X =>
      ⟨conjugateSet g X, by
        obtain ⟨a, ha⟩ := X.property
        exact ⟨f a, (translates g a H).symm.trans (congrArg (conjugateSet g) ha)⟩⟩
    have bij : Function.Bijective toCoset := by
      constructor
      · intro X Y eq
        exact Subtype.ext ((Set.image_injective.mpr f.injective) (congrArg Subtype.val eq))
      · rintro ⟨_, a, rfl⟩
        refine ⟨⟨{f.symm a} * (H : Set G), f.symm a, rfl⟩, Subtype.ext ?_⟩
        exact (translates g (f.symm a) H).trans (by
          change {f (f.symm a)} * (K : Set G) = {a} * (K : Set G)
          rw [f.apply_symm_apply])
    let e := Equiv.ofBijective toCoset bij
    let iso := H.equivMapOfInjective f.toMonoidHom f.injective
    refine ⟨K, rfl, ⟨iso, fun _ => rfl⟩, Cardinal.mk_congr iso.symm.toEquiv,
      ⟨e, fun _ => rfl, fun a => translates g a H⟩, Cardinal.mk_congr e.symm, ?_⟩
    intro n a enumerates
    convert e.bijective.comp enumerates using 1
    funext i
    exact Subtype.ext (translates g (a i) H).symm
  · constructor
    · exact fun H => ⟨1, (identity (H : Set G)).symm⟩
    · rintro H K ⟨a, eq⟩
      exact ⟨a⁻¹, by rw [eq, compose, inv_mul_cancel, identity]⟩
    · rintro H K L ⟨a, eq⟩ ⟨b, eq'⟩
      exact ⟨b * a, by rw [eq', eq, compose]⟩

end Arche.Lessons.Cosets.Statements.ConjugateSubgroup
