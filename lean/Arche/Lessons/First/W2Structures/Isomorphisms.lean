import Arche.Lessons.First.W2Structures.Basic

/-! # The second and the third isomorphism theorem, and the congruences of a quotient -/

namespace Arche.Lessons.First.W2Structures.Isomorphisms
open Arche.Lessons.UniversalAlgebra.Free Arche.Lessons.First.W2Structures.Basic
universe s u v

variable {σ : Signature.{s}} {A : Alg.{s,u} σ}

/-! ## A subalgebra and a congruence -/

/-- The inclusion of a subalgebra. -/
def incl (B : Subalg A) : Hom B.alg A := ⟨Subtype.val, fun _ _ => rfl⟩

/-- `α|_C`, the relation `α` between elements of `C`: the kernel of the restricted projection. -/
def restrict (α : Cong A) (C : Subalg A) : Cong C.alg where
  rel a b := α.rel a.1 b.1
  equiv := ⟨fun _ => α.equiv.refl _, α.equiv.symm, α.equiv.trans⟩
  respects c a b h := (α.proj_eq _ _).mp
    ((ker (α.proj.comp (incl C))).respects c a b fun i => (α.proj_eq _ _).mpr (h i))

lemma restrict_eq_ker (α : Cong A) (C : Subalg A) :
    restrict α C = ker (α.proj.comp (incl C)) :=
  cong_ext fun a b => (α.proj_eq a.1 b.1).symm

/-- Step 1. `π⁻¹(π(B))` consists of the elements related to an element of `B`. -/
lemma preimage_image_set (α : Cong A) (B : Subalg A) :
    (preimage α.proj (image α.proj B)).set = {a | ∃ b ∈ B.set, α.rel a b} := by
  ext a
  constructor
  · rintro ⟨b, hb, e⟩
    exact ⟨b, hb, (α.proj_eq a b).mp e.symm⟩
  · rintro ⟨b, hb, e⟩
    exact ⟨b, hb, ((α.proj_eq a b).mpr e).symm⟩

/-- Step 1. The subalgebra `B^α`, the union of the classes that meet `B`. -/
def enlarge (α : Cong A) (B : Subalg A) : Subalg A where
  set := {a | ∃ b ∈ B.set, α.rel a b}
  closed := preimage_image_set α B ▸ (preimage α.proj (image α.proj B)).closed

lemma subset_enlarge (α : Cong A) (B : Subalg A) : B.set ⊆ (enlarge α B).set :=
  fun b hb => ⟨b, hb, α.equiv.refl b⟩

/-- Step 2. `π(B) = π(B^α)`. -/
lemma range_eq (α : Cong A) (B : Subalg A) :
    (α.proj.comp (incl B)).range.set = (α.proj.comp (incl (enlarge α B))).range.set := by
  ext q
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨⟨b.1, subset_enlarge α B b.2⟩, rfl⟩
  · rintro ⟨⟨a, b, hb, hab⟩, rfl⟩
    exact ⟨⟨b, hb⟩, ((α.proj_eq a b).mpr hab).symm⟩

/-- `alg.structures.second.proof`. (a) `B^α` is a subalgebra that contains `B`, and the restricted
relations are congruences; (b) sending the class of `b` to the class of `b` is an isomorphism
`B/α|_B ≅ B^α/α|_{B^α}`. -/
theorem second (α : Cong A) (B : Subalg A) :
    ((enlarge α B).set = {a | ∃ b ∈ B.set, α.rel a b} ∧ B.set ⊆ (enlarge α B).set ∧
      ∀ (C : Subalg A) (a b : C.alg), (restrict α C).rel a b ↔ α.rel a.1 b.1) ∧
    ∃ F : Hom (restrict α B).quotient (restrict α (enlarge α B)).quotient,
      Function.Bijective F ∧
      ∀ b : B.alg, F ((restrict α B).proj b) =
        (restrict α (enlarge α B)).proj ⟨b.1, subset_enlarge α B b.2⟩ := by
  refine ⟨⟨rfl, subset_enlarge α B, fun _ _ _ => Iff.rfl⟩, ?_⟩
  obtain ⟨F₁, b₁, h₁⟩ := iso_range (restrict_eq_ker α B)
  obtain ⟨F₂, b₂, h₂⟩ := iso_range (restrict_eq_ker α (enlarge α B))
  obtain ⟨K, hl, hr⟩ := exists_inverse F₂ b₂
  -- the identity from `π(B)` to `π(B^α)`
  let j : Hom (α.proj.comp (incl B)).range.alg (α.proj.comp (incl (enlarge α B))).range.alg :=
    ⟨fun q => ⟨q.1, range_eq α B ▸ q.2⟩, fun _ _ => rfl⟩
  have hj : Function.Bijective j :=
    ⟨fun p q (e : j p = j q) => Subtype.ext (congrArg (fun z => z.1) e),
      fun q => ⟨⟨q.1, (range_eq α B).symm ▸ q.2⟩, rfl⟩⟩
  have hK : Function.Bijective K := Function.bijective_iff_has_inverse.mpr ⟨F₂, hr, hl⟩
  refine ⟨K.comp (j.comp F₁), hK.comp (hj.comp b₁), fun b => ?_⟩
  change K (j (F₁ _)) = _
  rw [← hl ((restrict α (enlarge α B)).proj ⟨b.1, subset_enlarge α B b.2⟩)]
  refine congrArg K (Subtype.ext ?_)
  exact (h₁ b).trans (h₂ ⟨b.1, subset_enlarge α B b.2⟩).symm

/-! ## The congruences of a quotient -/

/-- Step 1. The homomorphism `q : A/α → A/β`, `[a] ↦ [a]_β`. -/
noncomputable def between {α β : Cong A} (h : α ≤ β) : Hom α.quotient β.quotient :=
  α.factor β.proj fun a b hab => (β.proj_eq a b).mpr (h a b hab)

lemma between_proj {α β : Cong A} (h : α ≤ β) (a : A) : between h (α.proj a) = β.proj a := rfl

lemma between_surjective {α β : Cong A} (h : α ≤ β) : Function.Surjective (between h) := by
  intro q
  obtain ⟨a, rfl⟩ := β.proj_surjective q
  exact ⟨α.proj a, rfl⟩

/-- Step 1. The congruence `β/α`, as the kernel of `q`. -/
noncomputable def overCong {α β : Cong A} (h : α ≤ β) : Cong α.quotient := ker (between h)

lemma over_rel {α β : Cong A} (h : α ≤ β) (a b : A) :
    (overCong h).rel (α.proj a) (α.proj b) ↔ β.rel a b := β.proj_eq a b

/-- A relation on `A/α` is known from its values at the classes `[a]`. -/
lemma cong_quotient_ext {α : Cong A} {γ δ : Cong α.quotient}
    (h : ∀ a b, γ.rel (α.proj a) (α.proj b) ↔ δ.rel (α.proj a) (α.proj b)) : γ = δ := by
  refine cong_ext fun p q => ?_
  obtain ⟨a, rfl⟩ := α.proj_surjective p
  obtain ⟨b, rfl⟩ := α.proj_surjective q
  exact h a b

/-- Step 2. The congruence on `A` that is pulled back from `γ`: the kernel of
`A → A/α → (A/α)/γ`. -/
noncomputable def pull {α : Cong A} (γ : Cong α.quotient) : Cong A := ker (γ.proj.comp α.proj)

lemma pull_rel {α : Cong A} (γ : Cong α.quotient) (a b : A) :
    (pull γ).rel a b ↔ γ.rel (α.proj a) (α.proj b) := γ.proj_eq _ _

lemma le_pull {α : Cong A} (γ : Cong α.quotient) : α ≤ pull γ := fun a b hab => by
  rw [pull_rel, (α.proj_eq a b).mpr hab]
  exact γ.equiv.refl _

/-- Step 2. `pull` is a right inverse of `overCong`. -/
lemma over_pull {α : Cong A} (γ : Cong α.quotient) : overCong (le_pull γ) = γ :=
  cong_quotient_ext fun a b => (over_rel _ a b).trans (pull_rel γ a b)

/-- Step 2. Inclusion is preserved and reflected. -/
lemma over_le_iff {α β β' : Cong A} (h : α ≤ β) (h' : α ≤ β') : overCong h ≤ overCong h' ↔ β ≤ β' := by
  constructor
  · exact fun k a b hab => (over_rel h' a b).mp (k _ _ ((over_rel h a b).mpr hab))
  · intro k p q hpq
    obtain ⟨a, rfl⟩ := α.proj_surjective p
    obtain ⟨b, rfl⟩ := α.proj_surjective q
    exact (over_rel h' a b).mpr (k a b ((over_rel h a b).mp hpq))

lemma cong_le_refl {B : Alg.{s,v} σ} (α : Cong B) : α ≤ α := fun _ _ => id

/-- Step 2. The correspondence. -/
lemma over_bijective (α : Cong A) :
    Function.Bijective fun β : {β : Cong A // α ≤ β} => overCong β.2 := by
  constructor
  · intro β β' (e : overCong β.2 = overCong β'.2)
    exact Subtype.ext (cong_le_antisymm
      ((over_le_iff β.2 β'.2).mp (e ▸ cong_le_refl _))
      ((over_le_iff β'.2 β.2).mp (e ▸ cong_le_refl _)))
  · exact fun γ => ⟨⟨pull γ, le_pull γ⟩, over_pull γ⟩

/-- Step 3. `(A/α)/(β/α) ≅ A/β`. -/
lemma two_steps {α β : Cong A} (h : α ≤ β) :
    ∃ F : Hom (overCong h).quotient β.quotient, Function.Bijective F ∧
      ∀ a, F ((overCong h).proj (α.proj a)) = β.proj a := by
  obtain ⟨F, hF⟩ := (exists_factor_iff (overCong h) (between h)).mpr (cong_le_refl _)
  refine ⟨F, ⟨(factor_injective_iff hF).mpr rfl, ?_⟩, fun a => hF _⟩
  rw [← Set.range_eq_univ, factor_range hF, Set.range_eq_univ]
  exact between_surjective h

/-- `alg.structures.third.proof`. (a) For `α ⊆ β` there is exactly one relation `β/α` on `A/α` with
`[a] (β/α) [b] ↔ a β b`, it is the congruence `overCong h`, and `β ↦ β/α` is a bijection from the
congruences above `α` to the congruences on `A/α` that preserves and reflects inclusion;
(b) `(A/α)/(β/α) ≅ A/β` by `[[a]] ↦ [a]`. -/
theorem third (α : Cong A) :
    (∀ (β : Cong A) (h : α ≤ β),
      (∀ a b, (overCong h).rel (α.proj a) (α.proj b) ↔ β.rel a b) ∧
      ∀ r : α.quotient → α.quotient → Prop,
        (∀ a b, r (α.proj a) (α.proj b) ↔ β.rel a b) → r = (overCong h).rel) ∧
    (Function.Bijective fun β : {β : Cong A // α ≤ β} => overCong β.2) ∧
    (∀ (β β' : Cong A) (h : α ≤ β) (h' : α ≤ β'), β ≤ β' ↔ overCong h ≤ overCong h') ∧
    ∀ (β : Cong A) (h : α ≤ β),
      ∃ F : Hom (overCong h).quotient β.quotient, Function.Bijective F ∧
        ∀ a, F ((overCong h).proj (α.proj a)) = β.proj a := by
  refine ⟨fun β h => ⟨over_rel h, fun r hr => ?_⟩, over_bijective α,
    fun β β' h h' => (over_le_iff h h').symm, fun β h => two_steps h⟩
  funext p q
  obtain ⟨a, rfl⟩ := α.proj_surjective p
  obtain ⟨b, rfl⟩ := α.proj_surjective q
  exact propext ((hr a b).trans (over_rel h a b).symm)

end Arche.Lessons.First.W2Structures.Isomorphisms
