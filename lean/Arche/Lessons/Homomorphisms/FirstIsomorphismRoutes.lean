import Arche.Lessons.Homomorphisms.FirstIsomorphism

set_option autoImplicit false

namespace Arche.Lessons.Homomorphisms.FirstIsomorphismRoutes

open Arche.Lessons.Homomorphisms.KernelsAndProjections
open Arche.Lessons.Homomorphisms.FirstIsomorphism
open scoped Pointwise

universe u v w
variable {G : Type u} {H : Type v} [Group G] [Group H]

/-- The three consequences of grp.homs.first-isomorphism.proof-check-the-induced-map
for any isomorphism with the prescribed values. -/
theorem consequences (f : G →* H) (e : G ⧸ f.ker ≃* f.range)
    (value : ∀ a : G, (e (a : G ⧸ f.ker) : H) = f a) :
    (∀ a : G, (e (a : G ⧸ f.ker) : H) = f a) ∧
    (Function.Surjective f → ∃ e' : G ⧸ f.ker ≃* H, ∀ a : G, e' (a : G ⧸ f.ker) = f a) ∧
    Function.Surjective (canonicalProjection f.ker) ∧
    f.range.subtype.comp (e.toMonoidHom.comp (canonicalProjection f.ker)) = f ∧
    Function.Injective (f.range.subtype.comp e.toMonoidHom) ∧
    (∀ (Q : Type w) [Group Q], Nonempty (Q ≃* f.range) →
      ∃ (N : Subgroup G) (_ : N.Normal), Nonempty (Q ≃* G ⧸ N)) ∧
    (∀ (Q : Type w) [Group Q] (N : Subgroup G) [N.Normal], Nonempty (Q ≃* G ⧸ N) →
      ∃ p : G →* G ⧸ N, Nonempty (Q ≃* p.range)) := by
  have embedding : Function.Injective (f.range.subtype.comp e.toMonoidHom) :=
    Subtype.val_injective.comp e.injective
  refine ⟨value, ?_, canonicalProjection_surjective _, MonoidHom.ext value, embedding, ?_, ?_⟩
  · intro surj
    have full : Function.Surjective f.range.subtype := by
      intro y
      exact ⟨⟨y, surj y⟩, rfl⟩
    exact ⟨MulEquiv.ofBijective (f.range.subtype.comp e.toMonoidHom)
      ⟨embedding, full.comp e.surjective⟩, value⟩
  · rintro Q _ ⟨i⟩
    exact ⟨f.ker, kernelNormalByConjugation f, ⟨i.trans e.symm⟩⟩
  · rintro Q _ N _ ⟨i⟩
    let p := canonicalProjection N
    have full : Function.Surjective p.range.subtype :=
      fun y => ⟨⟨y, canonicalProjection_surjective N y⟩, rfl⟩
    let j := MulEquiv.ofBijective p.range.subtype ⟨Subtype.val_injective, full⟩
    exact ⟨p, ⟨i.trans j.symm⟩⟩

/-- grp.homs.first-isomorphism.proof-check-the-induced-map, including all consequences. -/
theorem by_checking (f : G →* H) :
    ∃ e : G ⧸ f.ker ≃* f.range,
    (∀ a : G, (e (a : G ⧸ f.ker) : H) = f a) ∧
    (Function.Surjective f → ∃ e' : G ⧸ f.ker ≃* H, ∀ a : G, e' (a : G ⧸ f.ker) = f a) ∧
    Function.Surjective (canonicalProjection f.ker) ∧
    f.range.subtype.comp (e.toMonoidHom.comp (canonicalProjection f.ker)) = f ∧
    Function.Injective (f.range.subtype.comp e.toMonoidHom) ∧
    (∀ (Q : Type w) [Group Q], Nonempty (Q ≃* f.range) →
      ∃ (N : Subgroup G) (_ : N.Normal), Nonempty (Q ≃* G ⧸ N)) ∧
    (∀ (Q : Type w) [Group Q] (N : Subgroup G) [N.Normal], Nonempty (Q ≃* G ⧸ N) →
      ∃ p : G →* G ⧸ N, Nonempty (Q ≃* p.range)) := by
  have equal_values : ∀ a b : G, f a = f b ↔ (a : G ⧸ f.ker) = b :=
    equalValueIffEqualKernelCoset f
  have well_defined (a b : G) (h : (a : G ⧸ f.ker) = b) :
      f.rangeRestrict a = f.rangeRestrict b :=
    Subtype.ext ((equal_values a b).mpr h)
  let down : G ⧸ f.ker → f.range :=
    Quotient.lift f.rangeRestrict fun a b h => well_defined a b (Quotient.sound h)
  let homomorphism : G ⧸ f.ker →* f.range :=
    { toFun := down
      map_one' := map_one f.rangeRestrict
      map_mul' := fun x y => Quotient.inductionOn₂ x y (fun a b => map_mul f.rangeRestrict a b) }
  have injective : Function.Injective homomorphism := fun x y =>
    Quotient.inductionOn₂ x y fun a b h => (equal_values a b).mp (congrArg Subtype.val h)
  have onto : Function.Surjective homomorphism := by
    rintro ⟨_, a, rfl⟩
    exact ⟨a, rfl⟩
  let e := MulEquiv.ofBijective homomorphism ⟨injective, onto⟩
  exact ⟨e, consequences f e (fun _ => rfl)⟩

/-- grp.homs.first-isomorphism.proof-universal-property, specialising to the full kernel. -/
theorem by_universal_property (f : G →* H) :
    ∃ e : G ⧸ f.ker ≃* f.range,
    (∀ a : G, (e (a : G ⧸ f.ker) : H) = f a) ∧
    (Function.Surjective f → ∃ e' : G ⧸ f.ker ≃* H, ∀ a : G, e' (a : G ⧸ f.ker) = f a) ∧
    Function.Surjective (canonicalProjection f.ker) ∧
    f.range.subtype.comp (e.toMonoidHom.comp (canonicalProjection f.ker)) = f ∧
    Function.Injective (f.range.subtype.comp e.toMonoidHom) ∧
    (∀ (Q : Type w) [Group Q], Nonempty (Q ≃* f.range) →
      ∃ (N : Subgroup G) (_ : N.Normal), Nonempty (Q ≃* G ⧸ N)) ∧
    (∀ (Q : Type w) [Group Q] (N : Subgroup G) [N.Normal], Nonempty (Q ≃* G ⧸ N) →
      ∃ p : G →* G ⧸ N, Nonempty (Q ≃* p.range)) := by
  -- Specialise the universal map to the full kernel.
  let induced := universalInduced f.ker f le_rfl
  have value : ∀ a : G, induced a = f a := universalInduced_apply f.ker f le_rfl
  -- Compute the image and collapse every kernel coset to the identity.
  have properties : induced.range = f.range ∧ Function.Injective induced := by
    have image := universalInducedRange f.ker f le_rfl
    have kernel : induced.ker = ⊥ := by
      unfold induced
      rw [universalInducedKernel]
      apply le_bot_iff.mp
      rintro _ ⟨k, hk, rfl⟩
      exact (QuotientGroup.eq_one_iff k).mpr hk
    exact ⟨image, (MonoidHom.ker_eq_bot_iff induced).mp kernel⟩
  -- Restrict to the image and apply the three consequences.
  let into := induced.codRestrict f.range fun x => properties.1 ▸ ⟨x, rfl⟩
  let isomorphism : G ⧸ f.ker ≃* f.range := MulEquiv.ofBijective into (by
    refine ⟨fun _ _ h => properties.2 (congrArg Subtype.val h), ?_⟩
    rintro ⟨y, hy⟩
    rw [← properties.1] at hy
    obtain ⟨x, hx⟩ := hy
    exact ⟨x, Subtype.ext hx⟩)
  exact ⟨isomorphism, consequences f isomorphism value⟩

/-- grp.homs.first-isomorphism.proof-transport-from-the-image, via the group of fibres. -/
theorem by_transport (f : G →* H) :
    ∃ e : G ⧸ f.ker ≃* f.range,
    (∀ a : G, (e (a : G ⧸ f.ker) : H) = f a) ∧
    (Function.Surjective f → ∃ e' : G ⧸ f.ker ≃* H, ∀ a : G, e' (a : G ⧸ f.ker) = f a) ∧
    Function.Surjective (canonicalProjection f.ker) ∧
    f.range.subtype.comp (e.toMonoidHom.comp (canonicalProjection f.ker)) = f ∧
    Function.Injective (f.range.subtype.comp e.toMonoidHom) ∧
    (∀ (Q : Type w) [Group Q], Nonempty (Q ≃* f.range) →
      ∃ (N : Subgroup G) (_ : N.Normal), Nonempty (Q ≃* G ⧸ N)) ∧
    (∀ (Q : Type w) [Group Q] (N : Subgroup G) [N.Normal], Nonempty (Q ≃* G ⧸ N) →
      ∃ p : G →* G ⧸ N, Nonempty (Q ≃* p.range)) := by
  let F : f.range → Set G := fun x => {a | f a = (x : H)}
  have nonempty (x : f.range) : (F x).Nonempty := x.property
  have disjoint {x y : f.range} (h : x ≠ y) : Disjoint (F x) (F y) := by
    apply Set.disjoint_left.mpr
    intro a ha hb
    exact h (Subtype.ext (ha.symm.trans hb))
  let fibres : f.range ≃ Set.range F :=
    Equiv.ofBijective (fun x => ⟨F x, x, rfl⟩) (by
      constructor
      · intro x y he
        have eq : F x = F y := congrArg Subtype.val he
        obtain ⟨a, ha⟩ := nonempty x
        by_contra h
        exact Set.disjoint_left.mp (disjoint h) ha (eq ▸ ha)
      · rintro ⟨_, x, rfl⟩
        exact ⟨x, rfl⟩)
  have product (x y : f.range) : F x * F y = F (x * y) :=
    productOfFibresIsProductFibre f x y
  let group : Group (Set.range F) := fibres.symm.group
  have set_mul (A B : Set.range F) : (A * B).val = A.val * B.val := by
    have recover (X : Set.range F) : F (fibres.symm X) = X.val :=
      congrArg Subtype.val (fibres.apply_symm_apply X)
    change F (fibres.symm A * fibres.symm B) = A.val * B.val
    rw [← product, recover, recover]
  let toImage : Set.range F ≃* f.range :=
    { toEquiv := fibres.symm
      map_mul' := fun A B => fibres.symm_apply_apply (fibres.symm A * fibres.symm B) }
  have cosets (a : G) : F (f.rangeRestrict a) = a • (f.ker : Set G) :=
    Set.ext fun b => kernelFibreByLeftCancellation f a b
  let rep : G → Set.range F := fun a => fibres (f.rangeRestrict a)
  have same (a b : G) : (a : G ⧸ f.ker) = b ↔ rep a = rep b := by
    rw [QuotientGroup.eq, ← leftCoset_eq_iff f.ker, ← cosets, ← cosets]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  let down : G ⧸ f.ker → Set.range F :=
    Quotient.lift rep fun a b h => (same a b).mp (Quotient.sound h)
  let hom : G ⧸ f.ker →* Set.range F :=
    { toFun := down
      map_one' := congrArg fibres (map_one f.rangeRestrict)
      map_mul' := fun x y => Quotient.inductionOn₂ x y fun a b => by
        apply Subtype.ext
        change F (f.rangeRestrict (a * b)) = (rep a * rep b).val
        rw [set_mul, map_mul, ← product]
        rfl }
  let toFibres := MulEquiv.ofBijective hom (by
    constructor
    · intro x y
      exact Quotient.inductionOn₂ x y fun a b => (same a b).mpr
    · intro A
      obtain ⟨a, ha⟩ := (fibres.surjective.comp f.rangeRestrict_surjective) A
      exact ⟨a, ha⟩)
  have sends (a : G) : (toFibres (a : G ⧸ f.ker)).val = a • (f.ker : Set G) := cosets a
  let e := toFibres.trans toImage
  have value (a : G) : (e (a : G ⧸ f.ker) : H) = f a := by
    have h : toFibres (a : G ⧸ f.ker) = fibres (f.rangeRestrict a) :=
      Subtype.ext ((sends a).trans (cosets a).symm)
    exact congrArg Subtype.val ((congrArg fibres.symm h).trans (fibres.symm_apply_apply _))
  exact ⟨e, consequences f e value⟩

/-- Roman's printed argument for grp.homs.first-isomorphism. Its injectivity step
is written in grp.homs.first-isomorphism.proof-universal-property. -/
theorem induced_embedding (f : G →* H) :
    ∃ g : G ⧸ f.ker →* H, (∀ a : G, g a = f a) ∧ Function.Injective g ∧
      g.range = f.range ∧ ∃ e : G ⧸ f.ker ≃* f.range, ∀ a : G, (e a : H) = f a := by
  have well_defined (a b : G) (h : (a : G ⧸ f.ker) = b) : f a = f b := by
    let k := a⁻¹ * b
    have hk : k ∈ f.ker := QuotientGroup.eq.mp h
    have hb : b = a * k := (mul_inv_cancel_left a b).symm
    symm
    calc
      f b = f (a * k) := congrArg f hb
      _ = f a * f k := map_mul f a k
      _ = f a := by rw [show f k = 1 from hk, mul_one]
  let down : G ⧸ f.ker → H :=
    Quotient.lift f fun a b h => well_defined a b (Quotient.sound h)
  let homomorphism := cosetMapAsHom f.ker f down (fun _ => rfl)
  let g := homomorphism
  have kernel : g.ker = ⊥ := by
    ext x
    obtain ⟨a, rfl⟩ := canonicalProjection_surjective f.ker x
    change g (a : G ⧸ f.ker) = 1 ↔ (a : G ⧸ f.ker) = 1
    calc
      _ ↔ f a = 1 := Iff.rfl
      _ ↔ a ∈ f.ker := Iff.rfl
      _ ↔ (a : G ⧸ f.ker) = 1 := (QuotientGroup.eq_one_iff a).symm
  have injective : Function.Injective g := (MonoidHom.ker_eq_bot_iff g).mp kernel
  have image : g.range = f.range := by
    ext y
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨a, rfl⟩ := canonicalProjection_surjective f.ker x
      exact ⟨a, hx⟩
    · rintro ⟨a, rfl⟩
      exact ⟨(a : G ⧸ f.ker), rfl⟩
  let into := g.codRestrict f.range fun x => image ▸ ⟨x, rfl⟩
  have bij : Function.Bijective into := by
    refine ⟨fun _ _ h => injective (congrArg Subtype.val h), ?_⟩
    rintro ⟨y, hy⟩
    rw [← image] at hy
    obtain ⟨x, hx⟩ := hy
    exact ⟨x, Subtype.ext hx⟩
  exact ⟨g, fun _ => rfl, injective, image, MulEquiv.ofBijective into bij, fun _ => rfl⟩

end Arche.Lessons.Homomorphisms.FirstIsomorphismRoutes
