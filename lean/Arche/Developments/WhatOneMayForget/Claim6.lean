import Arche.Lessons.First.W2Structures.OneClass

set_option autoImplicit false

namespace Arche.Developments.WhatOneMayForget.Claim6

/-!
Certificate for the claim `m6` of `dev.alg.structures.quotient.what-one-may-forget`, stated in the
exercise "One class is enough, from memory".

A congruence `Cong` is an equivalence relation that respects every key. `ringAlg R` is a ring with
the keys `0`, `1`, change of sign, `+` and product. `GroupOps A` says that product, inverse and
neutral element of a group are among the keys of `A`; there may be others.
-/

open Arche.Lessons.UniversalAlgebra.Free
open Arche.Lessons.First.W2Structures.OneClass
universe s u

/-- The proof of the page. From `a ~ b` one gets `0 = -a + a ~ -a + b`, so `0 ≈ -a + b`, and so
`a ≈ b`. -/
theorem one_way {G : Type u} [AddGroup G] {r t : G → G → Prop} (hr : Equivalence r)
    (ht : Equivalence t) (radd : ∀ a a' b b', r a a' → r b b' → r (a + b) (a' + b'))
    (tadd : ∀ a a' b b', t a a' → t b b' → t (a + b) (a' + b'))
    (h : {x | r 0 x} = {x | t 0 x}) {a b : G} (hab : r a b) : t a b := by
  have h1 : r 0 (-a + b) := by simpa using radd _ _ _ _ (hr.refl (-a)) hab
  have h2 : t 0 (-a + b) := h.subset h1
  simpa using tadd _ _ _ _ (ht.refl a) h2

/-- The claim `m6`. -/
theorem certificate :
    -- two congruences on the same ring with the same class of 0 are equal
    (∀ (R : Type u) [Ring R] (α β : Cong (ringAlg R)),
      {x : R | α.rel (0 : R) x} = {x : R | β.rel (0 : R) x} → α = β) ∧
    -- the same for every algebra with the operations of a group among its own, and the neutral
    -- element of this group
    (∀ (σ : Signature.{s}) (A : Alg.{s,u} σ) [Group A], GroupOps A → ∀ α β : Cong A,
      {x : A | α.rel (1 : A) x} = {x : A | β.rel (1 : A) x} → α = β) ∧
    -- only `+`, the change of sign and 0 are used: the statement holds for equivalence relations on
    -- an additive group, commutative or not, of which one knows only that they respect `+`
    ∀ (G : Type u) [AddGroup G] (r t : G → G → Prop), Equivalence r → Equivalence t →
      (∀ a a' b b', r a a' → r b b' → r (a + b) (a' + b')) →
      (∀ a a' b b', t a a' → t b b' → t (a + b) (a' + b')) →
      {x | r 0 x} = {x | t 0 x} → ∀ a b, r a b ↔ t a b := by
  have core (G : Type u) [AddGroup G] (r t : G → G → Prop) (hr : Equivalence r)
      (ht : Equivalence t) (radd : ∀ a a' b b', r a a' → r b b' → r (a + b) (a' + b'))
      (tadd : ∀ a a' b b', t a a' → t b b' → t (a + b) (a' + b'))
      (h : {x | r 0 x} = {x | t 0 x}) (a b : G) : r a b ↔ t a b :=
    ⟨one_way hr ht radd tadd h, one_way ht hr tadd radd h.symm⟩
  refine ⟨fun R _ α β h => ?_, fun σ A _ hA α β h => ?_, core⟩
  · have add (γ : Cong (ringAlg R)) (a a' b b' : R) (h : γ.rel a a') (k : γ.rel b b') :
        γ.rel (a + b : R) (a' + b' : R) :=
      γ.respects RingSym.add ![a, b] ![a', b'] (Fin.forall_fin_two.mpr ⟨h, k⟩)
    exact Arche.Lessons.First.W2Structures.Basic.cong_ext
      (core R α.rel β.rel α.equiv β.equiv (add α) (add β) h)
  · exact Arche.Lessons.First.W2Structures.Basic.cong_ext
      (core (Additive A) α.rel β.rel α.equiv β.equiv (fun _ _ _ _ => rel_mul hA α)
        (fun _ _ _ _ => rel_mul hA β) h)

end Arche.Developments.WhatOneMayForget.Claim6
