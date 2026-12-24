import Mathlib

namespace Arche.Lessons.CommutativeRings.IntegralClosure

open Algebra Polynomial
variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] [Algebra A B]

set_option backward.isDefEq.respectTransparency false in
private theorem extend (D : Subalgebra A B) [Module.Finite A D] (b : B)
    (hb : IsIntegral D b) : Module.Finite A ((adjoin D {b}).restrictScalars A) := by
  have : Module.Finite D (adjoin D {b}) := finite_adjoin_simple_of_isIntegral hb
  have : Module.Finite A (adjoin D {b}) := Module.Finite.trans D _
  exact this

/-- ring.comm.integral-closure.proof (a). -/
theorem finiteSet (s : Set B) (hs : s.Finite) (hi : ∀ b ∈ s, IsIntegral A b) :
    Module.Finite A (adjoin A s) ∧ Algebra.IsIntegral A (adjoin A s) := by
  suffices Module.Finite A (adjoin A s) from ⟨this, inferInstance⟩
  induction s, hs using Set.Finite.induction_on with
  | empty => rw [adjoin_empty]; infer_instance
  | @insert b s _ _ ih =>
    have : Module.Finite A (adjoin A s) := ih fun x hx => hi x (Set.mem_insert_of_mem _ hx)
    have hb : IsIntegral (adjoin A s) b := (hi b (Set.mem_insert _ _)).tower_top
    rw [← Set.union_singleton, adjoin_union_eq_adjoin_adjoin]
    exact extend _ b hb

/-- ring.comm.integral-closure.proof (b). The carrier is exactly the integral elements. -/
theorem closed (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] :
    ∃ S : Subring B, ∀ b : B, b ∈ S ↔ IsIntegral A b := by
  have pair (x y : B) (hx : IsIntegral A x) (hy : IsIntegral A y)
      (z : B) (hz : z ∈ adjoin A ({x,y} : Set B)) : IsIntegral A z := by
    have fin := (finiteSet ({x,y} : Set B) (by simp) (A := A) (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro _ (rfl | rfl) <;> assumption)).1
    exact (IsIntegral.of_finite A (⟨z,hz⟩ : adjoin A {x,y})).map (adjoin A {x,y}).val
  refine ⟨{ carrier := {x | IsIntegral A x}
            one_mem' := isIntegral_one
            zero_mem' := isIntegral_zero
            add_mem' := fun {x y} hx hy => pair x y hx hy _ ?_
            mul_mem' := fun {x y} hx hy => pair x y hx hy _ ?_
            neg_mem' := fun {x} hx => pair x x hx hx _ ?_ }, fun _ => Iff.rfl⟩
  · exact (adjoin A {x,y}).mul_mem (subset_adjoin (by simp : x ∈ ({x,y} : Set B))) (subset_adjoin (by simp : y ∈ ({x,y} : Set B)))
  · exact (adjoin A {x,y}).add_mem (subset_adjoin (by simp : x ∈ ({x,y} : Set B))) (subset_adjoin (by simp : y ∈ ({x,y} : Set B)))
  · exact neg_mem (subset_adjoin (by simp))

set_option backward.isDefEq.respectTransparency false in
/-- ring.comm.integral-closure.proof (c). Descend the equation to its coefficient algebra. -/
theorem tower [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    [Algebra.IsIntegral A B] (x : C) (hx : IsIntegral B x) : IsIntegral A x := by
  classical
  obtain ⟨p, hm, he⟩ := hx
  let D := adjoin A (p.coeffs : Set B)
  have : Module.Finite A D := (finiteSet _ p.coeffs.finite_toSet
    (fun a _ => Algebra.IsIntegral.isIntegral a)).1
  let q : D[X] := p.toSubring D.toSubring subset_adjoin
  have hd : IsIntegral D x := by
    refine ⟨q, (p.monic_toSubring _ _).mpr hm, ?_⟩
    rw [IsScalarTower.algebraMap_eq D B C, ← eval₂_map]
    convert he
    apply p.map_toSubring D.toSubring
  have : Module.Finite D (adjoin D {x}) := finite_adjoin_simple_of_isIntegral hd
  have : Module.Finite A (adjoin D {x}) := Module.Finite.trans D _
  exact (IsIntegral.of_finite A (⟨x, subset_adjoin rfl⟩ : adjoin D {x})).map
    ((adjoin D {x}).val.restrictScalars A)

/-- ring.comm.integral-closure.proof. All three parts, with the larger algebra bound in (c). -/
theorem certificate (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] :
    (∀ s : Set B, s.Finite → (∀ b ∈ s, IsIntegral A b) →
      Module.Finite A (adjoin A s) ∧ Algebra.IsIntegral A (adjoin A s)) ∧
    (∃ S : Subring B, ∀ b : B, b ∈ S ↔ IsIntegral A b) ∧
    (∀ (E : Type*) [CommRing E] [Algebra B E] [Algebra A E] [IsScalarTower A B E]
      [Algebra.IsIntegral A B] (x : E), IsIntegral B x → IsIntegral A x) :=
  ⟨finiteSet, closed A B, fun _ _ _ _ _ _ => tower⟩

end Arche.Lessons.CommutativeRings.IntegralClosure
