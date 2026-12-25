import Arche.Lessons.First.W2Structures.OneClass
import Mathlib.Order.Interval.Set.Basic

set_option autoImplicit false

namespace Arche.Developments.OnceForAll.Claim2
open Arche.Lessons.UniversalAlgebra.Free Arche.Lessons.First.W2Structures.Basic
open Arche.Lessons.First.W2Structures.OneClass
universe s u v

/-!
Certificate for the claim `m2` of `dev.alg.structures.first.once-for-all`, stated in the pause on the
results "up to passing". `latAlg L` is the lattice `L` with the keys "the smaller" and "the larger".
`Fin 21` is the chain of the numbers `0, ..., 20`, and `Fin 2` is the chain `0 < 1`.
-/

/-- The recipe of the page: a homomorphism that reaches everything in `B` and has the kernel `α`
gives an isomorphism from `A/α` to `B`, which sends the class of `a` to `f a`. -/
theorem iso_onto {σ : Signature.{s}} {A : Alg.{s,u} σ} {B : Alg.{s,v} σ} {α : Cong A} {f : Hom A B}
    (h : α = ker f) (hf : Function.Surjective f) :
    ∃ F : Hom α.quotient B, Function.Bijective F ∧ ∀ a, F (α.proj a) = f a := by
  obtain ⟨F, hF⟩ := (exists_factor_iff α f).mpr (h ▸ fun _ _ => id)
  refine ⟨F, ⟨(factor_injective_iff hF).mpr h, fun b => ?_⟩, hF⟩
  obtain ⟨a, rfl⟩ := hf b
  exact ⟨α.proj a, hF a⟩

/-- Passed (1) or not (0). -/
def pass (x : Fin 21) : Fin 2 := if 10 ≤ x then 1 else 0

/-- More points never turn "passed" into "not passed". -/
theorem pass_mono : Monotone pass := by unfold Monotone pass; decide

/-- The claim `m2`. -/
theorem certificate :
    ∃ g : Hom (latAlg (Fin 21)) (latAlg (Fin 2)),
      -- the map: 1 if `x ≥ 10`, and 0 otherwise
      (∀ x : Fin 21, g x = (if 10 ≤ x then 1 else 0 : Fin 2)) ∧
      -- it respects the smaller and the larger of two numbers, and it reaches 0 and 1
      (∀ x y : Fin 21, g (min x y : Fin 21) = min (show Fin 2 from g x) (g y) ∧
        g (max x y : Fin 21) = max (show Fin 2 from g x) (g y)) ∧
      Function.Surjective g ∧
      -- the classes of its kernel are `0, ..., 9` and `10, ..., 20`
      (∀ S : Set (Fin 21), (∃ x : Fin 21, S = {y : Fin 21 | (ker g).rel x y}) ↔
        S = Set.Iic 9 ∨ S = Set.Ici 10) ∧
      -- the quotient is isomorphic to the chain with two elements
      ∃ F : Hom (ker g).quotient (latAlg (Fin 2)), Function.Bijective F ∧
        ∀ x, F ((ker g).proj x) = g x := by
  have c0 : ∀ x : Fin 21, x ≤ 9 → ∀ y, pass x = pass y ↔ y ≤ 9 := by unfold pass; decide
  have c1 : ∀ x : Fin 21, 10 ≤ x → ∀ y, pass x = pass y ↔ 10 ≤ y := by unfold pass; decide
  have cases : ∀ x : Fin 21, x ≤ 9 ∨ 10 ≤ x := by decide
  have onto : ∀ y : Fin 2, ∃ x, pass x = y := by unfold pass; decide
  refine ⟨monoHom pass pass_mono, fun _ => rfl,
    fun x y => ⟨pass_mono.map_min, pass_mono.map_max⟩, onto, fun S => ⟨?_, ?_⟩, iso_onto rfl onto⟩
  · rintro ⟨x, rfl⟩
    rcases cases x with h | h
    · exact Or.inl (Set.ext (c0 x h))
    · exact Or.inr (Set.ext (c1 x h))
  · rintro (rfl | rfl)
    · exact ⟨(0 : Fin 21), (Set.ext (c0 0 (by decide))).symm⟩
    · exact ⟨(10 : Fin 21), (Set.ext (c1 10 (by decide))).symm⟩

end Arche.Developments.OnceForAll.Claim2
