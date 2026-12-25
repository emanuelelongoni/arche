import Arche.Developments.WhichKeys.Claim2
import Mathlib.Algebra.Field.Subfield.Defs

set_option autoImplicit false

namespace Arche.Developments.WhichKeys.Claim10
open Arche.Lessons.UniversalAlgebra.Free Arche.Lessons.First.W2Structures.Signatures Claim2
universe u v

/-!
Certificate for the claim `m10` of `dev.alg.structures.homomorphisms.which-keys`, the problem "May
one cheat with a field?". Mathlib's `x⁻¹` in a field is the key `j` of the problem: the inverse for
`x ≠ 0`, and `0⁻¹ = 0`. The certificate says so first.
-/

/-- The keys of a ring with 1 and one more, `j`, with one place. -/
def fieldSig : Signature :=
  ⟨Option RingSym, fun | none => 1 | some c => ringSig.places c⟩

/-- A field with the keys of a ring with 1 and `j`. -/
def fieldAlg (K : Type u) [Field K] : Alg fieldSig :=
  ⟨K, fun | none => fun a => ((a (0 : Fin 1))⁻¹ : K) | some c => (ringAlg K).op c⟩

/-- A homomorphism of rings with 1 between fields respects `j`. -/
theorem respects_inv {K : Type u} {L : Type v} [Field K] [Field L] (f : K → L)
    (hf : ∃ g : Hom (ringAlg K) (ringAlg L), g.toFun = f) (x : K) : f x⁻¹ = (f x)⁻¹ := by
  obtain ⟨g, hg⟩ := hf
  have h0 : f 0 = 0 := by rw [← hg]; exact g.map_op .zero Fin.elim0
  have h1 : f 1 = 1 := by rw [← hg]; exact g.map_op .one Fin.elim0
  have hm : ∀ a b : K, f (a * b) = f a * f b := by
    intro a b; rw [← hg]; exact g.map_op .mul ![a, b]
  by_cases hx : x = 0
  · rw [hx, inv_zero, h0, inv_zero]
  · -- `f(x) f(x⁻¹) = f(1) = 1`
    refine eq_inv_of_mul_eq_one_right ?_
    rw [← hm, mul_inv_cancel₀ hx, h1]

/-- The claim `m10`. -/
theorem certificate (K : Type u) [Field K] :
    -- the key `j`: the inverse for `x ≠ 0`, and 0 for `x = 0`
    ((∀ x : K, x ≠ 0 → x * x⁻¹ = 1) ∧ (0 : K)⁻¹ = 0) ∧
    -- the subsets that are closed under `+`, `-`, `0`, the product, `1` and `j` are the subfields
    (∀ S : Set K, IsSub (fieldAlg K) S ↔ ∃ F : Subfield K, (F : Set K) = S) ∧
    -- a homomorphism of rings with 1 between fields respects `j`
    (∀ (L : Type v) [Field L] (f : K → L), (∃ g : Hom (ringAlg K) (ringAlg L), g.toFun = f) →
      (∀ x : K, f x⁻¹ = (f x)⁻¹) ∧ ∃ g : Hom (fieldAlg K) (fieldAlg L), g.toFun = f) ∧
    -- in the pairs, with `j` in each entry, `j (1, 0) = (1, 0)`, and `(1, 0) j (1, 0) = (1, 0)`,
    -- which is not `(1, 1)`
    (((1 : K)⁻¹, (0 : K)⁻¹) = (1, 0) ∧ ((1, 0) : K × K) * ((1 : K)⁻¹, (0 : K)⁻¹) = (1, 0) ∧
      ((1, 0) : K × K) ≠ (1, 1)) ∧
    -- the same holds if `j` is the inverse for `x ≠ 0` and has any value at 0
    ∀ j : K → K, (∀ x, x ≠ 0 → x * j x = 1) →
      ((1, 0) : K × K) * (j 1, j 0) = (1, 0) ∧ ((1, 0) : K × K) * (j 1, j 0) ≠ (1, 1) := by
  have ne : ((1, 0) : K × K) ≠ (1, 1) := fun h => zero_ne_one (congrArg Prod.snd h)
  refine ⟨⟨fun x hx => mul_inv_cancel₀ hx, inv_zero⟩, fun S => ⟨fun h => ?_, ?_⟩,
    fun L _ f hf => ⟨respects_inv f hf, ⟨f, ?_⟩, rfl⟩, ⟨by simp, by simp, ne⟩, fun j hj => ?_⟩
  · have hS := (isSub_iff _ _).1 h
    obtain ⟨T, rfl⟩ := (sub_ring K S).1 ((isSub_iff _ _).2 fun c a ha => hS (some c) a ha)
    exact ⟨{ T with inv_mem' := fun x hx => hS none (fun _ => x) fun _ => hx }, rfl⟩
  · rintro ⟨F, rfl⟩
    refine (isSub_iff _ _).2 ?_
    rintro (_ | c) a ha
    · exact F.inv_mem (ha (0 : Fin 1))
    · exact (isSub_iff _ _).1 ((sub_ring K _).2 ⟨F.toSubring, rfl⟩) c a ha
  · rintro (_ | c) a
    · exact respects_inv f hf _
    · obtain ⟨g, rfl⟩ := hf
      exact g.map_op c a
  · have h1 : j 1 = 1 := by simpa using hj 1 one_ne_zero
    have h : ((1, 0) : K × K) * (j 1, j 0) = (1, 0) := by simp [h1]
    exact ⟨h, fun h' => ne (h.symm.trans h')⟩

end Arche.Developments.WhichKeys.Claim10
