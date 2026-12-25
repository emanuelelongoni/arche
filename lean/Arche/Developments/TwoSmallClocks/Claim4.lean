import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Basic.Real.Basic
import Arche.Lessons.First.W2Sequences.Sections

set_option autoImplicit false

namespace Arche.Developments.TwoSmallClocks.Claim4

/-!
Certificate for the claim `m4` of `dev.mod.sequences.sections.two-small-clocks`, stated in the section
"How many ways back?". `ShortExact f g` says that `f` is injective, that the kernel of `g` is the
image of `f`, and that `g` is surjective. `IsSection g s` says `g ∘ s = id` for the linear map `s`.
-/

open Function
open Arche.Lessons.First.W2Sequences.Sections (ShortExact IsSection sections free_section)

/-- The claim `m4`. -/
theorem certificate :
    -- for modules over any ring
    (∀ (R A B C : Type*) [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
        [AddCommGroup C] [Module R C] (f : A →ₗ[R] B) (g : B →ₗ[R] C), ShortExact f g →
      -- `h ↦ s + fh` is a bijection from the linear maps `C → A` to the sections
      (∀ s : C →ₗ[R] B, (∀ c, g (s c) = c) →
        Set.BijOn (fun h : C →ₗ[R] A => s + f ∘ₗ h) Set.univ {t | ∀ c, g (t c) = c}) ∧
      -- if `C` has a basis, there is a section, with any chosen values over the basis
      ∀ (I : Type*) (c : Module.Basis I R C),
        (∃ s : C →ₗ[R] B, ∀ c, g (s c) = c) ∧
        ∀ b : I → B, (∀ i, g (b i) = c i) →
          ∃ s : C →ₗ[R] B, (∀ c, g (s c) = c) ∧ ∀ i, s (c i) = b i) ∧
    -- every short exact sequence of vector spaces splits
    (∀ (K A B C : Type*) [Field K] [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
        [AddCommGroup C] [Module K C] (f : A →ₗ[K] B) (g : B →ₗ[K] C), ShortExact f g →
      ∃ s : C →ₗ[K] B, ∀ c, g (s c) = c) ∧
    -- the sections of `(x, y) ↦ x` are the maps `x ↦ (x, tx)`
    ((∀ s : ℝ →ₗ[ℝ] ℝ × ℝ, (∀ x, LinearMap.fst ℝ ℝ ℝ (s x) = x) ↔ ∃ t : ℝ, ∀ x, s x = (x, t * x)) ∧
      ∀ t : ℝ, ∃ s : ℝ →ₗ[ℝ] ℝ × ℝ, ∀ x, s x = (x, t * x)) := by
  refine ⟨fun R A B C _ _ _ _ _ _ _ f g e => ⟨fun s hs => ?_, fun I c => ⟨?_, fun b hb => ?_⟩⟩,
    fun K A B C _ _ _ _ _ _ _ f g e => ?_, fun s => ⟨fun h => ⟨(s 1).2, fun x => ?_⟩, ?_⟩,
    fun t => ⟨LinearMap.id.prod (LinearMap.mulLeft ℝ t), fun x => rfl⟩⟩
  · have h := (sections.{_, _, _, _, 0} e).1 s (LinearMap.ext hs)
    have same : {t : C →ₗ[R] B | IsSection g t} = {t | ∀ c, g (t c) = c} :=
      Set.ext fun _ => LinearMap.ext_iff
    rwa [same] at h
  · exact (free_section e.2.2 c).imp fun _ hs => LinearMap.congr_fun hs
  · refine ⟨c.constr ℕ b, LinearMap.congr_fun (f := g ∘ₗ c.constr ℕ b) (g := LinearMap.id)
      (c.ext fun i => ?_), fun i => c.constr_basis ℕ b i⟩
    rw [LinearMap.comp_apply, c.constr_basis, hb, LinearMap.id_apply]
  · exact (free_section e.2.2 (Module.Basis.ofVectorSpace K C)).imp
      fun _ hs => LinearMap.congr_fun hs
  · refine Prod.ext (h x) ?_
    have h1 : s x = x • s 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    rw [h1, Prod.smul_snd, smul_eq_mul, mul_comm]
  · rintro ⟨t, h⟩ x
    rw [h]
    rfl

end Arche.Developments.TwoSmallClocks.Claim4
