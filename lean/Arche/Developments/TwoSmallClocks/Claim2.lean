import Mathlib.LinearAlgebra.Prod
import Arche.Lessons.First.W2Sequences.Sections

set_option autoImplicit false

namespace Arche.Developments.TwoSmallClocks.Claim2

/-!
Certificate for the claim `m2` of `dev.mod.sequences.sections.two-small-clocks`, stated in the section
"Three ways to say it". `ShortExact f g` says that `f` is injective, that the kernel of `g` is the
image of `f`, and that `g` is surjective.
-/

open Function
open Arche.Lessons.First.W2Sequences.Sections (ShortExact)

section
variable {R A B C : Type*} [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] {f : A →ₗ[R] B} {g : B →ₗ[R] C}

/-- The argument of the page: `g` kills `b - s(g(b))`, so this is `f(a)` for exactly one `a`, which is
called `r(b)`. The map `r` is linear, because `f` is linear and injective. -/
theorem retraction_of_section (e : ShortExact f g) (s : C →ₗ[R] B) (hs : ∀ c, g (s c) = c) :
    ∃ r : B →ₗ[R] A, ∀ b, f (r b) = b - s (g b) := by
  have h (b : B) : ∃ a, f a = b - s (g b) :=
    (e.2.1 _).1 (by rw [map_sub, hs, sub_self])
  choose r hr using h
  exact ⟨{ toFun := r
           map_add' := fun x y => e.1 (by simp only [map_add, hr]; abel)
           map_smul' := fun t x => e.1 (by simp only [map_smul, hr, RingHom.id_apply, smul_sub]) }, hr⟩

/-- A map `r` with `f(r(b)) = b - s(g(b))` is a retraction. -/
theorem is_retraction (e : ShortExact f g) (s : C →ₗ[R] B) (r : B →ₗ[R] A)
    (hr : ∀ b, f (r b) = b - s (g b)) (a : A) : r (f a) = a :=
  e.1 (by rw [hr, e.2.1.apply_apply_eq_zero, map_zero, sub_zero])

/-- With a retraction `r`, the element `b` can be found again from the pair `(r(b), g(b))`, and each
pair occurs. -/
theorem pairs_bijective (e : ShortExact f g) (r : B →ₗ[R] A) (hr : ∀ a, r (f a) = a) :
    Bijective (r.prod g) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro b hb
    replace hb : r b = 0 ∧ g b = 0 := Prod.mk_eq_zero.1 hb
    obtain ⟨a, rfl⟩ := (e.2.1 b).1 hb.2
    rw [← hr a, hb.1, map_zero]
  · rintro ⟨a, c⟩
    obtain ⟨b, rfl⟩ := e.2.2 c
    refine ⟨b + f (a - r b), ?_⟩
    change (r (b + f (a - r b)), g (b + f (a - r b))) = (a, g b)
    rw [map_add, map_add, hr, e.2.1.apply_apply_eq_zero, add_zero, add_sub_cancel]

end

/-- The claim `m2`. -/
theorem certificate {R A B C : Type*} [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] [AddCommGroup C] [Module R C] (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (e : ShortExact f g) :
    -- a section, a retraction, and an isomorphism to the pairs that fits `f` and `g`
    List.TFAE [∃ s : C →ₗ[R] B, ∀ c, g (s c) = c, ∃ r : B →ₗ[R] A, ∀ a, r (f a) = a,
      ∃ i : B ≃ₗ[R] A × C, (∀ a, i (f a) = (a, 0)) ∧ ∀ b, (i b).2 = g b] ∧
    -- the retraction that belongs to a section; `b` is found again from the pair `(r(b), g(b))`
    ∀ s : C →ₗ[R] B, (∀ c, g (s c) = c) →
      ∃ r : B →ₗ[R] A, (∀ b, f (r b) = b - s (g b)) ∧ (∀ a, r (f a) = a) ∧
        (Bijective fun b => (r b, g b)) ∧ ∀ b, b = f (r b) + s (g b) := by
  have main (s : C →ₗ[R] B) (hs : ∀ c, g (s c) = c) :
      ∃ r : B →ₗ[R] A, (∀ b, f (r b) = b - s (g b)) ∧ (∀ a, r (f a) = a) ∧
        (Bijective fun b => (r b, g b)) ∧ ∀ b, b = f (r b) + s (g b) := by
    obtain ⟨r, hr⟩ := retraction_of_section e s hs
    have h := is_retraction e s r hr
    exact ⟨r, hr, h, pairs_bijective e r h, fun b => by rw [hr, sub_add_cancel]⟩
  refine ⟨?_, main⟩
  tfae_have 1 → 2 := fun ⟨s, hs⟩ => (main s hs).imp fun _ h => h.2.1
  tfae_have 2 → 3 := fun ⟨r, hr⟩ =>
    ⟨LinearEquiv.ofBijective (r.prod g) (pairs_bijective e r hr),
      fun a => Prod.ext (hr a) (e.2.1.apply_apply_eq_zero a), fun _ => rfl⟩
  tfae_have 3 → 1 := fun ⟨i, _, h⟩ =>
    ⟨i.symm.toLinearMap ∘ₗ LinearMap.inr R A C, fun c => by
      rw [← h, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, i.apply_symm_apply]; rfl⟩
  tfae_finish

end Arche.Developments.TwoSmallClocks.Claim2
