import Arche.Lessons.Next.N1Cancel.OneShift

set_option autoImplicit false

namespace Arche.Developments.TheLostConstant.Claim7

/-!
Certificate for the claim `m7` of `dev.ring.cancel.one-shift.the-lost-constant`, stated in
the section "They are all alike".
-/

open Arche.Lessons.Next.N1Cancel.OneShift

/-- The claim `m7`. The subring `T(a, b)` is `T K a b hab`, a subring that is closed under
multiplication by the elements of `K`; the second part says that its elements are exactly the linear
combinations of the `b ^ i a ^ j`. The last part says in addition that the homomorphism sends
`b ^ i a ^ j` to `b' ^ i a' ^ j`. -/
theorem certificate (K : Type*) [Field K] (A : Type*) [Ring A] [Algebra K A] (a b : A)
    (hab : a * b = 1) (hba : b * a ≠ 1) :
    LinearIndependent K (fun p : ℕ × ℕ => b ^ p.1 * a ^ p.2) ∧
    ((T K a b hab : Set A) =
      Submodule.span K (Set.range fun p : ℕ × ℕ => b ^ p.1 * a ^ p.2)) ∧
    (∀ (A' : Type*) [Ring A'] [Algebra K A'] (a' b' : A') (hab' : a' * b' = 1), b' * a' ≠ 1 →
      ∃ φ : T K a b hab →ₐ[K] T K a' b' hab',
        (φ ⟨a, a_mem hab⟩ = ⟨a', a_mem hab'⟩ ∧ φ ⟨b, b_mem hab⟩ = ⟨b', b_mem hab'⟩) ∧
        (∀ ψ : T K a b hab →ₐ[K] T K a' b' hab',
          ψ ⟨a, a_mem hab⟩ = ⟨a', a_mem hab'⟩ ∧ ψ ⟨b, b_mem hab⟩ = ⟨b', b_mem hab'⟩ → ψ = φ) ∧
        Function.Bijective φ ∧
        ∀ i j : ℕ, φ ⟨b ^ i * a ^ j, word_mem hab (i, j)⟩ =
          ⟨b' ^ i * a' ^ j, word_mem hab' (i, j)⟩) := by
  refine ⟨independent hab hba, rfl, fun A' _ _ a' b' hab' hba' => ?_⟩
  obtain ⟨φ, h1, h2, h3⟩ := exists_unique_hom (K := K) hab hba hab' hba'
  exact ⟨φ, h1, fun ψ h => h3 ψ h.1 h.2, h2, fun i j => hom_word hab hab' φ h1.1 h1.2 (i, j)⟩

end Arche.Developments.TheLostConstant.Claim7
