import Arche.Developments.PointsWithoutOrigin.Claim2
import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevGrpActionsTorsorPointsWithoutOrigin1.Line

open Arche.Developments.PointsWithoutOrigin.Claim2

variable {V X : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V X]

lemma param (P O : X) (v : V) (x y z a b c : ℝ) (hs : a + b + c = 1) :
    average ![a,b,c] ![x • v +ᵥ P, y • v +ᵥ P, z • v +ᵥ P] O =
      (a*x + b*y + c*z) • v +ᵥ P := by
  rw [average_indep (l := ![a,b,c]) (by simpa [Fin.sum_univ_succ, add_assoc] using hs) _ O P]
  simp [average, Fin.sum_univ_succ, add_smul, mul_smul, add_assoc]

theorem certificate (P O A B C : X) (v : V) (L : Set X)
    (hL : L = Set.range (fun t : ℝ => t • v +ᵥ P))
    (hA : A ∈ L) (hB : B ∈ L) (hC : C ∈ L)
    (D : X) (a b c : ℝ) (hs : a+b+c = 1)
    (hD : D = average ![a,b,c] ![A,B,C] O) :
    D ∈ L ∧ ∃ a' b' c' : ℝ, a'+b'+c' = 1 ∧ (a',b',c') ≠ (a,b,c) ∧
      D = average ![a',b',c'] ![A,B,C] O := by
  subst L
  obtain ⟨x, rfl⟩ := hA
  obtain ⟨y, rfl⟩ := hB
  obtain ⟨z, rfl⟩ := hC
  rw [param P O v x y z a b c hs] at hD
  refine ⟨⟨_, hD.symm⟩, ?_⟩
  by_cases h : y = z
  · have s : a + (b+1) + (c-1) = 1 := by linarith
    refine ⟨a, b+1, c-1, s, by simp, ?_⟩
    rw [param P O v x y z _ _ _ s, hD, h]
    ring_nf
  · have s : a+(y-z) + (b+(z-x)) + (c+(x-y)) = 1 := by linarith
    refine ⟨a+(y-z), b+(z-x), c+(x-y), s, ?_, ?_⟩
    · intro eq
      have e : a+(y-z) = a := congrArg Prod.fst eq
      exact h (by linarith)
    · rw [param P O v x y z _ _ _ s, hD]
      ring_nf

end Arche.Lessons.Astra.ClaimsDevGrpActionsTorsorPointsWithoutOrigin1.Line
