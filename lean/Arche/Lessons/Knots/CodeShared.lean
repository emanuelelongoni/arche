import TauCeti.KnotTheory.PDCode.Planar
import TauCeti.KnotTheory.PDCode.Components
import Mathlib.Tactic

/-!
Auxiliary lemmas on codes of link diagrams (`TauCeti.PDCode`), used by several files of this folder:
how to count the cycles of a permutation from labels, and how to see that a code is connected.
-/

namespace Arche.Lessons.Knots.CodeShared
open TauCeti Equiv Equiv.Perm

/-- A label that a permutation keeps is constant on its cycles. -/
theorem label_eq_of_sameCycle {α β : Type*} (σ : Perm α) (f : α → β)
    (hf : ∀ x, f (σ x) = f x) {x y : α} (h : σ.SameCycle x y) : f x = f y := by
  have hz : ∀ (k : ℤ) x, f ((σ ^ k) x) = f x := by
    intro k
    induction k using Int.induction_on with
    | zero => intro x; simp
    | succ k ih => intro x; rw [zpow_add_one, Perm.mul_apply, ih, hf]
    | pred k ih =>
      intro x
      rw [zpow_sub_one, Perm.mul_apply, ih, ← hf (σ⁻¹ x)]
      simp
  obtain ⟨k, rfl⟩ := h
  exact (hz k x).symm

/-- If each element carries a label, the permutation keeps the labels, every label occurs, and two
elements with the same label lie in one cycle, then there are as many cycles as labels. -/
theorem orbitCount_of_label {α β : Type*} (σ : Perm α) (f : α → β)
    (hf : ∀ x, f (σ x) = f x) (hs : Function.Surjective f)
    (hc : ∀ x y, f x = f y → σ.SameCycle x y) : orbitCount σ = Nat.card β := by
  rw [orbitCount_def]
  refine Nat.card_congr (Equiv.ofBijective (Quotient.lift f ?_) ⟨?_, ?_⟩)
  · intro x y h
    exact label_eq_of_sameCycle σ f hf h
  · intro x y
    induction x using Quotient.inductionOn
    induction y using Quotient.inductionOn
    intro h
    exact Quotient.sound (hc _ _ h)
  · intro b
    obtain ⟨x, rfl⟩ := hs b
    exact ⟨Quotient.mk _ x, rfl⟩

/-- A code with a crossing is connected if every set of ends that contains one given end and is
closed under the steps `e` (along an edge) and `r` (to the next end of the crossing) contains all
ends. -/
theorem isConnected_of_steps {n : ℕ} (D : PDCode n) (h₀ : Fin (4 * n))
    (H : ∀ S : Fin (4 * n) → Prop, S h₀ → (∀ h, S h → S (D.edgePair.val h)) →
      (∀ h, S h → S (D.crossingRotation h)) → ∀ h, S h) :
    D.toPermutationTriple.IsConnected := by
  have hr := D.crossingRotation_mem_monodromyGroup
  have he := D.edgePair_mem_monodromyGroup
  have key : ∀ h, ∃ g : D.toPermutationTriple.monodromyGroup, g • h₀ = h := by
    apply H
    · exact ⟨1, one_smul _ _⟩
    · rintro h ⟨g, rfl⟩
      exact ⟨⟨_, he⟩ * g, mul_smul _ _ _⟩
    · rintro h ⟨g, rfl⟩
      exact ⟨⟨_, hr⟩ * g, mul_smul _ _ _⟩
  refine PermutationTriple.isConnected_iff.mpr ⟨?_, ⟨fun x y => ?_⟩⟩
  · have := h₀.isLt
    omega
  · obtain ⟨g, rfl⟩ := key x
    obtain ⟨g', rfl⟩ := key y
    exact ⟨g' * g⁻¹, by rw [← mul_smul, inv_mul_cancel_right]⟩

end Arche.Lessons.Knots.CodeShared
