import Mathlib

namespace Arche.Lessons.Astra.ClaimsColouring1.Shared
noncomputable section
theorem arrows {V : Type} {q : ℕ} (D : V → V → Prop)
    (c : {e : V × V // D e.1 e.2} → Fin q)
    (h : ∀ a b, a.val.2 = b.val.1 → c a ≠ c b) :
    ∃ d : V → Fin (2^q), ∀ x y, D x y → d x ≠ d y := by
  classical
  let out (x : V) : Set (Fin q) := {i | ∃ a, a.val.1 = x ∧ c a = i}
  let code := Fintype.equivFinOfCardEq (show Fintype.card (Set (Fin q)) = 2^q by simp)
  refine ⟨fun x => code (out x), ?_⟩
  intro x y e eq
  let a : {e : V × V // D e.1 e.2} := ⟨(x,y),e⟩
  have ha : c a ∈ out x := ⟨a,rfl,rfl⟩
  rw [code.injective eq] at ha
  obtain ⟨b,hb,hc⟩ := ha
  exact h a b hb.symm hc.symm
end
end Arche.Lessons.Astra.ClaimsColouring1.Shared
