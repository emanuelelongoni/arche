import Mathlib.Tactic.TypeStar

/-! A changed diagonal that is a row up to a relation. -/

namespace Arche.Lessons.Next.N8Self.Scheme

/-- logic.self.scheme-up-to.proof. The relation `rel` is arbitrary. The second part is the
sentence "So if no `k` satisfies `k ∼ j k`, no row is related to the changed diagonal". -/
theorem scheme_up_to {T K : Type*} (r : T → T → K) (j : K → K) (rel : K → K → Prop) :
    (∀ t₀, (∀ t, rel (r t₀ t) (j (r t t))) → rel (r t₀ t₀) (j (r t₀ t₀))) ∧
    ((¬ ∃ k, rel k (j k)) → ¬ ∃ t₀, ∀ t, rel (r t₀ t) (j (r t t))) := by
  -- Step 1: the assumption holds for all `t`, so also for `t = t₀`.
  have step1 : ∀ t₀, (∀ t, rel (r t₀ t) (j (r t t))) → rel (r t₀ t₀) (j (r t₀ t₀)) :=
    fun t₀ h => h t₀
  exact ⟨step1, fun none ⟨t₀, h⟩ => none ⟨_, step1 t₀ h⟩⟩

end Arche.Lessons.Next.N8Self.Scheme
