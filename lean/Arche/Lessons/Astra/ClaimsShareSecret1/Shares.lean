import Mathlib

open Real MeasureTheory Set Filter Topology Finset
noncomputable section
namespace Arche.Lessons.Astra.ClaimsShareSecret1.Shares

/-- R is the support of the joint distribution. X can be a larger
alphabet than the set of actually used shares. -/
theorem short_share {S A X : Type*} [Fintype S] [Fintype X]
    (R : S → A → X → Prop)
    (possible : ∀ s, ∃ a x, R s a x)
    (privateA : ∀ s a x, R s a x → ∀ t, ∃ y, R t a y)
    (determined : ∀ s t a x, R s a x → R t a x → s = t) :
    Fintype.card S ≤ {x : X | ∃ s a, R s a x}.ncard := by
  classical
  cases isEmpty_or_nonempty S with
  | inl h => simp
  | inr h =>
    obtain ⟨s⟩ := h
    obtain ⟨a,x,hx⟩ := possible s
    choose f hf using privateA s a x hx
    have inj : Function.Injective f := by
      intro u v eq
      exact determined u v a (f v) (eq ▸ hf u) (hf v)
    rw [← Nat.card_eq_fintype_card, ← Set.ncard_range_of_injective inj]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro _ ⟨u,rfl⟩
    exact ⟨u,a,hf u⟩

end Arche.Lessons.Astra.ClaimsShareSecret1.Shares
