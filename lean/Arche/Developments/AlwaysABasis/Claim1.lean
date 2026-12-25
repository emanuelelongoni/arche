import Mathlib.LinearAlgebra.Dimension.ErdosKaplansky

set_option autoImplicit false

namespace Arche.Developments.AlwaysABasis.Claim1

open Module Submodule Cardinal

/-!
Certificate for the claim `m1` of `dev.lin.bases.existence.always-a-basis`, stated in the opening
and its margin. The space of all sequences in the field `K` is `ℕ → K`.
-/

/-- The claim `m1`. A countable index set is a finite one or one that can be listed by the natural
numbers. -/
theorem certificate.{u, w} (K : Type u) [Field K] :
    -- no countable family spans the space of all sequences
    (∀ (ι : Type w) [Countable ι] (v : ι → ℕ → K), span K (Set.range v) ≠ ⊤) ∧
    -- no countable family is a basis of it
    (∀ (ι : Type w) [Countable ι], IsEmpty (Basis ι K (ℕ → K))) ∧
    -- in particular: no infinite list and no finite list spans it
    (∀ v : ℕ → ℕ → K, span K (Set.range v) ≠ ⊤) ∧
    (∀ (n : ℕ) (v : Fin n → ℕ → K), span K (Set.range v) ≠ ⊤) := by
  have key : ∀ s : Set (ℕ → K), s.Countable → span K s ≠ ⊤ := by
    intro s hs h
    have h1 : Module.rank K (ℕ → K) ≤ #s := by
      rw [← rank_top K (ℕ → K), ← h]
      exact rank_span_le s
    rw [rank_fun_infinite] at h1
    have h2 : #(ℕ → K) ≤ ℵ₀ := h1.trans hs.le_aleph0
    have : Countable (ℕ → K) := mk_le_aleph0_iff.1 h2
    -- the sequences of zeros and ones correspond to the sets of natural numbers
    have hinj : Function.Injective fun (t : Set ℕ) => t.indicator (1 : ℕ → K) :=
      fun t t' ht => Set.indicator_one_inj K ht
    have : Countable (Set ℕ) := hinj.countable
    obtain ⟨g, hg⟩ := exists_surjective_nat (Set ℕ)
    exact Function.cantor_surjective g hg
  exact ⟨fun ι _ v => key _ (Set.countable_range v),
    fun ι _ => ⟨fun b => key _ (Set.countable_range b) b.span_eq⟩,
    fun v => key _ (Set.countable_range v), fun n v => key _ (Set.countable_range v)⟩

end Arche.Developments.AlwaysABasis.Claim1
