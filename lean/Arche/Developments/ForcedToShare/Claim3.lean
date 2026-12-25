import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option autoImplicit false

namespace Arche.Developments.ForcedToShare.Claim3

open Module Submodule

/-!
Certificate for the claim `m3` of `dev.lin.dimension.meeting.forced-to-share`, stated in the section
"What is left without W". A complement `C` of `W` satisfies `W ⊔ C = ⊤` and `W ⊓ C = ⊥`.
-/

/-- The claim `m3`. -/
theorem certificate (K : Type*) [Field K] :
    -- every complement has the dimension `dim V - dim W`, and so has the quotient
    (∀ (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V] (W C : Submodule K V),
      W ⊔ C = ⊤ → W ⊓ C = ⊥ →
      finrank K W ≤ finrank K V ∧ finrank K C = finrank K V - finrank K W ∧
        finrank K (V ⧸ W) = finrank K V - finrank K W) ∧
    -- in `K^2` the line of all `(x, 0)` has two different complements
    (∃ W C D : Submodule K (Fin 2 → K), W = span K {![1, 0]} ∧ C = span K {![0, 1]} ∧
      D = span K {![1, 1]} ∧ W ⊔ C = ⊤ ∧ W ⊓ C = ⊥ ∧ W ⊔ D = ⊤ ∧ W ⊓ D = ⊥ ∧ C ≠ D) := by
  refine ⟨?_, _, _, _, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro V _ _ _ W C hs hi
    have h := finrank_sup_add_finrank_inf_eq W C
    rw [hs, hi, finrank_top, finrank_bot] at h
    have hq := W.finrank_quotient_add_finrank
    omega
  · rw [eq_top_iff]
    intro v _
    refine mem_sup.2 ⟨v 0 • ![1, 0], smul_mem _ _ (mem_span_singleton_self _),
      v 1 • ![0, 1], smul_mem _ _ (mem_span_singleton_self _), ?_⟩
    ext i; fin_cases i <;> simp
  · rw [eq_bot_iff]
    rintro v ⟨h1, h2⟩
    obtain ⟨a, rfl⟩ := mem_span_singleton.1 h1
    obtain ⟨b, hb⟩ := mem_span_singleton.1 h2
    have := congrFun hb 0
    simp at this
    simp [← this]
  · rw [eq_top_iff]
    intro v _
    refine mem_sup.2 ⟨(v 0 - v 1) • ![1, 0], smul_mem _ _ (mem_span_singleton_self _),
      v 1 • ![1, 1], smul_mem _ _ (mem_span_singleton_self _), ?_⟩
    ext i; fin_cases i <;> simp
  · rw [eq_bot_iff]
    rintro v ⟨h1, h2⟩
    obtain ⟨a, rfl⟩ := mem_span_singleton.1 h1
    obtain ⟨b, hb⟩ := mem_span_singleton.1 h2
    have h0 := congrFun hb 0
    have h1 := congrFun hb 1
    simp at h0 h1
    simp [← h0, h1]
  · intro h
    have hm : (![0, 1] : Fin 2 → K) ∈ span K {![1, 1]} := h ▸ mem_span_singleton_self _
    obtain ⟨b, hb⟩ := mem_span_singleton.1 hm
    have h0 := congrFun hb 0
    have h1 := congrFun hb 1
    simp at h0 h1
    exact zero_ne_one (h0.symm.trans h1)

end Arche.Developments.ForcedToShare.Claim3
