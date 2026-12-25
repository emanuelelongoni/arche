import Mathlib.GroupTheory.SpecificGroups.Cyclic

set_option autoImplicit false

namespace Arche.Developments.NoPreferredRoot.Claim7

/-!
Certificate for the claim `m7` of `dev.fld.embeddings.splitting-unique.no-preferred-root`, stated
in the problem "The same count for groups". `Subgroup.zpowers g` is the subgroup of the powers of
`g`, so `g` generates the group if this is `⊤`.
-/

open Subgroup

/-- The claim `m7`, for cyclic groups `C` and `D` of finite order `n`. -/
theorem certificate (C D : Type*) [Group C] [Group D] [IsCyclic C] [IsCyclic D]
    [Finite C] [Finite D] (n : ℕ) (hC : Nat.card C = n) (hD : Nat.card D = n) :
    -- `τ ↦ τ(g)` is a bijection from the isomorphisms to the generators of `D`
    (∀ g : C, zpowers g = ⊤ →
      Set.BijOn (fun τ : C ≃* D => τ g) Set.univ {h : D | zpowers h = ⊤}) ∧
    -- a power `h ^ k` of a generator is a generator exactly if `k` and `n` have no common factor
    (∀ h : D, zpowers h = ⊤ → ∀ k : ℕ, zpowers (h ^ k) = ⊤ ↔ Nat.Coprime k n) ∧
    -- for `n = 8` there are four isomorphisms
    (n = 8 → Nat.card (C ≃* D) = 4) ∧
    -- and there is exactly one if and only if `n = 1` or `n = 2`
    ((∃! _ : C ≃* D, True) ↔ n = 1 ∨ n = 2) := by
  have generator (h : D) : zpowers h = ⊤ ↔ orderOf h = n := by
    rw [← hD, ← Nat.card_zpowers]
    exact ⟨fun e => by rw [e, Subgroup.card_top], Subgroup.eq_top_of_card_eq _⟩
  have bij (g : C) (hg : zpowers g = ⊤) :
      Set.BijOn (fun τ : C ≃* D => τ g) Set.univ {h : D | zpowers h = ⊤} := by
    have hg' : ∀ x, x ∈ zpowers g := (eq_top_iff' _).mp hg
    have og : orderOf g = n := hC ▸ orderOf_eq_card_of_zpowers_eq_top hg
    refine ⟨fun τ _ => ?_, fun τ _ ρ _ h => (MulEquiv.eq_iff_eq_on_generator hg' τ ρ).mpr h,
      fun h hh => ?_⟩
    · exact (generator _).mpr ((MulEquiv.orderOf_eq τ g).trans og)
    · exact ⟨mulEquivOfOrderOfEq hg' ((eq_top_iff' _).mp hh) (og.trans ((generator h).mp hh).symm),
        Set.mem_univ _, mulEquivOfOrderOfEq_apply_gen ..⟩
  -- so the number of the isomorphisms is Euler's `φ(n)`
  have count : Nat.card (C ≃* D) = n.totient := by
    classical
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := C)
    have := Fintype.ofFinite D
    have card : Fintype.card D = n := by rw [← Nat.card_eq_fintype_card, hD]
    rw [← IsCyclic.card_orderOf_eq_totient (α := D) (d := n) (by rw [card]),
      ← Set.ncard_univ, Set.ncard_congr' (bij g ((eq_top_iff' _).mpr hg)).equiv,
      ← Set.ncard_coe_finset]
    congr 1
    ext h
    simp [generator]
  refine ⟨bij, fun h hh k => ?_, ?_, ?_⟩
  · have oh := (generator h).mp hh
    have pos : 0 < n := hD ▸ Nat.card_pos
    rw [generator, orderOf_pow, oh, Nat.div_eq_self, Nat.coprime_comm]
    simp [pos.ne', Nat.Coprime]
  · rintro rfl
    rw [count]
    decide
  · rw [← Nat.totient_eq_one_iff, ← count, Nat.card_eq_one_iff_unique]
    constructor
    · rintro ⟨τ, -, h⟩
      exact ⟨⟨fun a b => (h a trivial).trans (h b trivial).symm⟩, ⟨τ⟩⟩
    · rintro ⟨h, ⟨τ⟩⟩
      exact ⟨τ, trivial, fun ρ _ => Subsingleton.elim _ _⟩

end Arche.Developments.NoPreferredRoot.Claim7
