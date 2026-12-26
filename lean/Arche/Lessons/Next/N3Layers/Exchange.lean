import Arche.Lessons.MissingAlgebra.Descent.Derivations

/-!
# Exchange of generators over `p`-th powers
-/

open Module Polynomial IntermediateField

namespace Arche.Lessons.Next.N3Layers.Exchange

open Arche.Lessons.MissingAlgebra.Descent.Derivations

variable {M L : Type*} [Field M] [Field L] [Algebra M L] {p : ℕ} [hp : Fact p.Prime] [CharP L p]

/-- Step 1, for any field `M₁ ⊇ L^p`: an element outside has the degree `p`. The minimal polynomial
is `(X - x)^j`, and its coefficient at `X^{j-1}` excludes `j < p`. -/
theorem step1 (h : Powers M L p) {x : L} (hx : x ∉ Set.range (algebraMap M L)) :
    finrank M M⟮x⟯ = p := by
  obtain ⟨m, hm⟩ := h x
  have hint : IsIntegral M x := ⟨_, monic_X_pow_sub_C m hp.out.ne_zero, by simp [hm]⟩
  rw [adjoin.finrank hint, minimal hm hx, natDegree_X_pow_sub_C]

/-- Step 2, for `T = ∅`: `M₁(y)` lies between `M₁` and `M₁(x)`, which has a prime degree. -/
theorem step2 (h : Powers M L p) {x y : L} (hy : y ∈ M⟮x⟯) (hn : y ∉ Set.range (algebraMap M L)) :
    x ∈ M⟮y⟯ := by
  -- `x` does not lie in `M₁`, since otherwise `y` would
  have hx : x ∉ Set.range (algebraMap M L) := fun hx => hn (by
    have : M⟮x⟯ = ⊥ := adjoin_simple_eq_bot_iff.2 (mem_bot.2 hx)
    exact mem_bot.1 (this ▸ hy))
  have hd := step1 h hx
  have hle : M⟮y⟯ ≤ M⟮x⟯ := adjoin_simple_le_iff.2 hy
  have : FiniteDimensional M M⟮x⟯ := finite_of_finrank_pos (hd ▸ hp.out.pos)
  have hdvd : finrank M M⟮y⟯ ∣ p := hd ▸ finrank_dvd_of_le_right hle
  rcases (Nat.dvd_prime hp.out).1 hdvd with h1 | h1
  · exact (hn (mem_bot.1 (finrank_adjoin_simple_eq_one_iff.1 h1))).elim
  · rw [eq_of_le_of_finrank_eq hle (h1.trans hd.symm)]
    exact mem_adjoin_simple_self M x

/-- `fld.layers.exchange.proof`. Let `L` have characteristic `p`, let `M` be a subfield that contains
all `x^p`, and `T ⊆ L`. If `y ∈ M(T ∪ {x})` and `y ∉ M(T)`, then `x ∈ M(T ∪ {y})`. -/
theorem exchange {L : Type*} [Field L] (p : ℕ) [Fact p.Prime] [CharP L p] (M : Subfield L)
    (hM : ∀ x : L, x ^ p ∈ M) (T : Set L) (x y : L) (hy : y ∈ adjoin M (T ∪ {x}))
    (hn : y ∉ adjoin M T) : x ∈ adjoin M (T ∪ {y}) := by
  have h : Powers M L p := fun x => ⟨⟨_, hM x⟩, rfl⟩
  rw [← adjoin_adjoin_left, mem_restrictScalars] at hy ⊢
  refine step2 (h.up (adjoin M T)) hy ?_
  rintro ⟨m, rfl⟩
  exact hn m.2

end Arche.Lessons.Next.N3Layers.Exchange
