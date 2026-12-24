import Mathlib

namespace Arche.Lessons.GroebnerBases.Elimination

open MvPolynomial MonomialOrder
variable {n : ℕ} {K : Type*} [Field K]
abbrev P (n : ℕ) (K : Type*) [Field K] := MvPolynomial (Fin n) K
abbrev E (n : ℕ) := Fin n →₀ ℕ

def free (k : ℕ) (a : E n) := ∀ i : Fin n, i.val < k → a i = 0

def retained (k : ℕ) (g : P n K) := ∀ a ∈ g.support, free k a

-- The intersection is represented inside the ambient polynomial ring.
def basisFor (S G : Set (P n K)) :=
  G.Finite ∧ (∀ g ∈ G, g ∈ S ∧ g ≠ 0) ∧
  ∀ f ∈ S, f ≠ 0 → ∃ g ∈ G, lex.degree g ≤ lex.degree f

private lemma firstDifference {a b : E n} {k : ℕ}
    (h : lex.toSyn a ≤ lex.toSyn b) (hb : free k b) : free k a := by
  rcases h.eq_or_lt with he | hl
  · rwa [lex.toSyn.injective he]
  obtain ⟨i,hi,hi'⟩ := Finsupp.Lex.lt_iff.mp (lex_lt_iff.mp hl)
  change a i < b i at hi'
  have hk : k ≤ i.val := by
    by_contra! hki
    rw [hb i hki] at hi'
    exact Nat.not_lt_zero _ hi'
  intro j hj
  exact (hi j (show j.val < i.val from hj.trans_le hk)).trans (hb j hj)

private lemma allTerms {g : P n K} {k : ℕ}
    (h : free k (lex.degree g)) : retained k g :=
  fun _ ha => firstDifference (le_degree ha) h

/-- ring.groebner.elimination.proof -/
theorem certify (I : Ideal (P n K)) (G : Set (P n K))
    (hG : basisFor I G) (k : ℕ) (_hk : k ≤ n) :
    basisFor (↑I ∩ {f | retained k f}) (G ∩ {g | retained k g}) := by
  refine ⟨hG.1.inter_of_left _, fun g hg =>
    ⟨⟨(hG.2.1 g hg.1).1,hg.2⟩,(hG.2.1 g hg.1).2⟩, ?_⟩
  intro f hf hn
  obtain ⟨g,hg,hd⟩ := hG.2.2 f hf.1 hn
  have hf' : free k (lex.degree f) := hf.2 _ (degree_mem_support hn)
  have hg' : free k (lex.degree g) := by
    intro i hi
    exact Nat.eq_zero_of_le_zero ((hd i).trans_eq (hf' i hi))
  exact ⟨g,⟨hg, allTerms hg'⟩,hd⟩

end Arche.Lessons.GroebnerBases.Elimination
