import Arche.Lessons.Next.N1Circle.Lengths

namespace Arche.Lessons.Astra.ClaimsDevRingFactorsCarlitzBlackBeads2.Degrees
open Arche.Lessons.Next.N1Circle

/-- A factorisation exists, and all have the stated length even if
a constant unit is moved outside the product. -/
def HasLength (f : Trig) (n : ℕ) : Prop :=
  deg f = n ∧
  (∃ s : Multiset Trig, (∀ p ∈ s, Irreducible p) ∧ s.prod = f) ∧
  (∀ s : Multiset Trig, (∀ p ∈ s, Irreducible p) → s.prod = f → s.card = n) ∧
  (∀ M ∈ Lengths.Factorisations f, M.card = n)

lemma of_degree {f : Trig} {n : ℕ} (hn : 0 < n) (h : deg f = n) : HasLength f n := by
  have hd : deg f ≠ 0 := by omega
  have hf := Primes.ne_zero_of_deg (q := f) hd
  refine ⟨h,Degree.factor n f hf ((Degree.unit_iff_deg hf).not.mpr hd) h,?_,?_⟩
  · intro s hs he
    exact (Lengths.lengths.1 f (by omega) s hs he).trans h
  · intro M hM
    exact (Lengths.card_factorisation hf hM).trans h

theorem degrees :
    HasLength (sin 2) 2 ∧ HasLength (sin 5) 5 ∧ HasLength (3 + cos 1) 1 ∧
    sin 2 = 2 * sin 1 * cos 1 := by
  refine ⟨of_degree (by decide) ?_,of_degree (by decide) ?_,of_degree (by decide) ?_,
    Degree.sin_two⟩
  · simpa using Lengths.deg_sin (n := 2) (by decide)
  · simpa using Lengths.deg_sin (n := 5) (by decide)
  · have eq : Degree.line 3 1 0 = (3 + cos 1 : Trig) := by
      rw [Degree.line,one_smul,zero_smul,add_zero,map_ofNat]
    rw [← eq]
    exact
      Degree.deg_line (α := 3) (β := 1) (γ := 0) (by simp)

end Arche.Lessons.Astra.ClaimsDevRingFactorsCarlitzBlackBeads2.Degrees
