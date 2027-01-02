import Arche.Lessons.SymmetricLeading
import Mathlib.Data.Finsupp.Interval
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.Tactic

/-! The fundamental theorem on symmetric polynomials, by removing the leading term again and
again. -/

namespace Arche.Lessons.Next.N3Equation.Symmetric

open MvPolynomial Arche.SymmetricLeading
universe u
variable {n : ℕ} {R : Type u} [CommRing R]

/-- The elementary symmetric polynomials of the cited lessons are those of Mathlib. -/
lemma elementary_eq (k : ℕ) : elementary R n k = esymm (Fin n) R k := rfl

/-- `a` is the leading exponent of `p` in the lexicographic order. -/
def Leading (p : MvPolynomial (Fin n) R) (a : Fin n →₀ ℕ) : Prop :=
  p.coeff a ≠ 0 ∧ ∀ b, p.coeff b ≠ 0 → b = a ∨ Before b a

/-- The exponents that precede `a` and have all entries at most `N`: a finite set. -/
noncomputable def below (N : ℕ) (a : Fin n →₀ ℕ) : Finset (Fin n →₀ ℕ) := by
  classical
  exact (Finset.Icc 0 (Finsupp.equivFunOnFinite.symm fun _ => N)).filter (Before · a)

lemma mem_below {N : ℕ} {a b : Fin n →₀ ℕ} : b ∈ below N a ↔ (∀ i, b i ≤ N) ∧ Before b a := by
  classical
  simp [below, Finsupp.le_def]

/-- A polynomial in `s₁, …, sₙ`. -/
def Expressed (p : MvPolynomial (Fin n) R) : Prop :=
  ∃ P : MvPolynomial (Fin n) R, substitute R P = p

/-- What is subtracted in one step is a polynomial in `s₁, …, sₙ`. -/
lemma expressed_term (c : R) (e : Fin n →₀ ℕ) : Expressed (C c * monomialIn R e) :=
  ⟨C c * ∏ k, X k ^ e k, by simp [substitute, monomialIn, algebraMap_eq]⟩

/-- The leading exponent `b` of a symmetric polynomial that precedes `a` has entries at most `N`,
if the entries of `a` are at most `N`: `bᵢ ≤ b₁ ≤ a₁`. -/
lemma entries_le {q : MvPolynomial (Fin n) R} (hq : Symmetric q) {a b : Fin n →₀ ℕ}
    (hb : Leading q b) (ba : Before b a) {N : ℕ} (hN : ∀ i, a i ≤ N) (i : Fin n) : b i ≤ N := by
  obtain _ | m := n
  · exact i.elim0
  have first : b 0 ≤ a 0 := by
    obtain ⟨j, hj, lt⟩ := ba
    rcases eq_or_ne j 0 with rfl | h
    · exact lt.le
    · exact (hj 0 (Fin.pos_of_ne_zero h)).le
  have dec : b i ≤ b 0 := by
    rcases eq_or_ne i 0 with rfl | h
    · exact le_rfl
    · exact symmetric_decreasing q hq b hb.1 hb.2 0 i (Fin.pos_of_ne_zero h)
  exact (dec.trans first).trans (hN 0)

/-- Step 1. Repeat the cancellation. The leading exponents that can still come form a finite set,
which gets smaller in each step. -/
lemma existence_aux (N : ℕ) (m : ℕ) : ∀ (p : MvPolynomial (Fin n) R) (a : Fin n →₀ ℕ),
    Symmetric p → Leading p a → (∀ i, a i ≤ N) → (below N a).card ≤ m → Expressed p := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro p a hp ha hN hm
  obtain ⟨-, -, hq, -, smaller⟩ := cancel_one_term p hp a ha.1 ha.2
  set q := p - C (p.coeff a) * monomialIn R (steps a) with hqdef
  have sum : p = q + C (p.coeff a) * monomialIn R (steps a) := by rw [hqdef]; ring
  -- `q` is a polynomial in the elementary symmetric ones
  have key : Expressed q := by
    by_cases h0 : q = 0
    · exact ⟨0, by rw [h0]; simp [substitute]⟩
    obtain ⟨b, hb, -⟩ := (leading_exists R).1 q h0
    have ba : Before b a := smaller b hb.1
    have hbN := entries_le hq hb ba hN
    have less : (below N b).card < (below N a).card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset fun c hc => mem_below.mpr
        ⟨(mem_below.mp hc).1, lex_total.2.1 _ _ _ (mem_below.mp hc).2 ba⟩]
      exact ⟨b, mem_below.mpr ⟨hbN, ba⟩, fun h => lex_total.1 b (mem_below.mp h).2⟩
    exact ih _ (less.trans_le hm) q b hq hb hbN le_rfl
  obtain ⟨Q, hQ⟩ := key
  obtain ⟨T, hT⟩ := expressed_term (p.coeff a) (steps a)
  exact ⟨Q + T, by rw [sum, ← hQ, ← hT]; simp [substitute]⟩

lemma existence (p : MvPolynomial (Fin n) R) (hp : Symmetric p) : Expressed p := by
  by_cases h0 : p = 0
  · exact ⟨0, by rw [h0]; simp [substitute]⟩
  obtain ⟨a, ha, -⟩ := (leading_exists R).1 p h0
  exact existence_aux (∑ i, a i) _ p a hp ha
    (fun i => Finset.single_le_sum (f := fun i => a i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)) le_rfl

/-- Step 2. Different polynomials have different values at `s₁, …, sₙ`. -/
lemma uniqueness (P P' : MvPolynomial (Fin n) R) (h : substitute R P = substitute R P') :
    P = P' := by
  by_contra ne
  obtain ⟨m, -, -, -, -, -, nz⟩ := (largest_marked_term R n).1 (P - P') (sub_ne_zero.mpr ne)
  exact nz (by rw [substitute, map_sub]; exact sub_eq_zero.mpr h)

/-- Certifies `fld.equation.symmetric.proof`. Every symmetric polynomial `p` is `P(s₁, …, sₙ)` for
exactly one `P`. The second part is the example of the statement. -/
theorem main (R : Type u) [CommRing R] (n : ℕ) :
    (∀ p : MvPolynomial (Fin n) R, p.IsSymmetric →
      ∃! P : MvPolynomial (Fin n) R, p = aeval (fun k : Fin n => esymm (Fin n) R (k + 1)) P) ∧
    ∑ i : Fin n, (X i : MvPolynomial (Fin n) R) ^ 2 =
      esymm (Fin n) R 1 ^ 2 - 2 * esymm (Fin n) R 2 := by
  constructor
  · intro p hp
    obtain ⟨P, hP⟩ := existence p hp
    exact ⟨P, hP.symm, fun P' h' => uniqueness P' P (h'.symm.trans hP.symm)⟩
  · have h := mul_esymm_eq_sum (Fin n) R 2
    have a : (Finset.antidiagonal 2).filter (fun a : ℕ × ℕ => a.1 < 2) = {(0, 2), (1, 1)} := by
      decide
    rw [a, Finset.sum_pair (by decide)] at h
    simp only [esymm_zero, psum, esymm_one, pow_one] at h ⊢
    push_cast at h
    linear_combination h

end Arche.Lessons.Next.N3Equation.Symmetric
