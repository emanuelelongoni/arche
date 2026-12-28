import Mathlib

noncomputable section
open Real
namespace Arche.Lessons.Astra.ClaimsBestSolution1.Sand
set_option autoImplicit false

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- Number of roads from a place, counting multiplicity. -/
def degree (roads : P → P → ℕ) (p : P) := ∑ q, roads p q

/-- Balance after the prescribed counts, even if some moves were illegal. -/
def grains (roads : P → P → ℕ) (initial v : P → ℕ) (p : P) : ℤ :=
  (initial p : ℤ) + (∑ q, (v q : ℤ) * roads q p) - v p * (degree roads p : ℤ)

def Step (roads : P → P → ℕ) (initial v w : P → ℕ) : Prop :=
  ∃ p, (degree roads p : ℤ) ≤ grains roads initial v p ∧
    ∀ q, w q = v q + if q = p then 1 else 0

/-- Least action and termination, with a bound on the length of every legal prefix. -/
theorem certificate (roads : P → P → ℕ) (initial u : P → ℕ)
    (quiet : ∀ p, grains roads initial u p < degree roads p) :
    (∀ (v : ℕ → P → ℕ), v 0 = 0 → ∀ n : ℕ,
      (∀ i < n, Step roads initial (v i) (v (i+1))) →
      v n ≤ u ∧ n ≤ ∑ p, u p) ∧
    ¬ ∃ v : ℕ → P → ℕ, v 0 = 0 ∧ ∀ i, Step roads initial (v i) (v (i+1)) := by
  have counts (v : ℕ → P → ℕ) (h0 : v 0 = 0) (n : ℕ)
      (hs : ∀ i < n, Step roads initial (v i) (v (i+1))) :
      v n ≤ u ∧ ∑ p, v n p = n := by
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      obtain ⟨le, tot⟩ := ih (fun i hi => hs i (by omega))
      obtain ⟨p,hp,update⟩ := hs n (by omega)
      have strict : v n p < u p := by
        apply lt_of_le_of_ne (le p)
        intro eq
        apply (quiet p).not_ge
        refine hp.trans ?_
        unfold grains
        rw [eq]
        gcongr with q
        exact le q
      constructor
      · intro q
        rw [update]
        split
        · subst q; exact strict
        · simpa using le q
      · simp_rw [update]
        simp [Finset.sum_add_distrib, tot]
  constructor
  · intro v h0 n hs
    obtain ⟨le,tot⟩ := counts v h0 n hs
    exact ⟨le, tot ▸ Finset.sum_le_sum (s := Finset.univ) (fun p _ => le p)⟩
  · rintro ⟨v,h0,hs⟩
    obtain ⟨le,tot⟩ := counts v h0 ((∑ p, u p) + 1) (fun i _ => hs i)
    have h := Finset.sum_le_sum (s := Finset.univ) (fun p _ => le p)
    rw [tot] at h
    omega

end Arche.Lessons.Astra.ClaimsBestSolution1.Sand
