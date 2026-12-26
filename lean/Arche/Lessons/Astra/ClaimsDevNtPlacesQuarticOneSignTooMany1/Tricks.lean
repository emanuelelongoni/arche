import Arche.Lessons.Padic.LocalGlobal
import Arche.Lessons.Places.Shared

namespace Arche.Lessons.Astra.ClaimsDevNtPlacesQuarticOneSignTooMany1.Tricks

open PadicInt Arche.Lessons.Padic

variable {p q l : ℕ}

private lemma nonzero (hl : l.Prime) (hp : p.Prime) (h : l ≠ p) : (p : ZMod l) ≠ 0 := by
  rwa [Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hl hp]

private lemma localSquares [hl : Fact l.Prime] (hp : p.Prime) (hq : q.Prime)
    (ne : p ≠ q) (a : p % 8 = 1) (_b : q % 4 = 1) (s : IsSquare (q : ZMod p)) :
    IsSquare (p : ℤ_[l]) ∨ IsSquare (q : ℤ_[l]) ∨ IsSquare ((p : ℤ_[l])*q) := by
  by_cases two : l = 2
  · subst l
    left
    have hu : IsUnit (p : ℤ_[2]) := (Squares.unitRed _).mpr (by
      rw [map_natCast]
      exact nonzero Nat.prime_two hp (by omega))
    apply (Squares.two _ hu).mpr
    refine ⟨↑(p / 8), ?_⟩
    have e : (p : ℤ_[2]) = 1 + 8 * ↑(p / 8) := by
      exact_mod_cast (show p = 1 + 8 * (p / 8) by omega)
    rw [e]
    ring
  have liftSq (n : ℕ) (nz : (n : ZMod l) ≠ 0) (sq : IsSquare (n : ZMod l)) :
      IsSquare (n : ℤ_[l]) := by
    apply (Squares.odd two _ ((Squares.unitRed _).mpr (by rwa [map_natCast]))).mpr
    rwa [map_natCast]
  by_cases lp : l = p
  · subst l
    exact Or.inr (Or.inl (liftSq q (nonzero hp hq ne) s))
  have np := nonzero hl.out hp lp
  by_cases lq : l = q
  · subst l
    let _ : Fact p.Prime := ⟨hp⟩
    left
    exact liftSq p np ((ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one
      (p := p) (q := q) (by omega) (by omega)).mp s)
  by_cases sp : IsSquare (p : ZMod l)
  · exact Or.inl (liftSq p np sp)
  have nq := nonzero hl.out hq lq
  by_cases sq : IsSquare (q : ZMod l)
  · exact Or.inr (Or.inl (liftSq q nq sq))
  right; right
  rw [← Nat.cast_mul]
  exact liftSq _ (by rw [Nat.cast_mul]; exact mul_ne_zero np nq)
    (by rw [Nat.cast_mul]; exact Places.Shared.mulNonsquare sp sq)

def HasRoot (K : Type) [Field K] (p q : ℕ) : Prop :=
  ∃ x : K, (x^2-p)*(x^2-q)*(x^2-p*q) = 0

def Conclusion (p q : ℕ) : Prop :=
  HasRoot ℝ p q ∧ (∀ l : ℕ, ∀ [Fact l.Prime], HasRoot ℚ_[l] p q) ∧ ¬ HasRoot ℚ p q

theorem general (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (a : p % 8 = 1) (b : q % 4 = 1) (s : IsSquare (q : ZMod p)) :
    Conclusion p q := by
  refine ⟨⟨Real.sqrt p, by simp [Real.sq_sqrt (Nat.cast_nonneg p)]⟩, ?_, ?_⟩
  · intro l hl
    obtain ⟨x, e⟩ : ∃ x : ℤ_[l], (x^2-p)*(x^2-q)*(x^2-p*q) = 0 := by
      rcases localSquares (l := l) hp hq ne a b s with h|h|h <;>
        obtain ⟨x,hx⟩ := h.exists_sq <;> exact ⟨x, by simp [← hx]⟩
    refine ⟨x, ?_⟩
    simpa only [coe_mul, coe_sub, coe_pow, coe_zero, coe_natCast] using
      congrArg (fun z : ℤ_[l] => (z : ℚ_[l])) e
  · rintro ⟨x, hx⟩
    have one (r : ℕ) (hr : r.Prime) := LocalGlobal.once r r hr dvd_rfl
      (by intro h; rw [sq] at h; exact hr.not_dvd_one ((Nat.mul_dvd_mul_iff_left hr.pos).mp (by simpa using h : r*r ∣ r*1))) x
    have prod := LocalGlobal.once (p*q) p hp (dvd_mul_right _ _)
      (by rw [sq, Nat.mul_dvd_mul_iff_left hp.pos, Nat.prime_dvd_prime_iff_eq hp hq]; exact ne) x
    rw [Nat.cast_mul] at prod
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (one p hp))
      (sub_ne_zero.mpr (one q hq))) (sub_ne_zero.mpr prod) hx

theorem certificate :
    (∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → p % 8 = 1 → q % 4 = 1 →
      IsSquare (q : ZMod p) → Conclusion p q) ∧ Conclusion 17 13 := by
  refine ⟨fun _ _ => general, general (by decide) (by decide) (by decide)
    (by decide) (by decide) ⟨8, by decide⟩⟩

end Arche.Lessons.Astra.ClaimsDevNtPlacesQuarticOneSignTooMany1.Tricks
