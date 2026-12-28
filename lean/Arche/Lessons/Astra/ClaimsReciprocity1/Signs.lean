import Arche.Lessons.Reciprocity.LeastNonresidue

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsReciprocity1.Signs
noncomputable section

variable (p : ℕ) [Fact p.Prime]

lemma nonsquare (hp : Odd p) : ∃ u : (ZMod p)ˣ, ¬ IsSquare (u.val) := by
  obtain ⟨x,hx⟩ := FiniteField.exists_nonsquare (F := ZMod p)
    (by rw [ringChar.eq (ZMod p) p]; rw [Nat.odd_iff] at hp; omega)
  exact ⟨Units.mk0 x (by rintro rfl; exact hx (by simp)),hx⟩

theorem long_run (hp : Odd p) :
    ∃ n : ℕ, IsLeast {k : ℕ | 0 < k ∧ ¬ IsSquare (k : ZMod p)} n ∧
      (n : ℝ) < 1 + Real.sqrt p := by
  classical
  obtain ⟨u,hu⟩ := nonsquare p hp
  have ex : ∃ k : ℕ, 0 < k ∧ ¬ IsSquare (k : ZMod p) :=
    ⟨u.val.val,ZMod.val_pos.mpr u.ne_zero,by simpa using hu⟩
  have m : IsLeast {k : ℕ | 0 < k ∧ ¬ IsSquare (k : ZMod p)} (Nat.find ex) :=
    ⟨Nat.find_spec ex,fun _ h => Nat.find_min' ex h⟩
  refine ⟨_,m,Arche.Lessons.Reciprocity.LeastNonresidue.least hp ?_⟩
  simpa only [legendreSym.eq_neg_one_iff'] using m

def Sign (s : (ZMod p)ˣ → ℤ) :=
  (∀ a, s a = 1 ∨ s a = -1) ∧ (∀ a b, s (a*b) = s a*s b) ∧ ∃ a b, s a ≠ s b

theorem one_sign (hp : Odd p) :
    (∃! s : (ZMod p)ˣ → ℤ, Sign p s) ∧
    ∀ s, Sign p s → ∀ a : (ZMod p)ˣ, s a = 1 ↔ IsSquare a.val := by
  let χ (a : (ZMod p)ˣ) := quadraticChar (ZMod p) a.val
  have yes (a) : χ a = 1 ↔ IsSquare a.val := quadraticChar_one_iff_isSquare a.ne_zero
  have no (a) : χ a = -1 ↔ ¬ IsSquare a.val := quadraticChar_neg_one_iff_not_isSquare
  obtain ⟨u,hu⟩ := nonsquare p hp
  have good : Sign p χ := by
    refine ⟨fun a => quadraticChar_dichotomy a.ne_zero,fun a b => map_mul _ _ _,1,u,?_⟩
    rw [(yes 1).mpr (by simp),(no u).mpr hu]
    decide
  have uniq (s) (hs : Sign p s) : s = χ := by
    obtain ⟨range,mul,ne⟩ := hs
    have pos (a : (ZMod p)ˣ) (ha : IsSquare a.val) : s a = 1 := by
      obtain ⟨x,hx⟩ := ha
      let v := Units.mk0 x (by rintro rfl; simp [a.ne_zero] at hx)
      rw [show a = v*v from Units.ext hx,mul]
      rcases range v with h|h <;> rw [h] <;> norm_num
    obtain ⟨b,hb⟩ : ∃ b, s b = -1 := by
      by_contra! h
      obtain ⟨a,b,d⟩ := ne
      exact d (((range a).resolve_right (h a)).trans ((range b).resolve_right (h b)).symm)
    have neg : χ b = -1 := (no b).mpr (fun H => by have := pos b H; omega)
    funext a
    by_cases h : IsSquare a.val
    · exact (pos a h).trans ((yes a).mpr h).symm
    have e := pos (a*b) ((yes _).mp (by rw [good.2.1,neg,(no a).mpr h];norm_num))
    rw [mul,hb] at e
    rw [(no a).mpr h]
    linarith
  exact ⟨⟨χ,good,uniq⟩,fun s hs a => by rw [uniq s hs];exact yes a⟩

end
end Arche.Lessons.Astra.ClaimsReciprocity1.Signs
