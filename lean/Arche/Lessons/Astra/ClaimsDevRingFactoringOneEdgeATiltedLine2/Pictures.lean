import Arche.Lessons.Next.N1Factoring.OneEdge

open Filter Topology Set
namespace Arche.Lessons.Astra.ClaimsDevRingFactoringOneEdgeATiltedLine2.Pictures

open Polynomial

/-- Single-edge test for the monic examples, with the line inequality multiplied by n. -/
def Picture (p : ℕ) (f : ℚ[X]) : Prop :=
  let n := f.natDegree
  let m := padicValRat p (f.coeff 0)
  f.Monic ∧ 0 < n ∧ f.coeff 0 ≠ 0 ∧ Int.gcd m n = 1 ∧
    ∀ i ≤ n, f.coeff i ≠ 0 → m * ((n:ℤ) - i) ≤ padicValRat p (f.coeff i) * n

private lemma bin (p n : ℕ) [Fact p.Prime] (hn : 0 < n) (a : ℚ) (ha : a ≠ 0) :
    Picture p (X^n + C a) ↔ Int.gcd (padicValRat p a) n = 1 := by
  have hc : (X^n + C a).coeff 0 = a := by simp [coeff_X_pow,hn.ne]
  simp only [Picture, natDegree_X_pow_add_C, hc]
  refine ⟨fun h => h.2.2.2.1, fun h => ⟨monic_X_pow_add_C _ hn.ne', hn, ha, h, ?_⟩⟩
  intro i hi hne
  by_cases h0 : i = 0
  · subst i; rw [hc]; simp
  by_cases he : n = i
  · subst i; simp [coeff_X_pow, coeff_C, hn.ne']
  simp [coeff_X_pow,coeff_C,h0,Ne.symm he] at hne

private lemma two : padicValRat 2 (2 : ℚ) = 1 := by
  simpa using padicValRat.self (p := 2) (by decide)
private lemma four : padicValRat 2 (4 : ℚ) = 2 := by
  rw [show (4:ℚ) = 2^2 by norm_num,padicValRat.pow,two]; norm_num
private lemma eight : padicValRat 2 (8 : ℚ) = 3 := by
  rw [show (8:ℚ) = 2^3 by norm_num,padicValRat.pow,two]; norm_num

theorem proved :
    Picture 2 (X^3 + C 4) ∧ ¬ Picture 2 (X^6 + C 8) ∧ Picture 2 (X^5 + C 8) ∧
    ¬ Picture 2 (X^3 + C 2*X + C 4) ∧ Picture 2 (X^3 + C 4*X + C 4) ∧
    ¬ Picture 2 (X^4 + C 6*X^2 + C 4) := by
  have h2 : (X^3 + C 2*X + C 4 : ℚ[X]).natDegree = 3 := by compute_degree!
  have h4 : (X^3 + C 4*X + C 4 : ℚ[X]).natDegree = 3 := by compute_degree!
  have h6 : (X^4 + C 6*X^2 + C 4 : ℚ[X]).natDegree = 4 := by compute_degree!
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [bin _ _ (by decide) _ (by norm_num), four]; decide
  · rw [bin _ _ (by decide) _ (by norm_num), eight]; decide
  · rw [bin _ _ (by decide) _ (by norm_num), eight]; decide
  · intro h
    have hh := h.2.2.2.2 1 (by omega) (by norm_num [coeff_X_pow])
    norm_num [h2,coeff_X_pow,two,four] at hh
  · simp only [Picture,h4]
    refine ⟨by monicity!, by decide, by norm_num [coeff_X_pow], ?_, ?_⟩
    · norm_num [coeff_X_pow, four]
    intro i hi
    interval_cases i <;> norm_num [coeff_X_pow, coeff_C, four]
  · intro h
    have hh := h.2.2.2.1
    norm_num [h6, coeff_X_pow, four] at hh

private lemma other {p q : ℕ} [hp : Fact p.Prime] (hq : q.Prime) (hne : p ≠ q) :
    padicValRat p (q : ℚ) = 0 := by
  rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd
    (mt (Nat.prime_dvd_prime_iff_eq hp.out hq).mp hne),Nat.cast_zero]

private lemma h72 (p : ℕ) [Fact p.Prime] :
    padicValRat p 72 = if p = 2 then 3 else if p = 3 then 2 else 0 := by
  rw [show (72:ℚ) = 2^3 * 3^2 by norm_num, padicValRat.mul (by norm_num) (by norm_num),
    padicValRat.pow,padicValRat.pow]
  split_ifs with h h'
  · subst p
    have := other Nat.prime_three (by decide : 2 ≠ 3)
    norm_num [two] at this ⊢
    rw [this]
  · subst p
    have ht := other Nat.prime_two (by decide : 3 ≠ 2)
    have hs := padicValRat.self (p := 3) (by decide)
    norm_num at ht hs
    norm_num [ht,hs]
  · have ht := other Nat.prime_two h
    have hs := other Nat.prime_three h'
    norm_num at ht hs
    norm_num [ht,hs]

def SomePrime (f : ℚ[X]) := ∃ p : ℕ, p.Prime ∧ Picture p f

theorem find :
    SomePrime (X^4 - C 12) ∧ ¬ SomePrime (X^4 + C 36) ∧
    SomePrime (X^5 + C 72) ∧ ¬ SomePrime (X^6 + C 72) ∧
    ¬ SomePrime (X^3 + X + 1) := by
  refine ⟨⟨3,Nat.prime_three,?_⟩, ?_, ⟨2,Nat.prime_two,?_⟩, ?_, ?_⟩
  · rw [sub_eq_add_neg, ← map_neg, bin _ _ (by decide) _ (by norm_num), padicValRat.neg,
      show (12:ℚ) = 2^2 * 3 by norm_num, padicValRat.mul (by norm_num) (by norm_num),
      padicValRat.pow]
    have ht := other Nat.prime_two (by decide : 3 ≠ 2)
    have hs := padicValRat.self (p := 3) (by decide)
    norm_num at ht hs
    norm_num [ht,hs]
  · rintro ⟨p,hp,h⟩
    have : Fact p.Prime := ⟨hp⟩
    rw [bin _ _ (by decide) _ (by norm_num),show (36:ℚ) = 6^2 by norm_num,padicValRat.pow] at h
    have hd : (2 : ℤ) ∣ (Int.gcd ((2:ℕ) * padicValRat p 6) (4:ℕ) : ℤ) :=
      Int.dvd_coe_gcd (by norm_num) (by norm_num)
    rw [h] at hd
    norm_num at hd
  · rw [bin _ _ (by decide) _ (by norm_num), h72]; decide
  · rintro ⟨p,hp,h⟩
    have : Fact p.Prime := ⟨hp⟩
    rw [bin _ _ (by decide) _ (by norm_num),h72] at h
    split_ifs at h <;> norm_num at h
  · rintro ⟨p,hp,h⟩
    have : Fact p.Prime := ⟨hp⟩
    have hd : (X^3 + X + 1 : ℚ[X]).natDegree = 3 := by compute_degree!
    have hh := h.2.2.2.1
    norm_num [hd, coeff_X_pow] at hh

theorem degrees (k : ℕ) (hk : k ≤ 6) :
    (X^6 + C 16 : ℚ[X]).natDegree = 6 ∧ (X^6 + C 16 : ℚ[X]).coeff 0 = 16 ∧
    padicValRat 2 ((X^6 + C 16 : ℚ[X]).coeff 6) = 0 ∧
    (padicValRat 2 (16 : ℚ) = 4) ∧
    ((∃ h : ℤ, 4 * (6 - (k:ℤ)) = 6 * h) ↔ k = 0 ∨ k = 3 ∨ k = 6) := by
  refine ⟨natDegree_X_pow_add_C, by norm_num, by norm_num [coeff_X_pow,coeff_C], ?_, ?_⟩
  · rw [show (16:ℚ) = 2^4 by norm_num, padicValRat.pow,two]; norm_num
  · constructor
    · rintro ⟨h,hh⟩; omega
    · rintro (rfl | rfl | rfl)
      · exact ⟨4, by norm_num⟩
      · exact ⟨2, by norm_num⟩
      · exact ⟨0, by norm_num⟩

end Arche.Lessons.Astra.ClaimsDevRingFactoringOneEdgeATiltedLine2.Pictures
