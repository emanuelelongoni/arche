import Arche.Lessons.Valuations.Dedekind

/-! Sums, intersections and products of ideals, by exponents. -/

namespace Arche.Lessons.Valuations.Lcm
open Dedekind

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

open Classical in
/-- The prime factors of a nonzero ideal, with multiplicity. -/
noncomputable def factors (I : Ideal R) : Multiset (Ideal R) :=
  if h : I ≠ ⊥ then (products_of_dedekind I h).choose else 0

lemma factors_prime (I : Ideal R) : ∀ P ∈ factors I, P.IsPrime := by
  unfold factors
  split_ifs with h
  · exact (products_of_dedekind I h).choose_spec.1
  · simp

lemma factors_prod {I : Ideal R} (h : I ≠ ⊥) : (factors I).prod = I := by
  rw [factors, dite_eq_left h]
  exact (products_of_dedekind I h).choose_spec.2

/-- The factorisation is unique. -/
lemma factors_eq {I : Ideal R} (h : I ≠ ⊥) (s : Multiset (Ideal R)) (hs : ∀ P ∈ s, P.IsPrime)
    (e : s.prod = I) : factors I = s :=
  unique_factors _ _ _ rfl (fun P hP => ⟨factors_prime I P hP, inv_factor
    ((factors_prod h).symm ▸ allInv_of_dedekind I h) hP⟩) hs ((factors_prod h).trans e.symm)

open Classical in
/-- The exponent `v_P(I)` of `P` in the factorisation of `I`. -/
noncomputable def v (P I : Ideal R) : ℕ := (factors I).count P

/-- Ideals with the same exponents are equal. -/
lemma eq_of_v {I J : Ideal R} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) (h : ∀ P, v P I = v P J) : I = J := by
  classical
  rw [← factors_prod hI, ← factors_prod hJ, Multiset.ext.mpr h]

lemma v_mul {I J : Ideal R} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) (P : Ideal R) :
    v P (I * J) = v P I + v P J := by
  classical
  have e := factors_eq (mul_ne_zero hI hJ) (factors I + factors J)
    (fun Q hQ => (Multiset.mem_add.mp hQ).elim (factors_prime I Q) (factors_prime J Q))
    (by rw [Multiset.prod_add, factors_prod hI, factors_prod hJ])
  rw [v, e, Multiset.count_add]; rfl

/-- `I ⊆ J` is equivalent to `v_P(I) ≥ v_P(J)` for all `P`: containing means dividing. -/
lemma le_iff {I J : Ideal R} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) : I ≤ J ↔ ∀ P, v P J ≤ v P I := by
  classical
  constructor
  · intro le P
    obtain ⟨L, rfl⟩ := (allInv_of_dedekind J hJ).divides le
    have hL : L ≠ ⊥ := by rintro rfl; exact hI (Ideal.mul_bot J)
    rw [v_mul hJ hL]; exact Nat.le_add_right _ _
  · intro h
    rw [← factors_prod hI, ← factors_prod hJ]
    exact Ideal.le_of_dvd (Multiset.prod_dvd_prod_of_le (Multiset.le_iff_count.mpr h))

/-- An ideal whose factors are prescribed, among the factors of nonzero ideals. -/
lemma exists_factors (s : Multiset (Ideal R)) (hs : ∀ P ∈ s, P.IsPrime ∧ P ≠ ⊥) :
    ∃ D : Ideal R, D ≠ ⊥ ∧ factors D = s := by
  have h0 : s.prod ≠ ⊥ := Multiset.prod_ne_zero fun h => (hs _ h).2 rfl
  exact ⟨s.prod, h0, factors_eq h0 s (fun P hP => (hs P hP).1) rfl⟩

lemma factors_ne {I P : Ideal R} (hP : P ∈ factors I) : P ≠ ⊥ := by
  by_cases h : I = ⊥
  · simp [factors, h] at hP
  · rintro rfl
    exact h (le_bot_iff.mp ((factors_prod h).symm.trans_le (prod_le_factor hP)))

/-- Step 1. `v_P(I + J) = min(v_P(I), v_P(J))`: `I + J` is the smallest ideal that contains both. -/
lemma v_sup {I J : Ideal R} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) (P : Ideal R) :
    v P (I ⊔ J) = min (v P I) (v P J) := by
  classical
  have h0 : I ⊔ J ≠ ⊥ := fun h => hI (le_bot_iff.mp (h ▸ le_sup_left))
  refine le_antisymm (le_min ((le_iff hI h0).mp le_sup_left P) ((le_iff hJ h0).mp le_sup_right P)) ?_
  obtain ⟨D, hD, e⟩ := exists_factors (factors I ∩ factors J) fun Q hQ =>
    have hQ := (Multiset.mem_inter.mp hQ).1
    ⟨factors_prime I Q hQ, factors_ne hQ⟩
  have vD (Q) : v Q D = min (v Q I) (v Q J) := by rw [v, e, Multiset.count_inter]; rfl
  rw [← vD]
  refine (le_iff h0 hD).mp (sup_le ?_ ?_) P
  · exact (le_iff hI hD).mpr fun Q => (vD Q).trans_le (min_le_left _ _)
  · exact (le_iff hJ hD).mpr fun Q => (vD Q).trans_le (min_le_right _ _)

lemma inf_ne {I J : Ideal R} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) : I ⊓ J ≠ ⊥ := fun h =>
  mul_ne_zero hI hJ (le_bot_iff.mp (h ▸ Ideal.mul_le_inf))

/-- Step 1. `v_P(I ∩ J) = max(v_P(I), v_P(J))`: `I ∩ J` is the largest ideal inside both. -/
lemma v_inf {I J : Ideal R} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) (P : Ideal R) :
    v P (I ⊓ J) = max (v P I) (v P J) := by
  classical
  have h0 := inf_ne hI hJ
  refine le_antisymm ?_ (max_le ((le_iff h0 hI).mp inf_le_left P) ((le_iff h0 hJ).mp inf_le_right P))
  obtain ⟨D, hD, e⟩ := exists_factors (factors I ∪ factors J) fun Q hQ =>
    (Multiset.mem_union.mp hQ).elim (fun h => ⟨factors_prime I Q h, factors_ne h⟩)
      fun h => ⟨factors_prime J Q h, factors_ne h⟩
  have vD (Q) : v Q D = max (v Q I) (v Q J) := by rw [v, e, Multiset.count_union]; rfl
  rw [← vD]
  refine (le_iff hD h0).mp (le_inf ?_ ?_) P
  · exact (le_iff hD hI).mpr fun Q => (le_max_left _ _).trans_eq (vD Q).symm
  · exact (le_iff hD hJ).mpr fun Q => (le_max_right _ _).trans_eq (vD Q).symm

/-- The equation of integers in Step 2: both sides are `a` if `a ≥ min(b, c)`, and otherwise
`min(b, c)`. -/
lemma max_min (a b c : ℕ) : max a (min b c) = min (max a b) (max a c) := by
  by_cases h : min b c ≤ a
  · rw [max_eq_left h]
    rcases min_le_iff.mp h with h | h
    · rw [max_eq_left h, min_eq_left (le_max_left _ _)]
    · rw [max_eq_left h, min_eq_right (le_max_left _ _)]
  · have h' := lt_min_iff.mp (not_le.mp h)
    rw [max_eq_right (not_le.mp h).le, max_eq_right h'.1.le, max_eq_right h'.2.le]

/-- `x.ring.valuations.lcm.solution`. -/
theorem lcm (I J : Ideal R) (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    (I ⊔ J) * (I ⊓ J) = I * J ∧
    ∀ L : Ideal R, L ≠ ⊥ → I ⊓ (J ⊔ L) = (I ⊓ J) ⊔ (I ⊓ L) := by
  have sup_ne {A B : Ideal R} (hA : A ≠ ⊥) : A ⊔ B ≠ ⊥ :=
    fun h => hA (le_bot_iff.mp (h ▸ le_sup_left))
  constructor
  · refine eq_of_v (mul_ne_zero (sup_ne hI) (inf_ne hI hJ)) (mul_ne_zero hI hJ) fun P => ?_
    rw [v_mul (sup_ne hI) (inf_ne hI hJ), v_mul hI hJ, v_sup hI hJ, v_inf hI hJ, min_add_max]
  · intro L hL
    refine eq_of_v (inf_ne hI (sup_ne hJ)) (sup_ne (inf_ne hI hJ)) fun P => ?_
    rw [v_inf hI (sup_ne hJ), v_sup hJ hL, v_sup (inf_ne hI hJ) (inf_ne hI hL), v_inf hI hJ,
      v_inf hI hL, max_min]

end Arche.Lessons.Valuations.Lcm
