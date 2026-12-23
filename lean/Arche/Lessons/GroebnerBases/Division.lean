import Mathlib

namespace Arche.Lessons.GroebnerBases.Division

open MvPolynomial MonomialOrder
variable {n : ℕ} {K : Type*} [Field K]
abbrev P (n : ℕ) (K : Type*) [Field K] := MvPolynomial (Fin n) K
abbrev E (n : ℕ) := Fin n →₀ ℕ

variable (m : MonomialOrder (Fin n)) {s : ℕ}

private lemma cancelTop {p t : P n K} (he : m.leadingTerm t = m.leadingTerm p)
    (hn : p - t ≠ 0) : m.toSyn (m.degree (p-t)) < m.toSyn (m.degree p) := by
  obtain ⟨hc,hd⟩ := leadingTerm_eq_leadingTerm_iff.mp he
  refine lt_of_le_of_ne (degree_sub_le.trans (max_le le_rfl (le_of_eq (congrArg _ hd)))) ?_
  intro h
  have hne := mem_support_iff.mp (degree_mem_support (m := m) hn)
  rw [m.toSyn.injective h, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply] at hne
  unfold leadingCoeff at hc
  rw [hd] at hc
  exact hne (sub_eq_zero.mpr hc.symm)

private lemma multiplier {p g : P n K} (hg : g ≠ 0) (hd : m.degree g ≤ m.degree p) :
    ∃ u : P n K, m.leadingTerm (u*g) = m.leadingTerm p := by
  refine ⟨monomial (m.degree p - m.degree g) (m.leadingCoeff p / m.leadingCoeff g), ?_⟩
  rw [leadingTerm_mul, leadingTerm_monomial]
  unfold leadingTerm
  rw [monomial_mul_monomial, tsub_add_cancel_of_le hd,
    div_mul_cancel₀ _ (leadingCoeff_ne_zero_iff.mpr hg)]

def normal (g : Fin s → P n K) (r : P n K) :=
  ∀ a ∈ r.support, ∀ i, ¬ m.degree (g i) ≤ a

/-- ring.groebner.division.proof -/
theorem certify (g : Fin s → P n K) (hg : ∀ i, g i ≠ 0) (f : P n K) :
    ∃ (q : Fin s → P n K) (r : P n K),
    f = (∑ i, q i * g i) + r ∧ normal m g r ∧
    ∀ i, m.toSyn (m.degree (q i * g i)) ≤ m.toSyn (m.degree f) := by
  classical
  -- Invariant after accumulating the quotients and remainder.
  suffices run : ∀ (d : m.syn) (p : P n K) (q : Fin s → P n K) (r : P n K),
      m.toSyn (m.degree p) = d →
      d ≤ m.toSyn (m.degree f) →
      f = (∑ i, q i * g i) + r + p → normal m g r →
      (∀ i, m.toSyn (m.degree (q i * g i)) ≤ m.toSyn (m.degree f)) →
      ∃ (q : Fin s → P n K) (r : P n K),
        f = (∑ i, q i * g i) + r ∧ normal m g r ∧
        ∀ i, m.toSyn (m.degree (q i * g i)) ≤ m.toSyn (m.degree f) by
    refine run _ f 0 0 rfl le_rfl (by simp) (by simp [normal]) ?_
    intro i
    simp only [Pi.zero_apply, zero_mul, degree_zero, map_zero]
    exact bot_le
  intro d
  induction d using (show WellFounded ((· < ·) : m.syn → m.syn → Prop) from wellFounded_lt).induction with
  | h d ih =>
    intro p q r hp hd he hr hq
    subst d
    by_cases hz : p = 0
    · exact ⟨q,r,by simpa [hz] using he,hr,hq⟩
    -- Either update finishes immediately or its residual has smaller degree.
    have resume (t : P n K) (ht : m.leadingTerm t = m.leadingTerm p)
        (Q : Fin s → P n K) (R : P n K)
        (hE : f = (∑ i, Q i * g i) + R + (p-t)) (hR : normal m g R)
        (hQ : ∀ i, m.toSyn (m.degree (Q i * g i)) ≤ m.toSyn (m.degree f)) :
        ∃ (q : Fin s → P n K) (r : P n K),
          f = (∑ i, q i * g i) + r ∧ normal m g r ∧
          ∀ i, m.toSyn (m.degree (q i * g i)) ≤ m.toSyn (m.degree f) := by
      by_cases h : p-t = 0
      · exact ⟨Q,R,by simpa [h] using hE,hR,hQ⟩
      have drop := cancelTop m ht h
      exact ih _ drop _ Q R rfl (drop.le.trans hd) hE hR hQ
    by_cases h : ∃ i, m.degree (g i) ≤ m.degree p
    · obtain ⟨i,hi⟩ := h
      obtain ⟨u,hu⟩ := multiplier m (hg i) hi
      refine resume _ hu (fun j => q j + if j = i then u else 0) r ?_ hr ?_
      · simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        linear_combination he
      · intro j
        by_cases hj : j = i
        · subst j
          simp only [ite_true, add_mul]
          apply degree_add_le.trans
          rw [(leadingTerm_eq_leadingTerm_iff.mp hu).2]
          exact max_le (hq i) hd
        · simpa [hj] using hq j
    · refine resume _ (leadingTerm_leadingTerm p) q (r + m.leadingTerm p) ?_ ?_ hq
      · linear_combination he
      · intro a ha i
        rcases Finset.mem_union.mp (support_add ha) with ha | ha
        · exact hr _ ha i
        · rw [support_leadingTerm' hz, Finset.mem_singleton] at ha
          subst a
          exact fun hi => h ⟨i,hi⟩

end Arche.Lessons.GroebnerBases.Division
