import Arche.Lessons.Next.N1Factoring.Count

namespace Arche.Lessons.Astra.ClaimsDevRingFactoringCountFiveEquations2.Split

open Polynomial Arche.Lessons.Next.N1Factoring.Count
open UniqueFactorizationMonoid hiding factors

local notation "P" => (ZMod 2)[X]

private lemma count_eq {f : P} (hf : f ≠ 0) (hs : NoSquare f) :
    (factors f).ncard = (normalizedFactors f).card := by
  rw [← factors_coe hf, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup
    ((squarefree_iff_nodup_normalizedFactors hf).mp (hs.squarefree hf))]

private lemma positive {a b f : P} (ha : a.Monic) (hb : b ≠ f) (he : f = a * b) :
    0 < (normalizedFactors a).card := by
  by_contra! h
  have hu := (normalizedFactors_eq_zero_iff ha.ne_zero).mp (Multiset.card_eq_zero.mp
    (Nat.eq_zero_of_le_zero h))
  have h1 := eq_of_monic_of_associated ha monic_one (associated_one_iff_isUnit.mpr hu)
  exact hb (by rw [he, h1, one_mul])

private lemma universal {f h : P} (hf : f.Monic) (hs : NoSquare f)
    (hc : (factors f).ncard = 3) (h1 : 1 ≤ h.natDegree) (h2 : h.natDegree < f.natDegree)
    (hd : f ∣ h ^ 2 - h) :
    f = mgcd f h * mgcd f (h + 1) ∧
    (Irreducible (mgcd f h) ∨ Irreducible (mgcd f (h + 1))) ∧
    ¬ (Irreducible (mgcd f h) ∧ Irreducible (mgcd f (h + 1))) := by
  have hB : AdjoinRoot.mk f h ∈ fixed f := by
    rw [mem_fixed, ZMod.card, ← map_pow, AdjoinRoot.mk_eq_mk]
    exact hd
  have e : f = mgcd f h * mgcd f (h + 1) := by
    have hu : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    simpa [hu, sub_eq_add_neg, CharTwo.neg_eq] using product hf hs hB
  have ha := mgcd_monic (b := h) hf.ne_zero
  have hb := mgcd_monic (b := h + 1) hf.ne_zero
  have pa := positive ha (by simpa [sub_eq_add_neg, CharTwo.neg_eq] using not_all h1 h2 1) e
  have pb := positive hb (by simpa using not_all h1 h2 0) (e.trans (mul_comm _ _))
  have sub {g : P} (hg : g ∣ f) : NoSquare g := fun d hD hd' => hs d hD (hd'.trans hg)
  rw [count_eq hf.ne_zero hs] at hc
  conv_lhs at hc => rw [e, normalizedFactors_mul ha.ne_zero hb.ne_zero, Multiset.card_add]
  refine ⟨e, ?_⟩
  rw [irreducible_iff ha.ne_zero (sub (mgcd_dvd _ _).1),
      irreducible_iff hb.ne_zero (sub (mgcd_dvd _ _).1),
      count_eq ha.ne_zero (sub (mgcd_dvd _ _).1), count_eq hb.ne_zero (sub (mgcd_dvd _ _).1)]
  omega

private lemma example_four :
    let f : P := X ^ 4 - X
    let h : P := X ^ 3
    f.Monic ∧ NoSquare f ∧ (factors f).ncard = 3 ∧
    1 ≤ h.natDegree ∧ h.natDegree < f.natDegree ∧ f ∣ h ^ 2 - h ∧ ¬ h ∣ f := by
  let f : P := X ^ 4 - X
  have hm : f.Monic := by unfold f; monicity!
  have e : f = X * (X - 1) * (X ^ 2 + X + 1) := by unfold f; ring
  have hi : Irreducible (X - 1 : P) := by simpa using irreducible_X_sub_C (1 : ZMod 2)
  have hl : (X - 1 : P).Monic := by monicity!
  have hq : (X ^ 2 + X + 1 : P).Monic := by monicity!
  have fact : normalizedFactors f = {(X : P)} + {X - 1} + {X ^ 2 + X + 1} := by
    rw [e, normalizedFactors_mul (mul_ne_zero X_ne_zero hi.ne_zero) quadratic.ne_zero,
      normalizedFactors_mul X_ne_zero hi.ne_zero, normalizedFactors_irreducible irreducible_X,
      normalizedFactors_irreducible hi, normalizedFactors_irreducible quadratic,
      monic_X.normalize_eq_self, hl.normalize_eq_self, hq.normalize_eq_self]
  have sf : Squarefree f := by
    rw [squarefree_iff_nodup_normalizedFactors hm.ne_zero, fact]
    have hn : (X : P) ≠ X - 1 := by simp [eq_sub_iff_add_eq]
    have d : (X ^ 2 + X + 1 : P).natDegree = 2 := by compute_degree!
    have hn' : (X : P) ≠ X ^ 2 + X + 1 := fun h => by
      have := congrArg natDegree h
      rw [natDegree_X, d] at this
      contradiction
    have hn'' : (X - 1 : P) ≠ X ^ 2 + X + 1 := fun h => by
      have := congrArg natDegree h
      rw [show (X - 1 : P).natDegree = 1 by compute_degree!, d] at this
      contradiction
    simp [Multiset.singleton_add, hn, hn', hn'']
  have hs : NoSquare f := by
    intro g hg hd
    rw [sq] at hd
    exact (Nat.ne_of_gt hg) (natDegree_eq_zero_of_isUnit (sf g hd))
  refine ⟨hm, hs, ?_, ?_, ?_, ⟨X ^ 2, by ring⟩, ?_⟩
  · rw [count_eq hm.ne_zero hs, fact]; simp
  · simp
  · rw [show (X ^ 4 - X : P).natDegree = 4 by compute_degree!, natDegree_X_pow]
    decide
  · intro hd
    exact hs X (by simp) ((pow_dvd_pow X (show 2 ≤ 3 by decide)).trans hd)

/-- The factorisation always splits three irreducibles into one and two.
The last choice fails for f = X⁴ − X and h = X³. -/
theorem splitting :
    (∀ f h : P, f.Monic → NoSquare f → (factors f).ncard = 3 →
      1 ≤ h.natDegree → h.natDegree < f.natDegree → f ∣ h ^ 2 - h →
      f = mgcd f h * mgcd f (h + 1) ∧
      (Irreducible (mgcd f h) ∨ Irreducible (mgcd f (h + 1))) ∧
      ¬ (Irreducible (mgcd f h) ∧ Irreducible (mgcd f (h + 1)))) ∧
    (let f : P := X ^ 4 - X
     let h : P := X ^ 3
     f.Monic ∧ NoSquare f ∧ (factors f).ncard = 3 ∧
     1 ≤ h.natDegree ∧ h.natDegree < f.natDegree ∧ f ∣ h ^ 2 - h ∧ ¬ h ∣ f) :=
  ⟨fun _ _ => universal, example_four⟩

end Arche.Lessons.Astra.ClaimsDevRingFactoringCountFiveEquations2.Split
