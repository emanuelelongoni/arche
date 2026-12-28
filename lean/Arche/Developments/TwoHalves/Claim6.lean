import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Arche.Developments.TwoHalves.Claim6

/-!
Certificate for the claim `m6` of `dev.ring.factors.pid-unique.two-halves`, stated in
the section "What cannot be split is prime".
-/

/-- The claim `m6`, for every principal ideal domain `R`. In the last part the two lists `p` and `q` have
the same product. Then they have equally many factors, and `e` orders them so that corresponding factors
differ only by a unit. -/
theorem certificate (R : Type*) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] :
    (∀ p a : R, Irreducible p → ¬ p ∣ a → ∃ x y, p * x + a * y = 1) ∧
    (∀ p : R, Irreducible p ↔ Prime p) ∧
    ∀ (n m : ℕ) (p : Fin n → R) (q : Fin m → R), (∀ i, Irreducible (p i)) → (∀ j, Irreducible (q j)) →
      ∏ i, p i = ∏ j, q j → n = m ∧ ∃ e : Fin n ≃ Fin m, ∀ i, ∃ w, IsUnit w ∧ q (e i) = p i * w := by
  have one (p a : R) (hp : Irreducible p) (ha : ¬ p ∣ a) : ∃ x y, p * x + a * y = 1 := by
    obtain ⟨x, y, h⟩ := (hp.coprime_iff_not_dvd).mpr ha
    exact ⟨x, y, by rw [← h]; ring⟩
  have prime (p : R) (hp : Irreducible p) : Prime p := by
    refine ⟨hp.ne_zero, hp.not_isUnit, fun a b h => or_iff_not_imp_left.mpr fun ha => ?_⟩
    obtain ⟨x, y, e⟩ := one p a hp ha
    have : b = p * (b * x) + a * b * y := by linear_combination (-b) * e
    rw [this]
    exact dvd_add (dvd_mul_right _ _) (h.mul_right _)
  refine ⟨one, fun p => ⟨prime p, Prime.irreducible⟩, fun n => ?_⟩
  -- a product of units and of the `q j` is compared with the product of the `p i`
  suffices H : ∀ (m : ℕ) (p : Fin n → R) (q : Fin m → R), (∀ i, Irreducible (p i)) →
      (∀ j, Irreducible (q j)) → Associated (∏ i, p i) (∏ j, q j) →
      ∃ e : Fin n ≃ Fin m, ∀ i, Associated (p i) (q (e i)) by
    intro m p q hp hq h
    obtain ⟨e, he⟩ := H m p q hp hq (h ▸ Associated.refl _)
    refine ⟨by simpa using Fintype.card_congr e, e, fun i => ?_⟩
    obtain ⟨w, hw⟩ := he i
    exact ⟨w, w.isUnit, hw.symm⟩
  induction n with
  | zero =>
    intro m p q _ hq h
    rcases m with _ | m
    · exact ⟨Equiv.refl _, fun i => i.elim0⟩
    · have h1 : IsUnit (∏ j, q j) := h.isUnit (by simp)
      exact ((hq 0).not_isUnit (isUnit_of_dvd_unit (Finset.dvd_prod_of_mem q (Finset.mem_univ 0)) h1)).elim
  | succ n ih =>
    intro m p q hp hq h
    have h1 : p 0 ∣ ∏ j, q j := (Finset.dvd_prod_of_mem p (Finset.mem_univ 0)).trans h.dvd
    obtain ⟨j, -, hj⟩ := (prime _ (hp 0)).exists_mem_finset_dvd h1
    have h2 : Associated (p 0) (q j) := (hp 0).associated_of_dvd (hq j) hj
    rcases m with _ | m
    · exact j.elim0
    rw [Fin.prod_univ_succ, Fin.prod_univ_succAbove q j] at h
    obtain ⟨e, he⟩ := ih m (fun i => p i.succ) (fun i => q (j.succAbove i)) (fun i => hp _)
      (fun i => hq _) (h.of_mul_left h2 (hp 0).ne_zero)
    refine ⟨(finSuccEquiv' 0).trans ((Equiv.optionCongr e).trans (finSuccEquiv' j).symm), fun i => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using h2
    · have h3 : finSuccEquiv' (0 : Fin (n + 1)) i.succ = some i := by
        rw [← Fin.succAbove_zero, finSuccEquiv'_succAbove]
      simpa [h3] using he i

end Arche.Developments.TwoHalves.Claim6
