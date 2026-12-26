import Arche.Lessons.Solvable.ClimbAChiefSeries
import Mathlib.Tactic

/-!
# Hall subgroups from p-complements

`grp.solvable.hall-subgroups-from-p-complements.proof-coprime-indices-multiply`.
-/

namespace Arche.Lessons.Solvable.HallFromComplements

open Subgroup ClimbAChiefSeries

variable {G : Type*} [Group G]

/-- A `p`-complement of `G`: a Hall subgroup for the set of all primes other than `p`. -/
abbrev IsComplementAt (p : ℕ) (H : Subgroup G) : Prop := IsHall {p}ᶜ H

/-- The `p`-part `n_p` of the order `n` of `G`. -/
noncomputable abbrev part (G : Type*) (p : ℕ) : ℕ := p ^ (Nat.card G).factorization p

/-- The index of a `p`-complement is the `p`-part of the order. -/
lemma index_complement [Finite G] {p : ℕ} (hp : p.Prime) {H : Subgroup G}
    (h : IsComplementAt p H) : H.index = part G p := by
  have hc : ¬ p ∣ Nat.card H := fun hd => h.1 p hp hd rfl
  have hi : H.index = p ^ H.index.primeFactorsList.length :=
    Nat.eq_prime_pow_of_unique_prime_dvd FiniteIndex.index_ne_zero
      fun {q} hq hd => not_not.mp (h.2 q hq hd)
  have e : (Nat.card G).factorization p = H.index.primeFactorsList.length := by
    rw [← H.card_mul_index, Nat.factorization_mul Nat.card_pos.ne' FiniteIndex.index_ne_zero,
      add_apply, Nat.factorization_eq_zero_of_not_dvd hc, zero_add]
    conv_lhs => rw [hi]
    exact Nat.factorization_pow_self hp
  rw [part, e]
  exact hi

/-- The theorem on coprime indices: `[G : X ∩ Y] = [G : X] [G : Y]`. The two indices divide the
index of the intersection, which is at most their product. -/
lemma index_inf_of_coprime [Finite G] (X Y : Subgroup G) (co : X.index.Coprime Y.index) :
    (X ⊓ Y).index = X.index * Y.index :=
  le_antisymm index_inf_le (Nat.le_of_dvd (Nat.pos_of_ne_zero FiniteIndex.index_ne_zero)
    (co.mul_dvd_of_dvd_of_dvd (index_dvd_of_le inf_le_left) (index_dvd_of_le inf_le_right)))

/-- The index of the intersection over a finite set of primes, by induction on the set. -/
lemma index_iInf [Finite G] (H : ℕ → Subgroup G) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ IsComplementAt p (H p)) :
    (⨅ p ∈ S, H p).index = ∏ p ∈ S, part G p := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert q S hq ih =>
    have ih := ih fun p hp => hS p (Finset.mem_insert_of_mem hp)
    obtain ⟨hqp, hqH⟩ := hS q (Finset.mem_insert_self q S)
    have co : (H q).index.Coprime (⨅ p ∈ S, H p).index := by
      rw [ih, index_complement hqp hqH]
      refine Nat.Coprime.prod_right fun p hp => Nat.Coprime.pow _ _ ?_
      exact (Nat.coprime_primes hqp (hS p (Finset.mem_insert_of_mem hp)).1).mpr
        fun e => hq (e ▸ hp)
    rw [Finset.iInf_insert, index_inf_of_coprime _ _ co, ih, Finset.prod_insert hq,
      index_complement hqp hqH]

/-- If the primes that divide the order and lie outside `π` form the set `S`, the intersection over
`S` is a Hall `π`-subgroup. Only the complements for the primes of `S` are used. -/
lemma isHall_iInf [Finite G] (π : Set ℕ) (H : ℕ → Subgroup G) (S : Finset ℕ)
    (mem : ∀ p, p ∈ S ↔ p ∈ (Nat.card G).primeFactors ∧ p ∉ π)
    (hS : ∀ p ∈ S, IsComplementAt p (H p)) : IsHall π (⨅ p ∈ S, H p) := by
  have prime : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors ((mem p).mp hp).1
  have hi := index_iInf H S fun p hp => ⟨prime p hp, hS p hp⟩
  refine ⟨fun q hq hd => ?_, fun q hq hd => ?_⟩
  · by_contra hqπ
    have hqG := hd.trans (card_subgroup_dvd_card _)
    have hqS : q ∈ S := (mem q).mpr ⟨Nat.mem_primeFactors.mpr ⟨hq, hqG, Nat.card_pos.ne'⟩, hqπ⟩
    -- the index already takes the whole `q`-part of the order
    refine Nat.pow_succ_factorization_not_dvd (Nat.card_pos (α := G)).ne' hq ?_
    have h := Nat.mul_dvd_mul (Finset.dvd_prod_of_mem (part G) hqS) hd
    rwa [← hi, index_mul_card, ← pow_succ] at h
  · rw [hi] at hd
    obtain ⟨p, hp, hd⟩ := ((Nat.Prime.prime hq).dvd_finsetProd_iff _).mp hd
    rw [(Nat.prime_dvd_prime_iff_eq hq (prime p hp)).mp (hq.dvd_of_dvd_pow hd)]
    exact ((mem p).mp hp).2

open scoped Classical in
/-- Certificate for
`grp.solvable.hall-subgroups-from-p-complements.proof-coprime-indices-multiply`. The set `P` of
primes that divide the order is `(Nat.card G).primeFactors`. -/
theorem hall_from_complements (G : Type*) [Group G] [Finite G] :
    (∀ H : ℕ → Subgroup G, (∀ p ∈ (Nat.card G).primeFactors, IsHall {p}ᶜ (H p)) →
      (∀ S ⊆ (Nat.card G).primeFactors,
        (⨅ p ∈ S, H p).index = ∏ p ∈ S, p ^ (Nat.card G).factorization p) ∧
      ∀ π : Set ℕ, IsHall π (⨅ p ∈ (Nat.card G).primeFactors.filter (· ∉ π), H p)) ∧
    ∀ π : Set ℕ, (∀ p ∈ (Nat.card G).primeFactors, p ∉ π → ∃ K : Subgroup G, IsHall {p}ᶜ K) →
      ∃ L : Subgroup G, IsHall π L := by
  refine ⟨fun H hH => ⟨fun S hS => index_iInf H S fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors (hS hp), hH p (hS hp)⟩, fun π => ?_⟩, fun π h => ?_⟩
  · exact isHall_iInf π H _ (fun p => Finset.mem_filter) fun p hp =>
      hH p (Finset.mem_filter.mp hp).1
  · choose! K hK using h
    exact ⟨_, isHall_iInf π K _ (fun p => Finset.mem_filter) fun p hp =>
      hK p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2⟩

end Arche.Lessons.Solvable.HallFromComplements
