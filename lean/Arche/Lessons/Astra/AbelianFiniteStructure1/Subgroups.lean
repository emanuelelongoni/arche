import Arche.Lessons.CertFour.AbDual.Types

namespace Arche.Lessons.Astra.AbelianFiniteStructure1.Subgroups
open Arche.Lessons.CertFour.AbDual Shared Types

variable {l m : ℕ}

def tally (a : Fin l → ℕ) (k : ℕ) := (Finset.univ.filter fun i => k < a i).card

def Below (b : Fin l → ℕ) (a : Fin m → ℕ) :=
  ∃ h : l ≤ m, ∀ i, b i ≤ a (Fin.castLE h i)

theorem compare {b : Fin l → ℕ} {a : Fin m → ℕ} (hb : Antitone b) (ha : Antitone a)
    (pb : ∀ i, 0 < b i) (pa : ∀ i, 0 < a i) :
    (∀ k, tally b k ≤ tally a k) ↔ Below b a := by
  constructor
  · intro h
    have hl : l ≤ m := by simpa [tally, pb, pa] using h 0
    refine ⟨hl, fun i => ?_⟩
    by_contra! hi
    let j := Fin.castLE hl i
    have lt : (Finset.Iic i).card ≤ tally b (a j) :=
      Finset.card_le_card fun t ht =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.trans_le (hb (Finset.mem_Iic.mp ht))⟩
    have gt : tally a (a j) ≤ (Finset.Iio j).card := by
      refine Finset.card_le_card fun t ht => Finset.mem_Iio.mpr ?_
      exact lt_of_not_ge fun ht' => (Finset.mem_filter.mp ht).2.not_ge (ha ht')
    have bad := lt.trans ((h _).trans gt)
    rw [Fin.card_Iic, Fin.card_Iio] at bad
    exact Nat.not_succ_le_self i.val bad
  · rintro ⟨hl, he⟩ k
    apply Finset.card_le_card_of_injOn (Fin.castLE hl)
    · exact fun i hi => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.trans_le (he i)⟩
    · exact (Fin.castLE_injective hl).injOn

variable {G K : Type*} [CommGroup G] [Finite G] [CommGroup K] [Finite K]

/-- Sorted positive exponents whose tallies are those of the p-primary elementary divisors. -/
def Profile (G : Type*) [CommGroup G] (p : ℕ) (a : Fin m → ℕ) : Prop :=
  Antitone a ∧ (∀ i, 0 < a i) ∧ ∃ (s : ℕ) (Z : Fin s → Subgroup G),
    IsInternalProduct Z ∧ (∀ i, IsCyclic (Z i)) ∧ (∀ i, IsPrimePow (Nat.card (Z i))) ∧
    ∀ k, tally a k = count (fun i => Nat.card (Z i)) p (k+1)

def Dom (K G : Type*) [CommGroup K] [CommGroup G] (p : ℕ) : Prop :=
  ∀ k : ℕ, Nat.card (layer K p (p^k)) ≤ Nat.card (layer G p (p^k))

theorem sorted {p : ℕ} (hp : p.Prime) {a : Fin m → ℕ} {b : Fin l → ℕ}
    (ha : Profile G p a) (hb : Profile K p b) : Dom K G p ↔ Below b a := by
  obtain ⟨aa, pa, s, Z, iz, cz, qz, hz⟩ := ha
  obtain ⟨ab, pb, t, Y, iy, cy, qy, hy⟩ := hb
  rw [← compare ab aa pb pa]
  apply forall_congr'
  intro k
  rw [card_layer iz cz qz p hp k, card_layer iy cy qy p hp k, hz, hy,
    Nat.pow_le_pow_iff_right hp.one_lt]

#check Subgroup.index_comap_le
#check MonoidHom.ofInjective
#check QuotientGroup.quotientKerEquivOfSurjective
#check Nat.card_dvd_of_injective
#check Subgroup.card_dvd_of_injective
#check Subgroup.card_dvd_of_surjective
#check Nat.card_le_card_of_surjective
#check Subgroup.card_lt_card
