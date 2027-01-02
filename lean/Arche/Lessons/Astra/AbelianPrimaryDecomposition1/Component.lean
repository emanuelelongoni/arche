import Arche.Lessons.CertFour.AbFinite.CoprimeSplitting

namespace Arche.Lessons.Astra.AbelianPrimaryDecomposition1.Component
open Arche.Lessons.CertFour.AbFinite Shared CommGroup

variable (A : Type*) [CommGroup A]

theorem power (n : ℕ) :
    (∀ x y : A, (x*y)^n = x^n*y^n) ∧
    (∀ x : A, x ∈ killed A n ↔ x^n = 1) ∧
    (∀ x : A, x ∈ powers A n ↔ ∃ y : A, y^n = x) ∧
    Nonempty ((A ⧸ killed A n) ≃* powers A n) ∧
    (Finite A → Nat.card A = Nat.card (killed A n) * Nat.card (powers A n) ∧
      Nat.card (killed A n) = (powers A n).index) := by
  let e : (A ⧸ killed A n) ≃* powers A n :=
    QuotientGroup.quotientKerEquivRange (powMonoidHom n : A →* A)
  refine ⟨fun x y => mul_pow x y n, fun _ => mem_killed, fun _ => mem_powers, ⟨e⟩, ?_⟩
  intro fin
  have idx : (killed A n).index = Nat.card (powers A n) := Nat.card_congr e.toEquiv
  have card := (killed A n).card_mul_index
  rw [idx] at card
  exact ⟨card.symm, Nat.eq_of_mul_eq_mul_right Nat.card_pos
    (card.trans (powers A n).index_mul_card.symm)⟩

variable {A} {p : ℕ}

lemma exactKernel (hp : p.Prime) (e m : ℕ) (h : Nat.card A = p^e * m) (hm : ¬ p ∣ m) :
    primaryComponent A p = killed A (p^e) := by
  have : Fact p.Prime := ⟨hp⟩
  ext x
  rw [mem_killed, ← orderOf_dvd_iff_pow_eq_one]
  constructor
  · intro hx
    obtain ⟨k,hk⟩ := mem_primaryComponent_iff_orderOf.mp hx
    have d := orderOf_dvd_natCard x
    rw [h,hk] at d
    rw [hk]
    exact ((hp.coprime_iff_not_dvd.mpr hm).pow_left k).dvd_of_dvd_mul_right d
  · exact fun d => mem_primaryComponent.mpr ⟨e,orderOf_dvd_iff_pow_eq_one.mp d⟩

lemma sizePower [Finite A] (hp : p.Prime) (e m : ℕ) (h : Nat.card A = p^e * m)
    (hm : ¬ p ∣ m) : ∃ t : ℕ, Nat.card (primaryComponent A p) = p^t := by
  rw [exactKernel hp e m h hm]
  obtain ⟨s,hs⟩ := PowerOfExponent.card_dvd_pow (G := killed A (p^e)) (pow_pos hp.pos e)
    (fun x => Subtype.ext (mem_killed.mp x.2))
  rw [← pow_mul] at hs
  obtain ⟨t,_,ht⟩ := (Nat.dvd_prime_pow hp).mp hs
  exact ⟨t,ht⟩

theorem certificate (A : Type*) [CommGroup A] (hp : p.Prime) :
    (∀ a : A, a ∈ primaryComponent A p ↔ ∃ k : ℕ, orderOf a = p^k) ∧
    (∀ k : ℕ, killed A (p^k) ≤ killed A (p^(k+1))) ∧
    ((primaryComponent A p : Set A) = ⋃ k : ℕ, (killed A (p^(k+1)) : Set A)) ∧
    (Finite A → (∀ e m : ℕ, Nat.card A = p^e*m → ¬ p ∣ m →
      primaryComponent A p = killed A (p^e) ∧
      ∃ t : ℕ, Nat.card (primaryComponent A p) = p^t) ∧
      ((∃ e : ℕ, Nat.card A = p^e) ↔ primaryComponent A p = ⊤)) := by
  have : Fact p.Prime := ⟨hp⟩
  have inc (k : ℕ) : killed A (p^k) ≤ killed A (p^(k+1)) := by
    intro x hx
    rw [mem_killed,pow_succ,pow_mul,mem_killed.mp hx,one_pow]
  refine ⟨fun _ => mem_primaryComponent_iff_orderOf,inc,?_,?_⟩
  · ext x
    rw [Set.mem_iUnion]
    exact ⟨fun ⟨k,hk⟩ => ⟨k,inc k (mem_killed.mpr hk)⟩,
      fun ⟨k,hk⟩ => mem_primaryComponent.mpr ⟨k+1,mem_killed.mp hk⟩⟩
  · intro fin
    refine ⟨fun e m h hm => ⟨exactKernel hp e m h hm,sizePower hp e m h hm⟩, ?_⟩
    constructor
    · rintro ⟨e,he⟩
      exact (Subgroup.eq_top_iff' _).mpr fun x =>
        mem_primaryComponent.mpr ⟨e,by rw [← he,pow_card_eq_one']⟩
    · intro top
      obtain ⟨s,hs⟩ := PowerOfExponent.card_dvd_pow (G := A) (pow_pos hp.pos (Nat.card A))
        (fun x => by
          have hx : x ∈ primaryComponent A p := by rw [top]; trivial
          obtain ⟨k,hk⟩ := mem_primaryComponent_iff_orderOf.mp hx
          have d := orderOf_dvd_natCard x
          rw [hk] at d
          exact orderOf_dvd_iff_pow_eq_one.mp (by
            rw [hk]
            exact pow_dvd_pow p ((Nat.lt_pow_self hp.one_lt).le.trans
              (Nat.le_of_dvd Nat.card_pos d))))
      rw [← pow_mul] at hs
      obtain ⟨t,_,ht⟩ := (Nat.dvd_prime_pow hp).mp hs
      exact ⟨t,ht⟩
end Arche.Lessons.Astra.AbelianPrimaryDecomposition1.Component
