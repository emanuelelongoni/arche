import Arche.Lessons.CertFour.AbDual.Types
namespace Arche.Lessons.Astra.AbelianFiniteStructure1.Shared
open Arche.Lessons.CertFour.AbDual.Types (count)
lemma exactCount {s : ℕ} (q : Fin s → ℕ) (hq : ∀ i, IsPrimePow (q i))
    (p : ℕ) (hp : p.Prime) (k : ℕ) (hk : 0 < k) :
    Nat.card {i // q i = p^k} = count q p k - count q p (k+1) := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (fun i => p^k ∣ q i))
    (fun i => p^(k+1) ∣ q i)
  rw [Finset.filter_filter, Finset.filter_filter] at h
  have first (i : Fin s) : (p^k ∣ q i ∧ p^(k+1) ∣ q i) ↔ p^(k+1) ∣ q i :=
    ⟨And.right, fun h => ⟨(pow_dvd_pow p (Nat.le_succ _)).trans h, h⟩⟩
  have last (i : Fin s) : (p^k ∣ q i ∧ ¬ p^(k+1) ∣ q i) ↔ q i = p^k := by
    obtain ⟨r,l,hr,_,he⟩ := hq i
    constructor
    · rintro ⟨a,b⟩
      rw [← he] at a b ⊢
      have eq := (Nat.prime_dvd_prime_iff_eq hp hr.nat_prime).mp
        (hp.dvd_of_dvd_pow ((dvd_pow_self p hk.ne').trans a))
      subst r
      rw [Nat.pow_dvd_pow_iff_le_right hp.one_lt] at a b
      rw [show l = k by omega]
    · intro a
      rw [a, Nat.pow_dvd_pow_iff_le_right hp.one_lt, Nat.pow_dvd_pow_iff_le_right hp.one_lt]
      omega
  simp only [first,last] at h
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  unfold count
  omega


end Arche.Lessons.Astra.AbelianFiniteStructure1.Shared
