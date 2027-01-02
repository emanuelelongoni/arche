import Mathlib
import Arche.Developments.MoreThanTwo.Claim1
import Arche.Lessons.Astra.ClaimsDevGrpHomsCyclicUnitGroupsWhichModuli1.Forward

namespace Arche.Lessons.Astra.ClaimsDevGrpHomsCyclicUnitGroupsWhichModuli1.Criterion

private def Simple (n : ℕ) := ∀ x : ZMod n, x^2 = 1 → x = 1 ∨ x = -1

private lemma split {a b : ℕ} (ha : 2 < a) (hb : 2 < b) (co : a.Coprime b) :
    ¬ Simple (a*b) := by
  intro h
  let e := ZMod.chineseRemainder co
  obtain ⟨x,hx⟩ := e.surjective (-1,1)
  have sq : x^2 = 1 := by
    apply e.injective
    rw [map_pow, hx, map_one]
    ext <;> simp
  rcases h x sq with rfl | rfl
  · rw [map_one] at hx
    have eq : (-1 : ZMod a) = 1 := (congrArg Prod.fst hx).symm
    have := ZMod.neg_one_eq_one_iff.mp eq
    omega
  · rw [map_neg, map_one] at hx
    have eq : (-1 : ZMod b) = 1 := congrArg Prod.snd hx
    have := ZMod.neg_one_eq_one_iff.mp eq
    omega

private lemma four (k : ℕ) (hk : 1 < k) : ¬ Simple (4*k) := by
  intro h
  have z : (4 : ZMod (4*k))*k = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (4*k) (4*k)).mpr dvd_rfl
  have sq : (1 + 2*(k : ZMod (4*k)))^2 = 1 := by
    linear_combination ((k : ZMod (4*k))+1)*z
  rcases h _ sq with he|he
  · have eq : ((↑(2*k) : ZMod (4*k))) = 0 := by push_cast; linear_combination he
    have := Nat.le_of_dvd (by omega : 0 < 2*k) ((ZMod.natCast_eq_zero_iff _ _).mp eq)
    omega
  · have eq : ((↑(2*k+2) : ZMod (4*k))) = 0 := by push_cast; linear_combination he
    have := Nat.le_of_dvd (by omega : 0 < 2*k+2) ((ZMod.natCast_eq_zero_iff _ _).mp eq)
    omega

private lemma converse (n : ℕ) (hn : 0 < n) (h : Simple n) : IsCyclic (ZMod n)ˣ := by
  by_cases d : 4 ∣ n
  · obtain ⟨k,rfl⟩ := d
    have : k = 1 := by
      by_contra ne
      exact four k (by omega) h
    rw [this, mul_one]
    exact ZMod.isCyclic_units_four
  rw [ZMod.isCyclic_units_iff]
  let m := n / 2^n.factorization 2
  have hm : Odd m := Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two hn.ne')
  by_cases small : m = 1
  · have fac : 2^n.factorization 2 * m = n := Nat.ordProj_mul_ordCompl_eq_self n 2
    rw [small, mul_one] at fac
    have e : n.factorization 2 < 2 := by
      by_contra! hle
      exact d (fac ▸ pow_dvd_pow 2 hle)
    rcases (show n.factorization 2 = 0 ∨ n.factorization 2 = 1 by omega) with he|he
    · simp [he] at fac
      omega
    · simp [he] at fac
      omega
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd small
  have odd := hm.of_dvd_nat pd
  have pdn : p ∣ n := pd.trans (Nat.ordCompl_dvd n 2)
  have pos := hp.factorization_pos_of_dvd hn.ne' pdn
  let q := p ^ n.factorization p
  let b := n / q
  have fac : q*b = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have big : 2 < q := by
    have : 2 < p := by have := hp.two_le; obtain ⟨j,hj⟩ := odd; omega
    exact this.trans_le (by simpa only [pow_one] using Nat.pow_le_pow_right hp.pos pos)
  have le : b ≤ 2 := by
    by_contra! gt
    exact split big gt ((Nat.coprime_ordCompl hp hn.ne').pow_left _) (fac.symm ▸ h)
  refine Or.inr (Or.inr (Or.inr (Or.inr ⟨p,_,hp,odd,pos,?_⟩)))
  change n = q ∨ n = 2*q
  have bp : 0 < b := Nat.ordCompl_pos p hn.ne'
  rcases (show b = 1 ∨ b = 2 by omega) with hb|hb
  · left; rw [hb,mul_one] at fac; exact fac.symm
  · right; rw [hb,mul_comm] at fac; exact fac.symm

theorem certificate (n : ℕ) (hn : 0 < n) :
    (IsCyclic (ZMod n)ˣ ↔ ∀ x : ZMod n, x^2 = 1 → x = 1 ∨ x = -1) ∧
    ∀ x : ℤ, (n : ℤ) ∣ x^2 - 1 → ¬ (n : ℤ) ∣ x - 1 → ¬ (n : ℤ) ∣ x + 1 →
      1 < (Int.gcd (x-1) n : ℤ) ∧ (Int.gcd (x-1) n : ℤ) < n := by
  refine ⟨⟨Forward.forward n hn, converse n hn⟩, ?_⟩
  intro x h h₁ h₂
  have ne : n ≠ 1 := by rintro rfl; simp at h₁
  exact Arche.Developments.MoreThanTwo.Claim1.certificate n x (by omega) h h₁ h₂

end Arche.Lessons.Astra.ClaimsDevGrpHomsCyclicUnitGroupsWhichModuli1.Criterion
