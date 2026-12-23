import Mathlib
namespace Arche.Lessons.Primes.Progressions

private lemma allOne (l : List ℕ) (h : ∀ q ∈ l, q % 4 = 1) : l.prod % 4 = 1 := by
  induction l with
  | nil => decide
  | cons a t ih =>
    rw [List.prod_cons, Nat.mul_mod, h a (by simp), ih (by aesop)]

/-- nt.primes.mod-four.proof -/
theorem three : {p : ℕ | p.Prime ∧ p % 4 = 3}.Infinite := by
  intro hf
  let s := hf.toFinset
  let P := ∏ p ∈ s, p
  have pos : 0 < P := Finset.prod_pos fun i hi =>
    (show i.Prime ∧ i % 4 = 3 from hf.mem_toFinset.mp hi).1.pos
  let N := 4 * P - 1
  have hn : N % 4 = 3 := by unfold N; omega
  have factor : ∃ q ∈ N.primeFactorsList, q % 4 = 3 := by
    by_contra! h
    have all := allOne N.primeFactorsList (by
      intro q hq
      have odd : ¬2 ∣ q := fun d => by
        have := d.trans (Nat.dvd_of_mem_primeFactorsList hq)
        omega
      specialize h q hq
      omega)
    rw [Nat.prod_primeFactorsList (by omega)] at all
    omega
  obtain ⟨q,hq,r⟩ := factor
  have prime := Nat.prime_of_mem_primeFactorsList hq
  have mem : q ∈ s := hf.mem_toFinset.mpr ⟨prime,r⟩
  have d : q ∣ P := Finset.dvd_prod_of_mem id mem
  have diff := Nat.dvd_sub (d.mul_left 4) (Nat.dvd_of_mem_primeFactorsList hq)
  rw [show 4 * P - N = 1 by unfold N; omega] at diff
  exact prime.not_dvd_one diff

private theorem period {p : ℕ} (hp : p.Prime) (hodd : 2 < p)
    (x : ZMod p) (n : ℕ) (h : x ^ (2 ^ n) = -1) :
    orderOf x = 2 ^ (n+1) ∧ p ≡ 1 [MOD 2 ^ (n+1)] := by
  let : Fact p.Prime := ⟨hp⟩
  have full : x ^ (2 ^ (n+1)) = 1 := by rw [pow_succ, pow_mul, h]; norm_num
  have hx : x ≠ 0 := by
    intro e
    simp [e, zero_pow (show 2 ^ (n+1) ≠ 0 by positivity)] at full
  let u := Units.mk0 x hx
  have divides := orderOf_dvd_of_pow_eq_one full
  have half : ¬orderOf x ∣ 2 ^ n := by
    intro d
    have e := orderOf_dvd_iff_pow_eq_one.mp d
    rw [h] at e
    have z : ((2 : ℕ) : ZMod p) = 0 := by
      push_cast
      linear_combination -e
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hodd)
      ((ZMod.natCast_eq_zero_iff 2 p).mp z)
  have exactOrder : orderOf x = 2 ^ (n+1) := by
    obtain ⟨j,hj,ej⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp divides
    have hj' : ¬j ≤ n := fun le => half (by rw [ej]; exact pow_dvd_pow 2 le : orderOf x ∣ 2 ^ n)
    rw [ej, show j = n+1 by omega]
  have size : orderOf u ∣ Fintype.card (ZMod p)ˣ := orderOf_dvd_card
  rw [ZMod.card_units_eq_totient, Nat.totient_prime hp, ← orderOf_units] at size
  change orderOf x ∣ p - 1 at size
  rw [exactOrder] at size
  exact ⟨exactOrder, ((Nat.modEq_iff_dvd' hp.one_lt.le).mpr size).symm⟩

/-- nt.primes.one-mod-four.proof -/
theorem one : {p : ℕ | p.Prime ∧ p ≡ 1 [MOD 4]}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro b
  let n := max b 2
  let x := n.factorial
  have xp : 0 < x := Nat.factorial_pos _
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd (show x^2+1 ≠ 1 by
    have : 0 < x^2 := by positivity
    omega)
  have large : n < p := by
    by_contra! le
    have dx : p ∣ x := Nat.dvd_factorial hp.pos le
    exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_pow dx (by decide : 2 ≠ 0))).mp d)
  have sq : (x : ZMod p) ^ (2 ^ 1 : ℕ) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa using (ZMod.natCast_eq_zero_iff _ p).mpr d
  have step := period hp (by unfold n at large; omega) x 1 sq
  exact ⟨p, ⟨hp, step.2⟩, by unfold n at large; omega⟩

end Arche.Lessons.Primes.Progressions
