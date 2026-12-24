import Mathlib
import Arche.Lessons.ArithmeticFunctions.DivisorFunctions

namespace Arche.Lessons.ArithmeticFunctions.Perfect
open Finset
open scoped ArithmeticFunction
open Arche.Lessons.ArithmeticFunctions.Multiplicative

open Arche.Lessons.ArithmeticFunctions.DivisorFunctions

lemma twoPart (j m : ℕ) (hm : Odd m) :
    sigma (2^j*m) = (2^(j+1)-1)*sigma m := by
  rw [sigmaMult.2 (hm.coprime_two_left.pow_left _), (powers Nat.prime_two j).2.2]
  simp

lemma euclid (j : ℕ) (hq : (2^(j+1)-1).Prime) :
    (2^j*(2^(j+1)-1)).Perfect := by
  let q := 2^(j+1)-1
  have pos : 0 < 2^j := by positivity
  have odd : Odd q := by
    refine ⟨2^j-1, ?_⟩
    unfold q
    rw [pow_succ]
    omega
  have sq : sigma q = q+1 := by
    rw [sigmaSum, hq.divisors, sum_insert (by simpa using hq.ne_one.symm), sum_singleton, add_comm]
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul (Nat.mul_pos pos hq.pos)]
  change sigma (2^j*q) = _
  rw [twoPart j q odd, sq, show q+1 = 2^(j+1) by unfold q; rw [Nat.sub_add_cancel (show 1 ≤ 2^(j+1) by rw [pow_succ]; omega)]]
  change q * 2^(j+1) = 2*(2^j*q)
  ring

lemma oddPart {j m : ℕ} (hm : Odd m) (h : (2^j*m).Perfect) :
    ∃ c : ℕ, 0 < c ∧ m = (2^(j+1)-1)*c ∧ sigma m = m+c := by
  have e : sigma (2^j*m) = 2*(2^j*m) :=
    (Nat.perfect_iff_sum_divisors_eq_two_mul h.2).mp h
  rw [twoPart j m hm, ← mul_assoc, mul_comm 2, ← pow_succ] at e
  let q := 2^(j+1)-1
  have pos : 0 < 2^j := by positivity
  have eq : 2^(j+1) = q+1 := by unfold q; rw [pow_succ]; omega
  have cop : q.Coprime (2^(j+1)) := by rw [eq, Nat.coprime_self_add_right]; simp
  obtain ⟨c,hc⟩ := cop.dvd_of_dvd_mul_left (show q ∣ 2^(j+1)*m from ⟨sigma m,e.symm⟩)
  have cp : 0 < c := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0,mul_zero] at hc
    rw [hc] at hm
    exact absurd hm (by decide)
  refine ⟨c,cp,hc,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (show 0 < q by rw [pow_succ] at eq; omega)
  calc
    _ = 2^(j+1)*m := e
    _ = q*(m+c) := by rw [eq, hc]; ring

lemma onlyTwo {m c : ℕ} (cp : 0 < c) (lt : c < m) (cd : c ∣ m) (s : sigma m = m+c) :
    c = 1 ∧ m.Prime := by
  have mn : m ≠ 0 := by omega
  have only (d : ℕ) (hd : d ∣ m) : d = c ∨ d = m := by
    by_contra! bad
    have sub : ({d,c,m} : Finset ℕ) ⊆ m.divisors := by
      intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl|rfl|rfl <;> simp [Nat.mem_divisors, *]
    have bound : ∑ i ∈ ({d,c,m} : Finset ℕ), i ≤ sigma m :=
      sum_le_sum_of_subset_of_nonneg sub (by intros; omega)
    rw [sum_insert (by simp [bad.1,bad.2]), sum_insert (by simp [lt.ne]),sum_singleton] at bound
    have := Nat.pos_of_dvd_of_pos hd (by omega)
    omega
  have c1 := ((only 1 (one_dvd _)).resolve_right (by omega)).symm
  refine ⟨c1,?_⟩
  by_contra bad
  obtain ⟨d,hd,h1,h2⟩ := (Nat.not_prime_iff_exists_dvd_ne (by omega)).mp bad
  exact h1 (((only d hd).resolve_right h2).trans c1)

/-- nt.functions.perfect.proof (a), Euclid's construction and the converse. -/
theorem evenPerfect {n : ℕ} (hn : 2 ≤ n) (he : Even n) :
    n.Perfect ↔ ∃ k : ℕ, 2 ≤ k ∧ (2^k-1).Prime ∧ n = 2^(k-1)*(2^k-1) := by
  constructor
  · intro h
    obtain ⟨j,m,hm,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (show n ≠ 0 by omega)
    have jp : 1 ≤ j := by
      by_contra! b
      simp [show j = 0 by omega, Nat.not_even_iff_odd.mpr hm] at he
    obtain ⟨c,cp,mc,s⟩ := oddPart hm h
    have low : 4 ≤ 2^(j+1) := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ j+1 by omega)
    have lt : c < m := by nlinarith [show 3 ≤ 2^(j+1)-1 by omega]
    obtain ⟨rfl,mp⟩ := onlyTwo cp lt (by rw [mc]; exact dvd_mul_left ..) s
    rw [mul_one] at mc
    exact ⟨j+1,by omega,mc ▸ mp,by rw [Nat.add_sub_cancel,mc]⟩
  · rintro ⟨k,hk,hq,rfl⟩
    cases k with
    | zero => omega
    | succ j => exact euclid j hq

/-- nt.functions.perfect.proof (b), split the geometric series for a composite exponent. -/
theorem exponentPrime {k : ℕ} (hk : 2 ≤ k) (hq : (2^k-1).Prime) : k.Prime := by
  by_contra bad
  obtain ⟨a,b,ha,hb,e⟩ := (Nat.not_prime_iff_exists_mul_eq hk).mp bad
  have al : 2 ≤ a := by by_contra! h; interval_cases a <;> simp_all
  have bl : 2 ≤ b := by by_contra! h; interval_cases b <;> simp_all
  let x := 2^a
  have xl : 4 ≤ x := Nat.pow_le_pow_right (by decide : 0 < 2) al
  have series : 1+x ≤ ∑ i ∈ range b, x^i := by
    have t : ∑ i ∈ range 2, x^i ≤ ∑ i ∈ range b, x^i :=
      sum_le_sum_of_subset_of_nonneg (range_mono bl) (by intros; omega)
    simpa [sum_range_succ] using t
  rw [← e,pow_mul,← geom_sum_mul_of_one_le (show 1 ≤ x by omega)] at hq
  exact Nat.not_prime_mul (by omega) (by omega) hq

lemma oneEven {s : Finset ℕ} (f : ℕ → ℕ) {n : ℕ} (hn : Odd n)
    (e : ∏ p ∈ s, f p = 2*n) :
    ∃ p ∈ s, 2 ∣ f p ∧ ¬4 ∣ f p ∧ ∀ q ∈ s.erase p, ¬2 ∣ f q := by
  have ex : ∃ p ∈ s, 2 ∣ f p := by
    by_contra! h
    have cp : Nat.Coprime 2 (∏ p ∈ s, f p) := Nat.coprime_prod_right_iff.mpr
      fun p hp => Nat.prime_two.coprime_iff_not_dvd.mpr (h p hp)
    rw [e,Nat.coprime_two_left] at cp
    rw [Nat.odd_iff] at cp
    omega
  obtain ⟨p,hp,d⟩ := ex
  have no : ¬4 ∣ ∏ p ∈ s, f p := by rw [e]; rw [Nat.odd_iff] at hn; omega
  refine ⟨p,hp,d,fun h => no (h.trans (dvd_prod_of_mem f hp)), fun q hq h => no ?_⟩
  rw [← mul_prod_erase s f hp]
  exact Nat.mul_dvd_mul d (h.trans (dvd_prod_of_mem f hq))

lemma sumMod {p r : ℕ} (h : p ≡ 1 [MOD r]) (k : ℕ) :
    (∑ i ∈ range k, p^i) ≡ k [MOD r] := by
  induction k with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    rw [sum_range_succ]
    exact ih.add (by simpa using h.pow k : p^k ≡ 1 [MOD r])

lemma paired (p b : ℕ) :
    (∑ i ∈ range (2*b+1+1), p^i) = (1+p)*∑ i ∈ range (b+1), p^(2*i) := by
  induction b with
  | zero => simp [sum_range_succ]
  | succ b ih =>
    rw [show 2*(b+1)+1+1 = 2*b+1+1+1+1 by omega, sum_range_succ, sum_range_succ, ih,
      sum_range_succ (n := b+1), show 2*(b+1) = 2*b+1+1 by omega, pow_succ p (2*b+1+1)]
    ring

lemma special {p a : ℕ} (pp : p.Prime) (po : Odd p) (ao : Odd a)
    (d : 2 ∣ sigma (p^a)) (nd : ¬4 ∣ sigma (p^a)) : p%4 = 1 ∧ a%4 = 1 := by
  rw [(powers pp a).2.1] at d nd
  have pm : p%4 = 1 := by
    by_contra h
    rw [Nat.odd_iff] at po
    obtain ⟨b,rfl⟩ := ao
    rw [paired] at nd
    exact nd (dvd_mul_of_dvd_left (show 4 ∣ 1+p by omega) _)
  have e := sumMod (show p ≡ 1 [MOD 4] from pm) (a+1)
  unfold Nat.ModEq at e
  exact ⟨pm, by omega⟩

/-- x.nt.functions.odd-perfect.solution, isolate the even divisor sum and pair its terms. -/
theorem oddPerfect {n : ℕ} (ho : Odd n) (h : n.Perfect) :
    (∃ p a m : ℕ, n = p^a*m^2 ∧ p.Prime ∧ 0 < a ∧ 0 < m ∧ ¬p ∣ m ∧ p%4 = 1 ∧ a%4 = 1) ∧ n%4 = 1 := by
  have hn := h.2.ne'
  let k := n.factorization
  let f := fun p : ℕ => sigma (p^k p)
  have prod : ∏ p ∈ n.primeFactors, f p = 2*n :=
    (expand sigmaMult hn).symm.trans ((Nat.perfect_iff_sum_divisors_eq_two_mul h.2).mp h)
  obtain ⟨p,hp,d,nd,rest⟩ := oneEven f ho prod
  have oddq (q : ℕ) (hq : q ∈ n.primeFactors) : Odd q :=
    Nat.coprime_two_left.mp (ho.coprime_two_left.coprime_dvd_right (Nat.dvd_of_mem_primeFactors hq))
  have parity (q : ℕ) (hq : q ∈ n.primeFactors) : 2 ∣ f q ↔ Odd (k q) := by
    have e := sumMod (show q ≡ 1 [MOD 2] from Nat.odd_iff.mp (oddq q hq)) (k q+1)
    unfold Nat.ModEq at e
    unfold f
    rw [(powers (Nat.prime_of_mem_primeFactors hq) _).2.1, Nat.odd_iff]
    omega
  have ao := (parity p hp).mp d
  let s := n.primeFactors.erase p
  let m := ∏ q ∈ s, q^(k q / 2)
  have sq : m^2 = ∏ q ∈ s, q^k q := by
    unfold m
    rw [← prod_pow]
    refine prod_congr rfl fun q hq => ?_
    have ev := mt (parity q (mem_of_mem_erase hq)).mpr (rest q hq)
    rw [Nat.odd_iff] at ev
    rw [← pow_mul, show k q / 2 * 2 = k q by omega]
  have shape : n = p^k p * m^2 := by
    rw [sq]
    exact (Nat.prod_primeFactors_pow_factorization hn).trans
      (mul_prod_erase _ (fun q => q^k q) hp).symm
  have pp := Nat.prime_of_mem_primeFactors hp
  have cop : p.Coprime m := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    exact ((Nat.coprime_primes pp (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hq))).mpr
      (ne_of_mem_erase hq).symm).pow_right _
  obtain ⟨pm,am⟩ := special pp (oddq p hp) ao d nd
  refine ⟨⟨p,k p,m,shape,pp,exponent hp,?_,pp.coprime_iff_not_dvd.mp cop,pm,am⟩,?_⟩
  · by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0, zero_pow (by decide : 2 ≠ 0), mul_zero] at shape
    exact hn shape
  have mo : Odd m := Nat.coprime_two_left.mp (ho.coprime_two_left.coprime_dvd_right
    (by rw [shape,pow_two]; exact dvd_mul_of_dvd_right (dvd_mul_right ..) _))
  have ms : m^2 ≡ 1 [MOD 4] := by
    obtain ⟨b,eb⟩ := mo
    rw [eb, show (2*b+1)^2 = 1+4*(b^2+b) by ring]
    simp [Nat.ModEq]
  rw [shape]
  change p^k p * m^2 ≡ 1 [MOD 4]
  simpa using ((show p ≡ 1 [MOD 4] from pm).pow (k p)).mul ms

/-- nt.functions.perfect.proof, both directions and primality of the exponent. -/
theorem characterization :
    (∀ n : ℕ, 2 ≤ n → Even n → (n.Perfect ↔
      ∃ k : ℕ, 2 ≤ k ∧ (2^k-1).Prime ∧ n = 2^(k-1)*(2^k-1))) ∧
    (∀ k : ℕ, 2 ≤ k → (2^k-1).Prime → k.Prime) :=
  ⟨fun _ => evenPerfect, fun _ => exponentPrime⟩

end Arche.Lessons.ArithmeticFunctions.Perfect
