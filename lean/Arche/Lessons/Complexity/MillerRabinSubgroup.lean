import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic

/-!
# The subgroup that contains all numbers that are not witnesses

Steps 2 and 3 of the proof of the Miller-Rabin test.
-/

namespace Arche.Lessons.Complexity.MillerRabinSubgroup

open Finset

/-- The class `a` is not a witness, stated in `ℤ/n`. -/
def passes {n : ℕ} (a : ZMod n) (s m : ℕ) :=
  a^m = 1 ∨ ∃ i < s, a^(2^i*m) = -1

/-- Step 2. Bound the index at every prime divisor. -/
theorem indexBound {n p : ℕ} [Fact p.Prime] (hp : p ∣ n) (odd : 2 < p)
    (a : ZMod n) (m i : ℕ) (h : a^(2^i*m) = -1) : 2^(i+1) ∣ p-1 := by
  let x := ZMod.castHom hp (ZMod p) (a^m)
  have hx : x^(2^i) = -1 := by
    unfold x
    rw [← map_pow, ← pow_mul, mul_comm m, h, map_neg, map_one]
  have two : (2 : ZMod p) ≠ 0 := by
    have v := ZMod.val_natCast_of_lt odd
    norm_num at v
    intro e
    rw [e, ZMod.val_zero] at v
    omega
  have bad : x^(2^i) ≠ 1 := by
    rw [hx]
    intro e
    apply two
    have t := neg_add_cancel (1 : ZMod p)
    rw [e] at t
    simpa [one_add_one_eq_two] using t
  have good : x^(2^(i+1)) = 1 := by rw [pow_succ, pow_mul, hx]; norm_num
  have ord : orderOf x = 2^(i+1) := orderOf_eq_prime_pow bad good
  have nz : x ≠ 0 := by
    intro e
    rw [e, zero_pow (by positivity)] at good
    exact zero_ne_one good
  rw [← ord]
  exact ZMod.orderOf_dvd_card_sub_one nz


/-- `2^(i+1)` divides all `p − 1`. The largest such `i+1` is the number `ν` of the prose. -/
def common (n i : ℕ) := ∀ p : ℕ, p.Prime → p ∣ n → 2^(i+1) ∣ p-1

/-- Step 2. Construct the maximal shared
index ν−1 and put all passing residues in the indicated set of units. -/
theorem containment {n s m : ℕ} (hn : 3 ≤ n) (odd : Odd n) (hm : Odd m) :
    ∃ j, common n j ∧ (∀ i, common n i → i ≤ j) ∧
      ∀ a : ZMod n, passes a s m → IsUnit a ∧
        (a^(2^j*m) = 1 ∨ a^(2^j*m) = -1) := by
  classical
  have large (p : ℕ) (pr : p.Prime) (d : p ∣ n) : 2 < p := by
    have ne : p ≠ 2 := by
      intro eq
      subst p
      obtain ⟨k,hk⟩ := odd
      omega
    have := pr.two_le
    omega
  let S := (range n).filter (common n)
  have init : common n 0 := by
    intro p pr d
    obtain ⟨k,h⟩ := pr.odd_of_ne_two (large p pr d).ne'
    exact ⟨k,by norm_num; omega⟩
  have ne : S.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),init⟩⟩
  let j := S.max' ne
  have maximal (i : ℕ) (h : common n i) : i ≤ j := by
    have pr := Nat.minFac_prime (by omega : n ≠ 1)
    have d := Nat.minFac_dvd n
    have b := large _ pr d
    have l := Nat.le_of_dvd (by omega : 0 < n.minFac-1) (h _ pr d)
    have u := Nat.le_of_dvd (by omega : 0 < n) d
    have v := Nat.lt_two_pow_self (n := i+1)
    exact le_max' S i (mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩)
  refine ⟨j,(mem_filter.mp (S.max'_mem ne)).2,maximal,?_⟩
  intro a pass
  have mp : 0 < m := hm.pos
  rcases pass with one | ⟨i,_,minus⟩
  · exact ⟨IsUnit.of_pow_eq_one one mp.ne',.inl (by
      rw [mul_comm, pow_mul, one, one_pow])⟩
  have unit : IsUnit a := IsUnit.of_pow_eq_one
    (show a^((2^i*m)*2) = 1 by rw [pow_mul,minus]; norm_num) (by positivity)
  have le := maximal i (by
    intro p pr d
    let inst : Fact p.Prime := ⟨pr⟩
    exact indexBound d (large p pr d) a m i minus)
  refine ⟨unit,?_⟩
  rcases le.eq_or_lt with eq | lt
  · exact .inr (eq ▸ minus)
  left
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le lt
  rw [hk, pow_add, pow_succ, show 2^i * 2 * 2^k * m = (2^i*m)*2*2^k by ring,
    pow_mul, pow_mul, minus]
  norm_num

/-! ### Step 3: the size of the subgroup -/

/-- The subgroup `B`, for the exponent `e = 2^(ν-1) m`. -/
def liars (n e : ℕ) : Subgroup (ZMod n)ˣ where
  carrier := {x | x^e = 1 ∨ x^e = -1}
  one_mem' := .inl (one_pow e)
  mul_mem' := by
    rintro x y (hx | hx) (hy | hy) <;> simp [mul_pow, hx, hy]
  inv_mem' := by
    rintro x (hx | hx) <;> simp [inv_pow, hx]

/-- The number of solutions of `x^e = c`. -/
noncomputable def solutions {G : Type} [Monoid G] (e : ℕ) (c : G) := Nat.card {x : G // x^e = c}

/-- Chinese remainder theorem for the units. -/
noncomputable def split {n : ℕ} (hn : n ≠ 0) :
    (ZMod n)ˣ ≃* ∀ p : n.primeFactors, (ZMod ((p:ℕ) ^ n.factorization p))ˣ :=
  (Units.mapEquiv (ZMod.equivPi _ hn).toMulEquiv).trans MulEquiv.piUnits

lemma split_neg {n : ℕ} (hn : n ≠ 0) : split hn (-1) = fun _ => -1 := by
  funext p
  apply Units.ext
  change ZMod.equivPi _ hn (((-1 : (ZMod n)ˣ)) : ZMod n) p = _
  simp

/-- The solutions modulo `n` are the families of solutions modulo the prime powers. -/
lemma solutions_split {n : ℕ} (hn : n ≠ 0) (e : ℕ) (c : (ZMod n)ˣ) :
    solutions e c = ∏ p : n.primeFactors, solutions e (split hn c p) := by
  unfold solutions
  rw [← Nat.card_pi]
  refine Nat.card_congr (((split hn).toEquiv.subtypeEquiv fun x => ?_).trans
    (Equiv.subtypePiEquivPi (p := fun p y => y^e = split hn c p)))
  rw [← (split hn).injective.eq_iff, map_pow, funext_iff]
  rfl

section PrimePower
variable {p a j m : ℕ}

/-- `φ = 2^ν g k` with `g = gcd(m, φ)`. -/
lemma factor (hm : Odd m) {f : ℕ} (hf : 2^(j+1) ∣ f) : ∃ k, f = 2^(j+1) * m.gcd f * k := by
  have cop : Nat.Coprime (2^(j+1)) (m.gcd f) :=
    (Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hm)).coprime_dvd_right (Nat.gcd_dvd_left _ _)
  exact cop.mul_dvd_of_dvd_of_dvd hf (Nat.gcd_dvd_right _ _)

/-- `gcd(2^(ν-1) m, φ) = 2^(ν-1) g`. -/
lemma gcd_eq (hm : Odd m) {f : ℕ} (hf : 2^(j+1) ∣ f) : f.gcd (2^j*m) = 2^j * m.gcd f := by
  obtain ⟨t, rfl⟩ := hf
  have odd2 : Nat.Coprime m 2 := Nat.coprime_two_right.mpr hm
  rw [pow_succ, mul_assoc, Nat.gcd_mul_left, Nat.gcd_comm, mul_comm (2^j) (2*t),
    Nat.Coprime.gcd_mul_right_cancel_right _ (odd2.pow_right j).symm]

variable (hp : p.Prime) (two : 2 < p) (ha : a ≠ 0) (hm : Odd m) (hj : 2^(j+1) ∣ p-1)

include hp ha hj in
lemma totient_dvd : 2^(j+1) ∣ (p^a).totient := by
  rw [Nat.totient_prime_pow hp (Nat.pos_of_ne_zero ha)]
  exact hj.mul_left _

include hp two ha hm hj

/-- The equation `x^e = 1` in the cyclic group of units modulo `p^a`. -/
lemma solutions_one : solutions (2^j*m) (1 : (ZMod (p^a))ˣ) = 2^j * m.gcd (p^a).totient := by
  have : NeZero (p^a) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have := ZMod.isCyclic_units_of_prime_pow p hp two.ne' a
  have h := IsCyclic.card_powMonoidHom_ker (ZMod (p^a))ˣ (2^j*m)
  rw [Nat.card_eq_fintype_card (α := (ZMod (p^a))ˣ), ZMod.card_units_eq_totient,
    gcd_eq hm (totient_dvd hp ha hj)] at h
  exact h

/-- A generator raised to `φ/2^ν` has order `2^ν`, and its power is `−1`, as `m` is odd. -/
lemma minus_solution : ∃ y : (ZMod (p^a))ˣ, y^(2^j*m) = -1 := by
  classical
  have : NeZero (p^a) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have cyc := ZMod.isCyclic_units_of_prime_pow p hp two.ne' a
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod (p^a))ˣ)
  have ord : orderOf g = (p^a).totient := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient]
  obtain ⟨t, ht⟩ := totient_dvd hp ha hj
  have pos : 0 < (p^a).totient := Nat.totient_pos.mpr (NeZero.pos _)
  have tpos : t ≠ 0 := by rintro rfl; omega
  have ordz : orderOf (g^t) = 2^(j+1) := by
    rw [orderOf_pow_of_dvd tpos (by rw [ord, ht]; exact Dvd.intro_left _ rfl), ord, ht,
      Nat.mul_div_cancel _ (Nat.pos_of_ne_zero tpos)]
  let w := (g^t)^(2^j)
  have w2 : w^2 = 1 := by
    rw [← pow_mul, ← pow_succ, ← ordz, pow_orderOf_eq_one]
  have w1 : w ≠ 1 := by
    intro h
    have := Nat.le_of_dvd (by positivity) (ordz ▸ orderOf_dvd_of_pow_eq_one h)
    rw [pow_succ] at this
    have := Nat.two_pow_pos j
    omega
  have big : 2 < p^a := two.trans_le (Nat.le_self_pow ha p)
  have neg : (-1 : (ZMod (p^a))ˣ) ≠ 1 := by
    have : Fact (2 < p^a) := ⟨big⟩
    intro h
    exact ZMod.neg_one_ne_one (n := p^a) (by simpa using congrArg Units.val h)
  have only : w = -1 := by
    by_contra bad
    have le := IsCyclic.card_pow_eq_one_le (α := (ZMod (p^a))ˣ) (n := 2) (by decide)
    have three : ({1, -1, w} : Finset (ZMod (p^a))ˣ).card = 3 :=
      card_eq_three.mpr ⟨1, -1, w, neg.symm, w1.symm, Ne.symm bad, rfl⟩
    have sub : ({1, -1, w} : Finset (ZMod (p^a))ˣ) ⊆ univ.filter fun x => x^2 = 1 := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp [w2]
    have := card_le_card sub
    omega
  exact ⟨g^t, by rw [pow_mul, show (g^t)^(2^j) = -1 from only, hm.neg_one_pow]⟩

/-- The equation with `−1` has as many solutions as the equation with `1`. -/
lemma solutions_neg : solutions (2^j*m) (-1 : (ZMod (p^a))ˣ) = 2^j * m.gcd (p^a).totient := by
  obtain ⟨y, hy⟩ := minus_solution hp two ha hm hj
  rw [← solutions_one hp two ha hm hj]
  refine Nat.card_congr ((Equiv.mulLeft y⁻¹).subtypeEquiv fun x => ?_)
  rw [Equiv.coe_mulLeft, mul_pow, inv_pow, hy, inv_mul_eq_one, eq_comm]
end PrimePower

/-- Step 3: `|B| = 2 ∏ 2^(ν-1) g_p`. -/
theorem card_liars {n j m : ℕ} (hn : 3 ≤ n) (odd : Odd n) (hm : Odd m) (hj : common n j) :
    Nat.card (liars n (2^j*m)) =
      2 * ∏ p ∈ n.primeFactors, 2^j * m.gcd (p^n.factorization p).totient := by
  have hn0 : n ≠ 0 := by omega
  have : Fact (2 < n) := ⟨by omega⟩
  have : NeZero n := ⟨hn0⟩
  have dis : Disjoint (fun x : (ZMod n)ˣ => x^(2^j*m) = 1) (fun x => x^(2^j*m) = -1) := by
    rw [Pi.disjoint_iff]
    intro x
    rw [Prop.disjoint_iff]
    by_contra h
    have e := h.1.symm.trans h.2
    exact ZMod.neg_one_ne_one (n := n) (by simpa using (congrArg Units.val e).symm)
  have sum : Nat.card (liars n (2^j*m)) =
      solutions (2^j*m) (1 : (ZMod n)ˣ) + solutions (2^j*m) (-1 : (ZMod n)ˣ) := by
    classical
    unfold solutions
    rw [← Nat.card_sum]
    exact Nat.card_congr (subtypeOrEquiv _ _ dis)
  have data (p : n.primeFactors) : (p:ℕ).Prime ∧ 2 < (p:ℕ) ∧ n.factorization p ≠ 0 ∧
      2^(j+1) ∣ (p:ℕ)-1 := by
    have pr := Nat.prime_of_mem_primeFactors p.2
    have d := Nat.dvd_of_mem_primeFactors p.2
    refine ⟨pr, ?_, (pr.factorization_pos_of_dvd hn0 d).ne', hj p pr d⟩
    have ne : (p:ℕ) ≠ 2 := fun h => by
      rw [h] at d
      obtain ⟨k, hk⟩ := odd
      omega
    have := pr.two_le
    omega
  rw [sum, solutions_split hn0, solutions_split hn0, map_one, split_neg, two_mul,
    ← prod_coe_sort n.primeFactors]
  congr 1 <;> refine prod_congr rfl fun p _ => ?_
  · exact solutions_one (data p).1 (data p).2.1 (data p).2.2.1 hm (data p).2.2.2
  · exact solutions_neg (data p).1 (data p).2.1 (data p).2.2.1 hm (data p).2.2.2

lemma totient_split {n : ℕ} (hn : n ≠ 0) :
    n.totient = ∏ p ∈ n.primeFactors, (p^n.factorization p).totient := by
  have : NeZero n := ⟨hn⟩
  rw [← ZMod.card_units_eq_totient, ← Nat.card_eq_fintype_card, Nat.card_congr (split hn).toEquiv,
    Nat.card_pi, ← prod_coe_sort n.primeFactors]
  refine prod_congr rfl fun p _ => ?_
  have : NeZero ((p:ℕ)^n.factorization p) :=
    ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

/-- Step 3: `φ(n) / |B| = 2^(r-1) k₁ ⋯ k_r`, where `φ_p = 2^ν g_p k_p`. -/
theorem ratio {n j m : ℕ} (hn : 3 ≤ n) (odd : Odd n) (hm : Odd m) (hj : common n j) :
    ∃ k : ℕ → ℕ, (∀ p ∈ n.primeFactors, (p^n.factorization p).totient =
        2^(j+1) * m.gcd (p^n.factorization p).totient * k p) ∧
      n.totient = Nat.card (liars n (2^j*m)) *
        (2^(n.primeFactors.card-1) * ∏ p ∈ n.primeFactors, k p) := by
  have ex (p : ℕ) : ∃ k, p ∈ n.primeFactors → (p^n.factorization p).totient =
      2^(j+1) * m.gcd (p^n.factorization p).totient * k := by
    by_cases hp : p ∈ n.primeFactors
    · have pr := Nat.prime_of_mem_primeFactors hp
      have d := Nat.dvd_of_mem_primeFactors hp
      have dv : 2^(j+1) ∣ (p^n.factorization p).totient := by
        rw [Nat.totient_prime_pow pr (pr.factorization_pos_of_dvd (by omega) d)]
        exact (hj p pr d).mul_left _
      obtain ⟨k, hk⟩ := factor hm dv
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose k hk using ex
  refine ⟨k, hk, ?_⟩
  have r : n.primeFactors.card = n.primeFactors.card - 1 + 1 := by
    have : 0 < n.primeFactors.card := card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
    omega
  have twos : (2:ℕ)^n.primeFactors.card = 2 * 2^(n.primeFactors.card-1) := by
    rw [← pow_succ', ← r]
  rw [totient_split (by omega), card_liars hn odd hm hj]
  calc
    _ = ∏ p ∈ n.primeFactors, 2 * (2^j * m.gcd (p^n.factorization p).totient) * k p :=
      prod_congr rfl fun p hp => (hk p hp).trans (by ring)
    _ = _ := by
      rw [prod_mul_distrib, prod_mul_distrib, prod_const, twos]
      ring

end Arche.Lessons.Complexity.MillerRabinSubgroup
