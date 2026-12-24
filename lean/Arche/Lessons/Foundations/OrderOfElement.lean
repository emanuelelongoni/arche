import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Foundations.OrderOfElement

variable {G : Type*} [Group G]

def LeastPositiveExponent (g : G) (n : ℤ) : Prop :=
  0 < n ∧ g ^ n = 1 ∧ ∀ k : ℤ, 0 < k → g ^ k = 1 → n ≤ k

def NoPositiveExponent (g : G) : Prop :=
  ∀ k : ℤ, 0 < k → g ^ k ≠ 1

-- grp.foundations.order-of-element.proof-divide-by-the-least-exponent
theorem exponentCriterion (g : G) (n : ℤ) (hn : LeastPositiveExponent g n) (k : ℤ) :
    g ^ k = 1 ↔ n ∣ k := by
  obtain ⟨pos, period, least⟩ := hn
  constructor
  · intro hk
    let q := k / n
    let r := k % n
    have split : k = n * q + r := (Int.mul_ediv_add_emod k n).symm
    have hr : r = k + n * (-q) := by linarith
    have hpow : g ^ r = 1 := by rw [hr, zpow_add, zpow_mul, hk, period, one_zpow, mul_one]
    have hr0 : 0 ≤ r := Int.emod_nonneg _ (ne_of_gt pos)
    have hrn : r < n := Int.emod_lt_of_pos _ pos
    have hz : r = 0 := by
      by_contra h
      have := least r (by omega) hpow
      omega
    exact ⟨q, by simpa only [hz, add_zero] using split⟩
  · rintro ⟨q, rfl⟩
    rw [zpow_mul, period, one_zpow]

theorem infiniteExponentCriterion (g : G) (h : NoPositiveExponent g) (k : ℤ) :
    g ^ k = 1 ↔ k = 0 := by
  constructor
  · intro hk
    have hn : g ^ (-k) = 1 := by rw [zpow_neg, hk, inv_one]
    by_contra hne
    rcases lt_or_gt_of_ne hne with neg | pos
    · exact h (-k) (by omega) hn
    · exact h k pos hk
  · rintro rfl
    exact zpow_zero g

-- grp.foundations.distinct-powers.proof-reduce-to-one-power
theorem powersEqualIff (g : G) (i j : ℤ) : g ^ i = g ^ j ↔ g ^ (i - j) = 1 := by
  constructor
  · intro h
    rw [zpow_sub, h, mul_inv_cancel]
  · intro h
    have hr := congrArg (fun x : G => x * g ^ j) h
    simpa only [zpow_sub, mul_assoc, inv_mul_cancel, mul_one, one_mul] using hr

theorem finitePowers (g : G) (n : ℤ) (hn : LeastPositiveExponent g n) :
    (Function.Injective fun i : {i : ℤ // 0 ≤ i ∧ i < n} => g ^ i.val) ∧
    ∀ k : ℤ, g ^ k = g ^ (k % n) := by
  constructor
  · intro i j h
    have hd := (exponentCriterion g n hn _).mp ((powersEqualIff g _ _).mp h)
    have hi := i.property
    have hj := j.property
    apply Subtype.ext
    have h₁ : i.val % n = i.val := Int.emod_eq_of_lt hi.1 hi.2
    have h₂ : j.val % n = j.val := Int.emod_eq_of_lt hj.1 hj.2
    have hm : i.val ≡ j.val [ZMOD n] := Int.modEq_iff_dvd.mpr (by
      obtain ⟨d, hd⟩ := hd
      refine ⟨-d, ?_⟩
      rw [mul_neg, ← hd]
      omega)
    exact h₁.symm.trans (Eq.trans (show i.val % n = j.val % n from hm) h₂)
  · intro k
    apply (powersEqualIff g _ _).mpr
    apply (exponentCriterion g n hn _).mpr
    exact ⟨k / n, by have := Int.mul_ediv_add_emod k n; omega⟩

theorem infinitePowers (g : G) (h : NoPositiveExponent g) :
    Function.Injective fun i : ℤ => g ^ i := by
  intro i j eq
  have := (infiniteExponentCriterion g h _).mp ((powersEqualIff g i j).mp eq)
  omega

-- grp.foundations.finite-group-is-torsion.proof-two-powers-coincide
theorem finiteGroupHasPositiveExponent [Fintype G] (g : G) :
    ∃ k : ℤ, 0 < k ∧ k ≤ Fintype.card G ∧ g ^ k = 1 := by
  let p (i : Fin (Fintype.card G + 1)) := g ^ (i.val : ℤ)
  have noInjection : ¬ Function.Injective p := by
    intro h
    have bound := Fintype.card_le_of_injective p h
    rw [Fintype.card_fin] at bound
    omega
  obtain ⟨i, j, h, hn⟩ := Function.not_injective_iff.mp noInjection
  have step (i j : Fin (Fintype.card G + 1)) (hij : j < i) (hp : p i = p j) :
      ∃ k : ℤ, 0 < k ∧ k ≤ Fintype.card G ∧ g ^ k = 1 := by
    have hi := i.isLt
    have hj := j.isLt
    refine ⟨(i.val : ℤ) - j.val, by exact_mod_cast sub_pos.mpr (show (j.val : ℤ) < i.val by
      exact_mod_cast hij), ?_, (powersEqualIff g _ _).mp hp⟩
    omega
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · exact step j i hlt h.symm
  · exact step i j hgt h

-- grp.foundations.order-of-power.proof-solve-the-divisibility
theorem orderOfPowerByDivisibility (g : G) (n k : ℤ) (hn : LeastPositiveExponent g n) :
    LeastPositiveExponent (g ^ k) (n / (Int.gcd n k : ℤ)) := by
  let d : ℤ := Int.gcd n k
  obtain ⟨n', hn'⟩ := Int.gcd_dvd_left n k
  obtain ⟨k', hk'⟩ := Int.gcd_dvd_right n k
  change n = d * n' at hn'
  change k = d * k' at hk'
  have hd : 0 < d := by
    have hnn := hn.1
    by_contra! h
    have hzero : d = 0 := le_antisymm h (Int.natCast_nonneg _)
    rw [hzero, zero_mul] at hn'
    omega
  have hpos : 0 < n' := pos_of_mul_pos_right (hn' ▸ hn.1) hd.le
  have hquot : n / d = n' := by rw [hn', Int.mul_ediv_cancel_left _ (ne_of_gt hd)]
  have hbez := Int.gcd_eq_gcd_ab n k
  let u := Int.gcdA n k
  let v := Int.gcdB n k
  have ha : 1 = n' * u + k' * v := by
    apply mul_left_cancel₀ (ne_of_gt hd)
    calc
      d * 1 = n * u + k * v := by simpa only [mul_one] using hbez
      _ = d * (n' * u + k' * v) := by rw [hn', hk']; ring
  have criteria (m : ℤ) : (g ^ k) ^ m = 1 ↔ n' ∣ m := by
    rw [← zpow_mul, exponentCriterion g n hn]
    rw [hn', hk', mul_assoc]
    constructor
    · rintro ⟨x, hx⟩
      have heq : k' * m = n' * x := mul_left_cancel₀ (ne_of_gt hd) (by simpa only [mul_assoc] using hx)
      refine ⟨u * m + v * x, ?_⟩
      calc
        m = (n' * u + k' * v) * m := by rw [← ha, one_mul]
        _ = n' * (u * m) + v * (k' * m) := by ring
        _ = n' * (u * m + v * x) := by rw [heq]; ring
    · rintro ⟨x, rfl⟩
      exact ⟨k' * x, by ring⟩
  change LeastPositiveExponent (g ^ k) (n / d)
  rw [hquot]
  refine ⟨hpos, (criteria _).mpr (dvd_refl _), ?_⟩
  intro m hm he
  exact Int.le_of_dvd hm ((criteria m).mp he)

theorem powerOfInfiniteOrder (g : G) (h : NoPositiveExponent g) (k : ℤ) (hk : k ≠ 0) :
    NoPositiveExponent (g ^ k) := by
  intro m hm hp
  rw [← zpow_mul] at hp
  have := (infiniteExponentCriterion g h _).mp hp
  exact (ne_of_gt hm) ((mul_eq_zero.mp this).resolve_left hk)

-- grp.foundations.order-of-power.proof-divisor-case-then-bezout
theorem orderOfDivisorPower (g : G) (d s : ℤ) (hd : 0 < d) (hs : 0 < s)
    (h : LeastPositiveExponent g (d * s)) : LeastPositiveExponent (g ^ d) s := by
  refine ⟨hs, by rw [← zpow_mul]; exact h.2.1, ?_⟩
  intro m hm he
  rw [← zpow_mul] at he
  have bound := h.2.2 (d * m) (mul_pos hd hm) he
  exact le_of_mul_le_mul_left bound hd

private theorem powersOfEachOther (x y : G) (n u v : ℤ)
    (h : LeastPositiveExponent x n) (hy : y = x ^ u) (hx : x = y ^ v) :
    LeastPositiveExponent y n := by
  have e : y ^ n = 1 := by
    rw [hy, ← zpow_mul, mul_comm u n, zpow_mul, h.2.1, one_zpow]
  refine ⟨h.1, e, ?_⟩
  intro m hm he
  apply h.2.2 m hm
  rw [hx, ← zpow_mul, mul_comm v m, zpow_mul, he, one_zpow]

theorem orderOfPowerByBezout (g : G) (n k : ℤ) (hn : LeastPositiveExponent g n) :
    LeastPositiveExponent (g ^ k) (n / (Int.gcd n k : ℤ)) := by
  let d : ℤ := Int.gcd n k
  obtain ⟨n', hn'⟩ := Int.gcd_dvd_left n k
  obtain ⟨k', hk'⟩ := Int.gcd_dvd_right n k
  change n = d * n' at hn'
  change k = d * k' at hk'
  have hd : 0 < d := by
    have hn0 := hn.1
    by_contra! h
    have hzero : d = 0 := le_antisymm h (Int.natCast_nonneg _)
    rw [hzero, zero_mul] at hn'
    omega
  have hs : 0 < n' := pos_of_mul_pos_right (hn' ▸ hn.1) hd.le
  have hdorder : LeastPositiveExponent (g ^ d) n' :=
    orderOfDivisorPower g d n' hd hs (hn' ▸ hn)
  have hp : g ^ k = (g ^ d) ^ k' := by rw [← zpow_mul, ← hk']
  have hp' : g ^ d = (g ^ k) ^ Int.gcdB n k := by
    calc
      g ^ d = g ^ (n * Int.gcdA n k + k * Int.gcdB n k) := congrArg (fun m : ℤ => g ^ m) (Int.gcd_eq_gcd_ab n k)
      _ = (g ^ n) ^ Int.gcdA n k * (g ^ k) ^ Int.gcdB n k := by rw [zpow_add, ← zpow_mul, ← zpow_mul]
      _ = _ := by rw [hn.2.1, one_zpow, one_mul]
  change LeastPositiveExponent (g ^ k) (n / d)
  rw [hn', Int.mul_ediv_cancel_left _ (ne_of_gt hd)]
  exact powersOfEachOther _ _ n' k' (Int.gcdB n k) hdorder hp hp'

-- grp.foundations.order-of-conjugate.proof-conjugate-the-powers
theorem conjugateNatPower (x g : G) (k : ℕ) :
    (x * g * x⁻¹) ^ k = x * g ^ k * x⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, pow_succ]; simp only [mul_assoc, inv_mul_cancel_left]

theorem conjugatePower (x g : G) (k : ℤ) :
    (x * g * x⁻¹) ^ k = x * g ^ k * x⁻¹ := by
  cases k with
  | ofNat k =>
    change (x * g * x⁻¹) ^ (k : ℤ) = x * g ^ (k : ℤ) * x⁻¹
    simpa only [zpow_natCast] using conjugateNatPower x g k
  | negSucc k =>
    rw [show (Int.negSucc k : ℤ) = -((k + 1 : ℕ) : ℤ) by omega]
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, conjugateNatPower, mul_inv_rev,
      mul_inv_rev, inv_inv, mul_assoc]

theorem conjugateExponents (x g : G) (k : ℤ) :
    (x * g * x⁻¹) ^ k = 1 ↔ g ^ k = 1 := by
  rw [conjugatePower]
  constructor
  · intro h
    have pulled := congrArg (fun y => x⁻¹ * y * x) h
    simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one, one_mul] using pulled
  · intro h
    rw [h, mul_one, mul_inv_cancel]

theorem inverseExponents (g : G) (k : ℤ) : g⁻¹ ^ k = 1 ↔ g ^ k = 1 := by
  rw [inv_zpow, inv_eq_one]

theorem swappedProductsHaveSameExponents (a b : G) (k : ℤ) :
    (b * a) ^ k = 1 ↔ (a * b) ^ k = 1 := by
  have h := conjugateExponents a⁻¹ (a * b) k
  rw [inv_inv, inv_mul_cancel_left] at h
  exact h

-- grp.foundations.order-of-conjugate.proof-conjugation-is-an-automorphism
private def conjugation (x : G) : G ≃ G where
  toFun y := x * y * x⁻¹
  invFun y := x⁻¹ * y * x
  left_inv y := by
    change x⁻¹ * (x * y * x⁻¹) * x = y
    rw [← mul_assoc x⁻¹, ← mul_assoc x⁻¹, inv_mul_cancel, one_mul, inv_mul_cancel_right]
  right_inv y := by
    change x * (x⁻¹ * y * x) * x⁻¹ = y
    rw [← mul_assoc x, ← mul_assoc x, mul_inv_cancel, one_mul, mul_inv_cancel_right]

private theorem isomorphismExponents {H : Type*} [Group H] (f : G ≃ H)
    (mul : ∀ a b, f (a * b) = f a * f b) (g : G) (k : ℕ) :
    f g ^ k = 1 ↔ g ^ k = 1 := by
  have h₁ : f (1 : G) = 1 := by
    have he := mul 1 1
    rw [one_mul] at he
    have hc := congrArg (fun y => (f 1)⁻¹ * y) he
    simpa only [inv_mul_cancel, ← mul_assoc, one_mul, eq_comm] using hc
  have hpow (k : ℕ) : f (g ^ k) = f g ^ k := by
    induction k with
    | zero => simpa only [pow_zero] using h₁
    | succ k ih => rw [pow_succ, pow_succ, mul, ih]
  rw [← hpow, ← h₁, f.injective.eq_iff]

theorem conjugateExponentsViaIsomorphism (x g : G) (k : ℕ) :
    (x * g * x⁻¹) ^ k = 1 ↔ g ^ k = 1 := by
  apply isomorphismExponents (conjugation x)
  intro y z
  change x * (y * z) * x⁻¹ = (x * y * x⁻¹) * (x * z * x⁻¹)
  simp only [mul_assoc, inv_mul_cancel_left]

section Pairing

open Finset

-- The two-element sets in the lesson are indexed by the sets themselves.
-- Membership of y in the pair of x forces the pair of y to be the same.
private theorem countByPairs {T : Type*} [DecidableEq T] (f : T → T)
    (invol : Function.Involutive f) (s : Finset T)
    (closed : ∀ x ∈ s, f x ∈ s) (moves : ∀ x ∈ s, x ≠ f x) : Even s.card := by
  let pair (x : T) : Finset T := {x, f x}
  let pairs := s.image pair
  have same (x y : T) (hy : y ∈ pair x) : pair y = pair x := by
    change y ∈ ({x, f x} : Finset T) at hy
    rcases (by simpa only [mem_insert, mem_singleton] using hy : y = x ∨ y = f x) with rfl | rfl
    · rfl
    · simp [pair, invol x, pair_comm]
  have covers : pairs.biUnion id = s := by
    ext x
    simp only [mem_biUnion, id_eq]
    constructor
    · rintro ⟨p, hp, hx⟩
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hp
      change x ∈ ({y, f y} : Finset T) at hx
      rcases (by simpa only [mem_insert, mem_singleton] using hx : x = y ∨ x = f y) with rfl | rfl
      · exact hy
      · exact closed _ hy
    · intro hx
      exact ⟨pair x, mem_image.mpr ⟨x, hx, rfl⟩, mem_insert_self _ _⟩
  have disjoint : (pairs : Set (Finset T)).PairwiseDisjoint id := by
    intro p hp q hq neq
    change Disjoint p q
    apply Finset.disjoint_left.mpr
    intro x hxp hxq
    change p ∈ pairs at hp
    change q ∈ pairs at hq
    obtain ⟨y, _, rfl⟩ := mem_image.mp hp
    obtain ⟨z, _, rfl⟩ := mem_image.mp hq
    exact neq ((same _ _ hxp).symm.trans (same _ _ hxq))
  have cardPair (p : Finset T) (hp : p ∈ pairs) : p.card = 2 := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    change ({x, f x} : Finset T).card = 2
    rw [card_insert_of_notMem (by simpa only [mem_singleton] using moves x hx), card_singleton]
  refine ⟨pairs.card, ?_⟩
  rw [← covers, card_biUnion disjoint]
  change (∑ p ∈ pairs, p.card) = _
  rw [sum_congr rfl fun p hp => cardPair p hp, sum_const, Nat.nsmul_eq_mul, Nat.mul_two]

theorem squareOneIffInverse (x : G) : x ^ (2 : ℕ) = 1 ↔ x = x⁻¹ := by
  rw [pow_two]
  constructor
  · intro h
    have := congrArg (fun y => x⁻¹ * y) h
    simpa only [← mul_assoc, inv_mul_cancel, one_mul, mul_one] using this
  · intro h
    calc
      x * x = x * x⁻¹ := congrArg (x * ·) h
      _ = 1 := mul_inv_cancel _

-- grp.foundations.even-order-has-involution.proof-pair-each-element-with-its-inverse
theorem parityOfSquares [Fintype G] [DecidableEq G] :
    ((univ.filter fun x : G => x ^ (2 : ℕ) = 1).card % 2 = Fintype.card G % 2) := by
  classical
  let F := univ.filter fun x : G => x ^ (2 : ℕ) = 1
  let M := (univ : Finset G) \ F
  have nonsquare (x : G) : x ∈ M ↔ x ^ (2 : ℕ) ≠ 1 := by simp [M, F]
  have moves (x : G) (hx : x ∈ M) : x ≠ x⁻¹ :=
    fun h => (nonsquare _).mp hx ((squareOneIffInverse _).mpr h)
  have closed (x : G) (hx : x ∈ M) : x⁻¹ ∈ M := by
    apply (nonsquare _).mpr
    intro h
    have hi := (squareOneIffInverse _).mp h
    rw [inv_inv] at hi
    exact moves x hx hi.symm
  obtain ⟨m, hm⟩ := countByPairs Inv.inv inv_inv M closed moves
  have count := card_sdiff_add_card_eq_card (subset_univ F)
  change M.card + F.card = Fintype.card G at count
  change F.card % 2 = Fintype.card G % 2
  omega

theorem oddInvolutionsOfEvenGroup [Fintype G] [DecidableEq G]
    (h : Even (Fintype.card G)) :
    Odd ((univ.filter fun x : G => x ≠ 1 ∧ x ^ (2 : ℕ) = 1).card) := by
  classical
  let F := univ.filter fun x : G => x ^ (2 : ℕ) = 1
  have h₁ : (1 : G) ∈ F := by simp [F]
  have eraseEq : F.erase 1 = univ.filter fun x : G => x ≠ 1 ∧ x ^ (2 : ℕ) = 1 := by
    ext x
    simp [F]
  rw [← eraseEq, card_erase_of_mem h₁]
  obtain ⟨m, hm⟩ := h
  have parity := parityOfSquares (G := G)
  change F.card % 2 = Fintype.card G % 2 at parity
  have pos := card_pos.mpr ⟨1, h₁⟩
  refine ⟨(F.card - 1) / 2, ?_⟩
  omega

-- grp.foundations.even-order-has-involution.proof-pair-x-with-ax
theorem evenGroupOfInvolution [Fintype G] (a : G) (ha : a ≠ 1)
    (hs : a ^ (2 : ℕ) = 1) : Even (Fintype.card G) := by
  classical
  rw [pow_two] at hs
  let f (x : G) := a * x
  have hf (x : G) : f (f x) = x := by
    change a * (a * x) = x
    rw [← mul_assoc, hs, one_mul]
  have moved (x : G) : x ≠ f x := by
    intro h
    have hr := congrArg (fun y => y * x⁻¹) h
    have : 1 = a := by
      simpa only [f, mul_assoc, mul_inv_cancel, mul_one] using hr
    exact ha this.symm
  exact countByPairs f hf (univ : Finset G) (fun _ _ => mem_univ _) (fun x _ => moved x)

end Pairing

section Examples

-- grp.foundations.pair-powers-repeat
example : (List.range 8).map (fun n => (3 : ZMod 7) ^ (n + 1)) = [3, 2, 6, 4, 5, 1, 3, 2] ∧
    (3 : ZMod 7) * 5 = 1 := by decide

private def LeastNaturalPow {M : Type*} [Monoid M] (a : M) (n : ℕ) : Prop :=
  a ^ n = 1 ∧ ∀ k : Fin n, 0 < k.val → a ^ k.val ≠ 1

private def LeastNaturalMultiple {M : Type*} [AddMonoid M] (a : M) (n : ℕ) : Prop :=
  n • a = 0 ∧ ∀ k : Fin n, 0 < k.val → k.val • a ≠ 0

-- grp.foundations.eg-orders-of-residues-mod-12
example : LeastNaturalMultiple (0 : ZMod 12) 1 ∧ LeastNaturalMultiple (1 : ZMod 12) 12 ∧
    LeastNaturalMultiple (2 : ZMod 12) 6 ∧ LeastNaturalMultiple (3 : ZMod 12) 4 ∧
    LeastNaturalMultiple (4 : ZMod 12) 3 ∧ LeastNaturalMultiple (5 : ZMod 12) 12 ∧
    LeastNaturalMultiple (6 : ZMod 12) 2 ∧ LeastNaturalMultiple (7 : ZMod 12) 12 ∧
    LeastNaturalMultiple (8 : ZMod 12) 3 ∧ LeastNaturalMultiple (9 : ZMod 12) 4 ∧
    LeastNaturalMultiple (10 : ZMod 12) 6 ∧ LeastNaturalMultiple (11 : ZMod 12) 12 := by
  unfold LeastNaturalMultiple
  decide

-- grp.foundations.eg-orders-of-units-mod-15
example : LeastNaturalPow (1 : ZMod 15) 1 ∧ LeastNaturalPow (2 : ZMod 15) 4 ∧
    LeastNaturalPow (4 : ZMod 15) 2 ∧ LeastNaturalPow (7 : ZMod 15) 4 ∧
    LeastNaturalPow (8 : ZMod 15) 4 ∧ LeastNaturalPow (11 : ZMod 15) 2 ∧
    LeastNaturalPow (13 : ZMod 15) 4 ∧ LeastNaturalPow (14 : ZMod 15) 2 := by
  unfold LeastNaturalPow
  decide

example : ∀ a : ZMod 15, IsUnit a ↔ a ∈ ({1, 2, 4, 7, 8, 11, 13, 14} : Finset (ZMod 15)) := by
  intro a
  have h : IsUnit a ↔ a.val.Coprime 15 := by
    conv_lhs => rw [← ZMod.natCast_zmod_val a]
    exact ZMod.isUnit_iff_coprime _ _
  rw [h]
  revert a
  decide

-- grp.foundations.false-order-of-power-is-n-over-k
-- grp.foundations.false-kth-power-trivial-means-order-k
example : LeastNaturalMultiple (1 : ZMod 6) 6 ∧ LeastNaturalMultiple (4 : ZMod 6) 3 ∧
    (12 : ℕ) • (6 : ZMod 12) = 0 ∧ LeastNaturalMultiple (6 : ZMod 12) 2 := by
  unfold LeastNaturalMultiple
  decide

-- grp.foundations.eg-quarter-turn-and-shear
open Matrix in
private def quarterTurn : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

open Matrix in
example : quarterTurn ^ (2 : ℕ) = !![-1, 0; 0, -1] ∧
    quarterTurn ^ (3 : ℕ) = !![0, 1; -1, 0] ∧ quarterTurn ^ (4 : ℕ) = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [quarterTurn, pow_succ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

open Matrix in
private def shear (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, t; 0, 1]

private theorem shearZero : shear 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [shear, Matrix.one_apply]

private theorem shearAdd (s t : ℝ) : shear s * shear t = shear (s + t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [shear, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private def shearUnit (t : ℝ) : (Matrix (Fin 2) (Fin 2) ℝ)ˣ where
  val := shear t
  inv := shear (-t)
  val_inv := by rw [shearAdd, add_neg_cancel, shearZero]
  inv_val := by rw [shearAdd, neg_add_cancel, shearZero]

private theorem shearNatPower (n : ℕ) :
    (((shearUnit 1) ^ n).val) = shear n := by
  induction n with
  | zero => exact shearZero.symm
  | succ n ih =>
    rw [pow_succ, Units.val_mul, ih, Nat.cast_succ]
    exact shearAdd n 1

theorem shearPower (m : ℤ) : (((shearUnit 1) ^ m).val) = shear m := by
  cases m with
  | ofNat n =>
    change (((shearUnit 1) ^ (n : ℤ)).val) = shear n
    rw [zpow_natCast]
    exact shearNatPower n
  | negSucc n =>
    rw [show (Int.negSucc n : ℤ) = -((n + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
    have h : (shearUnit 1) ^ (n + 1) = shearUnit (n + 1) := Units.ext (by
      rw [shearNatPower, Nat.cast_succ]; rfl)
    rw [h, Int.cast_neg, Int.cast_natCast, Nat.cast_succ]
    rfl

theorem shearHasInfiniteOrder : NoPositiveExponent (shearUnit 1) := by
  intro m hm he
  have hh : shear (m : ℝ) = 1 := by rw [← shearPower, he]; rfl
  have hv := congrArg (fun x : Matrix (Fin 2) (Fin 2) ℝ => x 0 1) hh
  have hz : (m : ℝ) = 0 := by simpa [shear] using hv
  exact (ne_of_gt hm) (by exact_mod_cast hz)

-- grp.foundations.eg-zero-one-sequences
example (x : ℕ → ZMod 2) : x + x = 0 := by
  funext n
  change x n + x n = 0
  have h : ∀ a : ZMod 2, a + a = 0 := by decide
  exact h (x n)

theorem binarySequencesInfinite : Infinite (ℕ → ZMod 2) := by
  let singleton (n k : ℕ) : ZMod 2 := if n = k then 1 else 0
  apply Infinite.of_injective singleton
  intro i j h
  have he := congrFun h i
  by_contra hn
  simp [singleton, Ne.symm hn] at he

-- grp.foundations.eg-neither-torsion-nor-torsion-free
theorem finiteOrderReal (x : ℝ) (k : ℕ) (hk : 0 < k) (h : x ^ k = 1) : x = 1 ∨ x = -1 := by
  have hp : |x| ^ k = 1 := by rw [← abs_pow, h, abs_one]
  have ha : |x| = 1 := by
    rcases lt_trichotomy |x| 1 with less | eq | greater
    · have hlt : |x| ^ k < 1 := pow_lt_one₀ (abs_nonneg _) less (ne_of_gt hk)
      rw [hp] at hlt
      exact (lt_irrefl _ hlt).elim
    · exact eq
    · have hgt : 1 < |x| ^ k := one_lt_pow₀ greater (ne_of_gt hk)
      rw [hp] at hgt
      exact (lt_irrefl _ hgt).elim
  exact (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp ha

example : (-1 : ℝ) ^ (2 : ℕ) = 1 ∧ (-1 : ℝ) ≠ 1 ∧
    ∀ k : ℕ, 0 < k → 1 < (2 : ℝ) ^ k := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  exact fun k hk => one_lt_pow₀ (by norm_num) (ne_of_gt hk)

-- grp.foundations.eg-conjugation-relation-and-a-congruence
theorem conjugationCongruence (a b : G) (p : ℕ) (q k : ℤ)
    (ha : a ^ p = 1) (hb : LeastPositiveExponent b q) (h : a * b * a⁻¹ = b ^ k) :
    q ∣ k ^ p - 1 := by
  have iterated (i : ℕ) : a ^ i * b * (a ^ i)⁻¹ = b ^ (k ^ i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      calc
        a ^ (i + 1) * b * (a ^ (i + 1))⁻¹ =
            a * (a ^ i * b * (a ^ i)⁻¹) * a⁻¹ := by
          rw [pow_succ', mul_inv_rev]; simp only [mul_assoc]
        _ = a * b ^ (k ^ i) * a⁻¹ := by rw [ih]
        _ = b ^ (k ^ (i + 1)) := by rw [← conjugatePower, h, ← zpow_mul, pow_succ']
  have hp := iterated p
  rw [ha, inv_one, one_mul, mul_one] at hp
  apply (exponentCriterion b q hb _).mp
  apply (powersEqualIff b _ _).mp
  simpa only [zpow_one] using hp.symm

example : ∀ x : ZMod 7, 2 * (4 * x + 1) = x + 2 := by decide

-- x.grp.foundations.order-of-element.06
theorem gcdExponent (g : G) (m n : ℤ) (hm : g ^ m = 1) (hn : g ^ n = 1) :
    g ^ ((Int.gcd m n : ℕ) : ℤ) = 1 := by
  rw [Int.gcd_eq_gcd_ab, zpow_add, zpow_mul, zpow_mul, hm, hn, one_zpow, one_zpow, mul_one]

-- x.grp.foundations.order-of-element.11
theorem uniqueOrderElementCommutes (t : G) (d : ℤ) (h : LeastPositiveExponent t d)
    (unique : ∀ u, LeastPositiveExponent u d → u = t) (x : G) : x * t = t * x := by
  have conjugateOrder : LeastPositiveExponent (x * t * x⁻¹) d := by
    refine ⟨h.1, (conjugateExponents x t d).mpr h.2.1, ?_⟩
    exact fun k hk he => h.2.2 k hk ((conjugateExponents x t k).mp he)
  have heq := congrArg (fun y => y * x) (unique _ conjugateOrder)
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using heq

end Examples

section Exercises

-- x.grp.foundations.order-of-element.01
example : ([12, 25, 7, -18, 30] : List ℤ).map (fun k => 30 / Int.gcd 30 k) = [5, 6, 30, 5, 1] ∧
    (List.range 18).filter (fun k => 18 / Nat.gcd 18 k = 6) = [3, 15] ∧
    (List.range 18).filter (fun k => 18 / Nat.gcd 18 k = 18) = [1, 5, 7, 11, 13, 17] := by
  decide

-- x.grp.foundations.order-of-element.03
example : LeastNaturalPow (1 : ZMod 16) 1 ∧ LeastNaturalPow (3 : ZMod 16) 4 ∧
    LeastNaturalPow (5 : ZMod 16) 4 ∧ LeastNaturalPow (7 : ZMod 16) 2 ∧
    LeastNaturalPow (9 : ZMod 16) 2 ∧ LeastNaturalPow (11 : ZMod 16) 4 ∧
    LeastNaturalPow (13 : ZMod 16) 4 ∧ LeastNaturalPow (15 : ZMod 16) 2 := by
  unfold LeastNaturalPow
  decide

example : LeastNaturalPow (1 : ZMod 20) 1 ∧ LeastNaturalPow (3 : ZMod 20) 4 ∧
    LeastNaturalPow (7 : ZMod 20) 4 ∧ LeastNaturalPow (9 : ZMod 20) 2 ∧
    LeastNaturalPow (11 : ZMod 20) 2 ∧ LeastNaturalPow (13 : ZMod 20) 4 ∧
    LeastNaturalPow (17 : ZMod 20) 4 ∧ LeastNaturalPow (19 : ZMod 20) 2 := by
  unfold LeastNaturalPow
  decide

-- x.grp.foundations.order-of-element.05
theorem swapProductsByRegrouping (a b : G) (k : ℕ) :
    (a * b) ^ (k + 1) = 1 ↔ (b * a) ^ (k + 1) = 1 := by
  have regroup (a b : G) (k : ℕ) : (a * b) ^ (k + 1) = a * (b * a) ^ k * b := by
    induction k with
    | zero => rw [pow_one, pow_zero, mul_one]
    | succ k ih =>
      rw [pow_succ (a * b), ih, pow_succ (b * a)]
      simp only [mul_assoc]
  have implication (a b : G) (h : (a * b) ^ (k + 1) = 1) : (b * a) ^ (k + 1) = 1 := by
    rw [regroup] at h
    have multiplied := congrArg (fun x => a⁻¹ * x * b⁻¹) h
    have eq : (b * a) ^ k = a⁻¹ * b⁻¹ := by
      simpa only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one] using multiplied
    calc
      (b * a) ^ (k + 1) = (b * a) ^ k * (b * a) := pow_succ _ _
      _ = (a⁻¹ * b⁻¹) * (b * a) := by rw [eq]
      _ = 1 := by simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel]
  exact ⟨implication a b, implication b a⟩

-- x.grp.foundations.order-of-element.07(a,b)
example : ((Finset.univ : Finset (ZMod 8)).filter fun x => x ≠ 0 ∧ x + x = 0).card = 1 ∧
    ((Finset.univ : Finset (ZMod 24)).filter
      fun x => x ≠ 1 ∧ x.val.Coprime 24 ∧ x * x = 1).card = 7 := by decide

-- x.grp.foundations.order-of-element.09
open Finset in
theorem oddCountOfCubeRoots [Fintype G] [DecidableEq G] :
    Odd ((univ.filter fun x : G => x ^ (3 : ℕ) = 1).card) := by
  let S := univ.filter fun x : G => x ^ (3 : ℕ) = 1
  let T := S.erase 1
  have hinT (x : G) : x ∈ T ↔ x ≠ 1 ∧ x ^ (3 : ℕ) = 1 := by simp [T, S]
  have closed (x : G) (hx : x ∈ T) : x⁻¹ ∈ T := by
    obtain ⟨ne, cube⟩ := (hinT x).mp hx
    apply (hinT _).mpr
    exact ⟨fun h => ne (inv_eq_one.mp h), by rw [inv_pow, cube, inv_one]⟩
  have moves (x : G) (hx : x ∈ T) : x ≠ x⁻¹ := by
    intro he
    obtain ⟨ne, cube⟩ := (hinT x).mp hx
    have square := (squareOneIffInverse x).mpr he
    have id : x = 1 := by simpa only [pow_succ x 2, square, one_mul] using cube
    exact ne id
  obtain ⟨k, hk⟩ := countByPairs Inv.inv inv_inv T closed moves
  have hc : T.card = S.card - 1 := card_erase_of_mem (by simp [S])
  have pos : 0 < S.card := card_pos.mpr ⟨1, by simp [S]⟩
  refine ⟨k, ?_⟩
  change S.card = _
  omega

end Exercises

open Finset in
theorem inversionParity [Fintype G] [DecidableEq G] :
    (univ.filter fun x : G => x ^ 2 = 1).card % 2 = Fintype.card G % 2 ∧
    (Even (Fintype.card G) ↔ ∃ x : G, x ≠ 1 ∧ x ^ 2 = 1) ∧
    (Even (Fintype.card G) → Odd (univ.filter fun x : G => x ≠ 1 ∧ x ^ 2 = 1).card) := by
  -- s1–s3: squareOneIffInverse and countByPairs inside parityOfSquares.
  refine ⟨parityOfSquares, ⟨?_, ?_⟩, oddInvolutionsOfEvenGroup⟩
  · -- s4: remove the identity, then use positivity of the odd count.
    intro he
    obtain ⟨x, hx⟩ := card_pos.mp (oddInvolutionsOfEvenGroup (G := G) he).pos
    exact ⟨x, (mem_filter.mp hx).2⟩
  · -- s5: left translation pairs the entire group.
    rintro ⟨x, hx, hs⟩
    exact evenGroupOfInvolution x hx hs

#print axioms inversionParity
#print axioms evenGroupOfInvolution

end Arche.Lessons.Foundations.OrderOfElement
