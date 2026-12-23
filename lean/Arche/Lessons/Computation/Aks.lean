import Arche.Lessons.Computation.AksIdentity
import Arche.Lessons.Computation.AksCounting
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
Certificate for `nt.computation.aks`: the test of Agrawal, Kayal and Saxena. The steps are those of
`nt.computation.aks.proof`.
-/

namespace Arche.Lessons.Computation.Aks

open Polynomial AksExponents AksCounting

/-- Condition (i): `n` is not a power `m ^ k` with `m ≥ 2` and `k ≥ 2`. -/
def NoPower (n : ℕ) : Prop := ¬ ∃ m k : ℕ, 2 ≤ m ∧ 2 ≤ k ∧ n = m ^ k

/-- Condition (ii): for `1 ≤ a ≤ l` the polynomials `(X + a) ^ n` and `X ^ n + a` leave the same
remainder modulo `n` after division by `X ^ r - 1`. -/
def Congruences (n r l : ℕ) : Prop := ∀ a : ℤ, 1 ≤ a → a ≤ l →
  ((X + C (a : ZMod n)) ^ n) %ₘ (X ^ r - 1 : (ZMod n)[X])
    = (X ^ n + C (a : ZMod n)) %ₘ (X ^ r - 1)

/-- Step 1. A prime satisfies both conditions. -/
theorem step_one {n : ℕ} (hn : n.Prime) (r l : ℕ) : NoPower n ∧ Congruences n r l := by
  constructor
  · rintro ⟨m, k, hm, hk, rfl⟩
    have lt : m < m ^ k := by
      calc m = m ^ 1 := (pow_one m).symm
        _ < m ^ k := Nat.pow_lt_pow_right (by omega) (by omega)
    rcases (Nat.dvd_prime hn).1 (dvd_pow_self m (by omega : k ≠ 0)) with h | h <;> omega
  · intro a _ _
    rw [AksIdentity.identity_prime hn a]

/-- Step 2. For `1 ≤ r < p` there is a field of characteristic `p` with an element of order
exactly `r`. -/
theorem step_two {p r : ℕ} [Fact p.Prime] (hr : 1 ≤ r) (hrp : r < p) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra (ZMod p) K) (ζ : K), orderOf ζ = r := by
  classical
  have r_ne : (r : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => absurd (Nat.le_of_dvd hr h) (by omega)
  -- `X ^ r - 1` and its derivative `r X ^ (r - 1)` are relatively prime
  have separable : (X ^ r - 1 : (ZMod p)[X]).Separable := by
    refine ⟨-1, C ((r : ZMod p)⁻¹) * X, ?_⟩
    have unit : (C ((r : ZMod p)⁻¹) : (ZMod p)[X]) * C (r : ZMod p) = 1 := by
      rw [← C_mul, inv_mul_cancel₀ r_ne, C_1]
    have power : (X : (ZMod p)[X]) * X ^ (r - 1) = X ^ r := by
      rw [← pow_succ', Nat.sub_add_cancel hr]
    rw [derivative_sub, derivative_one, derivative_X_pow, sub_zero]
    calc _ = -1 * (X ^ r - 1) + (C ((r : ZMod p)⁻¹) * C (r : ZMod p)) * (X * X ^ (r - 1)) := by ring
      _ = 1 := by rw [unit, power]; ring
  let K := (X ^ r - 1 : (ZMod p)[X]).SplittingField
  -- so it has `r` different roots in a field in which it splits
  have splits := SplittingField.splits (X ^ r - 1 : (ZMod p)[X])
  have nodup := nodup_roots (separable.map (f := algebraMap (ZMod p) K))
  have count := splits.natDegree_eq_card_roots
  have image : (X ^ r - 1 : (ZMod p)[X]).map (algebraMap (ZMod p) K) = X ^ r - C 1 := by simp
  rw [image] at nodup count
  rw [natDegree_X_pow_sub_C] at count
  have : NeZero r := ⟨by omega⟩
  -- these roots form a finite cyclic group
  have card : Nat.card (rootsOfUnity r K) = r := by
    rw [Nat.card_congr (rootsOfUnityEquivNthRoots K r), nthRoots, Nat.card_eq_fintype_card,
      Fintype.card_of_subtype ((X ^ r - C 1 : K[X]).roots.toFinset) (by simp),
      Multiset.toFinset_card_of_nodup nodup, ← count]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := rootsOfUnity r K)
  refine ⟨K, inferInstance, inferInstance, ((g : Kˣ) : K), ?_⟩
  rw [orderOf_units, Subgroup.orderOf_coe, orderOf_eq_card_of_forall_mem_zpowers hg, card]

/-- The set `H` of the products `q ^ i * p ^ j`. -/
def H (q p : ℕ) : Set ℕ := {m | ∃ i j : ℕ, m = q ^ i * p ^ j}

section

variable {p q r : ℕ} [Fact p.Prime]

lemma good_pow {K : Type*} [Field K] [Algebra (ZMod p) K] {f : (ZMod p)[X]} {m : ℕ}
    (h : Good K r m f) (i : ℕ) : Good K r (m ^ i) f := by
  induction i with
  | zero => exact ⟨by simp, fun η _ => by simp⟩
  | succ i ih => rw [pow_succ]; exact good_mul ih h

/-- Step 3. Every `m ∈ H` is good for `X + a` with `1 ≤ a ≤ l`. -/
theorem step_three (K : Type*) [Field K] [Algebra (ZMod p) K] (hr : 1 ≤ r) {l : ℕ}
    (hn : 2 ≤ q * p) (cong : Congruences (q * p) r l) {a : ℤ} (h1 : 1 ≤ a) (hl : a ≤ l) :
    ∀ m ∈ H q p, Good K r m (X + C (a : ZMod p)) := by
  have good_n : Good K r (q * p) (X + C (a : ZMod p)) :=
    good_of_congruence hr hn (dvd_mul_left p q) a (cong a h1 hl)
  have good_q : Good K r q (X + C (a : ZMod p)) := good_div (mul_comm q p ▸ good_n)
  rintro _ ⟨i, j, rfl⟩
  exact good_mul (good_pow good_q i) (good_pow (good_char _) j)

omit [Fact p.Prime] in
/-- Step 4. The number `t` of classes that meet `H` satisfies `L < t < r`. -/
theorem step_four {L : ℕ} (hr : 2 ≤ r) (coprime : Nat.Coprime (q * p) r)
    (order : L < orderOf ((q * p : ℕ) : ZMod r)) :
    L < (classes r (H q p)).ncard ∧ (classes r (H q p)).ncard < r := by
  have : NeZero r := ⟨by omega⟩
  have finite : (classes r (H q p)).Finite := Set.toFinite _
  constructor
  · -- the powers of `n = q p`
    have sub : (fun i => ((q * p : ℕ) : ZMod r) ^ i) '' Set.Iio (orderOf ((q * p : ℕ) : ZMod r)) ⊆
        classes r (H q p) := by
      rintro _ ⟨i, _, rfl⟩
      exact ⟨q ^ i * p ^ i, ⟨i, i, rfl⟩, by push_cast; rw [mul_pow]⟩
    have h := Set.ncard_le_ncard sub finite
    rw [pow_injOn_Iio_orderOf.ncard_image, ← Finset.coe_range, Set.ncard_coe_finset,
      Finset.card_range] at h
    omega
  · -- the class of `0` does not occur
    have zero : (0 : ZMod r) ∉ classes r (H q p) := by
      rintro ⟨_, ⟨i, j, rfl⟩, h⟩
      have hd := (ZMod.natCast_eq_zero_iff _ _).1 h
      have hc : Nat.Coprime (q ^ i * p ^ j) r :=
        Nat.Coprime.mul_left (coprime.coprime_mul_right.pow_left i)
          (coprime.coprime_mul_left.pow_left j)
      have := Nat.Coprime.eq_one_of_dvd hc.symm hd
      omega
    have h := Set.ncard_lt_ncard (Set.ssubset_univ_iff.2 ((Set.ne_univ_iff_exists_notMem _).2 ⟨0, zero⟩))
      (Set.toFinite (Set.univ : Set (ZMod r)))
    rwa [Set.ncard_univ, Nat.card_zmod] at h

end

/-- Step 5. The numbers `u = ⌊√t⌋` and `s = e u`. -/
theorem step_five {e t r : ℕ} (h1 : e ^ 2 < t) (h2 : t < r) :
    e * Nat.sqrt t < t ∧ e * Nat.sqrt t ≤ e * Nat.sqrt r := by
  have hu : e ≤ Nat.sqrt t := Nat.le_sqrt'.2 h1.le
  refine ⟨?_, Nat.mul_le_mul_left e (Nat.sqrt_le_sqrt h2.le)⟩
  rcases hu.eq_or_lt with h | h
  · rw [← h, ← pow_two]; exact h1
  · calc e * Nat.sqrt t < Nat.sqrt t * Nat.sqrt t := Nat.mul_lt_mul_of_pos_right h (by omega)
      _ ≤ t := Nat.sqrt_le t

/-- The set `A` of the classes of `1, …, s` modulo `p`. -/
def A (p s : ℕ) : Finset (ZMod p) := (Finset.Icc 1 s).image fun a : ℕ => (a : ZMod p)

/-- Step 5, the last part: the classes of `1, …, s` are different for `s < p`. -/
lemma card_A {p s : ℕ} (h : s < p) : (A p s).card = s := by
  rw [A, Finset.card_image_of_injOn, Nat.card_Icc, Nat.add_sub_cancel]
  intro a ha b hb hab
  have ha := (Finset.mem_Icc.1 (Finset.mem_coe.1 ha)).2
  have hb := (Finset.mem_Icc.1 (Finset.mem_coe.1 hb)).2
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 hab
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this

/-- Step 6, the exponents `i` and `j` are determined by the number `q ^ i * p ^ j`, when `q` has a
prime factor `w ≠ p`. -/
lemma pairs_injective {p q w : ℕ} (hp : p.Prime) (hq : 0 < q) (hw : w.Prime) (hwq : w ∣ q)
    (hwp : w ≠ p) {i j i' j' : ℕ} (h : q ^ i * p ^ j = q ^ i' * p ^ j') : i = i' ∧ j = j' := by
  have exponent : ∀ i j, (q ^ i * p ^ j).factorization w = i * q.factorization w := by
    intro i j
    rw [Nat.factorization_mul (pow_pos hq i).ne' (pow_pos hp.pos j).ne', Nat.factorization_pow,
      Nat.factorization_pow]
    simp [hp.factorization, hwp.symm]
  have pos : 0 < q.factorization w := hw.factorization_pos_of_dvd hq.ne' hwq
  have hi : i = i' := by
    have := congrArg (fun m => m.factorization w) h
    simp only [exponent] at this
    exact Nat.eq_of_mul_eq_mul_right pos this
  subst hi
  exact ⟨rfl, Nat.pow_right_injective hp.two_le (Nat.eq_of_mul_eq_mul_left (pow_pos hq i) h)⟩

/-- Step 6. The number `n = q p` is a power of `p`. -/
theorem step_six {p q e r : ℕ} (hp : p.Prime) (hq : 0 < q) (hne : q * p ≤ 2 ^ e) (hr : 2 ≤ r)
    (coprime : Nat.Coprime (q * p) r) (order : e ^ 2 < orderOf ((q * p : ℕ) : ZMod r))
    (hrp : r < p) (cong : Congruences (q * p) r (e * Nat.sqrt r)) :
    ∃ k, 1 ≤ k ∧ q * p = p ^ k := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero r := ⟨by omega⟩
  by_contra notpower
  -- a prime factor `w ≠ p` of `q`
  obtain ⟨w, hw, hwq, hwp⟩ : ∃ w, w.Prime ∧ w ∣ q ∧ w ≠ p := by
    by_contra none
    push Not at none
    have h := Nat.eq_prime_pow_of_unique_prime_dvd hq.ne' fun {d} hd hdq => none d hd hdq
    exact notpower ⟨q.primeFactorsList.length + 1, by omega, by rw [pow_succ, ← h]⟩
  obtain ⟨K, _, _, ζ, hζ⟩ := step_two (p := p) (r := r) (by omega) hrp
  obtain ⟨t_low, t_high⟩ := step_four hr coprime order
  set t := (classes r (H q p)).ncard with ht
  set u := Nat.sqrt t with hu
  obtain ⟨s_lt, s_le⟩ := step_five t_low t_high
  rw [← hu] at s_lt s_le
  -- two of the `(u + 1) ^ 2` numbers are congruent modulo `r`
  let number : ℕ × ℕ → ℕ := fun x => q ^ x.1 * p ^ x.2
  let box := Finset.range (u + 1) ×ˢ Finset.range (u + 1)
  have more : (classes r (H q p)).toFinset.card < box.card := by
    rw [← Set.ncard_eq_toFinset_card', ← ht, Finset.card_product, Finset.card_range]
    exact Nat.lt_succ_sqrt t
  obtain ⟨x, hx, y, hy, hxy, same⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to more
    (f := fun x => (number x : ZMod r))
    (fun x _ => Set.mem_toFinset.2 ⟨number x, ⟨x.1, x.2, rfl⟩, rfl⟩)
  have different : number x ≠ number y := fun h =>
    hxy (Prod.ext_iff.2 (pairs_injective hp hq hw hwq hwp h))
  -- all these numbers are at most `2 ^ s`
  have small : ∀ x ∈ box, number x ≤ 2 ^ (e * u) := by
    intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hx
    rw [Finset.mem_range] at h1 h2
    calc q ^ x.1 * p ^ x.2 ≤ q ^ u * p ^ u :=
          Nat.mul_le_mul (Nat.pow_le_pow_right hq (by omega))
            (Nat.pow_le_pow_right hp.pos (by omega))
      _ = (q * p) ^ u := (mul_pow _ _ _).symm
      _ ≤ (2 ^ e) ^ u := Nat.pow_le_pow_left hne u
      _ = 2 ^ (e * u) := (pow_mul _ _ _).symm
  -- the count of the values at `ζ`
  have cardA : (A p (e * u)).card = e * u := card_A (by omega)
  have good : ∀ m ∈ H q p, ∀ a ∈ A p (e * u), Good K r m (X + C a) := by
    intro m hm a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
    rw [Finset.mem_Icc] at hb
    have h := step_three K (by omega) (Nat.le_trans hp.two_le (Nat.le_mul_of_pos_left p hq)) cong
      (a := (b : ℤ)) (by omega) (by exact_mod_cast hb.2.trans s_le) m hm
    simpa using h
  have positive : ∀ m ∈ H q p, 1 ≤ m := by
    rintro _ ⟨i, j, rfl⟩
    exact Nat.mul_pos (pow_pos hq i) (pow_pos hp.pos j)
  have count := (aks_counting p K r (by omega) ζ hζ (H q p) positive (A p (e * u))
    (by rw [cardA]; exact s_lt) good).2
  rw [cardA] at count
  have cong_xy : number x ≡ number y [MOD r] := (ZMod.natCast_eq_natCast_iff _ _ _).1 same
  rcases lt_or_gt_of_ne different with h | h
  · have := count _ ⟨y.1, y.2, rfl⟩ _ ⟨x.1, x.2, rfl⟩ h cong_xy.symm
    exact absurd (small y hy) (not_le.2 this)
  · have := count _ ⟨x.1, x.2, rfl⟩ _ ⟨y.1, y.2, rfl⟩ h cong_xy
    exact absurd (small x hx) (not_le.2 this)

/-- `nt.computation.aks.proof`. The test of Agrawal, Kayal and Saxena, with `l = e * ⌊√r⌋`. -/
theorem aks (n e r : ℕ) (hn : 2 ≤ n) (_he : 1 ≤ e) (hne : n ≤ 2 ^ e) (hr : 2 ≤ r)
    (coprime : Nat.gcd n r = 1) (order : e ^ 2 < orderOf (n : ZMod r))
    (large : ∀ p, p.Prime → p ∣ n → ¬ p ≤ r) :
    n.Prime ↔
      (¬ ∃ m k : ℕ, 2 ≤ m ∧ 2 ≤ k ∧ n = m ^ k) ∧
      ∀ a : ℤ, 1 ≤ a → a ≤ (e * Nat.sqrt r : ℕ) →
        ((X + C (a : ZMod n)) ^ n) %ₘ (X ^ r - 1 : (ZMod n)[X])
          = (X ^ n + C (a : ZMod n)) %ₘ (X ^ r - 1) := by
  refine ⟨fun h => step_one h r _, fun ⟨noPower, cong⟩ => ?_⟩
  obtain ⟨p, hp, q, hq⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  rw [mul_comm] at hq
  subst hq
  have qpos : 0 < q := Nat.pos_of_ne_zero fun h => by simp [h] at hn
  obtain ⟨k, hk, hpow⟩ := step_six hp qpos hne hr coprime order
    (not_le.1 (large p hp (dvd_mul_left p q))) cong
  -- Step 7
  rcases hk.eq_or_lt with h | h
  · rw [hpow, ← h, pow_one]; exact hp
  · exact absurd ⟨p, k, hp.two_le, h, hpow⟩ noPower

end Arche.Lessons.Computation.Aks
