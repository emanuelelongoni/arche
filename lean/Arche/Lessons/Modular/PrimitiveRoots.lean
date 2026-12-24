import Mathlib

open Polynomial Finset
namespace Arche.Lessons.Modular.PrimitiveRoots

variable {p : ℕ} [hp : Fact p.Prime]

private lemma misses (f : (ZMod p)[X]) (hf : f ≠ 0) (hd : f.natDegree < p-1) :
    ∃ x : (ZMod p)ˣ, eval (x : ZMod p) f ≠ 0 := by
  by_contra! h
  exact hf (eq_zero_of_natDegree_lt_card_of_eval_eq_zero f Units.val_injective h
    (by rw [ZMod.card_units]; exact hd))

private lemma size : Nat.card (ZMod p)ˣ = p-1 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units]

-- Step 1. Find a unit outside the roots for this prime.
private lemma escape (q : ℕ) (hq : q ∈ (p-1).primeFactors) :
    ∃ x : (ZMod p)ˣ, x ^ ((p-1)/q) ≠ 1 := by
  have h := Nat.prime_of_mem_primeFactors hq
  have h2 := hp.out.two_le
  have pos := Nat.div_pos (Nat.le_of_mem_primeFactors hq) h.pos
  have lt := Nat.div_lt_self (show 0 < p-1 by omega) h.one_lt
  obtain ⟨x, hx⟩ := misses (X ^ ((p-1)/q) - C (1 : ZMod p))
    (monic_X_pow_sub_C _ pos.ne').ne_zero (by rw [natDegree_X_pow_sub_C]; exact lt)
  refine ⟨x, fun e => hx ?_⟩
  rw [eval_sub, eval_pow, eval_X, eval_C, ← Units.val_pow_eq_pow_val, e]
  simp

-- Step 2. Test the maximal proper divisor of the prime power.
private lemma extractOrder (q : ℕ) (hq : q ∈ (p-1).primeFactors) :
    ∃ y : (ZMod p)ˣ, orderOf y = q ^ (p-1).factorization q := by
  obtain ⟨x, hx⟩ := escape q hq
  let n := p-1
  let t := q ^ n.factorization q
  have ht : n / t * t = n := Nat.div_mul_cancel (Nat.ordProj_dvd n q)
  refine ⟨x^(n/t), orderOf_eq_of_pow_and_pow_div_prime ?_ ?_⟩
  · rw [← pow_mul, ht]
    exact orderOf_dvd_iff_pow_eq_one.mp (by
      simpa only [size] using orderOf_dvd_natCard x)
  · intro r hr hrdiv
    have e := (Nat.prime_dvd_prime_iff_eq hr (Nat.prime_of_mem_primeFactors hq)).mp
      (hr.dvd_of_dvd_pow hrdiv)
    subst r
    rw [← pow_mul, ← Nat.mul_div_assoc _ hrdiv, ht]
    exact hx

-- Step 3. Multiply the chosen units, including the empty product for p=2.
private lemma combine (s : Finset ℕ) (hs : s ⊆ (p-1).primeFactors) :
    ∃ y : (ZMod p)ˣ, orderOf y = ∏ q ∈ s, q ^ (p-1).factorization q := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | @insert q s hq ih =>
    have hmem := hs (mem_insert_self q s)
    have sub : s ⊆ (p-1).primeFactors := fun _ h => hs (mem_insert_of_mem h)
    obtain ⟨u, hu⟩ := extractOrder q hmem
    obtain ⟨v, hv⟩ := ih sub
    have co : (orderOf u).Coprime (orderOf v) := by
      rw [hu, hv]
      apply Nat.Coprime.prod_right
      intro r hr
      have ne : q ≠ r := by rintro rfl; contradiction
      exact (((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hmem)
        (Nat.prime_of_mem_primeFactors (sub hr))).mpr ne).pow_left _).pow_right _
    refine ⟨u*v, ?_⟩
    rw [(Commute.all u v).orderOf_mul_eq_mul_orderOf_of_coprime co, hu, hv, prod_insert hq]

/-- grp.foundations.units-mod-prime-cyclic.proof-one-prime-at-a-time -/
theorem onePrime (p : ℕ) [h : Fact p.Prime] :
    IsCyclic (ZMod p)ˣ ∧ Nat.card (ZMod p)ˣ = p-1 := by
  have h2 := h.out.two_le
  obtain ⟨y, hy⟩ := combine (p := p) _ (Subset.refl _)
  rw [← Nat.prod_primeFactors_pow_factorization (by omega : p-1 ≠ 0)] at hy
  exact ⟨isCyclic_of_orderOf_eq_card y (hy.trans size.symm), size⟩

noncomputable def lower (n : ℕ) : ℤ[X] :=
  ∏ d ∈ n.divisors.erase n, cyclotomic d ℤ

-- Step 1. Inclusion of divisor sets gives divisibility over the integers.
private lemma proper {n m : ℕ} (hm : 0 < m) (hd : m ∣ n) (lt : m < n) :
    X^m - 1 ∣ lower n := by
  rw [← prod_cyclotomic_eq_X_pow_sub_one hm ℤ]
  apply prod_dvd_prod_of_subset
  intro d h
  have dvd := (Nat.mem_divisors.mp h).1
  exact mem_erase.mpr ⟨(lt_of_le_of_lt (Nat.le_of_dvd hm dvd) lt).ne,
    Nat.mem_divisors.mpr ⟨dvd.trans hd, by omega⟩⟩

-- Step 2. Monicity keeps the product nonzero after reduction.
private lemma lowerMisses :
    ∃ g : (ZMod p)ˣ, eval (g : ZMod p) ((lower (p-1)).map (Int.castRingHom (ZMod p))) ≠ 0 := by
  let n := p-1
  have h2 := hp.out.two_le
  have hn : 0 < n := by unfold n; omega
  have mon : (lower n).Monic := monic_prod_of_monic _ _ (fun d _ => cyclotomic.monic d ℤ)
  have factor : cyclotomic n ℤ * lower n = X^n - 1 := by
    rw [lower, mul_prod_erase _ (fun d => cyclotomic d ℤ) (Nat.mem_divisors.mpr ⟨dvd_refl n, hn.ne'⟩),
      prod_cyclotomic_eq_X_pow_sub_one hn]
  have deg := congrArg natDegree factor
  rw [natDegree_mul (cyclotomic.monic n ℤ).ne_zero mon.ne_zero, natDegree_cyclotomic,
    ← C_1, natDegree_X_pow_sub_C] at deg
  have pos := Nat.totient_pos.mpr hn
  apply misses _ (mon.map _).ne_zero
  rw [mon.natDegree_map]
  change (lower n).natDegree < n
  omega

/-- grp.foundations.units-mod-prime-cyclic.proof-a-root-of-the-last-factor -/
theorem lastFactor (p : ℕ) [Fact p.Prime] :
    IsCyclic (ZMod p)ˣ ∧ Nat.card (ZMod p)ˣ = p-1 := by
  obtain ⟨g, hg⟩ := lowerMisses (p := p)
  -- Step 3. A smaller order would force the chosen unit to annihilate H.
  have dvd := orderOf_dvd_natCard g
  rw [size] at dvd
  have pos := orderOf_pos g
  have eq : orderOf g = p-1 := by
    have h2 := (Fact.out : p.Prime).two_le
    apply (Nat.le_of_dvd (by omega) dvd).eq_or_lt.resolve_right
    intro lt
    obtain ⟨F, hF⟩ := proper pos dvd lt
    apply hg
    rw [hF, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, map_X,
        Polynomial.map_one, eval_mul, eval_sub, eval_pow, eval_X, eval_one,
        ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one]
    simp
  exact ⟨isCyclic_of_orderOf_eq_card g (eq.trans size.symm), size⟩


/-- grp.foundations.units-mod-prime-cyclic.proof-a-root-of-the-last-factor,
the remark identifying the roots via the two complementary products. -/
theorem lastRoots (g : (ZMod p)ˣ) :
    eval (g : ZMod p) (cyclotomic (p-1) (ZMod p)) = 0 ↔ orderOf g = p-1 := by
  let n := p-1
  have h2 := hp.out.two_le
  have hn : 0 < n := by unfold n; omega
  let H := ∏ d ∈ n.divisors.erase n, cyclotomic d (ZMod p)
  have factor : cyclotomic n (ZMod p) * H = X^n - 1 := by
    unfold H
    rw [mul_prod_erase _ (fun d => cyclotomic d (ZMod p))
      (Nat.mem_divisors.mpr ⟨dvd_refl n, hn.ne'⟩), prod_cyclotomic_eq_X_pow_sub_one hn]
  have sep : (cyclotomic n (ZMod p) * H).Separable := by
    rw [factor, ← C_1]
    apply separable_X_pow_sub_C _ _ one_ne_zero
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hn (by unfold n; omega)
  constructor
  · intro root
    have dv : orderOf g ∣ n := by simpa only [size] using orderOf_dvd_natCard g
    apply (Nat.le_of_dvd hn dv).eq_or_lt.resolve_right
    intro lt
    obtain ⟨F, eq⟩ := proper (orderOf_pos g) dv lt
    have zero : eval (g : ZMod p) H = 0 := by
      have red : H = (lower n).map (Int.castRingHom (ZMod p)) := by
        simp only [H, lower, Polynomial.map_prod, map_cyclotomic]
      rw [red, eq, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, map_X,
        Polynomial.map_one, eval_mul, eval_sub, eval_pow, eval_X, eval_one,
        ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one]
      simp
    obtain ⟨A,B,e⟩ := sep.isCoprime
    have ev := congrArg (eval (g : ZMod p)) e
    change eval (g : ZMod p) (cyclotomic n (ZMod p)) = 0 at root
    simp [root, zero] at ev
  intro full
  have all := congrArg (eval (g : ZMod p)) factor
  rw [eval_mul, eval_sub, eval_pow, eval_X, eval_one, show (g : ZMod p)^n = 1 from
    ZMod.pow_card_sub_one_eq_one g.ne_zero, sub_self] at all
  apply (mul_eq_zero.mp all).resolve_right
  unfold H
  rw [eval_prod, prod_eq_zero_iff]
  rintro ⟨d,hd,root⟩
  obtain ⟨ne,mem⟩ := mem_erase.mp hd
  have pos := Nat.pos_of_mem_divisors mem
  have z : eval (g : ZMod p) (X^d - 1) = 0 := by
    rw [← prod_cyclotomic_eq_X_pow_sub_one pos, eval_prod]
    exact prod_eq_zero (Nat.mem_divisors.mpr ⟨dvd_refl d, pos.ne'⟩) root
  rw [eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero] at z
  have dv := orderOf_dvd_iff_pow_eq_one.mpr (show g^d = 1 from Units.ext z)
  rw [full] at dv
  exact ne (Nat.dvd_antisymm (Nat.mem_divisors.mp mem).1 dv)

/-- grp.foundations.units-mod-prime-cyclic.proof-one-prime-at-a-time, recipe at 7. -/
theorem sevenFactors :
    (3 : ZMod 7)^3 = 6 ∧ (2 : ZMod 7)^2 = 4 ∧
    orderOf (6 : ZMod 7) = 2 ∧ orderOf (4 : ZMod 7) = 3 ∧
    (6 : ZMod 7)*4 = 3 ∧ orderOf (3 : ZMod 7) = 6 := by
  have a : orderOf (6 : ZMod 7) = 2 := orderOf_eq_prime (by decide) (by decide)
  have b : orderOf (4 : ZMod 7) = 3 := orderOf_eq_prime (by decide) (by decide)
  have e : (6 : ZMod 7)*4 = 3 := by decide
  refine ⟨by decide, by decide, a, b, e, ?_⟩
  rw [← e, (Commute.all (6 : ZMod 7) 4).orderOf_mul_eq_mul_orderOf_of_coprime
    (by rw [a,b]; decide), a,b]

/-- grp.foundations.units-mod-prime-cyclic.proof-a-root-of-the-last-factor, roots at 7. -/
theorem sevenRoots (x : ZMod 7) :
    eval x (cyclotomic 6 (ZMod 7)) = 0 ↔ x = 3 ∨ x = 5 := by
  rw [cyclotomic_six, eval_add, eval_sub, eval_pow, eval_X, eval_one]
  revert x
  decide

end Arche.Lessons.Modular.PrimitiveRoots
