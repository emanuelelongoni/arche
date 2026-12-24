import Mathlib
open Polynomial
namespace Arche.Lessons.Primes.Cyclotomic

private lemma transfer (n : ℕ) (a : ℤ) (R : Type) [CommRing R] :
    eval (a : R) (cyclotomic n R) = ↑(eval a (cyclotomic n ℤ)) := by
  simpa only [map_cyclotomic, Int.coe_castRingHom] using
    (eval_map_apply (p := cyclotomic n ℤ) (Int.castRingHom R) a)

/-- nt.primes.cyclotomic-divisor.proof -/
theorem divisor {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (a : ℤ)
    (hd : (p : ℤ) ∣ eval a (cyclotomic n ℤ)) :
    ¬ (p : ℤ) ∣ a ∧ (¬ p ∣ n →
      (∃ u : (ZMod p)ˣ, (u : ZMod p) = (a : ZMod p) ∧ orderOf u = n) ∧
      p ≡ 1 [MOD n]) := by
  let inst : Fact p.Prime := ⟨hp⟩
  let x := (a : ZMod p)
  have root : eval x (cyclotomic n (ZMod p)) = 0 := by
    rw [show x = (a : ZMod p) from rfl, transfer]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  have mem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _, hn.ne'⟩
  -- Step 1. Evaluate the product with the nth factor singled out.
  have power : x ^ n = 1 := by
    have e := congrArg (eval x) (prod_cyclotomic_eq_X_pow_sub_one hn (ZMod p))
    rw [← Finset.mul_prod_erase _ _ mem, eval_mul, root, zero_mul,
      eval_sub, eval_pow, eval_X, eval_one] at e
    exact sub_eq_zero.mp e.symm
  have nz : x ≠ 0 := by
    intro z
    rw [z, zero_pow hn.ne'] at power
    exact zero_ne_one power
  refine ⟨fun d => nz ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr d), ?_⟩
  let u := Units.mk0 x nz
  let m := orderOf u
  have ord : orderOf x = m := orderOf_units (y := u)
  have divides : m ∣ n := ord ▸ orderOf_dvd_of_pow_eq_one power
  -- Step 2. A second vanishing factor comes from a divisor of m.
  have double (lt : m < n) :
      (X - C x)^2 ∣ (X ^ n - 1 : (ZMod p)[X]) := by
    have mp : 0 < m := orderOf_pos u
    have xm : x ^ m = 1 := by rw [← ord]; exact pow_orderOf_eq_one _
    have e := congrArg (eval x) (prod_cyclotomic_eq_X_pow_sub_one mp (ZMod p))
    rw [eval_prod, eval_sub, eval_pow, eval_X, eval_one, xm, sub_self] at e
    obtain ⟨i,hi,zero⟩ := Finset.prod_eq_zero_iff.mp e
    have im := (Nat.mem_divisors.mp hi).1
    have other : i ∈ n.divisors.erase n := Finset.mem_erase.mpr
      ⟨(lt_of_le_of_lt (Nat.le_of_dvd mp im) lt).ne,
        Nat.mem_divisors.mpr ⟨im.trans divides, hn.ne'⟩⟩
    rw [← prod_cyclotomic_eq_X_pow_sub_one hn, ← Finset.mul_prod_erase _ _ mem, sq]
    exact mul_dvd_mul (dvd_iff_isRoot.mpr root)
      (dvd_trans (dvd_iff_isRoot.mpr zero) (Finset.dvd_prod_of_mem _ other))
  intro cop
  -- Step 3. The derivative cannot vanish.
  have exactOrder : m = n := by
    by_contra ne
    have d := pow_sub_one_dvd_derivative_of_pow_dvd
      (double (lt_of_le_of_ne (Nat.le_of_dvd hn divides) ne))
    rw [show 2 - 1 = (1 : ℕ) by decide, pow_one] at d
    have vanish := dvd_iff_isRoot.mp d
    have nn : (n : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp cop
    simp [IsRoot.def, derivative_X_pow, nn, nz] at vanish
  -- Step 4. Count units.
  have size : orderOf u ∣ Fintype.card (ZMod p)ˣ := orderOf_dvd_card
  rw [ZMod.card_units_eq_totient, Nat.totient_prime hp, show orderOf u = n from exactOrder] at size
  exact ⟨⟨u,rfl,exactOrder⟩, ((Nat.modEq_iff_dvd' hp.one_lt.le).mpr size).symm⟩

private lemma large {n a : ℕ} (hn : 0 < n) (ha : 3 ≤ a) :
    2 ≤ (eval (a : ℤ) (cyclotomic n ℤ)).natAbs := by
  classical
  let z := Complex.exp (2 * ↑Real.pi * Complex.I / ↑n)
  have hz : IsPrimitiveRoot z n := Complex.isPrimitiveRoot_exp n hn.ne'
  have member := (mem_primitiveRoots hn).mpr hz
  have bound (y : ℂ) (hy : y ∈ primitiveRoots n ℂ) : 2 ≤ ‖(a : ℂ) - y‖ := by
    have unit := ((mem_primitiveRoots hn).mp hy).norm'_eq_one hn.ne'
    have h := norm_sub_norm_le (a : ℂ) y
    rw [unit, Complex.norm_natCast] at h
    linarith [show (3 : ℝ) ≤ a by exact_mod_cast ha]
  have estimate : 2 ≤ ‖eval (a : ℂ) (cyclotomic n ℂ)‖ := by
    rw [cyclotomic_eq_prod_X_sub_primitiveRoots hz, eval_prod, norm_prod,
      ← Finset.mul_prod_erase _ _ member]
    simp only [eval_sub, eval_X, eval_C]
    refine (bound z member).trans (le_mul_of_one_le_right (norm_nonneg _) ?_)
    exact Finset.one_le_prod₀ fun y hy =>
      le_trans (by norm_num : (1:ℝ) ≤ 2) (bound y (Finset.mem_of_mem_erase hy))
  have eq := transfer n (a : ℤ) ℂ
  rw [Int.cast_natCast] at eq
  rw [eq, Complex.norm_intCast] at estimate
  rw [← Int.ofNat_le, Int.natCast_natAbs]
  exact_mod_cast estimate

/-- nt.primes.one-mod-n.proof -/
theorem infinitelyMany (n : ℕ) (hn : 1 ≤ n) :
    {p : ℕ | p.Prime ∧ p ≡ 1 [MOD n]}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro b
  let B := b+1
  let a := 3*n*B.factorial
  have ha : 3 ≤ a := by
    have h := Nat.factorial_pos B
    unfold a
    nlinarith
  have lower := large hn ha
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd
    (show (eval (a : ℤ) (cyclotomic n ℤ)).natAbs ≠ 1 by omega)
  have info := divisor hn hp (a : ℤ) (Int.natAbs_dvd_natAbs.mp (by simpa using d))
  have avoids : ¬p ∣ a := by exact_mod_cast info.1
  have big : B < p := by
    by_contra! h
    exact avoids ((Nat.dvd_factorial hp.pos h).mul_left _)
  have cop : ¬p ∣ n := fun h => avoids ((h.mul_left 3).mul_right _)
  exact ⟨p, ⟨hp, (info.2 cop).2⟩, by unfold B at big; omega⟩

end Arche.Lessons.Primes.Cyclotomic

