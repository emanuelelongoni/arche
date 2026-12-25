import Arche.Lessons.Next.N1Factoring.Count
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! `ring.factoring.roots-of-unity`: orbits of `i ↦ q i` count the factors of `X ^ n - 1`. -/

namespace Arche.Lessons.Next.N1Factoring.Unity

open Polynomial Arche.Lessons.Next.N1Factoring.Count

universe u

section Orbits

variable {n q : ℕ}

/-- The permutation `i ↦ q i` of `ℤ/n`, for `q` prime to `n`. -/
def times (h : q.Coprime n) : Equiv.Perm (ZMod n) := Units.mulLeft (ZMod.unitOfCoprime q h)

theorem times_apply (h : q.Coprime n) (i : ZMod n) : times h i = q * i := rfl

theorem times_pow (h : q.Coprime n) (k : ℕ) (i : ZMod n) : (times h ^ k) i = (q : ZMod n) ^ k * i := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, times_apply]; ring

/-- The set of the orbits. -/
abbrev Orbits (h : q.Coprime n) : Type := Quotient (Equiv.Perm.SameCycle.setoid (times h))

/-- On an element of additive order `d` the powers of `q` act as they do modulo `d`. -/
theorem same_iff (i : ZMod n) (a b : ℕ) : (q : ZMod n) ^ a * i = (q : ZMod n) ^ b * i ↔
    (q : ZMod (addOrderOf i)) ^ a = (q : ZMod (addOrderOf i)) ^ b := by
  have e (k : ℕ) : (q : ZMod n) ^ k * i = (q ^ k) • i := by rw [nsmul_eq_mul, Nat.cast_pow]
  rw [e, e, nsmul_eq_nsmul_iff_modEq, ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow]

theorem order_pos {d : ℕ} [NeZero d] (h : q.Coprime d) : 0 < orderOf (q : ZMod d) := by
  rw [← ZMod.coe_unitOfCoprime q h, orderOf_units]
  exact orderOf_pos _

variable [NeZero n]

theorem dvd_n (i : ZMod n) : addOrderOf i ∣ n := by
  simpa [ZMod.card] using addOrderOf_dvd_card (x := i)

/-- The orbit of `i` consists of the `q ^ k i` with `k < ord_d(q)`, `d` the additive order. -/
theorem orbit_iff (h : q.Coprime n) (i j : ZMod n) : (times h).SameCycle i j ↔
    ∃ k < orderOf (q : ZMod (addOrderOf i)), (q : ZMod n) ^ k * i = j := by
  have : NeZero (addOrderOf i) := ⟨(addOrderOf_pos i).ne'⟩
  have hpos := order_pos (h.coprime_dvd_right (dvd_n i))
  constructor
  · intro hs
    obtain ⟨k, hk⟩ := hs.exists_nat_pow_eq
    refine ⟨k % _, Nat.mod_lt _ hpos, ?_⟩
    rw [← hk, times_pow, same_iff, pow_mod_orderOf]
  · rintro ⟨k, -, hk⟩
    exact ⟨k, by rw [zpow_natCast, times_pow, hk]⟩

open Classical in
/-- Each orbit of elements of additive order `d` has `ord_d(q)` elements. -/
theorem orbit_card (h : q.Coprime n) (i : ZMod n) :
    (Finset.univ.filter fun j => (times h).SameCycle i j).card =
      orderOf (q : ZMod (addOrderOf i)) := by
  have : (Finset.univ.filter fun j => (times h).SameCycle i j) =
      (Finset.range (orderOf (q : ZMod (addOrderOf i)))).image fun k => (q : ZMod n) ^ k * i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, orbit_iff, Finset.mem_image,
      Finset.mem_range]
  rw [this, Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  exact pow_injOn_Iio_orderOf (Finset.mem_range.mp ha) (Finset.mem_range.mp hb)
    ((same_iff i a b).mp hab)

theorem order_dvd (h : q.Coprime n) {i j : ZMod n} (hs : (times h).SameCycle i j) :
    addOrderOf j ∣ addOrderOf i := by
  obtain ⟨k, -, rfl⟩ := (orbit_iff h i j).mp hs
  rw [addOrderOf_dvd_iff_nsmul_eq_zero, nsmul_eq_mul, mul_left_comm, ← nsmul_eq_mul,
    addOrderOf_nsmul_eq_zero, mul_zero]

/-- The additive order is the same on a whole orbit. -/
noncomputable def order (h : q.Coprime n) : Orbits h → ℕ :=
  Quotient.lift addOrderOf fun _ _ hs => Nat.dvd_antisymm (order_dvd h hs.symm) (order_dvd h hs)

open Classical in
/-- The orbits of elements of order `d` have `φ(d)` elements together. -/
theorem fibre (h : q.Coprime n) {d : ℕ} (hd : d ∣ n) :
    (Finset.univ.filter fun x : Orbits h => order h x = d).card * orderOf (q : ZMod d) =
      d.totient := by
  have hc : (Finset.univ.filter fun i : ZMod n => addOrderOf i = d).card = d.totient :=
    IsAddCyclic.card_addOrderOf_eq_totient (by rwa [ZMod.card])
  rw [← hc, Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter fun i : ZMod n => addOrderOf i = d) (f := fun i => (Quotient.mk _ i : Orbits h))
    (t := Finset.univ.filter fun x : Orbits h => order h x = d)
    (fun i hi => Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩))]
  rw [Finset.sum_const_nat (m := orderOf (q : ZMod d))]
  intro x hx
  obtain ⟨i, rfl⟩ := Quotient.exists_rep x
  have hi : addOrderOf i = d := (Finset.mem_filter.mp hx).2
  subst hi
  rw [← orbit_card h i]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨-, e⟩
    exact (Quotient.exact e).symm
  · intro hs
    exact ⟨Nat.dvd_antisymm (order_dvd h hs) (order_dvd h hs.symm), Quotient.sound hs.symm⟩

/-- Step 3: the number of orbits as a sum over the divisors of `n`. -/
theorem orbits_sum (h : q.Coprime n) :
    Nat.card (Orbits h) = ∑ d ∈ n.divisors, d.totient / orderOf (q : ZMod d) := by
  classical
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (f := order h) (t := n.divisors) fun x _ => ?_]
  · refine Finset.sum_congr rfl fun d hd => ?_
    have hd := Nat.dvd_of_mem_divisors hd
    have : NeZero d := ⟨fun e => NeZero.ne n (Nat.eq_zero_of_zero_dvd (e ▸ hd))⟩
    exact (Nat.div_eq_of_eq_mul_left (order_pos (h.coprime_dvd_right hd)) (fibre h hd).symm).symm
  · obtain ⟨i, rfl⟩ := Quotient.exists_rep x
    exact Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨dvd_n i, NeZero.ne n⟩)

end Orbits

section Factors

variable {F : Type u} [Field F] [Fintype F] {n : ℕ} [NeZero n]

omit [Fintype F] in
theorem monic : (X ^ n - 1 : F[X]).Monic := monic_X_pow_sub_C 1 (NeZero.ne n)

omit [Fintype F] [NeZero n] in
theorem degree : (X ^ n - 1 : F[X]).natDegree = n := natDegree_X_pow_sub_C (n := n) (a := (1 : F))

omit [NeZero n] in
theorem cast_ne_zero (h : (Fintype.card F).Coprime n) : (n : F) ≠ 0 := by
  obtain ⟨p, hp⟩ := CharP.exists F
  obtain ⟨k, hpp, hk⟩ := FiniteField.card F p
  intro h0
  have h1 : p ∣ n := (CharP.cast_eq_zero_iff F p n).mp h0
  have h2 : p ∣ Fintype.card F := hk ▸ dvd_pow_self p k.pos.ne'
  exact hpp.one_lt.ne' (Nat.dvd_one.mp (h ▸ Nat.dvd_gcd h2 h1))

/-- Step 1: `X ^ n - 1` has no repeated factor. -/
theorem noSquare (h : (Fintype.card F).Coprime n) : NoSquare (X ^ n - 1 : F[X]) := by
  rintro g hg ⟨k, hk⟩
  have h1 : g ∣ X ^ n - 1 := ⟨g * k, by rw [hk]; ring⟩
  have h2 : g ∣ C (n : F) * X ^ (n - 1) := by
    have : derivative (X ^ n - 1 : F[X]) = C (n : F) * X ^ (n - 1) := by
      rw [derivative_sub, derivative_one, sub_zero, derivative_X_pow]
    rw [← this, hk, derivative_mul, sq, derivative_mul]
    exact ⟨2 * derivative g * k + g * derivative k, by ring⟩
  have hC : C (n : F)⁻¹ * C (n : F) = (1 : F[X]) := by
    rw [← C_mul, inv_mul_cancel₀ (cast_ne_zero h), C_1]
  have h3 : g ∣ X ^ n := by
    have : (X ^ n : F[X]) = (C (n : F)⁻¹ * X) * (C (n : F) * X ^ (n - 1)) := by
      have hX : (X : F[X]) * X ^ (n - 1) = X ^ n := mul_pow_sub_one (NeZero.ne n) X
      linear_combination (-X ^ n : F[X]) * hC - (C (n : F)⁻¹ * C (n : F)) * hX
    rw [this]; exact h2.mul_left _
  have h4 : g ∣ 1 := by
    have := dvd_sub h3 h1
    rwa [sub_sub_cancel] at this
  have := natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one h4)
  omega

omit [Fintype F] [NeZero n] in
theorem root_pow : AdjoinRoot.root (X ^ n - 1 : F[X]) ^ n = 1 := by
  have := AdjoinRoot.mk_self (f := (X ^ n - 1 : F[X]))
  rwa [map_sub, map_pow, map_one, sub_eq_zero] at this

omit [Fintype F] in
/-- The powers `x ^ i` with `i` in `ℤ/n` form a basis. -/
theorem exists_basis : ∃ b : Module.Basis (ZMod n) F (AdjoinRoot (X ^ n - 1 : F[X])),
    ∀ i, b i = AdjoinRoot.root (X ^ n - 1 : F[X]) ^ i.val := by
  let P := AdjoinRoot.powerBasis' (monic (F := F) (n := n))
  have hd : P.dim = n := degree
  let e : Fin P.dim ≃ ZMod n := (finCongr hd).trans (ZMod.finEquiv n).toEquiv
  have he (i : Fin P.dim) : (e i).val = i := by
    have (m : ℕ) [NeZero m] (j : Fin m) : (ZMod.finEquiv m j).val = j := by
      cases m with
      | zero => exact j.elim0
      | succ m => rfl
    exact this n _
  refine ⟨P.basis.reindex e, fun i => ?_⟩
  obtain ⟨i, rfl⟩ := e.surjective i
  rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply, he, PowerBasis.basis_eq_pow]
  rfl

/-- Step 2: the fixed elements are those with coefficients constant on the orbits. -/
theorem factors_card (h : (Fintype.card F).Coprime n) :
    (factors (X ^ n - 1 : F[X])).ncard = Nat.card (Orbits h) := by
  classical
  rw [← finrank_fixed monic.ne_zero (noSquare h)]
  obtain ⟨b, hb⟩ := exists_basis (F := F) (n := n)
  let σ := times h
  -- the power map sends `x ^ i` to `x ^ (q i)`
  have hpow (i : ZMod n) : power _ (b i) = b (σ i) := by
    rw [power_apply, hb, hb, ← pow_mul, pow_eq_pow_mod _ root_pow]
    congr 1
    change _ = ((Fintype.card F : ZMod n) * i).val
    rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod, mul_comm]
  have hcoord (a) (i : ZMod n) : b.equivFun (power _ a) (σ i) = b.equivFun a i := by
    have : b.coord (σ i) ∘ₗ power _ = b.coord i := b.ext fun j => by
      rw [LinearMap.comp_apply, hpow, b.coord_apply, b.coord_apply, b.repr_self, b.repr_self,
        Finsupp.single_apply, Finsupp.single_apply]
      simp only [σ.injective.eq_iff]
    exact LinearMap.congr_fun this a
  have hfix (a) : a ∈ fixed (X ^ n - 1 : F[X]) ↔ ∀ i, b.equivFun a (σ i) = b.equivFun a i := by
    rw [mem_fixed, ← power_apply]
    constructor
    · intro ha i
      conv_lhs => rw [← ha]
      exact hcoord a i
    · intro ha
      refine b.equivFun.injective (funext fun j => ?_)
      obtain ⟨i, rfl⟩ := σ.surjective j
      rw [hcoord, ha]
  -- functions on the set of orbits
  let L : (Orbits h → F) →ₗ[F] AdjoinRoot (X ^ n - 1 : F[X]) :=
    b.equivFun.symm.toLinearMap ∘ₗ LinearMap.funLeft F F (Quotient.mk _)
  have hL (c : Orbits h → F) (i) : b.equivFun (L c) i = c (Quotient.mk _ i) :=
    congrFun (b.equivFun.apply_symm_apply _) i
  have Linj : Function.Injective L := fun c d hcd => funext fun x => by
    obtain ⟨i, rfl⟩ := Quotient.exists_rep x
    rw [← hL c i, ← hL d i, hcd]
  have range : LinearMap.range L = fixed (X ^ n - 1 : F[X]) := by
    ext a
    rw [LinearMap.mem_range, hfix]
    constructor
    · rintro ⟨c, rfl⟩ i
      rw [hL, hL]
      exact congrArg c (Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr (.refl _ _)))
    · intro ha
      have hk (k : ℕ) (i) : b.equivFun a ((σ ^ k) i) = b.equivFun a i := by
        induction k with
        | zero => rfl
        | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ha, ih]
      let c : Orbits h → F := Quotient.lift (b.equivFun a) fun i j hs => by
        obtain ⟨k, rfl⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hs
        exact (hk k i).symm
      exact ⟨c, b.equivFun.injective (funext fun i => hL c i)⟩
  rw [← range, LinearMap.finrank_range_of_inj Linj, Module.finrank_fintype_fun_eq_card,
    Nat.card_eq_fintype_card]

end Factors

section Seven

theorem seven_coprime : Nat.Coprime 2 7 := by decide

theorem seven (i j : ZMod 7) : (times seven_coprime).SameCycle i j ↔
    j = i ∨ j = 2 * i ∨ j = 4 * i := by
  constructor
  · intro hs
    obtain ⟨k, hk⟩ := hs.exists_nat_pow_eq
    rw [times_pow, pow_eq_pow_mod k (show ((2 : ℕ) : ZMod 7) ^ 3 = 1 by decide)] at hk
    have := Nat.mod_lt k (show 0 < 3 by decide)
    subst hk
    generalize k % 3 = m at *
    interval_cases m
    · exact .inl (by simp)
    · exact .inr (.inl (by simp))
    · exact .inr (.inr (by norm_num))
  · rintro (rfl | rfl | rfl)
    · exact .refl _ _
    · exact ⟨1, by simp [times_apply]⟩
    · exact ⟨2, by rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, times_pow]; norm_num⟩

theorem seven_factors : (X ^ 7 - 1 : (ZMod 2)[X]) =
    (X + 1) * (X ^ 3 + X + 1) * (X ^ 3 + X ^ 2 + 1) := by
  linear_combination (-X ^ 6 - X ^ 5 - 2 * X ^ 4 - 2 * X ^ 3 - X ^ 2 - X - 1) * two_zero

theorem cubic' : Irreducible (X ^ 3 + X + 1 : (ZMod 2)[X]) := by
  have hd : (X ^ 3 + X + 1 : (ZMod 2)[X]).natDegree = 3 := by compute_degree!
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide) fun x => ?_
  simp only [IsRoot.def, eval_add, eval_pow, eval_X, eval_one]; revert x; decide

end Seven

/-- `ring.factoring.roots-of-unity.proof`: for a field `F` with `q` elements and `n ≥ 1` prime
to `q`, `X ^ n - 1` has no repeated factor, the number of its irreducible factors up to constants
is the number of orbits of `i ↦ q i` on `ℤ/n`, and this is the sum of `φ(d) / ord_d(q)` over the
divisors `d` of `n`, where each quotient is exact and `ord_1(q) = 1`. For `q = 2`, `n = 7` the
orbits are `{0}`, `{1, 2, 4}`, `{3, 6, 5}`, and the factorisation is the one of the text. -/
theorem rootsOfUnity :
    (∀ (F : Type u) [Field F] [Fintype F] (n : ℕ) [NeZero n] (h : (Fintype.card F).Coprime n),
      NoSquare (X ^ n - 1 : F[X]) ∧
      (factors (X ^ n - 1 : F[X])).ncard = Nat.card (Orbits h) ∧
      Nat.card (Orbits h) = ∑ d ∈ n.divisors, d.totient / orderOf (Fintype.card F : ZMod d) ∧
      (∀ d ∈ n.divisors, orderOf (Fintype.card F : ZMod d) ∣ d.totient) ∧
      orderOf (Fintype.card F : ZMod 1) = 1) ∧
    ({j | (times seven_coprime).SameCycle 0 j} = {0} ∧
      {j | (times seven_coprime).SameCycle 1 j} = {1, 2, 4} ∧
      {j | (times seven_coprime).SameCycle 3 j} = {3, 6, 5} ∧
      (Set.univ : Set (ZMod 7)) = {0} ∪ {1, 2, 4} ∪ {3, 6, 5}) ∧
    (X ^ 7 - 1 : (ZMod 2)[X]) = (X + 1) * (X ^ 3 + X + 1) * (X ^ 3 + X ^ 2 + 1) ∧
    Irreducible (X + 1 : (ZMod 2)[X]) ∧ Irreducible (X ^ 3 + X + 1 : (ZMod 2)[X]) ∧
    Irreducible (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]) := by
  classical
  refine ⟨fun F _ _ n _ h => ⟨noSquare h, factors_card h, orbits_sum h, fun d hd => ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, seven_factors, ?_, cubic', cubic⟩
  · exact ⟨_, (fibre h (Nat.dvd_of_mem_divisors hd)).symm.trans (mul_comm _ _)⟩
  · rw [Subsingleton.elim (Fintype.card F : ZMod 1) 1, orderOf_one]
  · ext j; simp only [Set.mem_ofPred_eq, seven, Set.mem_singleton_iff]; revert j; decide
  · ext j
    simp only [Set.mem_ofPred_eq, seven, Set.mem_singleton_iff, Set.mem_insert_iff]
    revert j; decide
  · ext j
    simp only [Set.mem_ofPred_eq, seven, Set.mem_singleton_iff, Set.mem_insert_iff]
    revert j; decide
  · ext j
    simp only [Set.mem_univ, Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]
    revert j; decide
  · exact irreducible_of_degree_eq_one (by compute_degree!)

end Arche.Lessons.Next.N1Factoring.Unity
