import Arche.Lessons.Next.N1Factoring.Count
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! `ring.factoring.roots-of-unity`: orbits of `i ↦ q i` count the factors of `X ^ n - 1`
and give their degrees. -/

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

section Least

/-- `ord_d(q)`: the least `k ≥ 1` such that `d` divides `q ^ k - 1`. -/
noncomputable def ord (d q : ℕ) : ℕ := sInf {k | 1 ≤ k ∧ d ∣ q ^ k - 1}

theorem dvd_iff {d q : ℕ} (hq : 1 ≤ q) (k : ℕ) : d ∣ q ^ k - 1 ↔ (q : ZMod d) ^ k = 1 := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ hq), sub_eq_zero, Nat.cast_pow,
    Nat.cast_one]

/-- `ord_d(q)` is the order of the residue `q` modulo `d`. -/
theorem ord_isLeast {d q : ℕ} [NeZero d] (hq : 1 ≤ q) (h : q.Coprime d) :
    IsLeast {k | 1 ≤ k ∧ d ∣ q ^ k - 1} (orderOf (q : ZMod d)) :=
  ⟨⟨order_pos h, (dvd_iff hq _).2 (pow_orderOf_eq_one _)⟩,
    fun _ hk => orderOf_le_of_pow_eq_one hk.1 ((dvd_iff hq _).1 hk.2)⟩

theorem ord_eq {d q : ℕ} [NeZero d] (hq : 1 ≤ q) (h : q.Coprime d) :
    ord d q = orderOf (q : ZMod d) := (ord_isLeast hq h).csInf_eq

end Least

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

/-! ### Step 4: the degree of one factor -/

section Degree

variable {F : Type u} [Field F] {n : ℕ} {g : F[X]}

/-- `x ^ i = 1` in `F[X]/(g)` exactly if `g` divides `X ^ i - 1`. -/
theorem root_pow_iff (i : ℕ) : AdjoinRoot.root g ^ i = 1 ↔ g ∣ X ^ i - 1 := by
  rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, map_one, AdjoinRoot.mk_X, sub_eq_zero]

/-- The least `d ≥ 1` for which `g` divides `X ^ d - 1` is the order of `x`. -/
theorem least_iff [NeZero n] (hg : g ∣ X ^ n - 1) (d : ℕ) : orderOf (AdjoinRoot.root g) = d ↔
    0 < d ∧ g ∣ X ^ d - 1 ∧ ∀ e, 0 < e → e < d → ¬ g ∣ X ^ e - 1 := by
  simp only [← root_pow_iff]
  constructor
  · rintro rfl
    exact ⟨orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2
      ⟨n, Nat.pos_of_ne_zero (NeZero.ne n), (root_pow_iff n).2 hg⟩), pow_orderOf_eq_one _,
      fun e he hlt h => hlt.not_ge (orderOf_le_of_pow_eq_one he h)⟩
  · rintro ⟨h0, h1, h2⟩
    exact (orderOf_eq_iff h0).2 ⟨h1, fun m hm hp => h2 m hp hm⟩

theorem least_dvd (hg : g ∣ X ^ n - 1) : orderOf (AdjoinRoot.root g) ∣ n :=
  orderOf_dvd_of_pow_eq_one ((root_pow_iff n).2 hg)

variable [Fintype F]

/-- Raising to the power `q` respects sums and products of `E = F[X]/(g)` and fixes `F`. -/
noncomputable def frob (g : F[X]) : AdjoinRoot g →ₐ[F] AdjoinRoot g :=
  AlgHom.ofLinearMap (power g) (one_pow _) fun a b => mul_pow a b _

theorem frob_pow (k : ℕ) (y : AdjoinRoot g) : (frob g ^ k) y = y ^ Fintype.card F ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', AlgHom.mul_apply, ih, pow_succ, pow_mul]; rfl

/-- A factor of `X ^ n - 1` with the least number `d` has the degree `ord_d(q)`. -/
theorem degree_eq [NeZero n] (h : (Fintype.card F).Coprime n) (hi : Irreducible g) (hg : g ∣ X ^ n - 1) :
    g.natDegree = orderOf (Fintype.card F : ZMod (orderOf (AdjoinRoot.root g))) := by
  classical
  have : Fact (Irreducible g) := ⟨hi⟩
  set x := AdjoinRoot.root g with hx
  have cancel (a b : ℕ) : x ^ a = x ^ b ↔ a ≡ b [MOD orderOf x] := by
    obtain ⟨u, hu⟩ : IsUnit x := IsUnit.of_pow_eq_one ((root_pow_iff n).2 hg) (NeZero.ne n)
    rw [← hu, orderOf_units, ← pow_eq_pow_iff_modEq, ← Units.val_inj, Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val]
  have same (a b : ℕ) : x ^ Fintype.card F ^ a = x ^ Fintype.card F ^ b ↔
      (Fintype.card F : ZMod (orderOf x)) ^ a = (Fintype.card F : ZMod (orderOf x)) ^ b := by
    rw [cancel, ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow]
  set k := orderOf (Fintype.card F : ZMod (orderOf x)) with hk
  apply le_antisymm
  · -- all elements of `E` satisfy `y ^ (q ^ k) = y`
    have hxk : x ^ Fintype.card F ^ k = x := by
      have := (same k 0).2 (by rw [hk, pow_orderOf_eq_one, pow_zero])
      rwa [pow_zero, pow_one] at this
    have hall (y : AdjoinRoot g) : y ^ Fintype.card F ^ k = y := by
      have e : frob g ^ k = AlgHom.id F _ := AdjoinRoot.algHom_ext (by rw [frob_pow]; exact hxk)
      rw [← frob_pow, e, AlgHom.id_apply]
    let P := AdjoinRoot.powerBasis hi.ne_zero
    have : Module.Finite F (AdjoinRoot g) := P.finite
    have : Finite (AdjoinRoot g) := Module.finite_of_finite F
    let := Fintype.ofFinite (AdjoinRoot g)
    have hcard : Fintype.card (AdjoinRoot g) = Fintype.card F ^ g.natDegree := by
      rw [Module.card_eq_pow_finrank (K := F), P.finrank, AdjoinRoot.powerBasis_dim]
    have hd := least_dvd hg
    have : NeZero (orderOf x) := ⟨fun e => NeZero.ne n (Nat.eq_zero_of_zero_dvd (e ▸ hd))⟩
    have h0 : 0 < k := order_pos (h.coprime_dvd_right hd)
    have h1 : 1 < Fintype.card F ^ k := Nat.one_lt_pow h0.ne' Fintype.one_lt_card
    have hle := card_le_degree_of_subset_roots (R := AdjoinRoot g)
      (p := X ^ Fintype.card F ^ k - X) (Z := Finset.univ) fun y _ => by
        rw [mem_roots (X_pow_sub_X_ne_zero h1)]
        simp [IsRoot.def, hall y]
    rw [natDegree_X_pow_sub_X h1, Finset.card_univ, hcard] at hle
    exact (Nat.pow_le_pow_iff_right Fintype.one_lt_card).1 hle
  · -- `x, x ^ q, …, x ^ (q ^ (k - 1))` are different roots of `g`
    have hinj : ((Finset.range k).image fun i => x ^ Fintype.card F ^ i).card = k := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      exact fun a ha b hb hab => pow_injOn_Iio_orderOf (Finset.mem_range.mp ha)
        (Finset.mem_range.mp hb) ((same a b).1 hab)
    rw [← hinj, ← natDegree_map (algebraMap F (AdjoinRoot g))]
    refine card_le_degree_of_subset_roots fun y hy => ?_
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hy)
    rw [mem_roots (Polynomial.map_ne_zero hi.ne_zero), IsRoot.def, eval_map_algebraMap, ← frob_pow,
      aeval_algHom_apply]
    have : aeval x g = 0 := by rw [hx, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    rw [this, map_zero]

end Degree

/-! ### Step 5: how often each degree occurs -/

section Often

variable {F : Type u} [Field F] {n : ℕ} [NeZero n]

/-- The irreducible factors of `X ^ n - 1` with the least number `d`. -/
def level (F : Type u) [Field F] (n d : ℕ) : Set F[X] :=
  {g ∈ factors (X ^ n - 1 : F[X]) | orderOf (AdjoinRoot.root g) = d}

theorem finite_factors : (factors (X ^ n - 1 : F[X])).Finite := by
  classical
  rw [← factors_coe monic.ne_zero]; exact Finset.finite_toSet _

omit [NeZero n] in
/-- The irreducible factors of `X ^ d - 1` are those of `X ^ n - 1` whose least number divides `d`. -/
theorem factors_dvd {d : ℕ} (hd : d ∣ n) (g : F[X]) : g ∈ factors (X ^ d - 1 : F[X]) ↔
    g ∈ factors (X ^ n - 1 : F[X]) ∧ orderOf (AdjoinRoot.root g) ∣ d := by
  constructor
  · rintro ⟨hm, hi, hg⟩
    exact ⟨⟨hm, hi, (root_pow_iff n).1 (orderOf_dvd_iff_pow_eq_one.1 ((least_dvd hg).trans hd))⟩,
      least_dvd hg⟩
  · rintro ⟨⟨hm, hi, -⟩, hg⟩
    exact ⟨hm, hi, (root_pow_iff d).1 (orderOf_dvd_iff_pow_eq_one.1 hg)⟩

theorem sum_levels {d : ℕ} (hd : d ∣ n) :
    (factors (X ^ d - 1 : F[X])).ncard = ∑ e ∈ d.divisors, (level F n e).ncard := by
  classical
  have d0 : NeZero d := ⟨fun e => NeZero.ne n (Nat.eq_zero_of_zero_dvd (e ▸ hd))⟩
  rw [Set.ncard_eq_toFinset_card _ (finite_factors (F := F) (n := d)),
    Finset.card_eq_sum_card_fiberwise (f := fun g : F[X] => orderOf (AdjoinRoot.root g))
      (t := d.divisors) fun g hg => ?_]
  · refine Finset.sum_congr rfl fun e he => ?_
    rw [← Set.ncard_coe_finset]
    congr 1
    ext g
    simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, level,
      factors_dvd hd]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ Nat.dvd_of_mem_divisors he⟩, h2⟩
  · have := (Set.Finite.mem_toFinset _).1 hg
    exact Finset.mem_coe.2 (Nat.mem_divisors.2 ⟨least_dvd this.2.2, d0.ne⟩)

variable [Fintype F]

/-- `a_d = φ(d) / ord_d(q)`, by induction on `d`. -/
theorem level_card (h : (Fintype.card F).Coprime n) (d : ℕ) (hd : d ∣ n) :
    (level F n d).ncard = d.totient / orderOf (Fintype.card F : ZMod d) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    have d0 : NeZero d := ⟨fun e => NeZero.ne n (Nat.eq_zero_of_zero_dvd (e ▸ hd))⟩
    have hc := h.coprime_dvd_right hd
    -- the first three steps for `d` in the place of `n`
    have hs := (sum_levels (F := F) hd).symm.trans ((factors_card hc).trans (orbits_sum hc))
    rw [← Nat.insert_self_properDivisors d0.ne, Finset.sum_insert Nat.self_notMem_properDivisors,
      Finset.sum_insert Nat.self_notMem_properDivisors, Finset.sum_congr rfl fun e he => ih e (Nat.mem_properDivisors.1 he).2
        ((Nat.mem_properDivisors.1 he).1.trans hd)] at hs
    exact Nat.add_right_cancel hs

/-- The factors correspond to the orbits: the least number of a factor is the additive order of the
elements of its orbit. -/
theorem exists_equiv (h : (Fintype.card F).Coprime n) :
    ∃ e : factors (X ^ n - 1 : F[X]) ≃ Orbits h,
      ∀ g, order h (e g) = orderOf (AdjoinRoot.root (g : F[X])) := by
  classical
  have : Finite (factors (X ^ n - 1 : F[X])) := finite_factors
  have key (d : ℕ) : Nonempty ({g : factors (X ^ n - 1 : F[X]) //
      orderOf (AdjoinRoot.root (g : F[X])) = d} ≃ {x : Orbits h // order h x = d}) := by
    by_cases hd : d ∣ n
    · refine Finite.card_eq.1 ?_
      have d0 : NeZero d := ⟨fun e => NeZero.ne n (Nat.eq_zero_of_zero_dvd (e ▸ hd))⟩
      have e1 := (Nat.div_eq_of_eq_mul_left (order_pos (h.coprime_dvd_right hd))
        (fibre h hd).symm).symm
      have e2 : Nat.card {x : Orbits h // order h x = d} =
          (Finset.univ.filter fun x : Orbits h => order h x = d).card := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [e2, e1, ← level_card h d hd, ← Nat.card_coe_set_eq]
      exact Nat.card_congr ⟨fun g => ⟨g.1.1, g.1.2, g.2⟩, fun g => ⟨⟨g.1, g.2.1⟩, g.2.2⟩,
        fun _ => rfl, fun _ => rfl⟩
    · have : IsEmpty {g : factors (X ^ n - 1 : F[X]) // orderOf (AdjoinRoot.root (g : F[X])) = d} :=
        ⟨fun g => hd (g.2 ▸ least_dvd g.1.2.2.2)⟩
      have : IsEmpty {x : Orbits h // order h x = d} := ⟨by
        rintro ⟨x, hx⟩
        obtain ⟨i, rfl⟩ := Quotient.exists_rep x
        exact hd (hx ▸ dvd_n i)⟩
      exact ⟨Equiv.equivOfIsEmpty _ _⟩
  exact ⟨Equiv.ofFiberEquiv fun d => (key d).some, fun g => Equiv.ofFiberEquiv_map _ g⟩

/-- The set of the elements of an orbit. -/
def elements {q : ℕ} {h : q.Coprime n} (x : Orbits h) : Set (ZMod n) := {i | Quotient.mk _ i = x}

/-- Step 3: an orbit whose elements have the additive order `d` has `ord_d(q)` elements. -/
theorem elements_card {q : ℕ} (h : q.Coprime n) (x : Orbits h) :
    (elements x).ncard = orderOf (q : ZMod (order h x)) := by
  classical
  obtain ⟨i, rfl⟩ := Quotient.exists_rep x
  change _ = orderOf (q : ZMod (addOrderOf i))
  rw [← orbit_card h i, ← Set.ncard_coe_finset]
  congr 1
  ext j
  simp only [elements, Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and]
  exact ⟨fun e => (Quotient.exact e).symm, fun e => Quotient.sound e.symm⟩

end Often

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

/-- `ring.factoring.roots-of-unity.proof`: let `F` be a field with `q` elements and `n ≥ 1` prime
to `q`. For `d ∣ n`, `ord d q` is the least `k ≥ 1` such that `d` divides `q ^ k - 1`, and it divides
`φ(d)`. (a) `X ^ n - 1` has no repeated factor, the number of its irreducible factors up to constants
is the number of orbits of `i ↦ q i` on `ℤ/n`, and this is the sum of `φ(d) / ord_d(q)` over the
divisors `d` of `n`. (b) A bijection from the factors to the orbits takes the degree to the size, and
for `d ∣ n` there are `φ(d) / ord_d(q)` factors that divide `X ^ d - 1` and no `X ^ e - 1` with
`0 < e < d`, each of the degree `ord_d(q)`. For `q = 2`, `n = 7` the orbits are `{0}`, `{1, 2, 4}`,
`{3, 6, 5}`, and the factorisation is the one of the text. -/
theorem rootsOfUnity :
    (∀ (F : Type u) [Field F] [Fintype F] (n : ℕ) [NeZero n] (h : (Fintype.card F).Coprime n),
      (∀ d ∈ n.divisors, IsLeast {k | 1 ≤ k ∧ d ∣ Fintype.card F ^ k - 1} (ord d (Fintype.card F)) ∧
        ord d (Fintype.card F) ∣ d.totient) ∧
      (NoSquare (X ^ n - 1 : F[X]) ∧
        (factors (X ^ n - 1 : F[X])).ncard = Nat.card (Orbits h) ∧
        Nat.card (Orbits h) = ∑ d ∈ n.divisors, d.totient / ord d (Fintype.card F)) ∧
      (∃ e : factors (X ^ n - 1 : F[X]) ≃ Orbits h,
        ∀ g : factors (X ^ n - 1 : F[X]), (g : F[X]).natDegree = (elements (e g)).ncard) ∧
      ∀ d ∈ n.divisors,
        {g ∈ factors (X ^ n - 1 : F[X]) | g ∣ X ^ d - 1 ∧
          ∀ e, 0 < e → e < d → ¬ g ∣ X ^ e - 1}.ncard = d.totient / ord d (Fintype.card F) ∧
        ∀ g ∈ factors (X ^ n - 1 : F[X]), g ∣ X ^ d - 1 →
          (∀ e, 0 < e → e < d → ¬ g ∣ X ^ e - 1) → g.natDegree = ord d (Fintype.card F)) ∧
    ({j | (times seven_coprime).SameCycle 0 j} = {0} ∧
      {j | (times seven_coprime).SameCycle 1 j} = {1, 2, 4} ∧
      {j | (times seven_coprime).SameCycle 3 j} = {3, 6, 5} ∧
      (Set.univ : Set (ZMod 7)) = {0} ∪ {1, 2, 4} ∪ {3, 6, 5}) ∧
    (X ^ 7 - 1 : (ZMod 2)[X]) = (X + 1) * (X ^ 3 + X + 1) * (X ^ 3 + X ^ 2 + 1) ∧
    Irreducible (X + 1 : (ZMod 2)[X]) ∧ Irreducible (X ^ 3 + X + 1 : (ZMod 2)[X]) ∧
    Irreducible (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]) := by
  classical
  refine ⟨fun F _ _ n _ h => ?_, ⟨?_, ?_, ?_, ?_⟩, seven_factors, ?_, cubic', cubic⟩
  · have hq : 1 ≤ Fintype.card F := Fintype.card_pos
    have he (d) (hd : d ∈ n.divisors) :
        ord d (Fintype.card F) = orderOf (Fintype.card F : ZMod d) := by
      have hd := Nat.dvd_of_mem_divisors hd
      have : NeZero d := ⟨fun e => NeZero.ne n (Nat.eq_zero_of_zero_dvd (e ▸ hd))⟩
      exact ord_eq hq (h.coprime_dvd_right hd)
    have hset (d) (hd : d ∈ n.divisors) (g) (hg : g ∈ factors (X ^ n - 1 : F[X])) :
        orderOf (AdjoinRoot.root g) = d ↔
          g ∣ X ^ d - 1 ∧ ∀ e, 0 < e → e < d → ¬ g ∣ X ^ e - 1 :=
      (least_iff hg.2.2 d).trans (and_iff_right (Nat.pos_of_mem_divisors hd))
    refine ⟨fun d hd => ⟨?_, ?_⟩, ⟨noSquare h, factors_card h, ?_⟩, ?_, fun d hd => ⟨?_, ?_⟩⟩
    · have hd' := Nat.dvd_of_mem_divisors hd
      have : NeZero d := ⟨fun e => NeZero.ne n (Nat.eq_zero_of_zero_dvd (e ▸ hd'))⟩
      rw [he d hd]; exact ord_isLeast hq (h.coprime_dvd_right hd')
    · rw [he d hd]
      exact ⟨_, (fibre h (Nat.dvd_of_mem_divisors hd)).symm.trans (mul_comm _ _)⟩
    · rw [orbits_sum h]; exact Finset.sum_congr rfl fun d hd => by rw [he d hd]
    · obtain ⟨e, hoe⟩ := exists_equiv (F := F) h
      exact ⟨e, fun g => by rw [elements_card, hoe]; exact degree_eq h g.2.2.1 g.2.2.2⟩
    · rw [he d hd, ← level_card h d (Nat.dvd_of_mem_divisors hd)]
      congr 1
      ext g
      exact and_congr_right fun hg => (hset d hd g hg).symm
    · intro g hg h1 h2
      have hl := (hset d hd g hg).2 ⟨h1, h2⟩
      rw [he d hd, degree_eq h hg.2.1 hg.2.2, hl]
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
