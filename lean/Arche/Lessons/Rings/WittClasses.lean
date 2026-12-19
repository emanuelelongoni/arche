import Arche.Lessons.Rings.Centralisers
import Arche.Lessons.Rings.WittConventions
import Arche.Lessons.Cosets.ClassSize
import Mathlib.FieldTheory.Finite.GaloisField

set_option autoImplicit false

namespace Arche.Witt
open Polynomial

/-- x.ring.witt.centre.solution and x.ring.witt.centralisers.solution, counting lists. -/
theorem coordinateCount (K V : Type*) [Field K] [AddCommGroup V] [Module K V] [Finite V] :
    ∃ (m : ℕ) (b : Module.Basis (Fin m) K V), m = Module.finrank K V ∧
      (∃ e : V ≃ (Fin m → K), e = b.equivFun.toEquiv) ∧ Nat.card V = Nat.card K ^ m := by
  let b := Module.finBasis K V
  exact ⟨_, b, rfl, ⟨b.equivFun.toEquiv, rfl⟩, by
    rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_fun, Nat.card_fin]⟩

/-- x.ring.witt.classes.solution, counting units. -/
theorem unitsCount {R : Type*} [Ring R] [Finite R] (hne : (0 : R) ≠ 1)
    (inv : ∀ x : R, x ≠ 0 → IsUnit x) : Nat.card Rˣ = Nat.card R - 1 := by
  classical
  let := Fintype.ofFinite R
  let e : Rˣ ≃ {x : R // x ≠ 0} :=
    { toFun := fun u => ⟨u, (unitsIff hne inv u).mp u.isUnit⟩
      invFun := fun x => ((unitsIff hne inv x).mpr x.property).unit
      left_inv := fun _ => Units.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl (fun x : R => x = 0), Fintype.card_subtype_eq]

/-- x.ring.witt.centre.solution, step 2. Construct the prime field and count coordinates. -/
theorem primeField (C : Type*) [Field C] [Finite C] :
    ∃ (p k : ℕ) (_ : Fact p.Prime), (∃ residue : ZMod p →+* C,
      Function.Injective residue ∧ (∀ m : ℕ, residue (m : ZMod p) = (m : C)) ∧
      (letI := residue.toModule; Module.finrank (ZMod p) C = k)) ∧
      0 < k ∧ Nat.card C = p ^ k := by
  classical
  -- Collision of two multiples of one.
  have collision : ∃ n : ℕ, 0 < n ∧ (n : C) = 0 := by
    obtain ⟨i, j, ne, eq⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => (i : C))
    wlog lt : i < j generalizing i j
    · exact this j i ne.symm eq.symm (by omega)
    exact ⟨j - i, Nat.sub_pos_of_lt lt, by rw [Nat.cast_sub lt.le, eq, sub_self]⟩
  -- Least positive vanishing multiple.
  let p := Nat.find collision
  have least : 0 < p ∧ (p : C) = 0 := Nat.find_spec collision
  have minimal {m : ℕ} (hm : 0 < m) (lt : m < p) (h : (m : C) = 0) : False :=
    Nat.find_min collision lt ⟨hm, h⟩
  -- Primality by excluding a factorisation into smaller positive factors.
  have prime : p.Prime := by
    have ne : p ≠ 1 := fun h => one_ne_zero (α := C) (by simpa [h] using least.2)
    refine Nat.prime_def_lt'.mpr ⟨by have := least.1; omega, ?_⟩
    rintro a ha lt ⟨b, eq⟩
    have hb : 0 < b := Nat.pos_of_ne_zero fun h => least.1.ne' (by simp [eq, h])
    have small : b < p := by
      calc
        b = 1 * b := (one_mul _).symm
        _ < a * b := Nat.mul_lt_mul_of_pos_right ha hb
        _ = p := eq.symm
    have product : (a : C) * b = 0 := by rw [← Nat.cast_mul, ← eq, least.2]
    exact (mul_eq_zero.mp product).elim (minimal (by omega) lt) (minimal hb small)
  let : Fact p.Prime := ⟨prime⟩
  -- Reduction modulo p preserves casts, so the residue map is well defined.
  let : CharP C p := by
    constructor
    intro m
    have reduce : ((m % p : ℕ) : C) = (m : C) := by
      simpa only [Nat.cast_add, Nat.cast_mul, least.2, zero_mul, add_zero] using
        congrArg (Nat.cast : ℕ → C) (Nat.mod_add_div m p)
    rw [← reduce, Nat.dvd_iff_mod_eq_zero]
    exact ⟨fun h => by
      by_contra ne
      exact minimal (Nat.pos_of_ne_zero ne) (Nat.mod_lt m least.1) h,
      fun h => by rw [h, Nat.cast_zero]⟩
  let residue : ZMod p →+* C := ZMod.castHom (dvd_refl p) C
  have formula (m : ℕ) : residue (m : ZMod p) = (m : C) := map_natCast residue m
  -- Equal images of distinct representatives contradict minimality.
  have inj : Function.Injective residue := by
    intro x y h
    have eq : (x.val : C) = y.val := by
      rw [← formula, ← formula, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, h]
    have diff {i j : ℕ} (lt : i < j) (small : j < p) (e : (i : C) = j) : False :=
      minimal (Nat.sub_pos_of_lt lt) (lt_of_le_of_lt (Nat.sub_le j i) small)
        (by rw [Nat.cast_sub lt.le, e, sub_self])
    rcases lt_trichotomy x.val y.val with lt | same | gt
    · exact (diff lt y.val_lt eq).elim
    · simpa only [ZMod.natCast_zmod_val] using congrArg (Nat.cast : ℕ → ZMod p) same
    · exact (diff gt x.val_lt eq.symm).elim
  -- Count coordinates for the action through residue.
  let := residue.toModule
  obtain ⟨k, _, rank, _, count⟩ := coordinateCount (ZMod p) C
  rw [Nat.card_eq_fintype_card (α := ZMod p), ZMod.card] at count
  refine ⟨p, k, inferInstance, ⟨residue, inj, formula, rank.symm⟩, Nat.pos_of_ne_zero ?_, count⟩
  intro hk
  have two : 1 < Nat.card C := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  simp [count, hk] at two

/-- x.ring.witt.centre.solution and x.ring.witt.centralisers.solution, left scalars. -/
theorem subringCount {R : Type*} [Ring R] (hne : (0 : R) ≠ 1)
    (inv : ∀ x : R, x ≠ 0 → IsUnit x) (C : Subring R)
    (hC : ∀ c : R, c ∈ C ↔ ∀ r : R, c * r = r * c)
    (V : Type*) [AddCommGroup V] [Module C V] [Finite V] [Nontrivial V] :
    ∃ d : ℕ, 0 < d ∧ Module.finrank C V = d ∧ Nat.card V = Nat.card C ^ d := by
  -- Count basis coordinates over the centre.
  let : Field C := (centreField hne inv C hC).toField
  obtain ⟨d, _, rank, _, hd⟩ := coordinateCount C V
  -- A nontrivial space cannot have just one coordinate list.
  refine ⟨d, Nat.pos_of_ne_zero ?_, rank.symm, hd⟩
  have two := Finite.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial V)
  intro e
  simp [hd, e] at two

/-- x.ring.witt.centre.solution, the centre and the two dimensions. -/
theorem wittCentre {R : Type*} [Ring R] [Finite R] (hne : (0 : R) ≠ 1)
    (inv : ∀ x : R, x ≠ 0 → IsUnit x) (C : Subring R)
    (hC : ∀ c : R, c ∈ C ↔ ∀ r : R, c * r = r * c) :
    ∃ (p k n : ℕ) (_ : Fact p.Prime), 0 < k ∧ 0 < n ∧ Nat.card C = p ^ k ∧
      (∃ residue : ZMod p →+* C, Function.Injective residue ∧
        (∀ m : ℕ, residue (m : ZMod p) = (m : C)) ∧
        (letI := residue.toModule; Module.finrank (ZMod p) C = k)) ∧
      Nonempty (C ≃+* GaloisField p k) ∧ Module.finrank C R = n ∧ Nat.card R = Nat.card C ^ n := by
  classical
  -- Step 1. The finite centre is a field.
  have field := centreField hne inv C hC
  let : Field C := field.toField
  let := Fintype.ofFinite C
  have two : 1 < Nat.card C := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  -- Step 2. Construct the prime field and count C.
  obtain ⟨p, k, hp, ⟨residue, inj, formula, rank⟩, hk, card⟩ := primeField C
  let := residue.toAlgebra
  -- Step 3. All elements are roots, giving the splitting field.
  have big : 1 < p ^ k := card ▸ two
  have roots : ∀ c : C, c ^ (p ^ k) = c := by
    intro c
    by_cases h : c = 0
    · rw [h, zero_pow (by omega : p ^ k ≠ 0)]
    let u := (isUnit_iff_ne_zero.mpr h).unit
    have hu := congrArg (fun v : Cˣ => (v : C)) (pow_card_eq_one' (x := u))
    rw [unitsCount (Ne.symm one_ne_zero) (fun _ => isUnit_iff_ne_zero.mpr), card,
      Units.val_pow_eq_pow_val] at hu
    change c ^ (p ^ k - 1) = 1 at hu
    calc
      _ = c ^ (p ^ k - 1 + 1) := by rw [Nat.sub_add_cancel (by omega)]
      _ = c := by rw [pow_succ, hu, one_mul]
  have factor : (X ^ (p ^ k) - X : C[X]) = ∏ c : C, (X - Polynomial.C c) := by
    have mon : (X ^ (p ^ k) - X : C[X]).Monic :=
      monic_X_pow_sub (by rw [degree_X]; exact_mod_cast big)
    refine eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C id _) mon ?_ ?_
    · have linear (c : C) : X - Polynomial.C c ∣ (X ^ (p ^ k) - X : C[X]) := by
        rw [dvd_iff_isRoot, IsRoot.def]
        simp [roots]
      exact Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C Function.injective_id) linear
    · rw [natDegree_sub_eq_left_of_natDegree_lt (by simp [big]), natDegree_X_pow,
        natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, ← Nat.card_eq_fintype_card, card]
  have splitting : IsSplittingField (ZMod p) C (X ^ (p ^ k) - X) := by
    constructor
    · rw [Polynomial.map_sub, Polynomial.map_pow, map_X, factor]
      exact Splits.prod fun c _ => Splits.X_sub_C c
    · apply top_unique
      intro c _
      apply Algebra.subset_adjoin
      rw [mem_rootSet]
      exact ⟨Monic.ne_zero (monic_X_pow_sub (by rw [degree_X]; exact_mod_cast big)), by simp [roots]⟩
  have identify : Nonempty (C ≃+* GaloisField p k) :=
    ⟨(IsSplittingField.algEquiv C (X ^ (p ^ k) - X : (ZMod p)[X])).toRingEquiv⟩
  -- Step 4. Count R under the usual left multiplication by C.
  let : Nontrivial R := ⟨0, 1, hne⟩
  obtain ⟨n, hn, dim, eq⟩ := subringCount hne inv C hC R
  exact ⟨p, k, n, hp, hk, hn, card, ⟨residue, inj, formula, rank⟩, identify, dim, eq⟩

/-- x.ring.witt.centralisers.solution and x.ring.witt.classes.solution, removing zero. -/
theorem countRestrictedUnits {R : Type*} [Ring R] [Finite R] (hne : (0 : R) ≠ 1)
    (inv : ∀ x : R, x ≠ 0 → IsUnit x) (S : Subring R) (P : Rˣ → Prop)
    (h : ∀ u, P u ↔ (u : R) ∈ S) : Nat.card {u // P u} = Nat.card S - 1 := by
  classical
  let := Fintype.ofFinite S
  let e : {u // P u} ≃ {s : S // s ≠ 0} :=
    { toFun := fun u => ⟨⟨u.val, (h _).mp u.property⟩, fun eq =>
        (unitsIff hne inv u.val).mp u.val.isUnit (congrArg Subtype.val eq)⟩
      invFun := fun s =>
        ⟨((unitsIff hne inv s.val).mpr (fun eq => s.property (Subtype.ext eq))).unit,
          (h _).mpr s.val.property⟩
      left_inv := fun _ => Subtype.ext (Units.ext rfl)
      right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl (fun s : S => s = 0), Fintype.card_subtype_eq]

/-- x.ring.witt.centralisers.solution, including the case x = 0. -/
theorem wittCentralisers {R : Type*} [Ring R] [Finite R] (hne : (0 : R) ≠ 1)
    (inv : ∀ x : R, x ≠ 0 → IsUnit x) (C : Subring R)
    (hC : ∀ c : R, c ∈ C ↔ ∀ r : R, c * r = r * c)
    {n : ℕ} (card : Nat.card R = Nat.card C ^ n) (x : R) :
    ∃ d : ℕ, 0 < d ∧ d ≤ n ∧
      (∃ Z : Submodule C R, (∀ r, r ∈ Z ↔ x * r = r * x) ∧
        Module.finrank C Z = d ∧ Nat.card Z = Nat.card C ^ d) ∧
      ∃ U : Subgroup Rˣ,
      (∀ u : Rˣ, u ∈ U ↔ x * u = u * x) ∧ Nat.card U = Nat.card C ^ d - 1 := by
  -- Step 1. Multiplication inside the subring restricts the C-action.
  have subspace : ∃ Z : Subring R, (∀ r : R, r ∈ Z ↔ x * r = r * x) ∧ C ≤ Z := by
    obtain ⟨Z, hz⟩ := centraliserSubring x
    exact ⟨Z, hz, fun {r} hr => (hz r).mpr ((hC r).mp hr x).symm⟩
  obtain ⟨Z, hz, le⟩ := subspace
  let W : Submodule C R :=
    { Z.toAddSubmonoid with
      smul_mem' := fun c _ hr => Z.mul_mem (le c.property) hr }
  -- Step 2. Count coordinates and compare with R.
  let : Nontrivial W := ⟨⟨⟨0, Z.zero_mem⟩, ⟨1, Z.one_mem⟩,
    fun e => hne (congrArg Subtype.val e)⟩⟩
  obtain ⟨d, hd, rank, eq⟩ := subringCount hne inv C hC W
  let : Nontrivial R := ⟨0, 1, hne⟩
  have two : 1 < Nat.card C := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  have bound : d ≤ n := by
    apply (pow_le_pow_iff_right₀ two).mp
    rw [← eq, ← card]
    exact Nat.card_le_card_of_injective _ (Subtype.val_injective : Function.Injective (Subtype.val : W → R))
  -- Step 3. Closure of the commuting units.
  have group : ∃ U : Subgroup Rˣ, ∀ u : Rˣ, u ∈ U ↔ (u : R) ∈ Z := by
    let U : Subgroup Rˣ :=
      { carrier := {u | (u : R) ∈ Z}
        one_mem' := Z.one_mem
        mul_mem' := fun ha hb => Z.mul_mem ha hb
        inv_mem' := fun {u} hu => (hz _).mpr
          (centraliserInverse ((hz _).mp hu) u.inv_val u.val_inv) }
    exact ⟨U, fun _ => Iff.rfl⟩
  obtain ⟨U, hu⟩ := group
  -- Step 4. Remove zero from the same carrier.
  have remove_zero : Nat.card U = Nat.card C ^ d - 1 := by
    rw [← eq]
    exact countRestrictedUnits hne inv Z (· ∈ U) hu
  exact ⟨d, hd, bound, ⟨W, hz, rank, eq⟩, U, fun u => (hu u).trans (hz u), remove_zero⟩

/-- x.ring.witt.classes.solution, enumeration of the noncentral classes. -/
theorem classPartition (G : Type*) [Group G] [Finite G] :
    ∃ (r : ℕ) (x : Fin r → G),
      (∀ i, ¬ ∀ v, x i * v = v * x i) ∧
      (∀ u : G, (¬ ∀ v, u * v = v * u) → ∃! i, IsConj (x i) u) ∧
      Nat.card G = Nat.card {u : G // ∀ v, u * v = v * u} +
        ∑ i, Nat.card {u : G // IsConj (x i) u} := by
  classical
  let P := fun u : G => ∀ v, u * v = v * u
  have singleton (u : G) : P u ↔ ∀ v, IsConj u v → v = u := by
    constructor
    · intro h v hv
      obtain ⟨g, rfl⟩ := isConj_iff.mp hv
      rw [← h g, mul_inv_cancel_right]
    · intro h g
      exact ((mul_inv_eq_iff_eq_mul).mp (h _ (isConj_iff.mpr ⟨g, rfl⟩))).symm
  let A := {u : G // ¬ P u}
  let f : A → ConjClasses G := fun u => ConjClasses.mk u.val
  let B := Set.range f
  let r := Nat.card B
  let e : Fin r ≃ B := (Finite.equivFin B).symm
  choose a ha using fun i => (e i).property
  let x : Fin r → G := fun i => (a i).val
  have key (i : Fin r) (u : G) : IsConj (x i) u ↔ (e i).val = ConjClasses.mk u := by
    rw [← ConjClasses.mk_eq_mk_iff_isConj, ← ha i]
  have unique (u : G) (hu : ¬ P u) : ∃! i, IsConj (x i) u := by
    obtain ⟨i, hi⟩ := e.surjective ⟨_, ⟨⟨u, hu⟩, rfl⟩⟩
    have eq : (e i).val = ConjClasses.mk u := congrArg Subtype.val hi
    exact ⟨i, (key i u).mpr eq, fun j hj =>
      e.injective (Subtype.ext (((key j u).mp hj).trans eq.symm))⟩
  let D := Σ i, {u : G // IsConj (x i) u}
  let forget : D → A := fun ⟨i, u, hu⟩ => ⟨u, fun h =>
    (a i).property (((singleton u).mp h _ hu.symm).symm ▸ h : P (x i))⟩
  have bij : Function.Bijective forget := by
    constructor
    · rintro ⟨i, u, hu⟩ ⟨j, v, hv⟩ h
      have eq : u = v := congrArg Subtype.val h
      subst v
      have ij := (unique u (forget ⟨i, u, hu⟩).property).unique hu hv
      subst j
      rfl
    · rintro ⟨u, hu⟩
      obtain ⟨i, hi, _⟩ := unique u hu
      exact ⟨⟨i, u, hi⟩, rfl⟩
  refine ⟨r, x, fun i => (a i).property, unique, ?_⟩
  exact (Nat.card_congr (Equiv.sumCompl P).symm).trans (Nat.card_sum.trans
    (congrArg (_ + ·) ((Nat.card_congr (Equiv.ofBijective forget bij).symm).trans Nat.card_sigma)))

/-- x.ring.witt.classes.solution, transport the Lagrange count to predicates. -/
theorem classProduct {G : Type*} [Group G] [Finite G] (x : G) :
    Nat.card {u // IsConj x u} * Nat.card {u // x * u = u * x} = Nat.card G := by
  have prod := (Arche.Lessons.Cosets.ClassSize.finiteClassSizeByLagrange x).2.1
  have a : Nat.card {u // IsConj x u} =
      Nat.card (Set.range fun g : G => g * x * g⁻¹) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun _ => isConj_iff)
  have b : Nat.card {u // x * u = u * x} =
      Nat.card (Subgroup.centralizer ({x} : Set G)) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun _ =>
      ⟨fun h => Subgroup.mem_centralizer_singleton_iff.mpr h.symm,
       fun h => (Subgroup.mem_centralizer_singleton_iff.mp h).symm.eq⟩)
  rw [a, b]
  exact prod

/-- x.ring.witt.classes.solution, class equation with exact quotients and exponents. -/
theorem wittClasses {R : Type*} [Ring R] [Finite R] (hne : (0 : R) ≠ 1)
    (inv : ∀ x : R, x ≠ 0 → IsUnit x) (C : Subring R)
    (hC : ∀ c : R, c ∈ C ↔ ∀ r : R, c * r = r * c)
    {n : ℕ} (card : Nat.card R = Nat.card C ^ n) :
    ∃ (r : ℕ) (x : Fin r → Rˣ) (d : Fin r → ℕ),
      (∀ u : Rˣ, (∀ v : Rˣ, u * v = v * u) ↔ (u : R) ∈ C) ∧
      Nat.card {u : Rˣ // ∀ v : Rˣ, u * v = v * u} = Nat.card C - 1 ∧
      (∀ i, ¬ ∀ v : Rˣ, x i * v = v * x i) ∧
      (∀ u : Rˣ, (¬ ∀ v : Rˣ, u * v = v * u) → ∃! i, IsConj (x i) u) ∧
      (∀ i, ∃ Z : Submodule C R, (∀ r, r ∈ Z ↔ (x i : R) * r = r * x i) ∧
        Module.finrank C Z = d i) ∧
      (∀ i, Nat.card {u : Rˣ // x i * u = u * x i} = Nat.card C ^ d i - 1) ∧
      (∀ i, 0 < d i ∧ d i < n) ∧
      (∀ i, (Nat.card C : ℤ) ^ d i - 1 ∣ (Nat.card C : ℤ) ^ n - 1) ∧
      (∀ i, (Nat.card {u : Rˣ // IsConj (x i) u} : ℤ) =
        ((Nat.card C : ℤ) ^ n - 1) / ((Nat.card C : ℤ) ^ d i - 1)) ∧
      (Nat.card C : ℤ) ^ n - 1 = ((Nat.card C : ℤ) - 1) +
        ∑ i, ((Nat.card C : ℤ) ^ n - 1) / ((Nat.card C : ℤ) ^ d i - 1) ∧
      ∀ i, d i ∣ n := by
  classical
  let : Nontrivial R := ⟨0, 1, hne⟩
  have two : 1 < Nat.card C := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  have order : Nat.card Rˣ = Nat.card C ^ n - 1 := (unitsCount hne inv).trans (by rw [card])
  -- Step 1. Count the central units.
  have centre : (∀ u : Rˣ, (∀ v : Rˣ, u * v = v * u) ↔ (u : R) ∈ C) ∧
      Nat.card {u : Rˣ // ∀ v : Rˣ, u * v = v * u} = Nat.card C - 1 := by
    have iff (u : Rˣ) : (∀ v : Rˣ, u * v = v * u) ↔ (u : R) ∈ C := by
      rw [hC]
      constructor
      · intro h y
        by_cases hy : y = 0
        · rw [hy, mul_zero, zero_mul]
        obtain ⟨v, rfl⟩ := inv y hy
        exact congrArg Units.val (h v)
      · exact fun h v => Units.ext (h v)
    exact ⟨iff, countRestrictedUnits hne inv C _ iff⟩
  -- Step 2. Partition into classes.
  have partition := classPartition Rˣ
  obtain ⟨r, x, noncentral, unique, sum⟩ := partition
  -- Step 3. Count centralisers and obtain exact quotients.
  have centralisers (i : Fin r) : ∃ t : ℕ, 0 < t ∧ t ≤ n ∧
      (∃ Z : Submodule C R, (∀ r, r ∈ Z ↔ (x i : R) * r = r * x i) ∧
        Module.finrank C Z = t) ∧
      Nat.card {u : Rˣ // x i * u = u * x i} = Nat.card C ^ t - 1 := by
    obtain ⟨t, ht, le, ⟨Z, hz, rank, _⟩, U, hu, size⟩ := wittCentralisers hne inv C hC card (x i)
    refine ⟨t, ht, le, ⟨Z, hz, rank⟩, Eq.trans ?_ size⟩
    exact Nat.card_congr (Equiv.subtypeEquivRight fun u =>
      ⟨fun h => (hu u).mpr (congrArg Units.val h), fun h => Units.ext ((hu u).mp h)⟩)
  choose d hd le spaces counts using centralisers
  let q : ℤ := Nat.card C
  have big : 1 < q := by unfold q; exact_mod_cast two
  have cast (m : ℕ) : ((Nat.card C ^ m - 1 : ℕ) : ℤ) = q ^ m - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow m _ two.le), Nat.cast_pow, Nat.cast_one]
  have sizes (i : Fin r) : (q ^ d i - 1 ∣ q ^ n - 1) ∧
      (Nat.card {u // IsConj (x i) u} : ℤ) = (q ^ n - 1) / (q ^ d i - 1) := by
    have prod := congrArg Nat.cast (α := ℕ) (β := ℤ) (classProduct (x i))
    rw [counts i, order, Nat.cast_mul, cast, cast] at prod
    have pos : 0 < q ^ d i - 1 := sub_pos.mpr (one_lt_pow₀ big (hd i).ne')
    rw [← prod]
    exact ⟨dvd_mul_left _ _, (Int.mul_ediv_cancel _ pos.ne').symm⟩
  -- Step 4. Exclude full centralisers before substitution.
  have strict (i : Fin r) : d i < n := by
    refine lt_of_le_of_ne (le i) ?_
    intro eq
    apply noncentral i
    intro u
    by_contra h
    let := Fintype.ofFinite Rˣ
    have lt := Fintype.card_subtype_lt (p := fun v => x i * v = v * x i) h
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, counts i, eq, order] at lt
    exact lt_irrefl _ lt
  have equation : q ^ n - 1 = q - 1 + ∑ i, (q ^ n - 1) / (q ^ d i - 1) := by
    rw [order, centre.2] at sum
    have eq := congrArg (Nat.cast : ℕ → ℤ) sum
    rw [cast, Nat.cast_add, Nat.cast_sub two.le, Nat.cast_one, Nat.cast_sum] at eq
    exact eq.trans (congrArg (q - 1 + ·) (Finset.sum_congr rfl fun i _ => (sizes i).2))
  -- Step 5. Divide n by each exponent with remainder.
  have exponents (i : Fin r) : d i ∣ n := by
    let k := n / d i
    let s := n % d i
    have rem : n = d i * k + s := (Nat.div_add_mod n (d i)).symm
    have small : s < d i := Nat.mod_lt n (hd i)
    have identity : q ^ n - 1 = q ^ s * (q ^ (d i * k) - 1) + (q ^ s - 1) := by
      calc
        _ = q ^ (d i * k + s) - 1 := congrArg (fun m => q ^ m - 1) rem
        _ = _ := by rw [pow_add]; ring
    have geom : q ^ d i - 1 ∣ q ^ (d i * k) - 1 := by
      rw [pow_mul]
      exact sub_one_dvd_pow_sub_one _ _
    have divides := (sizes i).1
    rw [identity] at divides
    have tail := (dvd_add_right (dvd_mul_of_dvd_right geom (q ^ s))).mp divides
    have lower : 0 ≤ q ^ s - 1 := sub_nonneg.mpr (one_le_pow₀ big.le)
    have upper : q ^ s - 1 < q ^ d i - 1 := sub_lt_sub_right (pow_lt_pow_right₀ big small) _
    have zero : q ^ s - 1 = 0 := by
      by_contra h
      exact (not_le_of_gt upper) (Int.le_of_dvd (lt_of_le_of_ne lower (Ne.symm h)) tail)
    have hs : s = 0 := by
      by_contra h
      exact (one_lt_pow₀ big h).ne (sub_eq_zero.mp zero).symm
    exact ⟨k, by simpa only [hs, add_zero] using rem⟩
  exact ⟨r, x, d, centre.1, centre.2, noncentral, unique, spaces, counts, fun i => ⟨hd i, strict i⟩,
    fun i => (sizes i).1, fun i => (sizes i).2, equation, exponents⟩

end Arche.Witt
