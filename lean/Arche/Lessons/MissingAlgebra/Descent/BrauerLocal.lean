import Arche.Lessons.MissingAlgebra.Descent.UnramifiedSubfield
import Arche.Lessons.MissingAlgebra.Descent.CyclicAlgebra
import TauCeti.Algebra.CrossedProduct.Splitting.Class
import TauCeti.Algebra.BrauerGroup.Division
import Mathlib.Topology.Instances.AddCircle.Defs

/-! The Brauer group of a local field. -/

open Module Arche.Lessons.LocalFields Basic Extension Unramified
open TauCeti

namespace Arche.Lessons.MissingAlgebra.Descent.BrauerLocal

set_option autoImplicit false

open UnramifiedSubfield CyclicAlgebra

universe u
variable {K : Type u} [Field K] {v : AddValuation K (WithTop ℤ)} (hv : IsLocalField v)

include hv

/-! ### The Frobenius automorphism and the cyclic algebras -/

theorem fin_Kn {n : ℕ} (hn : 0 < n) : FiniteDimensional K (Kn v n) := finite_unramExt hv hn
theorem gal_Kn {n : ℕ} (hn : 0 < n) : IsGalois K (Kn v n) := isGalois_unramExt hv hn

/-- The Frobenius automorphism `φ` of `K_n`. -/
noncomputable def frob {n : ℕ} (hn : 0 < n) : Kn v n ≃ₐ[K] Kn v n :=
  haveI := fin_Kn hv hn
  (exists_frobenius (Ω := AlgebraicClosure K) hv hn).choose

theorem frob_gen {n : ℕ} (hn : 0 < n) : ∀ σ, σ ∈ Subgroup.zpowers (frob hv hn) :=
  haveI := fin_Kn hv hn
  (exists_frobenius (Ω := AlgebraicClosure K) hv hn).choose_spec.2.2.1

/-- `φ(x) ≡ x^q` for the integers of `K_n`. -/
theorem frob_spec {n : ℕ} (hn : 0 < n) [FiniteDimensional K (Kn v n)] : ∀ x ∈ 𝒪 (extVal (Kn v n) hv),
    ((1 : ℤ) : WithTop ℤ) ≤ extVal (Kn v n) hv (frob hv hn x - x ^ resCard v) :=
  (exists_frobenius (Ω := AlgebraicClosure K) hv hn).choose_spec.1

theorem frob_unique {n : ℕ} (hn : 0 < n) [FiniteDimensional K (Kn v n)] (ψ : Kn v n ≃ₐ[K] Kn v n)
    (h : ∀ x ∈ 𝒪 (extVal (Kn v n) hv),
      ((1 : ℤ) : WithTop ℤ) ≤ extVal (Kn v n) hv (ψ x - x ^ resCard v)) : ψ = frob hv hn :=
  (exists_frobenius (Ω := AlgebraicClosure K) hv hn).choose_spec.2.1 ψ h

theorem orderOf_frob {n : ℕ} (hn : 0 < n) : orderOf (frob hv hn) = n := by
  have := fin_Kn hv hn
  have := gal_Kn hv hn
  rw [orderOf_eq (frob_gen hv hn), finrank_unramExt hv hn]

/-- The cyclic algebra `(K_n, φ, a)`, as the crossed product with the factor set `1` or `a`. -/
abbrev Cyc {n : ℕ} (hn : 0 < n) (a : Kˣ) : Type u := CrossedProduct (TwoCocycle.cyclic (frob_gen hv hn) a)

/-- The class of `(K_n, φ, a)`. -/
noncomputable def cyc {n : ℕ} (hn : 0 < n) (a : Kˣ) : BrauerGroup.{u, u} K :=
  haveI := fin_Kn hv hn
  haveI := gal_Kn hv hn
  BrauerGroup.crossedProductClass (TwoCocycle.cyclic (frob_gen hv hn) a)

/-! ### Step 4 -/

theorem cyc_mul {n : ℕ} (hn : 0 < n) (a b : Kˣ) : cyc hv hn (a * b) = cyc hv hn a * cyc hv hn b := by
  have := fin_Kn hv hn
  have := gal_Kn hv hn
  rw [cyc, map_mul, BrauerGroup.crossedProductClass_mul]; rfl

/-- The class is trivial if and only if `n` divides `v(a)`, because these are the norms. -/
theorem cyc_eq_one_iff {n : ℕ} (hn : 0 < n) (a : Kˣ) : cyc hv hn a = 1 ↔ (n : ℤ) ∣ ord v (a : K) := by
  have := fin_Kn hv hn
  have := gal_Kn hv hn
  rw [cyc, class_eq_one_iff, Norm.norm_iff hv (isUnramified_unramExt hv hn) a.ne_zero, finrank_unramExt hv hn]

/-- Every class that is split by `K_n` is the class of some `(K_n, φ, a)`. -/
theorem exists_cyc {n : ℕ} (hn : 0 < n) (A : Type u) [Ring A] [Algebra K A] [Algebra.IsCentral K A]
    [IsSimpleRing A] [FiniteDimensional K A] (h : Algebra.IsSplittingField K A (Kn v n)) :
    ∃ a : Kˣ, BrauerGroup.mk (CSA.of K A) = cyc hv hn a := by
  have := fin_Kn hv hn
  have := gal_Kn hv hn
  obtain ⟨c, hc⟩ := BrauerGroup.exists_crossedProductClass_eq_of_isSplittingField h
  obtain ⟨a, ha⟩ := exists_cyclic (frob_gen hv hn) c
  exact ⟨a, hc.symm.trans ha⟩

/-! ### Step 5 -/

/-- `(K_{nm}, φ, aᵐ)` has the class of `(K_n, φ, a)`. -/
theorem cyc_up {n m N : ℕ} (hn : 0 < n) (hN : 0 < N) (h : N = n * m) (a : Kˣ) :
    cyc hv hN (a ^ m) = cyc hv hn a := by
  have := fin_Kn hv hn
  have := gal_Kn hv hn
  have := fin_Kn hv hN
  have := gal_Kn hv hN
  have hle : Kn v n ≤ Kn v N := IntermediateField.adjoin.mono _ _ _ (fixSet_mono ⟨m, h⟩)
  let _ : Algebra (Kn v n) (Kn v N) := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower K (Kn v n) (Kn v N) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional (Kn v n) (Kn v N) := FiniteDimensional.right K _ _
  refine class_up (frob_gen hv hn) (frob_gen hv hN) ?_ (by rw [orderOf_frob, orderOf_frob, h]) a
  refine frob_unique hv hn _ fun x hx => ?_
  have hpos : ∀ y : Kn v n, 0 < extVal (Kn v N) hv (algebraMap _ _ y) ↔ 0 < extVal (Kn v n) hv y := fun y => by
    rw [val_tower]; exact nsmul_pos_iff (ramIdx_pos _).ne'
  refine one_le_of_pos ((hpos _).1 (pos_of_one_le ?_))
  rw [map_sub, map_pow, AlgEquiv.restrictNormal_commutes]
  refine frob_spec hv hN _ ?_
  rw [mem_𝒪, val_tower]
  exact nsmul_nonneg hx _

/-- The value `v(a)/n` modulo `1`. -/
noncomputable def val (v : AddValuation K (WithTop ℤ)) (n : ℕ) (a : Kˣ) : AddCircle (1 : ℚ) :=
  ((ord v (a : K) / n : ℚ) : AddCircle (1 : ℚ))

omit hv in
theorem coe_eq_iff (x y : ℚ) : (x : AddCircle (1 : ℚ)) = y ↔ ∃ k : ℤ, x - y = k := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  exact exists_congr fun k => by rw [zsmul_eq_mul, mul_one, eq_comm]

/-- The values agree for all presentations of a class. -/
theorem val_eq_iff {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (a b : Kˣ) :
    cyc hv hn a = cyc hv hm b ↔ val v n a = val v m b := by
  have hN := Nat.mul_pos hn hm
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [← cyc_up hv hn hN rfl a, ← cyc_up hv hm hN (mul_comm n m) b]
  have h1 : cyc hv hN (a ^ m) = cyc hv hN (b ^ n) ↔ cyc hv hN (a ^ m * (b ^ n)⁻¹) = 1 := by
    have h2 : cyc hv hN (a ^ m) = cyc hv hN (a ^ m * (b ^ n)⁻¹) * cyc hv hN (b ^ n) := by
      rw [← cyc_mul, inv_mul_cancel_right]
    rw [h2, mul_eq_right]
  rw [h1, cyc_eq_one_iff, val, val, coe_eq_iff]
  have h3 : ord v ((a ^ m * (b ^ n)⁻¹ : Kˣ) : K) = m * ord v (a : K) - n * ord v (b : K) := by
    rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
      ord_mul v (pow_ne_zero _ a.ne_zero) (inv_ne_zero (pow_ne_zero _ b.ne_zero)),
      ord_inv v (pow_ne_zero _ b.ne_zero), ord_pow v a.ne_zero, ord_pow v b.ne_zero, sub_eq_add_neg]
  rw [h3]
  refine exists_congr fun k => ?_
  rw [div_sub_div _ _ hn' hm', div_eq_iff (mul_ne_zero hn' hm')]
  constructor
  · intro h
    have : ((m * ord v (a : K) - n * ord v (b : K) : ℤ) : ℚ) = ((n * m : ℕ) * k : ℤ) := by rw [h]
    push_cast at this
    linarith
  · intro h
    have : ((m * ord v (a : K) - n * ord v (b : K) : ℤ) : ℚ) = ((n * m : ℕ) * k : ℤ) := by
      push_cast; linarith
    exact_mod_cast this

/-- By step 3 the group is the union of the classes split by the fields `K_n`. -/
theorem exists_pres (x : BrauerGroup.{u, u} K) : ∃ (n : ℕ) (hn : 0 < n) (a : Kˣ), x = cyc hv hn a := by
  induction x using BrauerGroup.inductionOn with
  | _ A =>
  obtain ⟨n, hn, h⟩ := exists_splits hv A
  obtain ⟨a, ha⟩ := exists_cyc hv hn A h
  exact ⟨n, hn, a, ha⟩

/-- The invariant of a class. -/
noncomputable def invFun (x : BrauerGroup.{u, u} K) : AddCircle (1 : ℚ) :=
  val v (exists_pres hv x).choose (exists_pres hv x).choose_spec.choose_spec.choose

theorem invFun_cyc {n : ℕ} (hn : 0 < n) (a : Kˣ) : invFun hv (cyc hv hn a) = val v n a :=
  (val_eq_iff hv (exists_pres hv (cyc hv hn a)).choose_spec.choose hn _ a).1
    (exists_pres hv (cyc hv hn a)).choose_spec.choose_spec.choose_spec.symm

theorem invFun_mul (x y : BrauerGroup.{u, u} K) : invFun hv (x * y) = invFun hv x + invFun hv y := by
  obtain ⟨n, hn, a, rfl⟩ := exists_pres hv x
  obtain ⟨m, hm, b, rfl⟩ := exists_pres hv y
  have hN := Nat.mul_pos hn hm
  have h : cyc hv hn a * cyc hv hm b = cyc hv hN (a ^ m * b ^ n) := by
    rw [cyc_mul, cyc_up hv hn hN rfl a, cyc_up hv hm hN (mul_comm n m) b]
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [h, invFun_cyc, invFun_cyc, invFun_cyc, val, val, val, ← AddCircle.coe_add]
  congr 1
  rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
    ord_mul v (pow_ne_zero _ a.ne_zero) (pow_ne_zero _ b.ne_zero), ord_pow v a.ne_zero, ord_pow v b.ne_zero]
  push_cast; field_simp

/-- A uniformiser as a unit. -/
noncomputable def unif {π : K} (hπ : IsUnif v π) : Kˣ := Units.mk0 π hπ.ne_zero

omit hv in
theorem ord_unif {π : K} (hπ : IsUnif v π) (r : ℤ) : ord v ((unif hπ ^ r : Kˣ) : K) = r := by
  rw [Units.val_zpow_eq_zpow_val]
  exact (ord_zpow v hπ.ne_zero r).trans (by rw [hπ.ord_eq_one, mul_one])

theorem invFun_bijective : Function.Bijective (invFun hv) := by
  constructor
  · intro x y h
    obtain ⟨n, hn, a, rfl⟩ := exists_pres hv x
    obtain ⟨m, hm, b, rfl⟩ := exists_pres hv y
    rw [invFun_cyc, invFun_cyc] at h
    exact (val_eq_iff hv hn hm a b).2 h
  · intro t
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective t
    obtain ⟨π, hπ⟩ := hv.exists_unif
    refine ⟨cyc hv q.den_pos (unif hπ ^ q.num), ?_⟩
    rw [invFun_cyc, val, ord_unif, Rat.num_div_den]

/-- The invariant as a homomorphism. -/
noncomputable def invHom : Additive (BrauerGroup.{u, u} K) →+ AddCircle (1 : ℚ) :=
  AddMonoidHom.mk' (fun x => invFun hv x.toMul) (fun x y => invFun_mul hv x.toMul y.toMul)

theorem invHom_bijective : Function.Bijective (invHom hv) :=
  (invFun_bijective hv).comp Additive.toMul.bijective

/-- The isomorphism `inv`. -/
noncomputable def inv : Additive (BrauerGroup.{u, u} K) ≃+ AddCircle (1 : ℚ) :=
  AddEquiv.ofBijective (invHom hv) (invHom_bijective hv)

/-! ### Step 6 -/

omit hv in
/-- A central simple algebra with the class of a division algebra `D` is a matrix algebra over `D`. -/
theorem matrix_of_class (A D : Type u) [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A]
    [FiniteDimensional K A] [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D] [FiniteDimensional K D]
    (h : BrauerGroup.mk (CSA.of K A) = BrauerGroup.mk (CSA.of K D)) :
    ∃ k, 0 < k ∧ finrank K A = k ^ 2 * finrank K D ∧ Nonempty (A ≃ₐ[K] Matrix (Fin k) (Fin k) D) := by
  obtain ⟨k, hk, E, _, _, _, _, hd, ⟨e⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_centralDivisionRing K A
  have h1 : BrauerGroup.mk (CSA.of K A) = BrauerGroup.mk (CSA.of K E) :=
    (BrauerGroup.mk_eq_mk_of_algEquiv (A := CSA.of K A) (B := CSA.matrix (CSA.of K E) k) e).trans
      (BrauerGroup.mk_matrix _ _)
  obtain ⟨f⟩ := BrauerGroup.nonempty_algEquiv_of_mk_eq_mk (h1.symm.trans h)
  exact ⟨k, Nat.pos_of_ne_zero hk.out, by rw [hd, f.toLinearEquiv.finrank_eq], ⟨e.trans f.mapMatrix⟩⟩

theorem finrank_Cyc {n : ℕ} (hn : 0 < n) (a : Kˣ) : finrank K (Cyc hv hn a) = n ^ 2 := by
  have := fin_Kn hv hn
  have := gal_Kn hv hn
  rw [CrossedProduct.finrank_eq_finrank_sq, finrank_unramExt hv hn]

/-- If `D` has the class of `(K_n, φ, a)`, then this is a matrix algebra over `D`. -/
theorem matrix_of_cyc {n : ℕ} (hn : 0 < n) (a : Kˣ) (D : Type u) [DivisionRing D] [Algebra K D]
    [Algebra.IsCentral K D] [FiniteDimensional K D] (h : cyc hv hn a = BrauerGroup.mk (CSA.of K D)) :
    ∃ k, 0 < k ∧ n ^ 2 = k ^ 2 * finrank K D ∧ Nonempty (Cyc hv hn a ≃ₐ[K] Matrix (Fin k) (Fin k) D) := by
  have := fin_Kn hv hn
  have := gal_Kn hv hn
  obtain ⟨k, hk, h1, h2⟩ := matrix_of_class (Cyc hv hn a) D h
  exact ⟨k, hk, by rw [← h1, finrank_Cyc], h2⟩

/-- If the dimensions are equal, the algebras are isomorphic. -/
theorem iso_of_cyc {n : ℕ} (hn : 0 < n) (a : Kˣ) (D : Type u) [DivisionRing D] [Algebra K D]
    [Algebra.IsCentral K D] [FiniteDimensional K D] (h : cyc hv hn a = BrauerGroup.mk (CSA.of K D))
    (hd : finrank K D = n ^ 2) : Nonempty (Cyc hv hn a ≃ₐ[K] D) := by
  obtain ⟨k, hk, h1, ⟨e⟩⟩ := matrix_of_cyc hv hn a D h
  rw [hd] at h1
  have : k = 1 := by
    have h2 : 0 < n ^ 2 := pow_pos hn 2
    have h3 : k ^ 2 = 1 := Nat.eq_of_mul_eq_mul_right h2 (by rw [← h1, one_mul])
    exact (Nat.pow_eq_one.1 h3).resolve_right two_ne_zero
  subst this
  exact ⟨e.trans Matrix.uniqueAlgEquiv⟩

variable {π : K} (hπ : IsUnif v π)

/-- A division algebra of dimension `n²` is `(K_n, φ, πʳ)` with `r` coprime to `n`. -/
theorem division (D : Type u) [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D] [FiniteDimensional K D]
    {n : ℕ} (hn : 0 < n) (hd : finrank K D = n ^ 2) : ∃ r : ℕ, 0 < r ∧ r ≤ n ∧ r.Coprime n ∧
      cyc hv hn (unif hπ ^ r) = BrauerGroup.mk (CSA.of K D) := by
  obtain ⟨a, ha⟩ := exists_cyc hv hn D (splits hv hd)
  -- the representative `r` of the value
  obtain ⟨r, h0, hr, hra⟩ : ∃ r : ℕ, 0 < r ∧ r ≤ n ∧ (n : ℤ) ∣ r - ord v (a : K) := by
    have hn' : (0 : ℤ) < n := by exact_mod_cast hn
    have h1 := Int.emod_nonneg (ord v (a : K) - 1) hn'.ne'
    have h2 := Int.emod_lt_of_pos (ord v (a : K) - 1) hn'
    refine ⟨((ord v (a : K) - 1) % n).toNat + 1, by omega, by omega, ?_⟩
    push_cast
    rw [Int.toNat_of_nonneg h1]
    have h3 := Int.emod_add_mul_ediv (ord v (a : K) - 1) n
    exact ⟨-((ord v (a : K) - 1) / n), by linarith⟩
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hcl : cyc hv hn (unif hπ ^ r) = BrauerGroup.mk (CSA.of K D) := by
    rw [ha, val_eq_iff, val, val, coe_eq_iff]
    obtain ⟨k, hk⟩ := hra
    have h1 := ord_unif hπ r
    rw [zpow_natCast] at h1
    refine ⟨k, ?_⟩
    rw [h1, ← sub_div, div_eq_iff hn', mul_comm]; exact_mod_cast hk
  refine ⟨r, h0, hr, ?_, hcl⟩
  -- a common divisor `t` gives a smaller algebra of the same class
  obtain ⟨r', hr'⟩ := Nat.gcd_dvd_left r n
  obtain ⟨n', hn''⟩ := Nat.gcd_dvd_right r n
  have hn0 : 0 < n' := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hn''; omega
  have h1 : cyc hv hn0 (unif hπ ^ r') = BrauerGroup.mk (CSA.of K D) := by
    rw [← hcl, ← cyc_up hv hn0 hn (m := r.gcd n) (by rw [mul_comm]; exact hn''), ← pow_mul, mul_comm r', ← hr']
  obtain ⟨k, hk, h2, -⟩ := matrix_of_cyc hv hn0 _ D h1
  rw [hd] at h2
  have h3 : n ≤ n' := by
    have h4 : n ^ 2 ≤ n' ^ 2 := by rw [h2]; exact Nat.le_mul_of_pos_left _ (pow_pos hk 2)
    exact (Nat.pow_le_pow_iff_left two_ne_zero).1 h4
  have h5 : r.gcd n * n' ≤ 1 * n' := by rw [← hn'', one_mul]; exact h3
  exact le_antisymm (Nat.le_of_mul_le_mul_right h5 hn0) (Nat.gcd_pos_of_pos_left n h0)

/-- Conversely `(K_n, φ, πʳ)` is a division algebra if `r` is coprime to `n`. -/
theorem cyc_division {n r : ℕ} (hn : 0 < n) (hc : r.Coprime n) :
    ∃ (D : Type u) (_ : DivisionRing D) (_ : Algebra K D), Nonempty (Cyc hv hn (unif hπ ^ r) ≃ₐ[K] D) := by
  have := fin_Kn hv hn
  have := gal_Kn hv hn
  obtain ⟨D, _, _, _, _, hD⟩ := BrauerGroup.exists_eq_mk_centralDivisionRing K (cyc hv hn (unif hπ ^ r))
  have ht := (TauCeti.Algebra.deg_sq K D).symm
  have ht0 := TauCeti.Algebra.deg_pos K D
  generalize TauCeti.Algebra.deg K D = t at ht ht0
  obtain ⟨r', -, -, hc', h'⟩ := division hv hπ D ht0 ht
  -- the fractions `r/n` and `r'/t` agree modulo one
  have h1 := (val_eq_iff hv hn ht0 _ _).1 (hD.trans h'.symm)
  rw [val, val, coe_eq_iff] at h1
  obtain ⟨k, hk⟩ := h1
  have o1 := ord_unif hπ r
  have o2 := ord_unif hπ r'
  rw [zpow_natCast] at o1 o2
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have ht' : (t : ℚ) ≠ 0 := by exact_mod_cast ht0.ne'
  rw [o1, o2, div_sub_div _ _ hn' ht', div_eq_iff (mul_ne_zero hn' ht')] at hk
  have hk' : (r * t - n * r' : ℤ) = k * (n * t) := by exact_mod_cast hk
  have d1 : n ∣ t := by
    have : (n : ℤ) ∣ r * t := ⟨r' + k * t, by linarith⟩
    exact hc.symm.dvd_of_dvd_mul_left (by exact_mod_cast this)
  have d2 : t ∣ n := by
    have : (t : ℤ) ∣ r' * n := ⟨r - k * n, by linarith⟩
    exact hc'.symm.dvd_of_dvd_mul_left (by exact_mod_cast this)
  have e : n = t := Nat.dvd_antisymm d1 d2
  exact ⟨D, _, _, iso_of_cyc hv hn _ D hD (by rw [ht, e])⟩

/-- `fld.descent.brauer-local.proof`. -/
theorem brauerLocal :
    -- the cyclic algebras `(K_n, φ, a)`
    (∀ (n : ℕ) (hn : 0 < n), finrank K (Kn v n) = n ∧ ∃ _ : FiniteDimensional K (Kn v n),
      IsUnramified (Kn v n) hv ∧ (∀ x ∈ 𝒪 (extVal (Kn v n) hv),
        ((1 : ℤ) : WithTop ℤ) ≤ extVal (Kn v n) hv (frob hv hn x - x ^ resCard v)) ∧
      ∀ a : Kˣ, Algebra.IsCentral K (Cyc hv hn a) ∧ IsSimpleRing (Cyc hv hn a) ∧
        finrank K (Cyc hv hn a) = n ^ 2 ∧ ∃ (j : Kn v n →ₐ[K] Cyc hv hn a) (u : Cyc hv hn a),
          (∀ x, u * j x = j (frob hv hn x) * u) ∧ u ^ n = algebraMap K _ (a : K)) ∧
    -- (a)
    (∀ (A : Type u) [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A],
      ∃ n, 0 < n ∧ TauCeti.Algebra.IsSplittingField K A (Kn v n)) ∧
    (∀ (D : Type u) [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D] [FiniteDimensional K D] (n : ℕ),
      finrank K D = n ^ 2 → Nonempty (Kn v n →ₐ[K] D)) ∧
    ∃ inv : Additive (BrauerGroup.{u, u} K) ≃+ AddCircle (1 : ℚ),
      -- (b)
      (∀ (n : ℕ) (hn : 0 < n) (a : Kˣ),
        inv (Additive.ofMul (cyc hv hn a)) = ((ord v (a : K) / n : ℚ) : AddCircle (1 : ℚ))) ∧
      -- (c)
      ∀ (π : K) (hπ : IsUnif v π),
        (∀ (n r : ℕ) (hn : 0 < n), 0 < r → r ≤ n → r.Coprime n →
          (∃ (D : Type u) (_ : DivisionRing D) (_ : Algebra K D),
            Nonempty (Cyc hv hn (unif hπ ^ r) ≃ₐ[K] D)) ∧
          inv (Additive.ofMul (cyc hv hn (unif hπ ^ r))) = ((r / n : ℚ) : AddCircle (1 : ℚ)) ∧
          ∀ (D : Type u) [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D] [FiniteDimensional K D],
            finrank K D = n ^ 2 →
            inv (Additive.ofMul (BrauerGroup.mk (CSA.of K D))) = ((r / n : ℚ) : AddCircle (1 : ℚ)) →
            Nonempty (Cyc hv hn (unif hπ ^ r) ≃ₐ[K] D)) ∧
        ∀ (D : Type u) [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D] [FiniteDimensional K D],
          ∃ (n r : ℕ) (hn : 0 < n), 0 < r ∧ r ≤ n ∧ r.Coprime n ∧
            Nonempty (Cyc hv hn (unif hπ ^ r) ≃ₐ[K] D) := by
  have hinv : ∀ (n : ℕ) (hn : 0 < n) (a : Kˣ), inv hv (Additive.ofMul (cyc hv hn a)) =
      ((ord v (a : K) / n : ℚ) : AddCircle (1 : ℚ)) := fun n hn a => invFun_cyc hv hn a
  refine ⟨fun n hn => ?_, fun A _ _ _ _ _ => exists_splits hv A,
    fun D _ _ _ _ n hd => exists_unramified_subfield hv hd, inv hv, hinv, fun π hπ => ⟨?_, ?_⟩⟩
  · have := fin_Kn hv hn
    have := gal_Kn hv hn
    refine ⟨finrank_unramExt hv hn, fin_Kn hv hn, isUnramified_unramExt hv hn, frob_spec hv hn, fun a =>
      ⟨inferInstance, inferInstance, finrank_Cyc hv hn a, CrossedProduct.inc _, ?_⟩⟩
    obtain ⟨u, h1, h2⟩ := exists_u (frob_gen hv hn) a
    exact ⟨u, h1, by rwa [orderOf_frob] at h2⟩
  · intro n r hn _ _ hc
    have h1 := ord_unif hπ r
    rw [zpow_natCast] at h1
    have h2 : inv hv (Additive.ofMul (cyc hv hn (unif hπ ^ r))) = ((r / n : ℚ) : AddCircle (1 : ℚ)) := by
      rw [hinv, h1]; push_cast; rfl
    exact ⟨cyc_division hv hπ hn hc, h2, fun D _ _ _ _ hd hD => iso_of_cyc hv hn _ D
      (Additive.ofMul.injective ((inv hv).injective (h2.trans hD.symm))) hd⟩
  · intro D _ _ _ _
    have ht := (TauCeti.Algebra.deg_sq K D).symm
    have ht0 := TauCeti.Algebra.deg_pos K D
    obtain ⟨r, h0, hr, hc, h⟩ := division hv hπ D ht0 ht
    exact ⟨_, r, ht0, h0, hr, hc, iso_of_cyc hv ht0 _ D h ht⟩

end Arche.Lessons.MissingAlgebra.Descent.BrauerLocal
