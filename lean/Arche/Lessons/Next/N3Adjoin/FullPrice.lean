import Arche.Lessons.Next.N3Adjoin.AllRootsField
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Square and subtract two

The polynomial `f = X⁵ + X⁴ - 4X³ - 3X² + 3X + 1` is irreducible over `ℚ`, and one root brings the four
others with it, because `y ↦ y² - 2` moves the five roots in one cycle.
-/

namespace Arche.Lessons.Next.N3Adjoin.FullPrice

open Polynomial Module IntermediateField Function

-- Every extension of `ℚ` below carries its own structure over `ℚ`.
attribute [-instance] DivisionRing.toRatAlgebra SubfieldClass.instSMulRat

/-- The polynomial over `ℤ`. -/
noncomputable def fZ : ℤ[X] := X ^ 5 + X ^ 4 - 4 * X ^ 3 - 3 * X ^ 2 + 3 * X + 1

/-- The polynomial over `ℚ`. -/
noncomputable def f : ℚ[X] := X ^ 5 + X ^ 4 - 4 * X ^ 3 - 3 * X ^ 2 + 3 * X + 1

theorem fZ_natDegree : fZ.natDegree = 5 := by unfold fZ; compute_degree!

theorem fZ_monic : fZ.Monic := by
  rw [Monic, leadingCoeff, fZ_natDegree, fZ]
  simp [coeff_X, coeff_one, coeff_ofNat_mul, coeff_X_pow]

theorem f_eq : fZ.map (Int.castRingHom ℚ) = f := by simp [fZ, f]

theorem f_monic : f.Monic := f_eq ▸ fZ_monic.map _

theorem f_natDegree : f.natDegree = 5 := by rw [← f_eq, fZ_monic.natDegree_map, fZ_natDegree]

/-! ## Step 1: the polynomial is irreducible -/

section Irreducible

/-- The polynomial modulo `2`. -/
noncomputable def f2 : (ZMod 2)[X] := X ^ 5 + X ^ 4 + X ^ 2 + X + 1

theorem f2_eq : fZ.map (Int.castRingHom (ZMod 2)) = f2 := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
  simp only [fZ, f2, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    map_X, Polynomial.map_ofNat, Polynomial.map_one]
  linear_combination (-2 * X ^ 3 - 2 * X ^ 2 + X) * h2

theorem no_root (a : ZMod 2) : eval a f2 ≠ 0 := by
  simp only [f2, eval_add, eval_pow, eval_X, eval_one]
  revert a
  decide

/-- The only irreducible polynomial of degree `2` modulo `2` is `X² + X + 1`: the three others have a
root. -/
theorem quadratic {g : (ZMod 2)[X]} (hg : g.Monic) (hd : g.natDegree = 2)
    (hr : ∀ a, eval a g ≠ 0) : g = X ^ 2 + X + 1 := by
  have e : g = X ^ 2 + C (g.coeff 1) * X + C (g.coeff 0) := by
    conv_lhs => rw [g.as_sum_range_C_mul_X_pow, hd]
    have h2 : g.coeff 2 = 1 := by have := hg.coeff_natDegree; rwa [hd] at this
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, h2]
    simp
    ring
  have key : ∀ b c : ZMod 2, (∀ a : ZMod 2, a ^ 2 + b * a + c ≠ 0) → b = 1 ∧ c = 1 := by decide
  obtain ⟨h1, h0⟩ := key (g.coeff 1) (g.coeff 0) fun a h => hr a (by
    rw [e]
    simpa using h)
  rw [e, h1, h0]
  simp

/-- `f` has no factor of degree `1` or `2` modulo `2`. -/
theorem f2_irreducible : Irreducible f2 := by
  have mon : f2.Monic := f2_eq ▸ fZ_monic.map _
  have deg : f2.natDegree = 5 := by rw [← f2_eq, fZ_monic.natDegree_map, fZ_natDegree]
  rw [mon.irreducible_iff_lt_natDegree_lt (fun h => by simp [h] at deg), deg]
  intro g hg hd hdvd
  have hroot (a : ZMod 2) : eval a g ≠ 0 := fun h =>
    no_root a (by obtain ⟨q, hq⟩ := hdvd; rw [hq, eval_mul, h, zero_mul])
  have hd' : g.natDegree = 1 ∨ g.natDegree = 2 := by
    have := Finset.mem_Ioc.mp hd
    omega
  rcases hd' with h1 | h2
  · refine hroot (-g.coeff 0) ?_
    conv_lhs => rw [hg.eq_X_add_C h1]
    simp [CharTwo.add_self_eq_zero]
  · -- the remainder modulo `X² + X + 1` is `1`
    have hrem : f2 = g * (X ^ 3 + X) + 1 := by
      have h2' : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
      rw [quadratic hg h2 hroot, f2]
      linear_combination -X ^ 3 * h2'
    have : g ∣ 1 := (dvd_add_right (dvd_mul_right g (X ^ 3 + X))).mp (hrem ▸ hdvd)
    have := natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one this)
    omega

/-- Step 1, through `ℤ` by the lemma of Gauss. -/
theorem f_irreducible : Irreducible f := by
  have hZ : Irreducible fZ :=
    fZ_monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) _ (f2_eq ▸ f2_irreducible)
  rw [← f_eq]
  exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast fZ_monic.isPrimitive).mp hZ

end Irreducible

/-! ## Step 2: from root to root -/

section Roots

variable {E : Type*} [Field E] [Algebra ℚ E]

/-- `y ↦ y² - 2`. -/
def φ (y : E) : E := y ^ 2 - 2

theorem aeval_f (y : E) : aeval y f = y ^ 5 + y ^ 4 - 4 * y ^ 3 - 3 * y ^ 2 + 3 * y + 1 := by
  simp [f, map_ofNat]

/-- `f(X² - 2) = -f(X) f(-X)`. -/
theorem identity : f.comp (X ^ 2 - 2) = -f * f.comp (-X) := by
  simp only [f, add_comp, sub_comp, mul_comp, pow_comp, X_comp, one_comp, ofNat_comp]
  ring

theorem root_next {y : E} (hy : aeval y f = 0) : aeval (φ y) f = 0 := by
  have h := congrArg (aeval y) identity
  rw [aeval_comp, map_mul, map_neg, hy, neg_zero, zero_mul] at h
  simpa [φ, map_ofNat] using h

theorem mem_roots {y : E} : y ∈ f.rootSet E ↔ aeval y f = 0 := mem_rootSet_of_ne f_monic.ne_zero

theorem root_iterate {y : E} (hy : aeval y f = 0) (k : ℕ) : aeval (φ^[k] y) f = 0 := by
  induction k with
  | zero => exact hy
  | succ k ih => rw [iterate_succ_apply']; exact root_next ih

/-- The map `φ` commutes with maps of extensions. -/
theorem map_iterate {E' : Type*} [Field E'] [Algebra ℚ E'] (σ : E →ₐ[ℚ] E') (y : E) (k : ℕ) :
    σ (φ^[k] y) = φ^[k] (σ y) :=
  (Semiconj.iterate_right (f := σ) (ga := φ) (gb := φ) (fun y => by simp [φ, map_ofNat]) k) y

/-! ## Step 3: one cycle -/

theorem isIntegral {y : E} (hy : aeval y f = 0) : IsIntegral ℚ y := ⟨f, f_monic, hy⟩

theorem minpoly_eq {y : E} (hy : aeval y f = 0) : minpoly ℚ y = f :=
  (minpoly.eq_of_irreducible_of_monic f_irreducible hy f_monic).symm

/-- No root is fixed: `y² - y - 2 = 0` has only the solutions `2` and `-1`. -/
theorem not_fixed {y : E} (hy : aeval y f = 0) : φ y ≠ y := by
  intro h
  have : CharZero E := algebraRat.charZero E
  have h2 : y ^ 2 - 2 = y := h
  have h' : (y - 2) * (y + 1) = 0 := by linear_combination h2
  rw [aeval_f] at hy
  rcases mul_eq_zero.mp h' with h | h
  · rw [sub_eq_zero.mp h] at hy
    norm_num at hy
  · rw [eq_neg_of_add_eq_zero_left h] at hy
    norm_num at hy

/-- The map `σ` of `ℚ(y)` with `σ(y) = y² - 2` has finite order, so `φ^k(y) = y` for some `k ≥ 1`. -/
theorem periodic {y : E} (hy : aeval y f = 0) : y ∈ periodicPts φ := by
  have hi := isIntegral hy
  have : FiniteDimensional ℚ ℚ⟮y⟯ := adjoin.finiteDimensional hi
  let g : ℚ⟮y⟯ := AdjoinSimple.gen ℚ y
  have hg : aeval g f = 0 := by
    refine (algebraMap ℚ⟮y⟯ E).injective ?_
    rw [← aeval_algebraMap_apply, map_zero]
    exact hy
  let σ : ℚ⟮y⟯ →ₐ[ℚ] ℚ⟮y⟯ := (algHomAdjoinIntegralEquiv ℚ hi).symm ⟨φ g, by
    rw [mem_aroots, minpoly_eq hy]
    exact ⟨f_monic.ne_zero, root_next hg⟩⟩
  have hσ : σ g = φ g := algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hi _
  -- bijective, because the dimension is finite
  let τ : ℚ⟮y⟯ ≃ₐ[ℚ] ℚ⟮y⟯ := AlgEquiv.ofBijective σ
    ⟨σ.toRingHom.injective, (LinearMap.injective_iff_surjective (f := σ.toLinearMap)).mp
      σ.toRingHom.injective⟩
  have hpow (k : ℕ) : (τ ^ k) g = φ^[k] g := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, iterate_succ, comp_apply, ← hσ]
      exact map_iterate σ g k
  -- there are finitely many such maps
  obtain ⟨k, hk, h1⟩ := (isOfFinOrder_of_finite τ).exists_pow_eq_one
  refine ⟨k, hk, ?_⟩
  have h2 : φ^[k] g = g := by rw [← hpow, h1]; rfl
  have h3 := map_iterate (IsScalarTower.toAlgHom ℚ ℚ⟮y⟯ E) g k
  rw [h2] at h3
  exact h3.symm

/-- `φ^k` as a polynomial. -/
noncomputable def P : ℕ → ℚ[X]
  | 0 => X
  | k + 1 => P k ^ 2 - 2

theorem aeval_P (y : E) (k : ℕ) : aeval y (P k) = φ^[k] y := by
  induction k with
  | zero => simp [P]
  | succ k ih => rw [iterate_succ_apply', ← ih]; simp [P, φ, map_ofNat]

/-- `φ^k(y) = y` is an equation for `y` with rational coefficients. -/
theorem periodic_iff {y : E} (hy : aeval y f = 0) (k : ℕ) :
    IsPeriodicPt φ k y ↔ f ∣ P k - X := by
  rw [← minpoly_eq hy, minpoly.dvd_iff, map_sub, aeval_P, aeval_X, sub_eq_zero]
  rfl

/-- So the least period is the same for all roots. -/
theorem same_period {y z : E} (hy : aeval y f = 0) (hz : aeval z f = 0) :
    minimalPeriod φ y = minimalPeriod φ z :=
  minimalPeriod_eq_minimalPeriod_iff.mpr fun k => (periodic_iff hy k).trans (periodic_iff hz k).symm

/-- If a permutation of a finite set has the least period `k` at each point, its cycles have the
length `k`, and `k` divides the number of points. -/
theorem cycles {A : Type*} [Finite A] (π : Equiv.Perm A) (k : ℕ)
    (h : ∀ a, minimalPeriod π a = k) : k ∣ Nat.card A := by
  classical
  have := Fintype.ofFinite A
  have h' (a : A) : Nat.card (MulAction.orbit (Subgroup.zpowers π) a) = k := by
    rw [Nat.card_eq_fintype_card, ← MulAction.minimalPeriod_eq_card]
    exact h a
  rw [Nat.card_congr (MulAction.selfEquivSigmaOrbits (Subgroup.zpowers π) A), Nat.card_sigma,
    Finset.sum_congr rfl fun ω _ => h' ω.out]
  simp

/-- In a field over which `f` splits there are five different roots, because `f` is irreducible and the
characteristic is `0`; so the common period is `5`. -/
theorem period_five (hs : (f.map (algebraMap ℚ E)).Splits) {x : E} (hx : aeval x f = 0) :
    minimalPeriod φ x = 5 := by
  have hcard : Nat.card (f.rootSet E) = 5 := by
    rw [Nat.card_eq_fintype_card, card_rootSet_eq_natDegree f_irreducible.separable hs, f_natDegree]
  let ψ : f.rootSet E → f.rootSet E := fun y => ⟨φ y, mem_roots.mpr (root_next (mem_roots.mp y.2))⟩
  have hψ (y : f.rootSet E) (k : ℕ) : ((ψ^[k] y : f.rootSet E) : E) = φ^[k] (y : E) :=
    (Semiconj.iterate_right (f := Subtype.val) (ga := ψ) (gb := φ) (fun _ => rfl) k) y
  have hper (y : f.rootSet E) : minimalPeriod ψ y = minimalPeriod φ x := by
    rw [← same_period (mem_roots.mp y.2) hx]
    refine minimalPeriod_eq_minimalPeriod_iff.mpr fun k => ?_
    rw [IsPeriodicPt, IsPeriodicPt, IsFixedPt, IsFixedPt, ← hψ]
    exact Subtype.ext_iff
  have hpos : 0 < minimalPeriod φ x := minimalPeriod_pos_of_mem_periodicPts (periodic hx)
  have hinj : Injective ψ := by
    intro y z h
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hid (y : f.rootSet E) : ψ^[m] (ψ y) = y := by
      rw [← iterate_succ_apply, ← hm, ← hper y]
      exact iterate_minimalPeriod
    rw [← hid y, ← hid z, h]
  let π : Equiv.Perm (f.rootSet E) := Equiv.ofBijective ψ (Finite.injective_iff_bijective.mp hinj)
  have hdvd := cycles π (minimalPeriod φ x) hper
  rw [hcard] at hdvd
  refine ((Nat.dvd_prime Nat.prime_five).mp hdvd).resolve_left fun h1 => ?_
  exact not_fixed hx (minimalPeriod_eq_one_iff_isFixedPt.mp h1)

/-- All roots are `x, φ(x), …, φ⁴(x)`, in every extension that contains one root `x`. -/
theorem all_roots {x : E} (hx : aeval x f = 0) :
    f.rootSet E = (fun k => φ^[k] x) '' Set.Iio 5 ∧ (f.rootSet E).ncard = 5 := by
  -- a larger field, over which `f` splits
  let Ω := AlgebraicClosure E
  let ι : E →ₐ[ℚ] Ω := IsScalarTower.toAlgHom ℚ E Ω
  have h5 : minimalPeriod φ (ι x) = 5 :=
    period_five (IsAlgClosed.splits _) (by rw [aeval_algHom_apply, hx, map_zero])
  have hinj : Set.InjOn (fun k => φ^[k] x) (Set.Iio 5) := by
    intro i hi j hj h
    refine iterate_injOn_Iio_minimalPeriod (f := φ) (x := ι x) (h5.symm ▸ hi) (h5.symm ▸ hj) ?_
    change φ^[i] (ι x) = φ^[j] (ι x)
    rw [← map_iterate, ← map_iterate]
    exact congrArg ι h
  have hcard : ((fun k => φ^[k] x) '' Set.Iio 5).ncard = 5 := by
    rw [hinj.ncard_image, Set.ncard_eq_toFinset_card']
    simp
  have hsub : (fun k => φ^[k] x) '' Set.Iio 5 ⊆ f.rootSet E := by
    rintro _ ⟨k, -, rfl⟩
    exact mem_roots.mpr (root_iterate hx k)
  have hle : (f.rootSet E).ncard ≤ 5 := (ncard_rootSet_le f E).trans f_natDegree.le
  have heq := Set.eq_of_subset_of_ncard_le hsub (by rw [hcard]; exact hle) (rootSet_finite f E)
  exact ⟨heq.symm, heq ▸ hcard⟩

theorem card_roots {x : E} (hx : aeval x f = 0) :
    (f.map (algebraMap ℚ E)).roots.card = 5 ∧ (f.map (algebraMap ℚ E)).roots.Nodup := by
  classical
  have h := (all_roots hx).2
  rw [rootSet, Set.ncard_coe_finset] at h
  have h1 := Multiset.toFinset_card_le (f.map (algebraMap ℚ E)).roots
  have h2 := (card_roots' (f.map (algebraMap ℚ E))).trans (natDegree_map _).le
  rw [f_natDegree] at h2
  rw [aroots] at h
  exact ⟨by omega, Multiset.toFinset_card_eq_card_iff_nodup.mp (by omega)⟩

/-- So `ℚ(x)` contains five different roots, it is a splitting field, and its degree is `5`. -/
theorem one_root_suffices {x : E} (hx : aeval x f = 0) :
    (f.rootSet ℚ⟮x⟯).ncard = 5 ∧ IsSplittingField ℚ ℚ⟮x⟯ f ∧ finrank ℚ ℚ⟮x⟯ = 5 := by
  have hi := isIntegral hx
  have hg : aeval (AdjoinSimple.gen ℚ x) f = 0 := by
    refine (algebraMap ℚ⟮x⟯ E).injective ?_
    rw [← aeval_algebraMap_apply, map_zero]
    exact hx
  refine ⟨(all_roots hg).2, ⟨?_, ?_⟩, ?_⟩
  · rw [splits_iff_card_roots, (card_roots hg).1, natDegree_map, f_natDegree]
  · rw [eq_top_iff, ← (adjoin.powerBasis hi).adjoin_gen_eq_top, adjoin.powerBasis_gen]
    exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr (mem_roots.mpr hg))
  · rw [adjoin.finrank hi, minpoly_eq hx, f_natDegree]

/-- The remark on the second root: the polynomial that remains after the division by `X - x` has degree
`4`, has four different roots in `ℚ(x)`, and is not irreducible. -/
theorem remainder {x : E} (hx : aeval x f = 0) (g : ℚ⟮x⟯[X])
    (hfg : f.map (algebraMap ℚ ℚ⟮x⟯) = (X - C (AdjoinSimple.gen ℚ x)) * g) :
    g.natDegree = 4 ∧ (g.rootSet ℚ⟮x⟯).ncard = 4 ∧ ¬ Irreducible g := by
  classical
  have hg : aeval (AdjoinSimple.gen ℚ x) f = 0 := by
    refine (algebraMap ℚ⟮x⟯ E).injective ?_
    rw [← aeval_algebraMap_apply, map_zero]
    exact hx
  have h0 : (X - C (AdjoinSimple.gen ℚ x)) * g ≠ 0 := hfg ▸ (f_monic.map _).ne_zero
  have hd := congrArg natDegree hfg
  rw [natDegree_map, f_natDegree, natDegree_mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0),
    natDegree_X_sub_C] at hd
  obtain ⟨h1, h2⟩ := card_roots hg
  rw [hfg, roots_mul h0, roots_X_sub_C] at h1 h2
  rw [Multiset.card_add, Multiset.card_singleton] at h1
  have hn : g.roots.Nodup := (Multiset.nodup_add.mp h2).2.1
  have hc : (g.rootSet ℚ⟮x⟯).ncard = 4 := by
    rw [rootSet, Set.ncard_coe_finset, aroots, Algebra.algebraMap_self, Polynomial.map_id]
    have := Multiset.toFinset_card_of_nodup hn
    convert this.trans (by omega : _ = 4)
  refine ⟨by omega, hc, fun hirr => ?_⟩
  obtain ⟨r, hr⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < g.roots.card)
  have := degree_eq_one_of_irreducible_of_root hirr (isRoot_of_mem_roots hr)
  have := natDegree_eq_of_degree_eq_some (n := 1) this
  omega

end Roots

/-! ## The remark on the cosines -/

section Cosines

open Real

theorem doubles (t : ℝ) : φ (2 * cos t) = 2 * cos (2 * t) := by
  rw [φ, cos_two_mul]
  ring

/-- `z⁵ f(z + z⁻¹) = 1 + z + ⋯ + z¹⁰ = 0` for `z = e^(2πik/11)`. -/
theorem cosine_root (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 5) :
    aeval (2 * cos (2 * π * k / 11)) f = 0 := by
  let z : ℂ := Complex.exp ((2 * π * k / 11 : ℝ) * Complex.I)
  have hz0 : z ≠ 0 := Complex.exp_ne_zero _
  have hz11 : z ^ 11 = 1 := by
    rw [← Complex.exp_natCast_mul, Complex.exp_eq_one_iff]
    exact ⟨k, by push_cast; field_simp⟩
  have hcos : ((2 * cos (2 * π * k / 11) : ℝ) : ℂ) = z + z⁻¹ := by
    change _ = Complex.exp _ + (Complex.exp _)⁻¹
    rw [← Complex.exp_neg, ← neg_mul]
    push_cast [Complex.cos]
    ring_nf
  have hz1 : z ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    rw [Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
    have hk : (1 : ℝ) ≤ k := by exact_mod_cast h1
    have hk' : (k : ℝ) ≤ 5 := by exact_mod_cast h2
    have := (cos_eq_one_iff_of_lt_of_lt (by have := pi_pos; nlinarith)
      (by have := pi_pos; rw [div_lt_iff₀ (by norm_num)]; nlinarith)).mp hre
    have hpos : 0 < 2 * π * k / 11 := by have := pi_pos; positivity
    exact hpos.ne' this
  have hsum : 1 + z + z ^ 2 + z ^ 3 + z ^ 4 + z ^ 5 + z ^ 6 + z ^ 7 + z ^ 8 + z ^ 9 + z ^ 10 = 0 := by
    refine (mul_eq_zero.mp (?_ : (z - 1) * _ = 0)).resolve_left (sub_ne_zero.mpr hz1)
    linear_combination hz11
  rw [aeval_f]
  have hC : (z + z⁻¹) ^ 5 + (z + z⁻¹) ^ 4 - 4 * (z + z⁻¹) ^ 3 - 3 * (z + z⁻¹) ^ 2 + 3 * (z + z⁻¹) + 1 =
      0 := by
    field_simp
    linear_combination hsum
  rw [← hcos] at hC
  exact_mod_cast hC

/-- The five roots are the numbers `2 cos(2πk/11)` with `k = 1, …, 5`. -/
theorem cosines : f.rootSet ℝ = (fun k : ℕ => 2 * cos (2 * π * k / 11)) '' Set.Icc 1 5 := by
  have hinj : Set.InjOn (fun k : ℕ => 2 * cos (2 * π * k / 11)) (Set.Icc 1 5) := by
    intro i hi j hj h
    have range (k : ℕ) (hk : k ∈ Set.Icc 1 5) : 2 * π * k / 11 ∈ Set.Icc 0 π := by
      have hk' : (k : ℝ) ≤ 5 := by exact_mod_cast hk.2
      have := pi_pos
      exact ⟨by positivity, by rw [div_le_iff₀ (by norm_num)]; nlinarith⟩
    have h' := injOn_cos (range i hi) (range j hj) (mul_left_cancel₀ two_ne_zero h)
    have := pi_pos
    field_simp at h'
    exact_mod_cast h'
  refine (Set.eq_of_subset_of_ncard_le ?_ ?_ (rootSet_finite f ℝ)).symm
  · rintro _ ⟨k, hk, rfl⟩
    exact mem_roots.mpr (cosine_root k hk.1 hk.2)
  · rw [hinj.ncard_image, Set.ncard_eq_toFinset_card' (Set.Icc 1 5)]
    exact (ncard_rootSet_le f ℝ).trans f_natDegree.le

end Cosines

/-- Every splitting field of `f` has the degree `5`, by uniqueness. -/
theorem degree_splitting (L : Type*) [Field L] [Algebra ℚ L] [IsSplittingField ℚ L f] :
    finrank ℚ L = 5 := by
  obtain ⟨x, hx⟩ := (IsSplittingField.splits L f).exists_eval_eq_zero (by
    rw [degree_map, degree_eq_natDegree f_monic.ne_zero, f_natDegree]
    norm_num)
  rw [eval_map_algebraMap] at hx
  obtain ⟨-, h, h5⟩ := one_root_suffices hx
  rw [(AllRootsField.splitting_unique f_monic f_natDegree (by norm_num) L
    ℚ⟮x⟯).some.toLinearEquiv.finrank_eq, h5]

/-- The price that the claim asks for: the splitting field of an irreducible polynomial of degree `n`
has the degree `n!`. -/
def Claim : Prop :=
  ∀ (K : Type) [Field K] (f : K[X]), Irreducible f →
    ∀ (L : Type) [Field L] [Algebra K L] [IsSplittingField K L f], finrank K L = f.natDegree.factorial

/-- **fld.adjoin.false-full-price.witness**: `f = X⁵ + X⁴ - 4X³ - 3X² + 3X + 1` is irreducible over `ℚ`;
if `x` is a root in some extension, so is `x² - 2`; for every root `x` in an extension of `ℚ` the field
`ℚ(x)` contains five different roots of `f`, namely `x, φ(x), …, φ⁴(x)`, and is a splitting field; every
splitting field of `f` has degree `5` and not `5! = 120`. So the claim is false. The remarks follow: the
real roots are the numbers `2 cos(2πk/11)`, `φ` doubles the angle, and what remains after the division
by `X - x` has degree `4`, four different roots in `ℚ(x)`, and is not irreducible. -/
theorem witness :
    f = X ^ 5 + X ^ 4 - 4 * X ^ 3 - 3 * X ^ 2 + 3 * X + 1 ∧ Irreducible f ∧
    (∀ (F : Type*) [Field F] [Algebra ℚ F] (x : F), aeval x f = 0 →
      aeval (x ^ 2 - 2) f = 0 ∧
      f.rootSet F = (fun k => (fun y : F => y ^ 2 - 2)^[k] x) '' Set.Iio 5 ∧
      (f.rootSet ℚ⟮x⟯).ncard = 5 ∧ IsSplittingField ℚ ℚ⟮x⟯ f ∧ finrank ℚ ℚ⟮x⟯ = 5) ∧
    (∀ (L : Type*) [Field L] [Algebra ℚ L] [IsSplittingField ℚ L f],
      finrank ℚ L = 5 ∧ f.natDegree.factorial = 120) ∧
    ¬ Claim ∧
    (f.rootSet ℝ = (fun k : ℕ => 2 * Real.cos (2 * Real.pi * k / 11)) '' Set.Icc 1 5 ∧
      ∀ t : ℝ, (2 * Real.cos t) ^ 2 - 2 = 2 * Real.cos (2 * t)) ∧
    ∀ (F : Type*) [Field F] [Algebra ℚ F] (x : F), aeval x f = 0 → ∀ g : ℚ⟮x⟯[X],
      f.map (algebraMap ℚ ℚ⟮x⟯) = (X - C (AdjoinSimple.gen ℚ x)) * g →
        g.natDegree = 4 ∧ (g.rootSet ℚ⟮x⟯).ncard = 4 ∧ ¬ Irreducible g := by
  refine ⟨rfl, f_irreducible, fun F _ _ x hx => ⟨root_next hx, (all_roots hx).1,
    one_root_suffices hx⟩, fun L _ _ _ => ⟨degree_splitting L, by rw [f_natDegree]; rfl⟩, fun h => ?_,
    ⟨cosines, doubles⟩, fun F _ _ x hx g => remainder hx g⟩
  have h1 := h ℚ f f_irreducible (SplittingField f)
  rw [degree_splitting, f_natDegree] at h1
  exact absurd h1 (by decide)

end Arche.Lessons.Next.N3Adjoin.FullPrice
