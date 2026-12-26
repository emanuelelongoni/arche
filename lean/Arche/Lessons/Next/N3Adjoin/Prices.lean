import Arche.Lessons.First.W7Extensions.FalseFinite
import Arche.Lessons.First.W7Extensions.Finite
import Arche.Lessons.Next.N3Adjoin.AllRootsField
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Prices of all roots

The splitting fields are computed inside `ℂ`, and `AllRootsField` carries the degrees to every other
splitting field.
-/

namespace Arche.Lessons.Next.N3Adjoin.Prices

open Polynomial Module IntermediateField AllRoots AllRootsField

/-! ## The theorem about the ring of all roots, for a separable polynomial -/

/-- A separable polynomial has as many different roots in a splitting field as its degree. -/
theorem ncard_roots {K L : Type*} [Field K] [Field L] [Algebra K L] {f : K[X]} [IsSplittingField K L f]
    (hs : f.Separable) : (f.rootSet L).ncard = f.natDegree := by
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
    card_rootSet_eq_natDegree hs (IsSplittingField.splits L f)]

/-- `fld.adjoin.all-roots-field`, part (c). -/
theorem pieces {K L : Type*} [Field K] [Field L] [Algebra K L] {f : K[X]} [IsSplittingField K L f]
    {n r : ℕ} (hf : f.Monic) (hn : f.natDegree = n) (h1 : 1 ≤ n) (hs : f.Separable)
    (hr : n.factorial / finrank K L = r) :
    Nat.card (MaximalSpectrum (RootRing f n)) = r ∧ Nonempty (RootRing f n ≃ₐ[K] (Fin r → L)) := by
  subst hr
  have h := (allRootsField.{_, _, 0} hf hn h1).2.2.2 L (by rw [ncard_roots hs, hn])
  exact ⟨h.2.1, h.2.2.1⟩

/-- A splitting field inside `ℂ` has the degree of every splitting field. -/
theorem degree_of_model {f : ℚ[X]} (hf : f.Monic) (h1 : 1 ≤ f.natDegree) (L : Type*) [Field L]
    [Algebra ℚ L] [IsSplittingField ℚ L f] (E : IntermediateField ℚ ℂ)
    (hE : adjoin ℚ (f.rootSet ℂ) = E) : finrank ℚ L = finrank ℚ E := by
  subst hE
  have := IntermediateField.adjoin_rootSet_isSplittingField
    (IsAlgClosed.splits (f.map (algebraMap ℚ ℂ)))
  exact (splitting_unique hf rfl h1 L (adjoin ℚ (f.rootSet ℂ))).some.toLinearEquiv.finrank_eq

/-! ## Step 1: the splitting field of `X ^ p - 2` -/

section First

variable {p : ℕ} (hp : p.Prime)

/-- The real `p`-th root of `2`, as a complex number. -/
noncomputable def c (p : ℕ) : ℂ := ((2 : ℝ) ^ (1 / p : ℝ) : ℝ)

/-- `ζ = e^(2πi/n)`. -/
noncomputable def ζ (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)

include hp

theorem c_pow : c p ^ p = 2 := by
  have : ((2 : ℝ) ^ (1 / p : ℝ)) ^ p = 2 := by
    rw [one_div]
    exact Real.rpow_inv_natCast_pow (by norm_num) hp.ne_zero
  unfold c
  exact_mod_cast this

theorem ζ_prim : IsPrimitiveRoot (ζ p) p := Complex.isPrimitiveRoot_exp p hp.ne_zero

theorem f_monic : (X ^ p - C 2 : ℚ[X]).Monic := monic_X_pow_sub_C _ hp.ne_zero

theorem f_irreducible : Irreducible (X ^ p - C 2 : ℚ[X]) := by
  simpa using First.W7Extensions.FalseFinite.irreducible_X_pow_sub Nat.prime_two hp.ne_zero

theorem mem_roots {z : ℂ} : z ∈ (X ^ p - C 2 : ℚ[X]).rootSet ℂ ↔ z ^ p = 2 := by
  rw [mem_rootSet_of_ne (f_monic hp).ne_zero]
  simp [sub_eq_zero]

/-- The roots are `c ζ ^ j`. -/
theorem roots_eq : (X ^ p - C 2 : ℚ[X]).rootSet ℂ = Set.range fun j : ℕ => c p * ζ p ^ j := by
  have hc : c p ≠ 0 := fun h => by
    have := c_pow hp
    rw [h, zero_pow hp.ne_zero] at this
    norm_num at this
  ext z
  rw [mem_roots hp]
  constructor
  · intro hz
    have : (z / c p) ^ p = 1 := by rw [div_pow, hz, c_pow hp, div_self two_ne_zero]
    have hpos : NeZero p := ⟨hp.ne_zero⟩
    obtain ⟨j, -, hj⟩ := (ζ_prim hp).eq_pow_of_pow_eq_one this
    exact ⟨j, by change c p * ζ p ^ j = z; rw [hj, mul_div_cancel₀ _ hc]⟩
  · rintro ⟨j, rfl⟩
    change (c p * ζ p ^ j) ^ p = 2
    rw [mul_pow, c_pow hp, pow_right_comm, (ζ_prim hp).pow_eq_one, one_pow, mul_one]

/-- So the splitting field is `ℚ(c, ζ)`. -/
theorem field_eq : adjoin ℚ ((X ^ p - C 2 : ℚ[X]).rootSet ℂ) = ℚ⟮c p, ζ p⟯ := by
  have hc : c p ≠ 0 := fun h => by
    have := c_pow hp
    rw [h, zero_pow hp.ne_zero] at this
    norm_num at this
  rw [roots_eq hp]
  apply le_antisymm
  · rw [adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    exact mul_mem (subset_adjoin _ _ (by simp)) (pow_mem (subset_adjoin _ _ (by simp)) j)
  · rw [adjoin_le_iff]
    have h0 : c p ∈ adjoin ℚ (Set.range fun j : ℕ => c p * ζ p ^ j) :=
      subset_adjoin _ _ ⟨0, by simp⟩
    have h1 : c p * ζ p ∈ adjoin ℚ (Set.range fun j : ℕ => c p * ζ p ^ j) :=
      subset_adjoin _ _ ⟨1, by simp⟩
    rintro z (rfl | rfl)
    · exact h0
    · have := div_mem h1 h0
      rwa [mul_div_cancel_left₀ _ hc] at this

/-- `c` has degree `p`. -/
theorem minpoly_c : minpoly ℚ (c p) = X ^ p - C 2 :=
  (minpoly.eq_of_irreducible_of_monic (f_irreducible hp) (by simp [c_pow hp]) (f_monic hp)).symm

/-- `1 + X + ⋯ + X ^ (p - 1)`, which the problem allows to take as irreducible. -/
theorem minpoly_ζ : minpoly ℚ (ζ p) = ∑ i ∈ Finset.range p, X ^ i := by
  have := Fact.mk hp
  rw [← cyclotomic_prime ℚ p, ← cyclotomic_eq_minpoly_rat (ζ_prim hp) hp.pos]

theorem sum_natDegree : (∑ i ∈ Finset.range p, X ^ i : ℚ[X]).natDegree = p - 1 := by
  have := Fact.mk hp
  rw [← cyclotomic_prime ℚ p, natDegree_cyclotomic, Nat.totient_prime hp]

/-- `[ℚ(c, ζ) : ℚ] = p (p - 1)`. -/
theorem degree_field : finrank ℚ ℚ⟮c p, ζ p⟯ = p * (p - 1) := by
  have ic : IsIntegral ℚ (c p) := ⟨_, f_monic hp, by simp [c_pow hp]⟩
  have iζ : IsIntegral ℚ (ζ p) := (ζ_prim hp).isIntegral hp.pos |>.tower_top
  have hfin : FiniteDimensional ℚ ℚ⟮c p, ζ p⟯ :=
    finiteDimensional_adjoin fun x hx => by
      rcases hx with rfl | rfl
      exacts [ic, iζ]
  -- both degrees divide
  have divides {a : ℂ} (ha : a ∈ ℚ⟮c p, ζ p⟯) : (minpoly ℚ a).natDegree ∣ finrank ℚ ℚ⟮c p, ζ p⟯ := by
    have := (First.W7Extensions.Finite.finite.1 hfin (⟨a, ha⟩ : ℚ⟮c p, ζ p⟯)).2
    rwa [← minpoly.algebraMap_eq (algebraMap ℚ⟮c p, ζ p⟯ ℂ).injective] at this
  have d1 : p ∣ finrank ℚ ℚ⟮c p, ζ p⟯ := by
    have := divides (a := c p) (subset_adjoin _ _ (by simp))
    rwa [minpoly_c hp, natDegree_X_pow_sub_C] at this
  have d2 : p - 1 ∣ finrank ℚ ℚ⟮c p, ζ p⟯ := by
    have := divides (a := ζ p) (subset_adjoin _ _ (by simp))
    rwa [minpoly_ζ hp, sum_natDegree hp] at this
  have cop : Nat.Coprime p (p - 1) :=
    (Nat.coprime_self_sub_right hp.one_le).mpr (Nat.coprime_one_right p)
  -- `ζ` has at most the degree `p - 1` over `ℚ(c)`
  have le : finrank ℚ ℚ⟮c p, ζ p⟯ ≤ p * (p - 1) := by
    have e : finrank ℚ ℚ⟮c p, ζ p⟯ = finrank ℚ ℚ⟮c p⟯ * finrank ℚ⟮c p⟯ ℚ⟮c p⟯⟮ζ p⟯ := by
      rw [← adjoin_simple_adjoin_simple]
      exact (finrank_mul_finrank ℚ ℚ⟮c p⟯ ℚ⟮c p⟯⟮ζ p⟯).symm
    rw [e, adjoin.finrank ic, minpoly_c hp, natDegree_X_pow_sub_C, adjoin.finrank iζ.tower_top]
    refine Nat.mul_le_mul_left _ ?_
    rw [← sum_natDegree hp, ← minpoly_ζ hp, ← natDegree_map (algebraMap ℚ ℚ⟮c p⟯)]
    exact natDegree_le_of_dvd (minpoly.dvd_map_of_isScalarTower ℚ ℚ⟮c p⟯ (ζ p))
      (map_ne_zero (minpoly.ne_zero iζ))
  exact le_antisymm le (Nat.le_of_dvd finrank_pos (cop.mul_dvd_of_dvd_of_dvd d1 d2))

/-- Step 1. -/
theorem partA (L : Type*) [Field L] [Algebra ℚ L] [IsSplittingField ℚ L (X ^ p - C 2 : ℚ[X])] :
    finrank ℚ L = p * (p - 1) := by
  rw [degree_of_model (f_monic hp) (by rw [natDegree_X_pow_sub_C]; exact hp.one_le) L _ (field_eq hp),
    degree_field hp]

/-- Step 2: `p! / (p (p - 1)) = (p - 2)!`. -/
theorem partB (L : Type*) [Field L] [Algebra ℚ L] [IsSplittingField ℚ L (X ^ p - C 2 : ℚ[X])] :
    Nat.card (MaximalSpectrum (RootRing (X ^ p - C 2 : ℚ[X]) p)) = (p - 2).factorial ∧
      Nonempty (RootRing (X ^ p - C 2 : ℚ[X]) p ≃ₐ[ℚ] (Fin (p - 2).factorial → L)) := by
  refine pieces (f_monic hp) (natDegree_X_pow_sub_C _) hp.one_le (f_irreducible hp).separable ?_
  rw [partA hp L]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hp.two_le
  rw [Nat.factorial_succ, Nat.factorial_succ]
  simp only [Nat.add_sub_cancel, Nat.add_succ_sub_one]
  rw [← mul_assoc]
  exact Nat.mul_div_cancel_left _ (by positivity)

end First

/-! ## Step 3: `X ^ 4 + 1` -/

section Fourth

theorem g_monic : (X ^ 4 + 1 : ℚ[X]).Monic := by monicity!

theorem g_natDegree : (X ^ 4 + 1 : ℚ[X]).natDegree = 4 := by compute_degree!

theorem g_separable : (X ^ 4 + 1 : ℚ[X]).Separable := by
  have h := separable_X_pow_sub_C (n := 4) (-1 : ℚ) (by norm_num) (by norm_num)
  simpa using h

theorem ζ_eight : ζ 8 = (√2 : ℂ) / 2 * (1 + Complex.I) := by
  have h : ζ 8 = Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) := by
    unfold ζ
    congr 1
    push_cast
    ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  push_cast
  ring

theorem sqrt_sq : (√2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

theorem ζ_sq : ζ 8 ^ 2 = Complex.I := by
  rw [ζ_eight]
  linear_combination (1 + Complex.I) ^ 2 / 4 * sqrt_sq + 1 / 2 * Complex.I_sq

theorem ζ_four : ζ 8 ^ 4 = -1 := by
  rw [show ζ 8 ^ 4 = (ζ 8 ^ 2) ^ 2 by ring, ζ_sq, Complex.I_sq]

theorem ζ_ne : ζ 8 ≠ 0 := Complex.exp_ne_zero _

/-- `ζ + ζ⁻¹ = √2`. -/
theorem ζ_add_inv : ζ 8 + (ζ 8)⁻¹ = √2 := by
  have : (ζ 8)⁻¹ = -(ζ 8) ^ 3 := by
    rw [inv_eq_iff_eq_inv, eq_comm, inv_eq_of_mul_eq_one_left]
    linear_combination -ζ_four
  rw [this, show ζ 8 ^ 3 = ζ 8 ^ 2 * ζ 8 by ring, ζ_sq, ζ_eight]
  linear_combination -(√2 : ℂ) / 2 * Complex.I_sq

/-- The roots are `ζ, ζ³, ζ⁵, ζ⁷`. -/
theorem g_roots : (X ^ 4 + 1 : ℚ[X]).rootSet ℂ = {ζ 8, ζ 8 ^ 3, ζ 8 ^ 5, ζ 8 ^ 7} := by
  ext z
  rw [mem_rootSet_of_ne g_monic.ne_zero]
  have e : aeval z (X ^ 4 + 1 : ℚ[X]) =
      (z - ζ 8) * (z - ζ 8 ^ 3) * (z - ζ 8 ^ 5) * (z - ζ 8 ^ 7) := by
    have h5 : ζ 8 ^ 5 = -ζ 8 := by linear_combination ζ 8 * ζ_four
    have h7 : ζ 8 ^ 7 = -ζ 8 ^ 3 := by linear_combination ζ 8 ^ 3 * ζ_four
    have h6 : ζ 8 ^ 6 = -ζ 8 ^ 2 := by linear_combination ζ 8 ^ 2 * ζ_four
    rw [h5, h7]
    simp only [map_add, map_pow, aeval_X, map_one]
    linear_combination (1 - ζ 8 ^ 4) * ζ_four + z ^ 2 * h6
  rw [e]
  simp [sub_eq_zero, or_assoc]

/-- The splitting field is `ℚ(ζ) = ℚ(√2, i)`. -/
theorem g_field : adjoin ℚ ((X ^ 4 + 1 : ℚ[X]).rootSet ℂ) = ℚ⟮ζ 8⟯ ∧
    ℚ⟮ζ 8⟯ = ℚ⟮(√2 : ℂ), Complex.I⟯ := by
  have hz : ζ 8 ∈ ℚ⟮ζ 8⟯ := mem_adjoin_simple_self ℚ _
  constructor
  · rw [g_roots]
    apply le_antisymm
    · rw [adjoin_le_iff]
      rintro z (rfl | rfl | rfl | rfl)
      exacts [hz, pow_mem hz _, pow_mem hz _, pow_mem hz _]
    · rw [adjoin_simple_le_iff]
      exact subset_adjoin _ _ (by simp)
  · apply le_antisymm
    · rw [adjoin_simple_le_iff, ζ_eight]
      have h1 : (√2 : ℂ) ∈ ℚ⟮(√2 : ℂ), Complex.I⟯ := subset_adjoin _ _ (by simp)
      have h2 : Complex.I ∈ ℚ⟮(√2 : ℂ), Complex.I⟯ := subset_adjoin _ _ (by simp)
      exact mul_mem (div_mem h1 (ofNat_mem _ 2)) (add_mem (one_mem _) h2)
    · rw [adjoin_le_iff]
      rintro z (rfl | rfl)
      · rw [← ζ_add_inv]
        exact add_mem hz (inv_mem hz)
      · change Complex.I ∈ ℚ⟮ζ 8⟯
        rw [← ζ_sq]
        exact pow_mem hz 2

/-- Every element of `ℚ(√2)` is real. -/
theorem real_of_mem {z : ℂ} (hz : z ∈ ℚ⟮(√2 : ℂ)⟯) : z.im = 0 := by
  have h : ℚ⟮(√2 : ℂ)⟯ ≤ (IsScalarTower.toAlgHom ℚ ℝ ℂ).fieldRange := by
    rw [adjoin_simple_le_iff]
    exact ⟨√2, rfl⟩
  obtain ⟨x, rfl⟩ := h hz
  exact Complex.ofReal_im x

/-- As `i` is not real, the degree is `4`. -/
theorem g_degree : finrank ℚ ℚ⟮(√2 : ℂ), Complex.I⟯ = 4 := by
  have m1 : minpoly ℚ (√2 : ℂ) = X ^ 2 - C 2 :=
    (minpoly.eq_of_irreducible_of_monic (f_irreducible Nat.prime_two) (by simp [sqrt_sq])
      (f_monic Nat.prime_two)).symm
  have i1 : IsIntegral ℚ (√2 : ℂ) := ⟨_, f_monic Nat.prime_two, by simp [sqrt_sq]⟩
  have mon : (X ^ 2 + 1 : ℚ⟮(√2 : ℂ)⟯[X]).Monic := by monicity!
  have i2 : IsIntegral ℚ⟮(√2 : ℂ)⟯ Complex.I := ⟨_, mon, by simp⟩
  have e : finrank ℚ ℚ⟮(√2 : ℂ), Complex.I⟯ =
      finrank ℚ ℚ⟮(√2 : ℂ)⟯ * finrank ℚ⟮(√2 : ℂ)⟯ ℚ⟮(√2 : ℂ)⟯⟮Complex.I⟯ := by
    rw [← adjoin_simple_adjoin_simple]
    exact (finrank_mul_finrank ℚ ℚ⟮(√2 : ℂ)⟯ ℚ⟮(√2 : ℂ)⟯⟮Complex.I⟯).symm
  have le : (minpoly ℚ⟮(√2 : ℂ)⟯ Complex.I).natDegree ≤ 2 := by
    refine (natDegree_le_of_dvd (minpoly.dvd _ _ (by simp)) mon.ne_zero).trans ?_
    compute_degree
  have ge : 2 ≤ (minpoly ℚ⟮(√2 : ℂ)⟯ Complex.I).natDegree := by
    rw [minpoly.two_le_natDegree_iff i2]
    rintro ⟨x, hx⟩
    have := real_of_mem x.2
    rw [show (x : ℂ) = Complex.I from hx, Complex.I_im] at this
    exact one_ne_zero this
  rw [e, adjoin.finrank i1, m1, natDegree_X_pow_sub_C, adjoin.finrank i2, le_antisymm le ge]

theorem partC (L : Type*) [Field L] [Algebra ℚ L] [IsSplittingField ℚ L (X ^ 4 + 1 : ℚ[X])] :
    finrank ℚ L = 4 ∧ Nat.card (MaximalSpectrum (RootRing (X ^ 4 + 1 : ℚ[X]) 4)) = 6 ∧
      Nonempty (RootRing (X ^ 4 + 1 : ℚ[X]) 4 ≃ₐ[ℚ] (Fin 6 → L)) := by
  have h : finrank ℚ L = 4 := by
    rw [degree_of_model g_monic (by rw [g_natDegree]; norm_num) L _ (g_field.1.trans g_field.2),
      g_degree]
  exact ⟨h, pieces g_monic g_natDegree (by norm_num) g_separable (by rw [h]; rfl)⟩

end Fourth

/-! ## Step 4: different factors over `K` -/

section Split

variable {K : Type*} [Field K] {n : ℕ} (c : Fin n → K)

theorem h_monic : (∏ i, (X - C (c i))).Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem h_natDegree : (∏ i, (X - C (c i))).natDegree = n := by
  rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp

theorem c_isList : IsList (∏ i, (X - C (c i))) c := by simp [IsList]

/-- `K` itself is the splitting field. -/
theorem h_splitting : IsSplittingField K K (∏ i, (X - C (c i))) :=
  ⟨isList_splits (c_isList c), by rw [eq_top_iff]; intro x _; exact Subalgebra.algebraMap_mem _ x⟩

/-- The map from `A` to the copies of `K`, one for each numbering. -/
noncomputable def values : RootRing (∏ i, (X - C (c i))) n →ₐ[K] (Equiv.Perm (Fin n) → K) :=
  AlgHom.pi fun π => (maps _ n K).symm ⟨_, isList_perm (c_isList c) π⟩

theorem values_letter (i : Fin n) (π : Equiv.Perm (Fin n)) :
    values c (letter _ n i) π = c (π i) := maps_symm_letter _ i

theorem partD (hc : Function.Injective c) (h1 : 1 ≤ n) :
    Nat.card (MaximalSpectrum (RootRing (∏ i, (X - C (c i))) n)) = n.factorial ∧
      Function.Bijective (values c) := by
  have := h_splitting c
  have hd : ((∏ i, (X - C (c i))).rootSet K).ncard = n := by
    rw [isList_rootSet (h_monic c) (c_isList c), ← Set.image_univ, Set.ncard_image_of_injective _ hc,
      Set.ncard_univ, Nat.card_fin]
  have h := (allRootsField.{_, _, 0} (h_monic c) (h_natDegree c) h1).2.2.2 K hd
  rw [finrank_self, Nat.div_one] at h
  refine ⟨h.2.1, ?_⟩
  have hdim := dimension (h_monic c) (h_natDegree c) h1
  have := hdim.1
  -- a common zero of all numberings lies in every maximal ideal
  have hinj : Function.Injective (values c) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨-, hbij, -⟩ := AllRootsField.partC (L := K) (h_monic c) (h_natDegree c) h1 hd
    refine hbij.1 ?_
    rw [map_zero]
    funext M
    refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
    obtain ⟨e⟩ := quotient_iso (h_monic c) (h_natDegree c) h1 K M
    let φ := e.toAlgHom.comp (Ideal.Quotient.mkₐ K M.asIdeal)
    obtain ⟨π, hπ⟩ := same_up_to_order (c_isList c) (isList_letter.map φ)
    have : φ = (Pi.evalAlgHom K _ π).comp (values c) := map_ext fun i =>
      (hπ i).trans (values_letter c i π).symm
    have h0 : φ a = 0 := by
      rw [this]
      exact congrFun ha π
    exact Ideal.Quotient.eq_zero_iff_mem.mp ((map_eq_zero_iff e e.injective).mp h0)
  refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (values c).toLinearMap) ?_).mp hinj⟩
  rw [hdim.2, finrank_pi, Fintype.card_perm, Fintype.card_fin]

end Split

/-- **x.fld.adjoin.prices.solution**, with `RootRing f n` the ring of all roots of `f`.
(a) For a prime `p` every splitting field of `X ^ p - 2` over `ℚ` has degree `p (p - 1)`.
(b) The ring of all roots of `X ^ p - 2` has `(p - 2)!` maximal ideals and is isomorphic to a product
of `(p - 2)!` copies of the splitting field.
(c) The splitting field of `X ^ 4 + 1` has degree `4`, and the ring of all roots is a product of six
copies of it.
(d) If `f` is a product of `n ≥ 1` different factors `X - c_i` over `K`, then `K` is a splitting field,
the ring has `n!` maximal ideals, and it is isomorphic to a product of `n!` copies of `K`, one for each
numbering `π` of the `c_i`: the class of `x_i` goes to `c_{π(i)}` in the copy of `π`. -/
theorem solution :
    (∀ p : ℕ, p.Prime → ∀ (L : Type*) [Field L] [Algebra ℚ L]
      [IsSplittingField ℚ L (X ^ p - C 2 : ℚ[X])],
        finrank ℚ L = p * (p - 1) ∧
        Nat.card (MaximalSpectrum (RootRing (X ^ p - C 2 : ℚ[X]) p)) = (p - 2).factorial ∧
        Nonempty (RootRing (X ^ p - C 2 : ℚ[X]) p ≃ₐ[ℚ] (Fin (p - 2).factorial → L))) ∧
    (∀ (L : Type*) [Field L] [Algebra ℚ L] [IsSplittingField ℚ L (X ^ 4 + 1 : ℚ[X])],
        finrank ℚ L = 4 ∧ Nat.card (MaximalSpectrum (RootRing (X ^ 4 + 1 : ℚ[X]) 4)) = 6 ∧
        Nonempty (RootRing (X ^ 4 + 1 : ℚ[X]) 4 ≃ₐ[ℚ] (Fin 6 → L))) ∧
    ∀ (K : Type*) [Field K] (n : ℕ) (c : Fin n → K), 1 ≤ n → Function.Injective c →
        IsSplittingField K K (∏ i, (X - C (c i))) ∧
        Nat.card (MaximalSpectrum (RootRing (∏ i, (X - C (c i))) n)) = n.factorial ∧
        ∃ e : RootRing (∏ i, (X - C (c i))) n ≃ₐ[K] (Equiv.Perm (Fin n) → K),
          ∀ i π, e (letter _ n i) π = c (π i) :=
  ⟨fun _ hp L _ _ _ => ⟨partA hp L, partB hp L⟩, fun L _ _ _ => partC L, fun _ _ _ c h1 hc =>
    ⟨h_splitting c, (partD c hc h1).1, AlgEquiv.ofBijective _ (partD c hc h1).2, values_letter c⟩⟩

end Arche.Lessons.Next.N3Adjoin.Prices
