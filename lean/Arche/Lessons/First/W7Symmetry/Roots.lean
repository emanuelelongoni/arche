import Arche.Lessons.First.W7Embeddings.NormalBetween

/-!
# The automorphisms permute the roots

Certifies `fld.symmetry.roots.proof`. `L` is a splitting field of `f` over `K`, the set of the roots
is `f.rootSet L`, and the group is `L ≃ₐ[K] L`.
-/

namespace Arche.Lessons.First.W7Symmetry.Roots

open Polynomial IntermediateField UniqueFactorizationMonoid W7Embeddings.Normal

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Step 1. `g(σ(a)) = σ(g(a)) = σ(0) = 0`. -/
theorem step1 (σ : L ≃ₐ[K] L) {g : K[X]} {a : L} (h : aeval a g = 0) : aeval (σ a) g = 0 := by
  have : aeval (σ a) g = σ (aeval a g) := by
    rw [aeval_eq_sum_range, aeval_eq_sum_range, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_pow]
  rw [this, h, map_zero]

theorem maps {f : K[X]} (σ : L ≃ₐ[K] L) {a : L} (h : a ∈ f.rootSet L) : σ a ∈ f.rootSet L :=
  mem_rootSet.mpr ⟨(mem_rootSet.mp h).1, step1 σ (mem_rootSet.mp h).2⟩

/-- The action on the roots, as a homomorphism to the permutations of the roots. -/
def action (f : K[X]) : (L ≃ₐ[K] L) →* Equiv.Perm (f.rootSet L) where
  toFun σ :=
    { toFun := fun a => ⟨σ a, maps σ a.2⟩
      invFun := fun a => ⟨σ⁻¹ a, maps σ⁻¹ a.2⟩
      left_inv := fun a => Subtype.ext (σ.symm_apply_apply a)
      right_inv := fun a => Subtype.ext (σ.apply_symm_apply a) }
  map_one' := rfl
  map_mul' _ _ := rfl

theorem action_apply (f : K[X]) (σ : L ≃ₐ[K] L) (a : f.rootSet L) :
    (action f σ a : L) = σ a := rfl

/-- The elements that `σ` fixes form a field that contains `K`. -/
def fixed (σ : L ≃ₐ[K] L) : IntermediateField K L where
  carrier := {x | σ x = x}
  mul_mem' {x y} (hx : σ x = x) (hy : σ y = y) := show σ (x * y) = x * y by rw [map_mul, hx, hy]
  add_mem' {x y} (hx : σ x = x) (hy : σ y = y) := show σ (x + y) = x + y by rw [map_add, hx, hy]
  algebraMap_mem' c := σ.commutes c
  inv_mem' x (hx : σ x = x) := show σ x⁻¹ = x⁻¹ by rw [map_inv₀, hx]

/-- Step 2. If `σ` fixes every root, its fixed field contains `K` and `R`, so it is `L`. -/
theorem step2 {f : K[X]} (hf : IsSplittingField K L f) {σ : L ≃ₐ[K] L}
    (h : ∀ a ∈ f.rootSet L, σ a = a) : σ = 1 := by
  have hle : adjoin K (f.rootSet L) ≤ fixed σ := adjoin_le_iff.mpr h
  rw [(isSplittingField_iff_intermediateField.mp hf).2] at hle
  exact AlgEquiv.ext fun x => hle (mem_top (x := x))

theorem faithful {f : K[X]} (hf : IsSplittingField K L f) :
    Function.Injective (action (L := L) f) :=
  (injective_iff_map_eq_one _).mpr fun _ h => step2 hf fun a ha =>
    congrArg Subtype.val (DFunLike.congr_fun h (⟨a, ha⟩ : f.rootSet L))

/-- Step 3. Two elements of `L` lie in one orbit exactly if they have the same minimal
polynomial. -/
theorem step3 {f : K[X]} (hf : IsSplittingField K L f) (a b : L) :
    (∃ σ : L ≃ₐ[K] L, σ a = b) ↔ minpoly K a = minpoly K b := by
  have : FiniteDimensional K L := IsSplittingField.finiteDimensional L f
  have ha : IsIntegral K a := Algebra.IsIntegral.isIntegral a
  constructor
  · rintro ⟨σ, rfl⟩
    -- `m` is monic and irreducible and has the root `σ(a)`
    exact minpoly.eq_of_irreducible_of_monic (minpoly.irreducible ha)
      (step1 σ (minpoly.aeval K a)) (minpoly.monic ha)
  · intro h
    obtain ⟨ρ, hρ⟩ := send ha (b := b) (by rw [h]; exact minpoly.aeval K b)
    obtain ⟨σ, hσ⟩ := (W7Embeddings.NormalBetween.normal_between (of_splitting hf) K⟮a⟯).2.1 ρ
    exact ⟨σ, (hσ (AdjoinSimple.gen K a)).trans hρ⟩

/-- The orbit of a root is the set of the roots of its minimal polynomial. -/
theorem orbit_eq {f : K[X]} (hf : IsSplittingField K L f) (a : L) :
    (Set.range fun σ : L ≃ₐ[K] L => σ a) = (minpoly K a).rootSet L := by
  have : FiniteDimensional K L := IsSplittingField.finiteDimensional L f
  have ha : IsIntegral K a := Algebra.IsIntegral.isIntegral a
  ext b
  rw [Set.mem_range, step3 hf, mem_rootSet, and_iff_right (minpoly.ne_zero ha)]
  constructor
  · intro h
    rw [h]
    exact minpoly.aeval K b
  · exact fun h => minpoly.eq_of_irreducible_of_monic (minpoly.irreducible ha) h (minpoly.monic ha)

/-- Each irreducible factor of `f` has a root in `L`. -/
theorem factor_root {f : K[X]} (h0 : f ≠ 0) (hf : IsSplittingField K L f) {m : K[X]}
    (hm : Irreducible m) (hd : m ∣ f) : ∃ a ∈ f.rootSet L, aeval a m = 0 := by
  have hs : (m.map (algebraMap K L)).Splits := (IsSplittingField.splits L f).of_dvd
    (Polynomial.map_ne_zero h0) (Polynomial.map_dvd _ hd)
  obtain ⟨a, ha⟩ := hs.exists_eval_eq_zero (by rw [degree_map]; exact hm.degree_pos.ne')
  rw [eval_map_algebraMap] at ha
  exact ⟨a, mem_rootSet.mpr ⟨h0, aeval_eq_zero_of_dvd_aeval_eq_zero hd ha⟩, ha⟩

/-- Part (b), second sentence: the orbits are the root sets of the irreducible factors. -/
theorem orbits {f : K[X]} (h0 : f ≠ 0) (hf : IsSplittingField K L f) :
    (Set.range fun a : f.rootSet L => Set.range fun σ : L ≃ₐ[K] L => σ a) =
      {S | ∃ m : K[X], Irreducible m ∧ m ∣ f ∧ S = m.rootSet L} := by
  have : FiniteDimensional K L := IsSplittingField.finiteDimensional L f
  ext S
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨minpoly K (a : L), minpoly.irreducible (Algebra.IsIntegral.isIntegral _),
      minpoly.dvd _ _ (mem_rootSet.mp a.2).2, orbit_eq hf _⟩
  · rintro ⟨m, hm, hd, rfl⟩
    obtain ⟨a, ha, ham⟩ := factor_root h0 hf hm hd
    refine ⟨⟨a, ha⟩, (orbit_eq hf a).trans ?_⟩
    ext b
    rw [mem_rootSet, mem_rootSet, and_iff_right hm.ne_zero,
      and_iff_right (minpoly.ne_zero (Algebra.IsIntegral.isIntegral a)),
      ← minpoly.eq_of_irreducible hm ham, map_mul, aeval_C, mul_eq_zero]
    simp [hm.ne_zero]

/-- Step 4. If there is only one monic irreducible factor `m`, then `f = c mᵏ`, and `k = 1` because
`f` has no multiple root. -/
theorem step4 {f : K[X]} (hpos : 0 < f.natDegree) (hf : IsSplittingField K L f)
    (hsimple : (f.map (algebraMap K L)).roots.Nodup) :
    (∀ a ∈ f.rootSet L, ∀ b ∈ f.rootSet L, ∃ σ : L ≃ₐ[K] L, σ a = b) ↔ Irreducible f := by
  classical
  have h0 : f ≠ 0 := ne_zero_of_natDegree_gt hpos
  have : FiniteDimensional K L := IsSplittingField.finiteDimensional L f
  constructor
  · intro h
    obtain ⟨g, hg, hgf⟩ := exists_irreducible_of_natDegree_pos hpos
    obtain ⟨a, ha, -⟩ := factor_root h0 hf hg hgf
    have hi := minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := K) a)
    -- every monic irreducible factor is the minimal polynomial `m` of `a`
    have only : ∀ q ∈ normalizedFactors f, q = minpoly K a := by
      intro q hq
      have hqi := irreducible_of_normalized_factor q hq
      have hqm : q.Monic := by
        rw [← normalize_normalized_factor q hq]
        exact monic_normalize hqi.ne_zero
      obtain ⟨b, hb, hbq⟩ := factor_root h0 hf hqi (dvd_of_mem_normalizedFactors hq)
      rw [(step3 hf a b).mp (h a ha b hb)]
      exact minpoly.eq_of_irreducible_of_monic hqi hbq hqm
    -- so `f = c mᵏ`
    obtain ⟨k, hk⟩ : ∃ k, f = C f.leadingCoeff * minpoly K a ^ k := by
      refine ⟨(normalizedFactors f).card, ?_⟩
      have hp := leadingCoeff_mul_prod_normalizedFactors f
      rw [Multiset.eq_replicate_card.mpr only, Multiset.prod_replicate] at hp
      exact hp.symm
    have hc : IsUnit (C f.leadingCoeff) := isUnit_C.mpr (leadingCoeff_ne_zero.mpr h0).isUnit
    have k0 : k ≠ 0 := by
      rintro rfl
      rw [pow_zero, mul_one] at hk
      rw [hk, natDegree_C] at hpos
      exact hpos.false
    have k2 : k < 2 := by
      by_contra hk2
      have hd : (X - C a) ^ 2 ∣ f.map (algebraMap K L) := by
        have h1 : X - C a ∣ (minpoly K a).map (algebraMap K L) :=
          dvd_iff_isRoot.mpr (by rw [IsRoot, eval_map_algebraMap, minpoly.aeval])
        refine (pow_dvd_pow_of_dvd h1 2).trans ?_
        rw [← Polynomial.map_pow]
        refine Polynomial.map_dvd _ ((pow_dvd_pow _ (not_lt.mp hk2)).trans ?_)
        exact ⟨C f.leadingCoeff, hk.trans (mul_comm _ _)⟩
      have hmult := (le_rootMultiplicity_iff (Polynomial.map_ne_zero h0)).mpr hd
      rw [← count_roots] at hmult
      exact absurd (Multiset.nodup_iff_count_le_one.mp hsimple a) (by omega)
    have k1 : k = 1 := by omega
    rw [k1, pow_one] at hk
    rw [hk]
    exact (irreducible_isUnit_mul hc).mpr hi
  · intro hi a ha b hb
    refine (step3 hf a b).mpr ?_
    rw [← minpoly.eq_of_irreducible hi (mem_rootSet.mp ha).2,
      ← minpoly.eq_of_irreducible hi (mem_rootSet.mp hb).2]

/-- `fld.symmetry.roots.proof`. The set of the roots is finite and nonempty.
(a) `G = Aut(L/K)` maps roots to roots; this is a homomorphism from `G` to the permutations of the
roots, only the identity fixes every root, and the homomorphism is injective.
(b) Two roots lie in one orbit exactly if their minimal polynomials agree, and the orbits are the
root sets of the irreducible factors of `f`.
(c) If `f` has no multiple root, `G` is transitive exactly if `f` is irreducible. -/
theorem roots {f : K[X]} (hpos : 0 < f.natDegree) (hf : IsSplittingField K L f) :
    ((f.rootSet L).Finite ∧ (f.rootSet L).Nonempty) ∧
    ((∀ σ : L ≃ₐ[K] L, ∀ a ∈ f.rootSet L, σ a ∈ f.rootSet L) ∧
      (∀ σ : L ≃ₐ[K] L, (∀ a ∈ f.rootSet L, σ a = a) → σ = 1) ∧
      ∃ Φ : (L ≃ₐ[K] L) →* Equiv.Perm (f.rootSet L),
        (∀ σ a, (Φ σ a : L) = σ a) ∧ Function.Injective Φ) ∧
    ((∀ a ∈ f.rootSet L, ∀ b ∈ f.rootSet L,
        (∃ σ : L ≃ₐ[K] L, σ a = b) ↔ minpoly K a = minpoly K b) ∧
      (Set.range fun a : f.rootSet L => Set.range fun σ : L ≃ₐ[K] L => σ a) =
        {S | ∃ m : K[X], Irreducible m ∧ m ∣ f ∧ S = m.rootSet L}) ∧
    ((f.map (algebraMap K L)).roots.Nodup →
      ((∀ a ∈ f.rootSet L, ∀ b ∈ f.rootSet L, ∃ σ : L ≃ₐ[K] L, σ a = b) ↔ Irreducible f)) := by
  have h0 : f ≠ 0 := ne_zero_of_natDegree_gt hpos
  refine ⟨⟨rootSet_finite f L, ?_⟩, ⟨fun σ a => maps σ, fun _ => step2 hf, action f,
    action_apply f, faithful hf⟩, ⟨fun a _ b _ => step3 hf a b, orbits h0 hf⟩, step4 hpos hf⟩
  obtain ⟨g, hg, hgf⟩ := exists_irreducible_of_natDegree_pos hpos
  obtain ⟨a, ha, -⟩ := factor_root h0 hf hg hgf
  exact ⟨a, ha⟩

end Arche.Lessons.First.W7Symmetry.Roots
