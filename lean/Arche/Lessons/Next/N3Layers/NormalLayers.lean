import Arche.Lessons.Next.N3Layers.TwoLayers
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Tactic

/-!
# In a normal extension the layers can be exchanged

`P = fixedField ⊤` is the field of the elements that every automorphism of `L` over `K` fixes, and
`S = separableClosure K L`.
-/

namespace Arche.Lessons.Next.N3Layers.NormalLayers

open Polynomial IntermediateField Module

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

/-- The field of the elements that `Aut(L/K)` fixes. -/
abbrev Fix : IntermediateField K L := fixedField (⊤ : Subgroup (L ≃ₐ[K] L))

variable {K L}

theorem mem_fix {a : L} : a ∈ Fix K L ↔ ∀ σ : L ≃ₐ[K] L, σ a = a := by
  simp [Fix, mem_fixedField_iff]

/-- Step 1, first half. If `a^q = b ∈ K` then `(σ(a) - a)^q = 0`. -/
theorem fixed_of_pow (p : ℕ) [Fact p.Prime] [CharP K p] {a : L} {k : ℕ}
    (h : a ^ p ^ k ∈ (⊥ : IntermediateField K L)) : a ∈ Fix K L := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  obtain ⟨b, hb⟩ := mem_bot.mp h
  refine mem_fix.mpr fun σ => ?_
  have e : (σ a - a) ^ p ^ k = 0 := by
    rw [sub_pow_char_pow, ← map_pow, ← hb, σ.commutes, sub_self]
  exact sub_eq_zero.mp (pow_eq_zero_iff (pow_ne_zero k (Fact.out : p.Prime).ne_zero) |>.mp e)

variable [Normal K L]

/-- Step 1. Every root of the minimal polynomial of `a` is some `σ(a)`. So a fixed `a` is the only
root. -/
theorem only_root {a : L} (ha : a ∈ Fix K L) {b : L} (hb : aeval b (minpoly K a) = 0) : b = a := by
  have e : minpoly K a = minpoly K b := minpoly.eq_of_irreducible_of_monic
    (minpoly.irreducible (Normal.isIntegral inferInstance a)) hb
    (minpoly.monic (Normal.isIntegral inferInstance a))
  obtain ⟨σ, hσ⟩ := Normal.minpoly_eq_iff_mem_orbit L |>.mp e.symm
  exact hσ.symm.trans (mem_fix.mp ha σ)

/-- Steps 1 and 3. A fixed and separable element is the only root of a polynomial with simple
roots that splits, so this polynomial has degree 1. -/
theorem base_of_fixed_separable {a : L} (ha : a ∈ Fix K L) (hs : IsSeparable K a) :
    a ∈ (⊥ : IntermediateField K L) := by
  have int : IsIntegral K a := Normal.isIntegral inferInstance a
  have card := card_rootSet_eq_natDegree hs (Normal.splits (F := K) inferInstance a)
  have le : Fintype.card ((minpoly K a).rootSet L) ≤ 1 := Fintype.card_le_one_iff.mpr
    fun x y => Subtype.ext ((only_root ha (mem_rootSet.mp x.2).2).trans
      (only_root ha (mem_rootSet.mp y.2).2).symm)
  have one : (minpoly K a).natDegree = 1 := le_antisymm (card ▸ le) (minpoly.natDegree_pos int)
  exact mem_bot.mpr (minpoly.natDegree_eq_one_iff.mp one)

variable [FiniteDimensional K L]

/-- Step 1, second half. -/
theorem pow_of_fixed (p : ℕ) [Fact p.Prime] [CharP K p] {a : L} (ha : a ∈ Fix K L) :
    ∃ k : ℕ, a ^ p ^ k ∈ (⊥ : IntermediateField K L) := by
  obtain ⟨k, hk⟩ := TwoLayers.step1 (K := K) p a
  exact ⟨k, base_of_fixed_separable (pow_mem ha _) (mem_separableClosure_iff.mp hk)⟩

omit [Normal K L] in
/-- Step 2. `[L : P] = |G|` and `Aut(L/P) = G`, by Artin's theorem. So `P` consists of the
elements that `Aut(L/P)` fixes, and `L/P` is Galois. -/
theorem step2 : finrank (Fix K L) L = Nat.card (L ≃ₐ[K] L) ∧
    Function.Bijective (fun τ : L ≃ₐ[Fix K L] L => τ.restrictScalars K) ∧
    (∀ x : L, (∀ τ : L ≃ₐ[Fix K L] L, τ x = x) ↔ x ∈ Fix K L) ∧ IsGalois (Fix K L) L := by
  have card : finrank (Fix K L) L = Nat.card (L ≃ₐ[K] L) := by
    rw [finrank_fixedField_eq_card, Nat.card_congr Subgroup.topEquiv.toEquiv]
  have bij : Function.Bijective (fun τ : L ≃ₐ[Fix K L] L => τ.restrictScalars K) := by
    refine ⟨AlgEquiv.restrictScalars_injective K, fun σ => ?_⟩
    exact ⟨AlgEquiv.ofCommutes σ.toRingEquiv fun x => mem_fix.mp x.2 σ, rfl⟩
  have fix (x : L) : (∀ τ : L ≃ₐ[Fix K L] L, τ x = x) ↔ x ∈ Fix K L := by
    refine ⟨fun h => mem_fix.mpr fun σ => ?_, fun h τ => τ.commutes ⟨x, h⟩⟩
    obtain ⟨τ, rfl⟩ := bij.2 σ
    exact h τ
  refine ⟨card, bij, fix, IsGalois.of_fixedField_eq_bot _ _ (eq_bot_iff.mpr fun x hx => ?_)⟩
  exact mem_bot.mpr ⟨⟨x, (fix x).mp fun τ => mem_fixedField_iff _ _ |>.mp hx τ trivial⟩, rfl⟩

omit [Normal K L] in
/-- Step 3. With `E = S ⊔ P` the minimal polynomial of `a` over `E` divides `(X - a)^q` and has
only simple roots, so it is `X - a`. -/
theorem step3 (p : ℕ) [Fact p.Prime] [CharP K p] : separableClosure K L ⊔ Fix K L = ⊤ := by
  let E := separableClosure K L ⊔ Fix K L
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  refine eq_top_iff.mpr fun a _ => show a ∈ E from ?_
  have : IsGalois (Fix K L) L := step2.2.2.2
  let : Algebra (Fix K L) E := (inclusion (le_sup_right : Fix K L ≤ E)).toRingHom.toAlgebra
  have : IsScalarTower (Fix K L) E L := .of_algebraMap_eq fun _ => rfl
  have sep : IsSeparable E a :=
    (Algebra.IsSeparable.isSeparable (Fix K L) a).tower_top E
  obtain ⟨k, hk⟩ := TwoLayers.step1 (K := K) p a
  have hk : a ^ p ^ k ∈ E := (le_sup_left : separableClosure K L ≤ E) hk
  have int : IsIntegral E a := .of_finite E a
  have dvd : (minpoly E a).map (algebraMap E L) ∣ (X - C a) ^ p ^ k := by
    have : minpoly E a ∣ X ^ p ^ k - C (⟨a ^ p ^ k, hk⟩ : E) := minpoly.dvd E a (by
      simp [IntermediateField.algebraMap_apply])
    have := Polynomial.map_dvd (algebraMap E L) this
    rwa [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, IntermediateField.algebraMap_apply,
      C_pow, ← sub_pow_char_pow] at this
  obtain ⟨j, -, e⟩ := (dvd_prime_pow (prime_X_sub_C a) _).mp dvd
  have e : (minpoly E a).map (algebraMap E L) = (X - C a) ^ j :=
    eq_of_monic_of_associated ((minpoly.monic int).map _) ((monic_X_sub_C a).pow j) e
  have deg : (minpoly E a).natDegree = j := by
    rw [← natDegree_map (algebraMap E L), e, natDegree_pow, natDegree_X_sub_C, mul_one]
  have hj : j ≠ 0 := deg ▸ (minpoly.natDegree_pos int).ne'
  have sep' : ((X - C a) ^ j).Separable := e ▸ Polynomial.Separable.map sep
  have one : j = 1 := (sep'.of_pow (irreducible_X_sub_C a).not_isUnit hj).2
  obtain ⟨x, hx⟩ := minpoly.natDegree_eq_one_iff.mp (deg.trans one)
  exact hx ▸ x.2

/-- `fld.layers.normal-layers.proof`. Let `L/K` be finite and normal of characteristic `p`, let
`P` be the fixed field of `G = Aut(L/K)`, and let `S` be the field of the separable elements.
(a) `a ∈ P` exactly if some `a^(p^k)` lies in `K`.
(b) `L/P` is Galois, and its group is `G`.
(c) `S ∩ P = K`, and `S` and `P` generate `L`.
(d) `[S : K] = [L : P] = |G|`. -/
theorem normalLayers (K L : Type*) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [Normal K L] (p : ℕ) [Fact p.Prime] [CharP K p] :
    ((∀ x : L, x ∈ Fix K L ↔ ∀ σ : L ≃ₐ[K] L, σ x = x) ∧
      ∀ x : L, x ∈ separableClosure K L ↔ IsSeparable K x) ∧
    (∀ a : L, a ∈ Fix K L ↔ ∃ k : ℕ, a ^ p ^ k ∈ (⊥ : IntermediateField K L)) ∧
    (IsGalois (Fix K L) L ∧
      (∀ x : L, (∀ τ : L ≃ₐ[Fix K L] L, τ x = x) ↔ x ∈ Fix K L) ∧
      Function.Bijective (fun τ : L ≃ₐ[Fix K L] L => τ.restrictScalars K)) ∧
    (separableClosure K L ⊓ Fix K L = ⊥ ∧ separableClosure K L ⊔ Fix K L = ⊤) ∧
    finrank K (separableClosure K L) = finrank (Fix K L) L ∧
    finrank (Fix K L) L = Nat.card (L ≃ₐ[K] L) := by
  obtain ⟨card, bij, fix, gal⟩ := step2 (K := K) (L := L)
  refine ⟨⟨fun _ => mem_fix, fun _ => mem_separableClosure_iff⟩,
    fun a => ⟨pow_of_fixed p, fun ⟨_, h⟩ => fixed_of_pow p h⟩, ⟨gal, fix, bij⟩,
    ⟨eq_bot_iff.mpr fun a ha => base_of_fixed_separable ha.2 (mem_separableClosure_iff.mp ha.1),
      step3 p⟩, ?_, card⟩
  -- Step 4. The embeddings of `L` into `L` over `K` are the elements of `G`.
  have := ((TwoLayers.twoLayers K L p).2.2.1 L Set.univ (adjoin_univ K L)
    fun a _ => Normal.splits inferInstance a).2
  rw [card, ← this, Nat.card_congr (algEquivEquivAlgHom K L).toEquiv]

end Arche.Lessons.Next.N3Layers.NormalLayers
