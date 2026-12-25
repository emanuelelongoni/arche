import Arche.Lessons.First.W7Embeddings.Count

/-!
# Separable elements form a field, and separability in towers

Certifies `fld.embeddings.separable-tower.proof`.
-/

namespace Arche.Lessons.First.W7Embeddings.SeparableTower

open Polynomial IntermediateField Module SharedCount

section One
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Whether an element is separable does not depend on the field in which it is considered. -/
theorem sep_coe {M : Type*} [Field M] [Algebra K M] [Algebra M L] [IsScalarTower K M L] {x : M} :
    SepElt K (algebraMap M L x) ↔ SepElt K x := by
  rw [sepElt_iff, sepElt_iff, minpoly.algebraMap_eq (algebraMap M L).injective,
    isAlgebraic_algebraMap_iff (algebraMap M L).injective]

/-- Step 1. An element of `K` has the minimal polynomial `X - c`. -/
theorem sep_base (c : K) : SepElt K (algebraMap K L c) := by
  refine sepElt_iff.mpr ⟨isAlgebraic_algebraMap c, ?_⟩
  rw [minpoly.eq_X_sub_C]
  exact separable_X_sub_C

/-- Step 1. All elements of `K(a, b)` are separable, by `fld.embeddings.count`. -/
theorem sep_pair {a b : L} (ha : SepElt K a) (hb : SepElt K b) {x : L}
    (hx : x ∈ adjoin K {a, b}) : SepElt K x := by
  let a' : adjoin K {a, b} := ⟨a, subset_adjoin K _ (by simp)⟩
  let b' : adjoin K {a, b} := ⟨b, subset_adjoin K _ (by simp)⟩
  have gen : adjoin K (Set.range ![a', b']) = ⊤ :=
    adjoin_top _ (by simp [a', b', Matrix.range_cons, Set.pair_comm])
  have h := Count.step4 ![a', b'] gen
    (Fin.forall_fin_two.mpr ⟨(sep_coe (L := L) (x := a')).mp ha, (sep_coe (L := L) (x := b')).mp hb⟩)
  exact (sep_coe (L := L)).mpr (h ⟨x, hx⟩)

/-- Step 1. The separable elements form a field that contains `K`. -/
def sepField (K L : Type*) [Field K] [Field L] [Algebra K L] : IntermediateField K L where
  carrier := {x | SepElt K x}
  algebraMap_mem' := sep_base
  add_mem' ha hb := sep_pair ha hb (add_mem (subset_adjoin K _ (by simp))
    (subset_adjoin K _ (by simp)))
  mul_mem' ha hb := sep_pair ha hb (mul_mem (subset_adjoin K _ (by simp))
    (subset_adjoin K _ (by simp)))
  inv_mem' a ha := sep_pair ha ha (inv_mem (subset_adjoin K _ (by simp)))

end One

section Tower
variable {K M L : Type*} [Field K] [Field M] [Field L] [Algebra K M] [Algebra M L] [Algebra K L]
  [IsScalarTower K M L]

/-- Step 2. The minimal polynomial over `M` divides the one over `K`. -/
theorem step2 (h : SepExt K L) : SepExt K M ∧ SepExt M L := by
  refine ⟨fun x => sep_coe.mp (h (algebraMap M L x)), fun a => ?_⟩
  obtain ⟨h1, h2⟩ := sepElt_iff.mp (h a)
  exact sepElt_iff.mpr ⟨h1.tower_top M,
    ((separable_map (algebraMap K M)).mpr h2).of_dvd (minpoly.dvd_map_of_isScalarTower K M a)⟩

/-- Step 3. A polynomial `q` over a middle field `E` that is carried to the minimal polynomial over
`M` is the minimal polynomial over `E`. -/
theorem minpoly_down {E : Type*} [Field E] [Algebra E M] [Algebra E L] [IsScalarTower E M L]
    {a : L} (ha : IsIntegral M a) {q : E[X]} (hq : q.map (algebraMap E M) = minpoly M a) :
    IsIntegral E a ∧ q = minpoly E a := by
  have hm : q.Monic := monic_of_injective (algebraMap E M).injective (hq ▸ minpoly.monic ha)
  have h0 : aeval a q = 0 := by rw [← aeval_map_algebraMap M, hq, minpoly.aeval]
  refine ⟨⟨q, hm, h0⟩, minpoly.unique E a hm h0 fun f hf hfa => ?_⟩
  have := minpoly.min M a (hf.map (algebraMap E M)) (by rwa [aeval_map_algebraMap])
  rwa [← hq, degree_map, degree_map] at this

/-- Step 3. The count for `K' = K(c_0, …, c_{n-1})` and `K'(a)`. -/
theorem step3 (hM : SepExt K M) (hL : SepExt M L) : SepExt K L := by
  classical
  intro a
  obtain ⟨ha, hsep⟩ := sepElt_iff.mp (hL a)
  -- the field of the coefficients
  let S : Finset M := (minpoly M a).coeffs
  let E : IntermediateField K M := adjoin K (S : Set M)
  have fin : FiniteDimensional K E := finiteDimensional_adjoin fun x _ => (hM x).1.isIntegral
  obtain ⟨q, hq⟩ : ∃ q : E[X], q.map (algebraMap E M) = minpoly M a := by
    rw [← mem_lifts, lifts_iff_coeff_lifts]
    intro n
    by_cases hn : (minpoly M a).coeff n = 0
    · exact ⟨0, by rw [hn, map_zero]⟩
    · exact ⟨⟨_, subset_adjoin K _ (coeff_mem_coeffs hn)⟩, rfl⟩
  obtain ⟨hE, rfl⟩ := minpoly_down ha.isIntegral hq
  have hqsep : (minpoly E a).Separable := (separable_map (algebraMap E M)).mp (hq ▸ hsep)
  have fin2 : FiniteDimensional E E⟮a⟯ := adjoin.finiteDimensional hE
  have fin3 : FiniteDimensional K E⟮a⟯ := FiniteDimensional.trans K E E⟮a⟯
  have haK : IsIntegral K a := isIntegral_trans (R := K) (A := E) a hE
  -- the field `Ω`
  let f : K[X] := minpoly K a * ∏ c ∈ S, minpoly K c
  have hf : f ≠ 0 := mul_ne_zero (minpoly.ne_zero haK)
    (Finset.prod_ne_zero_iff.mpr fun c _ => minpoly.ne_zero (hM c).1.isIntegral)
  let σ := algebraMap K f.SplittingField
  have split {g : K[X]} (hg : g ∣ f) : (g.map σ).Splits :=
    (SplittingField.splits f).of_dvd (map_ne_zero hf) (Polynomial.map_dvd _ hg)
  -- `[K' : K]` extensions `τ` to `K'`
  obtain ⟨hfin, hcard⟩ := Count.chain_eq σ S (fun c _ => hM c) fun c hc =>
    split ((Finset.dvd_prod_of_mem _ hc).mul_left _)
  -- each has `n` extensions to `K'(a)`
  have each (τ : Ext σ E) : Nat.card (Ext τ.1 E⟮a⟯) = finrank E E⟮a⟯ := by
    have hdvd : (minpoly E a).map τ.1 ∣ (minpoly K a).map σ := by
      have := Polynomial.map_dvd τ.1 (minpoly.dvd_map_of_isScalarTower K E a)
      rwa [Polynomial.map_map, τ.2] at this
    have hs := (split (dvd_mul_right _ _)).of_dvd (map_ne_zero (minpoly.ne_zero haK)) hdvd
    exact Count.one_eq τ.1 hE hs ((nodup_roots_iff_of_splits
      (map_ne_zero (minpoly.ne_zero hE)) hs).mpr ((separable_map τ.1).mpr hqsep))
  -- in all `[K'(a) : K]`
  have total : Nat.card (Ext σ E⟮a⟯) = finrank K E⟮a⟯ := by
    rw [Count.card_eq (M := E) σ hfin fun τ => ⟨(Count.one_le τ.1 hE).1, each τ⟩, hcard,
      Count.degrees]
  have key := Count.step2 σ total (AdjoinSimple.gen E a)
  have : IsScalarTower K E⟮a⟯ L :=
    IsScalarTower.of_algebraMap_eq fun x => by
      rw [IsScalarTower.algebraMap_apply K E E⟮a⟯, ← IsScalarTower.algebraMap_apply E E⟮a⟯ L,
        IsScalarTower.algebraMap_apply E M L, ← IsScalarTower.algebraMap_apply K E M,
        ← IsScalarTower.algebraMap_apply K M L]
  exact (sep_coe (M := E⟮a⟯) (L := L)).mpr key

end Tower

/-- `fld.embeddings.separable-tower.proof`. Part (a), and part (b) for fields `K ⊆ M ⊆ L`. -/
theorem separable_tower :
    (∀ (K L : Type*) [Field K] [Field L] [Algebra K L],
      ∃ S : IntermediateField K L, ∀ x : L, x ∈ S ↔ SepElt K x) ∧
    ∀ (K M L : Type*) [Field K] [Field M] [Field L] [Algebra K M] [Algebra M L] [Algebra K L]
      [IsScalarTower K M L], SepExt K L ↔ SepExt K M ∧ SepExt M L :=
  ⟨fun K L _ _ _ => ⟨sepField K L, fun _ => Iff.rfl⟩,
    fun _ _ _ _ _ _ _ _ _ _ => ⟨step2, fun h => step3 h.1 h.2⟩⟩

end Arche.Lessons.First.W7Embeddings.SeparableTower
