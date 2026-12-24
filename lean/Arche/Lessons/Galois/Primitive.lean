/-
Copyright (c) 2020 Thomas Browning, Patrick Lutz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Browning, Patrick Lutz
-/
import Mathlib
-- GCD and cyclic-unit arguments adapted from Mathlib.FieldTheory.PrimitiveElement.
namespace Arche.Lessons.Galois.Primitive
open Module Polynomial IntermediateField
variable (F E : Type*) [Field F] [Field E] [Algebra F E]
theorem cyclicCase [Finite E] : ∃ α : E, F⟮α⟯ = ⊤ := by
  obtain ⟨α, hα⟩ := @IsCyclic.exists_generator Eˣ _ _
  use α
  rw [eq_top_iff]
  rintro x -
  by_cases hx : x = 0
  · rw [hx]
    exact F⟮α.val⟯.zero_mem
  · obtain ⟨n, hn⟩ := Set.mem_range.mp (hα (Units.mk0 x hx))
    rw [show x = α ^ n by norm_cast; rw [hn, Units.val_mk0]]
    exact zpow_mem (mem_adjoin_simple_self F (E := E) ↑α) n

variable {E} [FiniteDimensional F E]
set_option backward.isDefEq.respectTransparency.types false in
lemma goodCoefficients (α β : E) (sep : IsSeparable F β) :
    ∃ bad : Finset F, ∀ c ∉ bad, F⟮α, β⟯ = F⟮α + c • β⟯ := by
  classical
  have hα := IsIntegral.of_finite F α
  have hβ := IsIntegral.of_finite F β
  let f := minpoly F α
  let g := minpoly F β
  let ιFE := algebraMap F E
  let ιEE' := algebraMap E (SplittingField (g.map ιFE))
  let ϕ := ιEE'.comp ιFE
  let sf := (f.map ϕ).roots
  let sg := (g.map ϕ).roots
  let s := (sf.bind fun a => sg.map fun b => -(a - ιEE' α) / (b - ιEE' β)).toFinset
  refine ⟨s.preimage ϕ (fun _ _ _ _ h => ϕ.injective h), ?_⟩
  intro c hc
  simp only [s, sf, sg, Finset.mem_preimage, Multiset.mem_toFinset, Multiset.mem_bind,
    Multiset.mem_map] at hc
  push Not at hc
  let γ := α + c • β
  suffices β_in_Fγ : β ∈ F⟮γ⟯ by
    apply le_antisymm
    · rw [adjoin_le_iff]
      have α_in_Fγ : α ∈ F⟮γ⟯ := by
        rw [← add_sub_cancel_right α (c • β)]
        exact F⟮γ⟯.sub_mem (mem_adjoin_simple_self F γ) (F⟮γ⟯.toSubalgebra.smul_mem β_in_Fγ c)
      rintro x (rfl | rfl) <;> assumption
    · rw [adjoin_simple_le_iff]
      have α_in_Fαβ : α ∈ F⟮α, β⟯ := subset_adjoin F {α, β} (Set.mem_insert α {β})
      have β_in_Fαβ : β ∈ F⟮α, β⟯ := subset_adjoin F {α, β} (Set.mem_insert_of_mem α rfl)
      exact F⟮α, β⟯.add_mem α_in_Fαβ (F⟮α, β⟯.smul_mem β_in_Fαβ)
  classical
  let p := EuclideanDomain.gcd ((f.map (algebraMap F F⟮γ⟯)).comp
    (C (AdjoinSimple.gen F γ) - (C ↑c : F⟮γ⟯[X]) * X)) (g.map (algebraMap F F⟮γ⟯))
  let h := EuclideanDomain.gcd ((f.map ιFE).comp (C γ - C (ιFE c) * X)) (g.map ιFE)
  have map_g_ne_zero : g.map ιFE ≠ 0 := map_ne_zero (minpoly.ne_zero hβ)
  have h_ne_zero : h ≠ 0 :=
    mt EuclideanDomain.gcd_eq_zero_iff.mp (not_and.mpr fun _ => map_g_ne_zero)
  suffices p_linear : p.map (algebraMap F⟮γ⟯ E) = C h.leadingCoeff * (X - C β) by
    have finale : β = algebraMap F⟮γ⟯ E (-p.coeff 0 / p.coeff 1) := by
      simp [map_div₀, map_neg, ← coeff_map, ← coeff_map, p_linear,
        mul_sub, coeff_C, mul_div_cancel_left₀ β (mt leadingCoeff_eq_zero.mp h_ne_zero)]
    rw [finale]
    exact Subtype.mem (-p.coeff 0 / p.coeff 1)
  have h_sep : h.Separable := separable_gcd_right _ (.map sep)
  have h_root : h.eval β = 0 := by
    apply eval_gcd_eq_zero
    · rw [eval_comp, eval_sub, eval_mul, eval_C, eval_C, eval_X, eval_map_algebraMap, ←
        Algebra.smul_def, add_sub_cancel_right, minpoly.aeval]
    · rw [eval_map_algebraMap, minpoly.aeval]
  have h_splits : Splits (h.map ιEE') := by
    rw [← Polynomial.gcd_map]
    exact (SplittingField.splits _).of_dvd (map_ne_zero map_g_ne_zero)
      (EuclideanDomain.gcd_dvd_right _ _)
  have h_roots : ∀ x ∈ (h.map ιEE').roots, x = ιEE' β := by
    intro x hx
    rw [mem_roots_map h_ne_zero] at hx
    specialize hc (ιEE' γ - ιEE' (ιFE c) * x) (by
      have f_root := root_left_of_root_gcd hx
      rw [eval₂_comp, eval₂_sub, eval₂_mul, eval₂_C, eval₂_C, eval₂_X, eval₂_map] at f_root
      exact (mem_roots_map (minpoly.ne_zero hα)).mpr f_root)
    specialize hc x (by
      rw [mem_roots_map (minpoly.ne_zero hβ), ← eval₂_map]
      exact root_right_of_root_gcd hx)
    by_contra a
    apply hc
    apply (div_eq_iff (sub_ne_zero.mpr a)).mpr
    simp only [γ, Algebra.smul_def, map_add, map_mul, ϕ, ιFE, RingHom.comp_apply]
    ring
  rw [← eq_X_sub_C_of_separable_of_root_eq h_sep h_root h_splits h_roots]
  trans EuclideanDomain.gcd (?_ : E[X]) (?_ : E[X])
  · dsimp only [γ]
    convert (gcd_map (algebraMap F⟮γ⟯ E)).symm
  · simp only [map_comp, Polynomial.map_map, ← IsScalarTower.algebraMap_eq, Polynomial.map_sub,
      map_C, AdjoinSimple.algebraMap_gen, Polynomial.map_mul, map_X]
    congr

variable (E)
lemma finiteGenerators (S : Set E) (gen : adjoin F S = ⊤) :
    ∃ t : Finset E, (t : Set E) ⊆ S ∧ adjoin F (t : Set E) = ⊤ := by
  classical
  let b := Module.finBasis F E
  have mem (i) : b i ∈ adjoin F S := by rw [gen]; trivial
  choose t sub ht using fun i => exists_finset_of_mem_adjoin (mem i)
  let T := Finset.univ.biUnion t
  refine ⟨T, ?_, eq_top_iff.mpr ?_⟩
  · intro x hx
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
    exact sub i hi
  · have inc : ⊤ ≤ (adjoin F (T : Set E)).toSubalgebra.toSubmodule := by
      rw [← b.span_eq, Submodule.span_le, Set.range_subset_iff]
      intro i
      exact adjoin.mono F _ _ (show (t i : Set E) ⊆ T from
        fun _ h => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩) (ht i)
    exact fun x _ => inc (show x ∈ (⊤ : Submodule F E) from trivial)

/-- fld.galois.primitive.proof-by-exceptions -/
theorem exceptions (S : Set E) (gen : adjoin F S = ⊤) (sep : ∀ x ∈ S, IsSeparable F x) :
    ∃ α : E, F⟮α⟯ = ⊤ := by
  cases finite_or_infinite F with
  | inl h =>
    have : Finite E := Module.finite_of_finite F
    exact cyclicCase F E
  | inr h =>
    obtain ⟨t,sub,ht⟩ := finiteGenerators F E S gen
    rw [← ht]
    refine induction_on_adjoin_finset (F := F) t (motive := fun M => ∃ a : E, F⟮a⟯ = M)
      ⟨0, adjoin_zero⟩ ?_
    · intro K β hb hK
      obtain ⟨α, hK⟩ := hK
      rw [← hK, adjoin_simple_adjoin_simple]
      obtain ⟨bad, good⟩ := goodCoefficients F α β (sep β (sub hb))
      obtain ⟨c,hc⟩ := Infinite.exists_notMem_finset bad
      exact ⟨_, (good c hc).symm⟩

omit [FiniteDimensional F E] in
lemma avoid [Infinite F] (s : Finset (IntermediateField F E)) (hs : ∀ M ∈ s, M ≠ ⊤) :
    ∃ x : E, ∀ M ∈ s, x ∉ M := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert M s hm ih =>
    obtain ⟨u,hu⟩ := ih (fun N hn => hs N (Finset.mem_insert_of_mem hn))
    by_cases h : u ∈ M
    · obtain ⟨w, hw⟩ : ∃ w : E, w ∉ M := by
        by_contra! hall
        exact hs M (Finset.mem_insert_self ..) (eq_top_iff.mpr fun x _ => hall x)
      by_contra! cover
      have rest (c : F) : ∃ N : ↥s, w + c • u ∈ N.val := by
        obtain ⟨N,hn,hx⟩ := cover (w + c • u)
        rcases Finset.mem_insert.mp hn with rfl | hn
        · exact (hw (by simpa using N.sub_mem hx (show c • u ∈ N from N.smul_mem h))).elim
        exact ⟨⟨N,hn⟩,hx⟩
      choose N hN using rest
      obtain ⟨c,d,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite N
      have hc := hN c
      rw [e] at hc
      have sub : (c-d) • u ∈ (N d).val := by
        simpa [sub_smul] using (N d).val.sub_mem hc (hN d)
      apply hu _ (N d).property
      simpa [inv_smul_smul₀ (sub_ne_zero.mpr ne)] using
        (show (c-d)⁻¹ • ((c-d) • u) ∈ (N d).val from (N d).val.smul_mem sub)
    · exact ⟨u, by simpa using And.intro h hu⟩

/-- fld.galois.primitive.proof-by-intermediate-fields -/
theorem intermediate (S : Set E) (gen : adjoin F S = ⊤) (sep : ∀ x ∈ S, IsSeparable F x) :
    ∃ α : E, F⟮α⟯ = ⊤ := by
  classical
  cases finite_or_infinite F with
  | inl h =>
    have : Finite E := Module.finite_of_finite F
    exact cyclicCase F E
  | inr h =>
    obtain ⟨t,sub,ht⟩ := finiteGenerators F E S gen
    let s := t.image (minpoly F)
    let p := ∏ q ∈ s, q
    have facts (q) (hq : q ∈ s) : q.Monic ∧ Irreducible q ∧ q.Separable := by
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
      exact ⟨minpoly.monic (IsIntegral.of_finite F _),
        minpoly.irreducible (IsIntegral.of_finite F _), sep i (sub hi)⟩
    have ps : p.Separable := by
      refine separable_prod' ?_ (fun q hq => (facts q hq).2.2)
      intro q hq r hr ne
      apply ((facts q hq).2.1.isCoprime_or_dvd r).resolve_right
      intro d
      exact ne (eq_of_monic_of_associated (facts q hq).1 (facts r hr).1
        ((facts q hq).2.1.associated_of_dvd (facts r hr).2.1 d))
    let C := adjoin F (p.rootSet (AlgebraicClosure E))
    have : p.IsSplittingField F C :=
      adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
    have : IsGalois F C := IsGalois.of_separable_splitting_field ps
    let f := IsScalarTower.toAlgHom F E (AlgebraicClosure E)
    have inc : ⊤ ≤ C.comap f := by
      rw [← ht, adjoin_le_iff]
      intro j hj
      change f j ∈ C
      apply subset_adjoin
      rw [mem_rootSet]
      refine ⟨Finset.prod_ne_zero_iff.mpr fun q hq => (facts q hq).1.ne_zero, ?_⟩
      unfold p
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_image_of_mem _ hj)
        (minpoly.aeval_algHom F f j)
    let i : E →ₐ[F] C := f.codRestrict _ fun x => inc (show x ∈ (⊤ : IntermediateField F E) from trivial)
    have : Finite (IntermediateField F C) :=
      Finite.of_injective _ IsGalois.intermediateFieldEquivSubgroup.injective
    have : Finite (IntermediateField F E) := Finite.of_injective _ (map_injective i)
    have := Fintype.ofFinite (IntermediateField F E)
    obtain ⟨x,hx⟩ := avoid F E (Finset.univ.erase ⊤) (fun _ h => (Finset.mem_erase.mp h).1)
    exact ⟨x, Classical.byContradiction fun ne => hx _ (Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩)
      (mem_adjoin_simple_self F x)⟩
end Arche.Lessons.Galois.Primitive
