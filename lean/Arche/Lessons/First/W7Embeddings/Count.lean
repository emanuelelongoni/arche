import Arche.Lessons.First.W7Embeddings.SharedCount

/-!
# The number of embeddings of a finite extension

Certifies `fld.embeddings.count.proof`.
-/

namespace Arche.Lessons.First.W7Embeddings.Count

open Polynomial IntermediateField Module SharedCount

universe u

section Tower
variable {K M N Ω : Type*} [Field K] [Field M] [Field N] [Field Ω]
  [Algebra K M] [Algebra K N] [Algebra M N] [IsScalarTower K M N]

/-- Every embedding of `N` that extends `σ` is an extension of its restriction to `M`. -/
def restrict (σ : K →+* Ω) : Ext σ N ≃ Σ τ : Ext σ M, Ext τ.1 N where
  toFun ρ := ⟨⟨ρ.1.comp (algebraMap M N), by
    rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq, ρ.2]⟩, ⟨ρ.1, rfl⟩⟩
  invFun ρ := ⟨ρ.2.1, by
    rw [IsScalarTower.algebraMap_eq K M N, ← RingHom.comp_assoc, ρ.2.2, ρ.1.2]⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨τ, ρ, h⟩
    have hρ : (ρ.comp (algebraMap M N)).comp (algebraMap K M) = σ := by rw [h, τ.2]
    have key (t : Ext σ M) (e : ⟨ρ.comp (algebraMap M N), hρ⟩ = t)
        (h : ρ.comp (algebraMap M N) = t.1) :
        (⟨⟨ρ.comp (algebraMap M N), hρ⟩, ⟨ρ, rfl⟩⟩ : Σ τ : Ext σ M, Ext τ.1 N) = ⟨t, ⟨ρ, h⟩⟩ := by
      subst e
      rfl
    exact key τ (Subtype.ext h) h

/-- At most `d` extensions of each embedding of `M`. -/
theorem card_le (σ : K →+* Ω) (hM : Finite (Ext σ M)) {d : ℕ}
    (h : ∀ τ : Ext σ M, Finite (Ext τ.1 N) ∧ Nat.card (Ext τ.1 N) ≤ d) :
    Finite (Ext σ N) ∧ Nat.card (Ext σ N) ≤ Nat.card (Ext σ M) * d := by
  have (τ : Ext σ M) : Finite (Ext τ.1 N) := (h τ).1
  have := Fintype.ofFinite (Ext σ M)
  refine ⟨Finite.of_equiv _ (restrict (M := M) (N := N) σ).symm, ?_⟩
  rw [Nat.card_congr (restrict (M := M) (N := N) σ), Nat.card_sigma, Nat.card_eq_fintype_card,
    Fintype.card, ← smul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun τ _ => (h τ).2

/-- Exactly `d` extensions of each embedding of `M`. -/
theorem card_eq (σ : K →+* Ω) (hM : Finite (Ext σ M)) {d : ℕ}
    (h : ∀ τ : Ext σ M, Finite (Ext τ.1 N) ∧ Nat.card (Ext τ.1 N) = d) :
    Nat.card (Ext σ N) = Nat.card (Ext σ M) * d := by
  have (τ : Ext σ M) : Finite (Ext τ.1 N) := (h τ).1
  have := Fintype.ofFinite (Ext σ M)
  rw [Nat.card_congr (restrict (M := M) (N := N) σ), Nat.card_sigma, Nat.card_eq_fintype_card,
    Fintype.card, ← smul_eq_mul]
  exact Finset.sum_eq_card_nsmul fun τ _ => (h τ).2

/-- The degrees multiply, `fld.extensions.product-basis`. -/
theorem degrees : finrank K M * finrank M N = finrank K N := finrank_mul_finrank K M N

end Tower

section Steps
variable {K L Ω : Type*} [Field K] [Field L] [Field Ω] [Algebra K L]

/-- One element: at most `[K(a) : K]` extensions. -/
theorem one_le (σ : K →+* Ω) {a : L} (ha : IsIntegral K a) :
    Finite (Ext σ K⟮a⟯) ∧ Nat.card (Ext σ K⟮a⟯) ≤ finrank K K⟮a⟯ := by
  classical
  obtain ⟨h1, h2⟩ := card_oneRoot σ ha
  refine ⟨h1, ?_⟩
  rw [h2, adjoin.finrank ha, ← natDegree_map (p := minpoly K a) σ]
  exact (Multiset.toFinset_card_le _).trans (card_roots' _)

/-- One element: exactly `[K(a) : K]` extensions if `m^σ` is a product of different factors of
degree 1. -/
theorem one_eq (σ : K →+* Ω) {a : L} (ha : IsIntegral K a)
    (hs : ((minpoly K a).map σ).Splits) (hd : ((minpoly K a).map σ).roots.Nodup) :
    Nat.card (Ext σ K⟮a⟯) = finrank K K⟮a⟯ := by
  classical
  rw [(card_oneRoot σ ha).2, adjoin.finrank ha, ← natDegree_map (p := minpoly K a) σ,
    Multiset.toFinset_card_of_nodup hd, hs.natDegree_eq_card_roots]

/-- `K` itself has the one extension `σ`. -/
theorem card_bot (σ : K →+* Ω) :
    Finite (Ext σ (⊥ : IntermediateField K L)) ∧
      Nat.card (Ext σ (⊥ : IntermediateField K L)) = 1 := by
  have : Unique (Ext σ (⊥ : IntermediateField K L)) :=
    { default := Ext.congr σ (botEquiv K L).symm ⟨σ, RingHom.ext fun _ => rfl⟩
      uniq := fun τ => (Ext.congr σ (botEquiv K L)).injective (Subtype.ext (RingHom.ext fun c =>
        ((Ext.congr σ (botEquiv K L) τ).apply c).trans
          ((Ext.congr σ (botEquiv K L) _).apply c).symm)) }
  exact ⟨inferInstance, Nat.card_unique⟩

/-- Step 1, along `K_i = K_{i-1}(a_i)`. -/
theorem chain_le (σ : K →+* Ω) (S : Finset L) (hS : ∀ x ∈ S, IsIntegral K x) :
    Finite (Ext σ (adjoin K (S : Set L))) ∧
      Nat.card (Ext σ (adjoin K (S : Set L))) ≤ finrank K (adjoin K (S : Set L)) := by
  refine induction_on_adjoin_finset S (motive := fun E => Finite (Ext σ E) ∧
    Nat.card (Ext σ E) ≤ finrank K E) ?_ fun E x hx ih => ?_
  · exact ⟨(card_bot σ).1, by rw [(card_bot σ).2, IntermediateField.finrank_bot]⟩
  · have h := card_le (N := E⟮x⟯) σ ih.1 fun τ => one_le τ.1 (hS x hx).tower_top
    refine ⟨h.1, h.2.trans ?_⟩
    change _ ≤ finrank K E⟮x⟯
    rw [← degrees (K := K) (M := E) (N := E⟮x⟯)]
    exact Nat.mul_le_mul_right _ ih.2

/-- Step 1. `N ≤ [L : K]`. -/
theorem step1 [FiniteDimensional K L] (σ : K →+* Ω) :
    Finite (Ext σ L) ∧ Nat.card (Ext σ L) ≤ finrank K L := by
  obtain ⟨S, hS⟩ := (IntermediateField.fg_of_noetherian (⊤ : IntermediateField K L))
  have h := chain_le σ S fun x _ => Algebra.IsIntegral.isIntegral x
  rw [hS] at h
  have e := Ext.congr σ (topEquiv (F := K) (E := L))
  exact ⟨have := h.1; Finite.of_equiv _ e, by
    rw [← Nat.card_congr e, ← finrank_top' (F := K) (E := L)]; exact h.2⟩

/-- Step 2, the count: if `N = [L : K]`, then `K(a)` has at least `[K(a) : K]` embeddings. -/
theorem step2_count [FiniteDimensional K L] (σ : K →+* Ω)
    (h : Nat.card (Ext σ L) = finrank K L) (a : L) :
    finrank K K⟮a⟯ ≤ Nat.card (Ext σ K⟮a⟯) := by
  have ha : IsIntegral K a := Algebra.IsIntegral.isIntegral a
  have h1 := (card_le (N := L) σ (one_le σ ha).1 fun τ => step1 τ.1).2
  rw [h, ← finrank_mul_finrank K K⟮a⟯ L] at h1
  exact Nat.le_of_mul_le_mul_right h1 finrank_pos

/-- Step 2. So `m^σ` is a product of different factors of degree 1, and `a` is separable. -/
theorem step2 [FiniteDimensional K L] (σ : K →+* Ω)
    (h : Nat.card (Ext σ L) = finrank K L) : SepExt K L := by
  classical
  intro a
  have ha : IsIntegral K a := Algebra.IsIntegral.isIntegral a
  have h1 := step2_count σ h a
  rw [(card_oneRoot σ ha).2, adjoin.finrank ha, ← natDegree_map (p := minpoly K a) σ] at h1
  have h2 := Multiset.toFinset_card_le ((minpoly K a).map σ).roots
  have h3 := card_roots' ((minpoly K a).map σ)
  have hs : ((minpoly K a).map σ).Splits := splits_iff_card_roots.mpr (by omega)
  have hd : ((minpoly K a).map σ).roots.Nodup :=
    Multiset.toFinset_card_eq_card_iff_nodup.mp (by omega)
  refine sepElt_iff.mpr ⟨ha.isAlgebraic, ?_⟩
  exact (separable_map σ).mp
    ((nodup_roots_iff_of_splits (map_ne_zero (minpoly.ne_zero ha)) hs).mp hd)

/-- Step 3 for one `i`: an embedding `τ` of `E = K_{i-1}` that extends `σ` has exactly
`[E(x) : E]` extensions to `E(x)`, because `q^τ` divides `m^τ = m^σ`. -/
theorem step3_one (σ : K →+* Ω) (E : IntermediateField K L) {x : L} (hx : SepElt K x)
    (hs : ((minpoly K x).map σ).Splits) (τ : Ext σ E) :
    Nat.card (Ext τ.1 E⟮x⟯) = finrank E E⟮x⟯ := by
  obtain ⟨hx1, hx2⟩ := sepElt_iff.mp hx
  have hdvd : (minpoly E x).map τ.1 ∣ (minpoly K x).map σ := by
    have := Polynomial.map_dvd τ.1 (minpoly.dvd_map_of_isScalarTower K E x)
    rwa [Polynomial.map_map, τ.2] at this
  have h0 : (minpoly K x).map σ ≠ 0 := map_ne_zero (minpoly.ne_zero hx1.isIntegral)
  have hd : ((minpoly K x).map σ).roots.Nodup :=
    (nodup_roots_iff_of_splits h0 hs).mpr ((separable_map σ).mpr hx2)
  exact one_eq τ.1 hx1.isIntegral.tower_top (hs.of_dvd h0 hdvd)
    (Multiset.nodup_of_le (roots.le_of_dvd h0 hdvd) hd)

/-- Step 3, multiplied along the chain. -/
theorem chain_eq (σ : K →+* Ω) (S : Finset L) (hS : ∀ x ∈ S, SepElt K x)
    (hs : ∀ x ∈ S, ((minpoly K x).map σ).Splits) :
    Finite (Ext σ (adjoin K (S : Set L))) ∧
      Nat.card (Ext σ (adjoin K (S : Set L))) = finrank K (adjoin K (S : Set L)) := by
  refine induction_on_adjoin_finset S (motive := fun E => Finite (Ext σ E) ∧
    Nat.card (Ext σ E) = finrank K E) ?_ fun E x hx ih => ?_
  · exact ⟨(card_bot σ).1, by rw [(card_bot σ).2, IntermediateField.finrank_bot]⟩
  · have hi (τ : Ext σ E) := one_le τ.1 ((hS x hx).1.isIntegral.tower_top (A := E))
    refine ⟨(card_le (N := E⟮x⟯) σ ih.1 hi).1, ?_⟩
    have h := card_eq (N := E⟮x⟯) σ ih.1 fun τ =>
      ⟨(hi τ).1, step3_one σ E (hS x hx) (hs x hx) τ⟩
    change Nat.card (Ext σ E⟮x⟯) = finrank K E⟮x⟯
    rw [h, ih.2, degrees]

/-- Step 3. If separable elements `a_i` generate `L` and the `m_i^σ` split, then `N = [L : K]`. -/
theorem step3 (σ : K →+* Ω) {r : ℕ} (a : Fin r → L) (ha : adjoin K (Set.range a) = ⊤)
    (hs : ∀ i, ((minpoly K (a i)).map σ).Splits) (hsep : ∀ i, SepElt K (a i)) :
    Nat.card (Ext σ L) = finrank K L := by
  classical
  have h := (chain_eq σ (Finset.univ.image a) (by simpa using hsep) (by simpa using hs)).2
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, ha, finrank_top'] at h
  rw [← h, Nat.card_congr (Ext.congr σ (topEquiv (F := K) (E := L)))]

/-- Step 4. If separable elements generate `L`, then `L/K` is separable: take for `Ω` a splitting
field of `m_1 ⋯ m_r`. -/
theorem step4 {r : ℕ} (a : Fin r → L) (ha : adjoin K (Set.range a) = ⊤)
    (hsep : ∀ i, SepElt K (a i)) : SepExt K L := by
  have hfin : FiniteDimensional K L := by
    have := finiteDimensional_adjoin (K := K) (S := Set.range a) (by
      rintro _ ⟨i, rfl⟩
      exact (hsep i).1.isIntegral)
    rw [ha] at this
    exact Module.Finite.equiv (topEquiv (F := K) (E := L)).toLinearEquiv
  let f : K[X] := ∏ i, minpoly K (a i)
  have hf : f ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => minpoly.ne_zero (hsep i).1.isIntegral
  refine step2 (algebraMap K f.SplittingField) (step3 _ a ha (fun i => ?_) hsep)
  exact (SplittingField.splits f).of_dvd (map_ne_zero hf)
    (Polynomial.map_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))

/-- A finite extension is generated by finitely many elements. -/
theorem generators [FiniteDimensional K L] :
    ∃ (r : ℕ) (a : Fin r → L), adjoin K (Set.range a) = ⊤ := by
  obtain ⟨S, hS⟩ := (IntermediateField.fg_of_noetherian (⊤ : IntermediateField K L))
  refine ⟨S.card, fun i => (S.equivFin.symm i : L), ?_⟩
  rw [← hS]
  congr 1
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact (S.equivFin.symm i).2
  · exact fun hx => ⟨S.equivFin ⟨x, hx⟩, by simp⟩

end Steps

/-- The last sentence of the statement: `n` embeddings into `ℂ`. In characteristic 0 an irreducible
polynomial is separable, and over `ℂ` every polynomial splits. -/
theorem complex (L : Type*) [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L] :
    Nat.card (L →+* ℂ) = finrank ℚ L := by
  obtain ⟨r, a, ha⟩ := generators (K := ℚ) (L := L)
  have hi (i) : IsIntegral ℚ (a i) := Algebra.IsIntegral.isIntegral _
  rw [← step3 (algebraMap ℚ ℂ) a ha (fun i => IsAlgClosed.splits _) fun i =>
    ⟨(hi i).isAlgebraic, Arche.Multiple.charZeroSimple (minpoly.irreducible (hi i))⟩]
  exact Nat.card_congr ⟨fun τ => ⟨τ, Subsingleton.elim _ _⟩, fun τ => τ.1, fun _ => rfl, fun _ => rfl⟩

/-- `fld.embeddings.count.proof`. For a finite extension `L/K` and `σ : K → Ω`, let `N` be the
number of embeddings of `L` that extend `σ`. Parts (a), (b), (c), then the two consequences: a field
generated by separable elements is separable, and `L/ℚ` of degree `n` has `n` embeddings into `ℂ`. -/
theorem count :
    (∀ (K L Ω : Type*) [Field K] [Field L] [Field Ω] [Algebra K L] [FiniteDimensional K L]
      (σ : K →+* Ω),
      (Finite (Ext σ L) ∧ Nat.card (Ext σ L) ≤ finrank K L) ∧
      (Nat.card (Ext σ L) = finrank K L → SepExt K L) ∧
      ∀ (r : ℕ) (a : Fin r → L), adjoin K (Set.range a) = ⊤ →
        (∀ i, ((minpoly K (a i)).map σ).Splits) → (∀ i, SepElt K (a i)) →
        Nat.card (Ext σ L) = finrank K L) ∧
    (∀ (K L : Type*) [Field K] [Field L] [Algebra K L] (r : ℕ) (a : Fin r → L),
      adjoin K (Set.range a) = ⊤ → (∀ i, SepElt K (a i)) → SepExt K L) ∧
    ∀ (L : Type*) [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L],
      Nat.card (L →+* ℂ) = finrank ℚ L :=
  ⟨fun _ _ _ _ _ _ _ _ σ => ⟨step1 σ, step2 σ, fun _ => step3 σ⟩,
    fun _ _ _ _ _ _ => step4, fun L _ _ _ => complex L⟩

end Arche.Lessons.First.W7Embeddings.Count
