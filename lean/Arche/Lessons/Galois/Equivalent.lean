import Mathlib
namespace Arche.Lessons.Galois.Equivalent
open Module IntermediateField Polynomial MulAction Algebra.IsAlgebraic
universe u v
variable (F : Type u) (E : Type v) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
local notation "G" => (E ≃ₐ[F] E)
local notation "A" => fixedField (⊤ : Subgroup G)

lemma degree : Nat.card G ≤ finrank F E ∧
    (A = ⊥ ↔ Nat.card G = finrank F E) := by
  have bound : Nat.card G ≤ finrank F E := by
    rw [Nat.card_eq_fintype_card]
    exact AlgEquiv.card_le
  have artin : finrank A E = Nat.card G :=
    (finrank_fixedField_eq_card _).trans Subgroup.card_top
  refine ⟨bound, ?_⟩
  rw [← artin]
  exact ⟨fun h => by rw [h,finrank_bot'], fun h =>
    (eq_of_le_of_finrank_eq' bot_le (finrank_bot'.trans h.symm)).symm⟩

lemma images (h : A = ⊥) (x : E) :
    IsSeparable F x ∧ ((minpoly F x).map (algebraMap F E)).Splits := by
  classical
  let p := prodXSubSMul G E x
  have coeffs (i : ℕ) : ∃ c : F, algebraMap F E c = p.coeff i := by
    apply mem_bot.mp
    rw [← h,mem_fixedField_iff]
    exact fun σ _ => prodXSubSMul.coeff G E x σ i
  choose c hc using coeffs
  let f := ∑ i ∈ Finset.range (p.natDegree + 1), C (c i) * X ^ i
  have lift : f.map (algebraMap F E) = p := by
    simpa only [f,Polynomial.map_sum,Polynomial.map_mul,map_C,Polynomial.map_pow,
      map_X,hc] using p.as_sum_range_C_mul_X_pow.symm
  have div : minpoly F x ∣ f := minpoly.dvd F x (by
    rw [← eval_map_algebraMap,lift]
    exact prodXSubSMul.eval G E x)
  have dvd := Polynomial.map_dvd (algebraMap F E) div
  rw [lift] at dvd
  have sep : p.Separable :=
    separable_prod_X_sub_C_iff.2 (injective_ofQuotientStabilizer G x)
  have spl : p.Splits := Splits.prod fun _ _ => Splits.X_sub_C _
  exact ⟨(separable_map (algebraMap F E)).mp (sep.of_dvd dvd),
    spl.of_dvd (prodXSubSMul.monic G E x).ne_zero dvd⟩

lemma product (h : ∀ x : E, IsSeparable F x ∧
    ((minpoly F x).map (algebraMap F E)).Splits) :
    ∃ p : F[X], p.Separable ∧ p.IsSplittingField F E := by
  classical
  let b := Module.finBasis F E
  let s := Finset.univ.image (fun i => minpoly F (b i))
  have facts (p) (hp : p ∈ s) :
      p.Monic ∧ Irreducible p ∧ p.Separable ∧ (p.map (algebraMap F E)).Splits := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨minpoly.monic (IsIntegral.of_finite F _),minpoly.irreducible
      (IsIntegral.of_finite F _), h _⟩
  refine ⟨∏ p ∈ s, p, separable_prod' ?_ (fun p hp => (facts p hp).2.2.1), ?_, ?_⟩
  · intro p hp q hq ne
    apply ((facts p hp).2.1.isCoprime_or_dvd q).resolve_right
    intro d
    exact ne (eq_of_monic_of_associated (facts p hp).1 (facts q hq).1
      ((facts p hp).2.1.associated_of_dvd (facts q hq).2.1 d))
  · rw [Polynomial.map_prod]
    exact Splits.prod fun p hp => (facts p hp).2.2.2
  · apply Subalgebra.toSubmodule.injective
    rw [Algebra.top_toSubmodule,eq_top_iff,← b.span_eq,Submodule.span_le,Set.range_subset_iff]
    intro i
    apply Algebra.subset_adjoin
    rw [mem_rootSet]
    refine ⟨Finset.prod_ne_zero_iff.mpr fun p hp => (facts p hp).1.ne_zero, ?_⟩
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_image_of_mem _ (Finset.mem_univ i)) (minpoly.aeval _ _)

variable (T : Type*) [Field T] [Algebra F T]

-- Count extensions of each choice for the first root.
lemma countStep (p : F[X]) (hp : p.Separable) [sp : p.IsSplittingField F E]
    (ht : (p.map (algebraMap F T)).Splits)
    (ih : ∀ x : E, x ∉ (⊥ : IntermediateField F E) →
      ∀ f : F⟮x⟯ →ₐ[F] T,
        Nat.card (@AlgHom F⟮x⟯ E T _ _ _ _ f.toRingHom.toAlgebra) = finrank F⟮x⟯ E) :
    Nat.card (E →ₐ[F] T) = finrank F E := by
  classical
  by_cases all : p.rootSet E ⊆ (⊥ : IntermediateField F E)
  · have eq : (⊥ : IntermediateField F E) = ⊤ := by
      have g := (adjoin_eq_top_iff_of_isAlgebraic (S := p.rootSet E)
        (fun x _ => (IsIntegral.of_finite F x).isAlgebraic)).mpr sp.adjoin_rootSet'
      exact top_le_iff.mp (g ▸ (adjoin_le_iff.mpr all))
    have one := (IntermediateField.bot_eq_top_iff_finrank_eq_one).mp eq
    let e := AlgEquiv.ofBijective (Algebra.ofId F E)
      (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp one)
    rw [one,Nat.card_congr (e.symm.arrowCongr (AlgEquiv.refl (R := F) (A₁ := T)))]
    exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,⟨Algebra.ofId F T⟩⟩
  obtain ⟨x,hx,out⟩ := Set.not_subset.mp all
  have dv := minpoly.dvd F x (mem_rootSet.mp hx).2
  have deg : Nat.card (F⟮x⟯ →ₐ[F] T) = finrank F F⟮x⟯ := by
    rw [adjoin.finrank (IsIntegral.of_finite F x)]
    exact card_algHom_adjoin_integral F (IsIntegral.of_finite F x) (hp.of_dvd dv)
      (ht.of_dvd (Polynomial.map_ne_zero (mem_rootSet.mp hx).1) (Polynomial.map_dvd _ dv))
  let e : (E →ₐ[F] T) ≃ Σ f : F⟮x⟯ →ₐ[F] T,
      @AlgHom F⟮x⟯ E T _ _ _ _ f.toRingHom.toAlgebra := algHomEquivSigma
  rw [Nat.card_congr e,Nat.card_sigma,← Module.finrank_mul_finrank F F⟮x⟯ E,← deg,
    Nat.card_eq_fintype_card]
  exact Finset.sum_const_nat (fun f _ => ih x out f)

lemma smaller (x : E) (out : x ∉ (⊥ : IntermediateField F E)) :
    finrank F⟮x⟯ E < finrank F E := by
  have lt : (⊥ : IntermediateField F E) < F⟮x⟯ :=
    lt_of_le_not_ge bot_le (fun h => out (h (mem_adjoin_simple_self F x)))
  simpa only [finrank_bot'] using IntermediateField.finrank_lt_of_gt lt

set_option maxHeartbeats 600000 in
lemma count (p : F[X]) (hp : p.Separable) [p.IsSplittingField F E]
    (ht : (p.map (algebraMap F T)).Splits) : Nat.card (E →ₐ[F] T) = finrank F E := by
  have recur : ∀ n : ℕ, ∀ (B : Type v) [Field B] [Algebra B E]
      [FiniteDimensional B E] [Algebra B T], finrank B E = n →
      ∀ q : B[X], q.Separable → q.IsSplittingField B E →
      (q.map (algebraMap B T)).Splits → Nat.card (E →ₐ[B] T) = finrank B E := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro B _ _ _ _ hn q hq sp st
      apply countStep B E T q hq st
      intro x out f
      let := f.toRingHom.toAlgebra
      apply ih _ ((smaller B E x out).trans_eq hn) B⟮x⟯ rfl
        (q.map (algebraMap B B⟮x⟯)) hq.map (by infer_instance)
      rw [Polynomial.map_map, RingHom.algebraMap_toAlgebra]
      exact (congrArg (fun r : B →+* T => (q.map r).Splits) f.comp_algebraMap).mpr st
  apply countStep F E T p hp ht
  intro x _ f
  let := f.toRingHom.toAlgebra
  apply recur _ F⟮x⟯ rfl (p.map (algebraMap F F⟮x⟯)) hp.map (by infer_instance)
  rw [Polynomial.map_map, RingHom.algebraMap_toAlgebra]
  exact (congrArg (fun r : F →+* T => (p.map r).Splits) f.comp_algebraMap).mpr ht

/-- fld.galois.equivalent.proof, step 4. The target algebra structure
encodes the given identification of base fields. -/
theorem extensions (p : F[X]) (hp : p.Separable) [p.IsSplittingField F E]
    [p.IsSplittingField F T] : Nat.card (E ≃ₐ[F] T) = finrank F E := by
  have bij (f : E →ₐ[F] T) : Function.Bijective f := by
    refine ⟨f.injective, (AlgHom.range_eq_top f).mp ?_⟩
    rw [← IsSplittingField.adjoin_rootSet_eq_range E p f, IsSplittingField.adjoin_rootSet]
  let e : (E →ₐ[F] T) ≃ (E ≃ₐ[F] T) :=
    ⟨fun f => AlgEquiv.ofBijective f (bij f), fun g => g.toAlgHom,
      fun _ => rfl, fun _ => AlgEquiv.ext fun _ => rfl⟩
  exact (Nat.card_congr e.symm).trans (count F E T p hp (IsSplittingField.splits T p))

/-- fld.galois.equivalent.proof. Galois means the fixed field is the base. -/
theorem equivalent : Nat.card G ≤ finrank F E ∧ List.TFAE [
    A = ⊥, Nat.card G = finrank F E,
    ∀ x : E, IsSeparable F x ∧ ((minpoly F x).map (algebraMap F E)).Splits,
    ∃ p : F[X], p.Separable ∧ p.IsSplittingField F E] := by
  obtain ⟨bound,iffAB⟩ := degree F E
  refine ⟨bound, ?_⟩
  tfae_have 1 ↔ 2 := iffAB
  tfae_have 1 → 3 := images F E
  tfae_have 3 → 4 := product F E
  tfae_have 4 → 2 := by
    rintro ⟨p,hp,sp⟩
    exact extensions F E E p hp
  tfae_finish
end Arche.Lessons.Galois.Equivalent
