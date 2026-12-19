import Mathlib

set_option autoImplicit false

namespace Arche.AlgebraicExchange
open Polynomial IntermediateField
universe u v

section
variable {K : Type u} {E : Type v} [Field K] [Field E] [Algebra K E]

/-- fld.indets.exchange.proof, step 2. Quotients form an intermediate field containing s. -/
theorem quotients (s z : E) (hz : z ∈ K⟮s⟯) :
    ∃ f g : K[X], aeval s g ≠ 0 ∧ z = aeval s f / aeval s g := by
  let L : IntermediateField K E :=
    { carrier := {x | ∃ f g : K[X], aeval s g ≠ 0 ∧ x = aeval s f / aeval s g}
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      one_mem' := ⟨1, 1, by simp, by simp⟩
      algebraMap_mem' := fun x => ⟨C x, 1, by simp, by simp⟩
      add_mem' := by
        rintro _ _ ⟨f, g, hg, rfl⟩ ⟨p, q, hq, rfl⟩
        refine ⟨f*q + p*g, g*q, by rw [map_mul]; exact mul_ne_zero hg hq, ?_⟩
        rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ hg hq]
        ring
      mul_mem' := by
        rintro _ _ ⟨f, g, hg, rfl⟩ ⟨p, q, hq, rfl⟩
        refine ⟨f*p, g*q, by rw [map_mul]; exact mul_ne_zero hg hq, ?_⟩
        rw [map_mul, map_mul, div_mul_div_comm]
      inv_mem' := by
        rintro _ ⟨f, g, hg, rfl⟩
        by_cases hf : aeval s f = 0
        · exact ⟨0, 1, by simp, by simp [hf]⟩
        · exact ⟨g, f, hf, inv_div ..⟩ }
  -- IntermediateField derives negation from scalar multiplication. Check it directly too.
  have negClosed : ∀ x ∈ L, -x ∈ L := by
    rintro _ ⟨f, g, hg, rfl⟩
    exact ⟨-f, g, hg, by rw [map_neg, neg_div]⟩
  have hs : s ∈ L := ⟨X, 1, by simp, by simp⟩
  exact (show K⟮s⟯ ≤ L from adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hs)) hz

/-- fld.indets.exchange.proof, step 3. Omit just the denominator being cancelled. -/
theorem clearDenominators {d : ℕ} (s : E) (c : Fin d → E) (hc : ∀ i, c i ∈ K⟮s⟯) :
    ∃ (h : K[X]) (H : Fin d → K[X]), aeval s h ≠ 0 ∧
      ∀ i, aeval s h * c i = aeval s (H i) := by
  choose f g hg he using fun i => quotients s (c i) (hc i)
  refine ⟨∏ j, g j, fun i => f i * ∏ j ∈ Finset.univ.erase i, g j, ?_, ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hg i
  · intro i
    rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ i), map_mul, he i, map_mul]
    have hi := hg i
    field_simp

/-- fld.indets.exchange.proof, step 3. Split off the monic term and scale the equation. -/
theorem clearedRelation (s a : E) (ha : IsAlgebraic K⟮s⟯ a) :
    ∃ (d : ℕ) (h : K[X]) (H : Fin d → K[X]), aeval s h ≠ 0 ∧
      aeval s h * a ^ d + ∑ i, aeval s (H i) * a ^ (i : ℕ) = 0 := by
  let p := minpoly K⟮s⟯ a
  let c := fun i : Fin p.natDegree => (p.coeff i : E)
  obtain ⟨h, H, hh, he⟩ := clearDenominators (K := K) s c fun i => (p.coeff i).property
  refine ⟨p.natDegree, h, H, hh, ?_⟩
  have hp : aeval a p = 0 := minpoly.aeval _ _
  have hm : p.coeff p.natDegree = 1 := minpoly.monic ha.isIntegral
  rw [aeval_eq_sum_range, Finset.sum_range_succ, hm, one_smul, add_comm,
    ← Fin.sum_univ_eq_sum_range] at hp
  simp only [Algebra.smul_def] at hp
  rw [← show aeval s h * 0 = 0 by rw [mul_zero], ← hp, mul_add, Finset.mul_sum]
  simp only [← he, mul_assoc]
  rfl

/-- fld.indets.exchange.proof, step 4. Keep a fixed and replace s by the variable. -/
noncomputable def swapped (a : E) {d : ℕ} (h : K[X]) (H : Fin d → K[X]) : K⟮a⟯[X] :=
  C (AdjoinSimple.gen K a ^ d) * h.map (algebraMap K K⟮a⟯) +
    ∑ i : Fin d, C (AdjoinSimple.gen K a ^ (i : ℕ)) * (H i).map (algebraMap K K⟮a⟯)

variable {d : ℕ} (s a : E) (n : ℕ) (h : K[X]) (H : Fin d → K[X])

/-- fld.indets.exchange.proof, step 4. Evaluation recovers the cleared relation. -/
theorem swapped_root : aeval s (swapped a h H) =
    aeval s h * a ^ d + ∑ i, aeval s (H i) * a ^ (i : ℕ) := by
  simp only [swapped, map_add, map_sum, map_mul, aeval_C, map_pow,
    AdjoinSimple.algebraMap_gen, aeval_map_algebraMap, mul_comm]

/-- fld.indets.exchange.proof, step 5. Collect the nth coefficients before evaluating at a. -/
noncomputable def coefficientPolynomial : K[X] :=
  C (h.coeff n) * X ^ d + ∑ i, C ((H i).coeff n) * X ^ (i : ℕ)

/-- fld.indets.exchange.proof, step 5. Every index in the sum is below d. -/
theorem coefficientPolynomial_top : (coefficientPolynomial n h H).coeff d = h.coeff n := by
  rw [coefficientPolynomial, coeff_add, coeff_C_mul_X_pow, ite_eq_left rfl, finsetSum_coeff]
  refine add_eq_left.mpr (Finset.sum_eq_zero fun i _ => ?_)
  simp [i.isLt.ne']

/-- fld.indets.exchange.proof, step 5. The nth coefficient is qₙ(a) inside E. -/
theorem swapped_coeff : algebraMap K⟮a⟯ E ((swapped a h H).coeff n) =
    aeval a (coefficientPolynomial n h H) := by
  simp only [swapped, coefficientPolynomial, coeff_add, finsetSum_coeff, coeff_C_mul,
    coeff_map]
  simp only [map_add, map_sum, map_mul, map_pow, AdjoinSimple.algebraMap_gen,
    IsScalarTower.algebraMap_apply K K⟮a⟯ E, aeval_C, aeval_X, mul_comm]

/-- fld.indets.exchange.proof, step 5. Transcendence prevents cancellation at a. -/
theorem coefficientSurvives (ha : Transcendental K a) (hn : h.coeff n ≠ 0) :
    (swapped a h H).coeff n ≠ 0 := by
  have hq : coefficientPolynomial n h H ≠ 0 := by
    intro hz
    exact hn (by rw [← coefficientPolynomial_top n h H, hz, coeff_zero])
  intro hz
  exact ha ⟨_, hq, by rw [← swapped_coeff, hz, map_zero]⟩

/-- fld.indets.exchange.proof, steps 2–6. A surviving coefficient gives a nonzero equation. -/
theorem exchange (s a : E) (ha : IsAlgebraic K⟮s⟯ a) (ht : Transcendental K a) :
    IsAlgebraic K⟮a⟯ s := by
  obtain ⟨d, h, H, hh, hr⟩ := clearedRelation s a ha
  have hnz : h ≠ 0 := fun hz => hh (by rw [hz, map_zero])
  obtain ⟨n, hn⟩ : ∃ n, h.coeff n ≠ 0 := by
    by_contra! hz
    apply hnz
    ext i
    rw [hz, coeff_zero]
  refine ⟨swapped a h H, ?_, (swapped_root s a h H).trans hr⟩
  intro hz
  exact coefficientSurvives a n h H ht hn (by rw [hz, coeff_zero])

end

section
variable (F : Type u) [Field F] {E : Type v} [Field E] [Algebra F E]

/-- fld.indets.exchange.proof, step 1. Compare both least fields by their generators. -/
theorem generated_insert (T : Set E) (s : E) :
    restrictScalars F ((adjoin F T)⟮s⟯) = adjoin F (T ∪ {s}) := by
  apply le_antisymm
  · change ((adjoin F T)⟮s⟯ : Set E) ⊆ adjoin F (T ∪ {s})
    rw [adjoin_subset_adjoin_iff]
    constructor
    · rintro _ ⟨x, rfl⟩
      exact adjoin.mono F T (T ∪ {s}) Set.subset_union_left x.property
    · exact Set.subset_union_right.trans (subset_adjoin F _)
  · apply adjoin_le_iff.mpr
    rintro x (hx | hx)
    · exact IntermediateField.algebraMap_mem ((adjoin F T)⟮s⟯) ⟨x, subset_adjoin F T hx⟩
    · exact subset_adjoin (adjoin F T) {s} hx

/-- fld.indets.exchange.proof, steps 1 and 6. Reduce both fields or discharge the conflict. -/
theorem exchange_set (S : Set E) (s a : E) (ha : IsAlgebraic (adjoin F S) a)
    (ht : Transcendental (adjoin F (S \ {s})) a) :
    IsAlgebraic (adjoin F ((S \ {s}) ∪ {a})) s := by
  by_cases hs : s ∈ S
  · have he := generated_insert F (S \ {s}) s
    rw [Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hs)] at he
    rw [← he] at ha
    rw [← generated_insert]
    exact exchange (K := adjoin F (S \ {s})) s a ha ht
  · have he : S \ {s} = S := by
      ext x
      exact ⟨fun hx => hx.1, fun hx => ⟨hx, fun h => hs ((Set.mem_singleton_iff.mp h) ▸ hx)⟩⟩
    rw [he] at ht
    exact (ht ha).elim

end

/-- fld.indets.false-exchange-always.witness, steps 1–3. One cannot replace the variable. -/
theorem witness (F : Type u) [Field F] :
    let E := FractionRing F[X]
    let t := algebraMap F[X] E X
    t ∈ ({t} : Set E) ∧ IsAlgebraic (adjoin F {t}) (1 : E) ∧
    IsAlgebraic (adjoin F ({t} \ {t})) (1 : E) ∧
    adjoin F (({t} \ {t}) ∪ {1}) = ⊥ ∧ Transcendental F t ∧
    ¬ IsAlgebraic (adjoin F (({t} \ {t}) ∪ {1})) t := by
  intro E t
  have oneAlg (L : IntermediateField F E) : IsAlgebraic L (1 : E) :=
    ⟨X - 1, by simpa using (monic_X_sub_C (1 : L)).ne_zero, by simp⟩
  have he : adjoin F (({t} \ {t}) ∪ {1}) = ⊥ := by
    apply bot_unique
    rw [Set.sdiff_self, Set.empty_union, adjoin_le_iff, Set.singleton_subset_iff]
    exact one_mem _
  have ht : Transcendental F t := by
    rintro ⟨p, hp, hz⟩
    have ev : aeval t p = algebraMap F[X] E p := by
      unfold t
      rw [aeval_algebraMap_apply, aeval_X_left_apply]
    rw [ev] at hz
    exact hp (IsFractionRing.injective F[X] E (hz.trans (map_zero _).symm))
  refine ⟨rfl, oneAlg _, oneAlg _, he, ht, ?_⟩
  rw [he]
  exact fun ha => ht (Subalgebra.isAlgebraic_of_isAlgebraic_bot ha)

/-- fld.indets.false-exchange-always.witness, steps 1–3. Refute the universal claim in each universe. -/
theorem false_exchange_always :
    (∀ (F : Type u) [Field F],
      let E := FractionRing F[X]
      let t := algebraMap F[X] E X
      t ∈ ({t} : Set E) ∧ IsAlgebraic (adjoin F {t}) (1 : E) ∧
      IsAlgebraic (adjoin F ({t} \ {t})) (1 : E) ∧
      adjoin F (({t} \ {t}) ∪ {1}) = ⊥ ∧ Transcendental F t ∧
      ¬ IsAlgebraic (adjoin F (({t} \ {t}) ∪ {1})) t) ∧
    ¬ (∀ (F E : Type u) [Field F] [Field E] [Algebra F E] (S : Set E) (s : E),
      s ∈ S → ∀ a : E, IsAlgebraic (adjoin F S) a →
        IsAlgebraic (adjoin F ((S \ {s}) ∪ {a})) s) := by
  refine ⟨witness, ?_⟩
  intro claim
  obtain ⟨hs, ha, _, _, _, hn⟩ := witness (ULift.{u} ℚ)
  exact hn (claim (ULift.{u} ℚ) _ _ _ hs 1 ha)

end Arche.AlgebraicExchange
