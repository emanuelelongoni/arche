import Arche.Lessons.Dimension.Height
import Arche.Lessons.CommutativeRings.Nakayama

/-!
Auxiliary lemmas on Noetherian local rings for `Regular.lean`: generators of the maximal ideal,
the quotient by one element, and Nakayama's lemma for ideals.
-/

namespace Arche.Lessons.Dimension.LocalRings
open Ideal IsLocalRing Shared

attribute [-instance] Ideal.finiteHeight_of_isNoetherianRing
attribute [-instance] instFiniteRingKrullDimOfIsLocalRing

universe u

section Local
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

omit [IsNoetherianRing R] in
lemma dim_iff {d : ℕ} : ringKrullDim R = d ↔ (maximalIdeal R).height = d := by
  rw [← maximalIdeal_height_eq_ringKrullDim]
  exact_mod_cast Iff.rfl

/-- The maximal ideal has at least as many generators as the dimension. -/
lemma height_le_of_gens {n : ℕ} (y : Fin n → R) (hy : span (Set.range y) = maximalIdeal R) :
    (maximalIdeal R).height ≤ n :=
  Height.height_le n y _ (by rw [hy]; exact ⟨⟨inferInstance, le_rfl⟩, fun _ h _ => h.2⟩)

omit [IsNoetherianRing R] in
lemma quotient_local {I : Ideal R} (hI : I ≤ maximalIdeal R) : ∃ _ : IsLocalRing (R ⧸ I),
    maximalIdeal (R ⧸ I) = (maximalIdeal R).map (Ideal.Quotient.mk I) := by
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top Ideal.IsPrime.ne_top' hI)
  have := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  refine ⟨this, ?_⟩
  have := Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    (K := maximalIdeal (R ⧸ I))
  rw [← eq_maximalIdeal this, map_comap_mk]

/-- Nakayama's lemma for an ideal `J` and an ideal `N`. -/
lemma nakayama {I J N : Ideal R} (hI : I ≤ maximalIdeal R) (h : J ≤ N ⊔ I * J) : J ≤ N := by
  have := (CommutativeRings.Nakayama.fewest (R := R) (I := I) (M := J)
    (by rwa [ringJacobson_eq_maximalIdeal])).2 (Submodule.comap J.subtype N) (by
      rw [eq_top_iff]
      rintro ⟨z, hz⟩ -
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (h hz)
      have bJ : b ∈ J := Ideal.mul_le_right hb
      have aJ : a ∈ J := by simpa using J.sub_mem hz bJ
      refine Submodule.mem_sup.mpr ⟨⟨a, aJ⟩, ha, ⟨b, bJ⟩, ?_, rfl⟩
      exact (Submodule.mem_smul_top_iff I J ⟨b, bJ⟩).mpr hb)
  intro z hz
  have mem : (⟨z, hz⟩ : J) ∈ Submodule.comap J.subtype N := by rw [this]; trivial
  exact mem

omit [IsNoetherianRing R] in
/-- An element of the maximal ideal outside its square can replace one of the generators. -/
lemma replace_generator {d : ℕ} (y : Fin d → R) (hy : span (Set.range y) = maximalIdeal R) {x : R}
    (hx : x ∈ maximalIdeal R) (hx' : x ∉ maximalIdeal R ^ 2) : ∃ (n : ℕ) (z : Fin n → R),
      d = n + 1 ∧ (maximalIdeal R).map (Ideal.Quotient.mk (span {x})) =
        span (Set.range fun i => Ideal.Quotient.mk (span {x}) (z i)) := by
  have ym : ∀ i, y i ∈ maximalIdeal R := fun i => hy ▸ subset_span ⟨i, rfl⟩
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp (hy ▸ hx)
  -- One coefficient is a unit.
  obtain ⟨j, hj⟩ : ∃ j, c j ∉ maximalIdeal R := by
    by_contra! all
    refine hx' ?_
    rw [← hc, pow_two]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_mul (all i) (ym i)
  have unit : IsUnit (c j) := by simpa using hj
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by have := j.2; omega⟩
  refine ⟨n, fun i => y (j.succAbove i), rfl, ?_⟩
  rw [← hy, map_span_range]
  apply le_antisymm
  · rw [span_le]
    rintro _ ⟨i, rfl⟩
    obtain rfl | ⟨i, rfl⟩ := Fin.eq_self_or_eq_succAbove j i
    · rw [SetLike.mem_coe, ← Ideal.unit_mul_mem_iff_mem _ (unit.map (Ideal.Quotient.mk (span {x})))]
      have zero : Ideal.Quotient.mk (span {x}) x = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_singleton_self x)
      have eq := congrArg (Ideal.Quotient.mk (span {x})) hc
      rw [Fin.sum_univ_succAbove _ i, zero, map_add, map_sum, map_mul] at eq
      rw [eq_neg_of_add_eq_zero_left eq]
      refine neg_mem (Ideal.sum_mem _ fun k _ => ?_)
      rw [map_mul]
      exact Ideal.mul_mem_left _ _ (subset_span ⟨k, rfl⟩)
    · exact subset_span ⟨i, rfl⟩
  · rw [span_le]
    rintro _ ⟨i, rfl⟩
    exact subset_span ⟨_, rfl⟩

/-- If the maximal ideal of `R/(x)` is minimal over `e` elements, then that of `R` is minimal over
`e + 1` elements. -/
lemma height_le_quotient {x : R} (hx : x ∈ maximalIdeal R) {e : ℕ}
    (he : ((maximalIdeal R).map (Ideal.Quotient.mk (span {x}))).height = e) :
    (maximalIdeal R).height ≤ (e + 1 : ℕ) := by
  have sub : span {x} ≤ maximalIdeal R := (span_singleton_le_iff_mem _).mpr hx
  obtain ⟨a, ha⟩ := Height.exists_equations _ (map_mk_prime inferInstance sub) e he
  choose b hb using fun i => Ideal.Quotient.mk_surjective (a i)
  refine Height.height_le (e + 1) (Fin.cons (α := fun _ => R) x b) _
    ⟨⟨inferInstance, ?_⟩, fun J ⟨hJ, le⟩ sub' => ?_⟩
  · rw [span_le]
    rintro _ ⟨i, rfl⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hx
    · have : a i ∈ (maximalIdeal R).map (Ideal.Quotient.mk (span {x})) :=
        ha.le (subset_span ⟨i, rfl⟩)
      rw [← hb, ← mem_comap, comap_map_mk sub] at this
      simpa using this
  · have xJ : span {x} ≤ J := (span_singleton_le_iff_mem _).mpr (le (subset_span ⟨0, by simp⟩))
    have := ha.2 ⟨map_mk_prime hJ xJ, span_le.mpr (by
      rintro _ ⟨i, rfl⟩
      rw [← hb]
      exact mem_map_of_mem _ (le (subset_span ⟨i.succ, by simp⟩)))⟩ (Ideal.map_mono sub')
    have := Ideal.comap_mono (f := Ideal.Quotient.mk (span {x})) this
    rwa [comap_map_mk sub, comap_map_mk xJ] at this

end Local
end Arche.Lessons.Dimension.LocalRings
