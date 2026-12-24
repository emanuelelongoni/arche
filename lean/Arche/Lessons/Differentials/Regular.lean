import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic
import Arche.Lessons.CommutativeRings.Nakayama

namespace Arche.Lessons.Differentials.Regular
open IsLocalRing Submodule Module

variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

/-- Step 1, first part: elements of the maximal ideal generate it exactly if their classes
generate the cotangent space. The converse is Nakayama's lemma for `N + 𝔪 𝔪 = 𝔪`. -/
theorem generate_iff {ι : Type*} (x : ι → maximalIdeal R) :
    Ideal.span (Set.range fun i => (x i : R)) = maximalIdeal R ↔
      span (ResidueField R) (Set.range fun i => (maximalIdeal R).toCotangent (x i)) = ⊤ := by
  have h1 : Ideal.span (Set.range fun i => (x i : R)) = maximalIdeal R ↔
      span R (Set.range x) = ⊤ := by
    have himg : (Set.range fun i => (x i : R)) = (maximalIdeal R).subtype '' Set.range x := by
      rw [← Set.range_comp]; rfl
    have hm : (span R (Set.range x)).map (maximalIdeal R).subtype
        = Ideal.span (Set.range fun i => (x i : R)) := by
      rw [himg, Ideal.span, Submodule.map_span]
    rw [← hm]
    refine ⟨fun h => ?_, fun h => by rw [h, Submodule.map_top, range_subtype]⟩
    refine Submodule.map_injective_of_injective (maximalIdeal R).injective_subtype ?_
    rw [h, Submodule.map_top, range_subtype]
  have h2 : span (ResidueField R) (Set.range fun i => (maximalIdeal R).toCotangent (x i)) = ⊤ ↔
      (span R (Set.range x)).map (maximalIdeal R).toCotangent = ⊤ := by
    have himg : (Set.range fun i => (maximalIdeal R).toCotangent (x i)) =
        (maximalIdeal R).toCotangent '' Set.range x := by rw [← Set.range_comp]; rfl
    rw [Submodule.map_span, ← himg, ← restrictScalars_eq_top_iff R,
      restrictScalars_span R (ResidueField R) Ideal.Quotient.mk_surjective]
  rw [h1, h2]
  constructor
  · intro h
    rw [h, Submodule.map_top, Ideal.toCotangent_range]
  · intro h
    refine (CommutativeRings.Nakayama.fewest (I := maximalIdeal R) (M := maximalIdeal R)
      (ringJacobson_eq_maximalIdeal R).ge).2 _ ?_
    refine eq_top_iff.mpr fun m _ => ?_
    obtain ⟨n, hn, hnm⟩ : (maximalIdeal R).toCotangent m ∈
        (span R (Set.range x)).map (maximalIdeal R).toCotangent := h ▸ mem_top
    refine mem_sup.mpr ⟨n, hn, m - n, ?_, by abel⟩
    rw [← Submodule.ker_mkQ (maximalIdeal R • (⊤ : Submodule R (maximalIdeal R))),
      LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact hnm.symm

/-- Step 1, second part: the dimension is the smallest number of generators. -/
theorem least : IsLeast {r : ℕ | ∃ x : Fin r → R, Ideal.span (Set.range x) = maximalIdeal R}
    (finrank (ResidueField R) (CotangentSpace R)) := by
  constructor
  · let b := finBasis (ResidueField R) (CotangentSpace R)
    choose x hx using fun i => (maximalIdeal R).toCotangent_surjective (b i)
    refine ⟨fun i => x i, (generate_iff x).mpr ?_⟩
    simp only [hx]
    exact b.span_eq
  · rintro r ⟨x, hx⟩
    have hmem (i) : x i ∈ maximalIdeal R := hx ▸ Ideal.subset_span ⟨i, rfl⟩
    have := (generate_iff fun i => (⟨x i, hmem i⟩ : maximalIdeal R)).mp hx
    simpa using finrank_le_of_span_eq_top this

/-- The definition of the atom: the maximal ideal has `dim R` generators. -/
def HasDimGenerators (R : Type*) [CommRing R] [IsLocalRing R] : Prop :=
  ∃ d : ℕ, (d : WithBot ℕ∞) = ringKrullDim R ∧
    ∃ x : Fin d → R, Ideal.span (Set.range x) = maximalIdeal R

/-- The definition of Mathlib is that of the atom. -/
theorem regular_iff : IsRegularLocalRing R ↔ HasDimGenerators R := by
  have fg : (maximalIdeal R).FG := IsNoetherian.noetherian _
  constructor
  · intro h
    refine ⟨_, h.spanFinrank_maximalIdeal, ?_⟩
    have fin := Submodule.FG.finite_generators fg
    have card : Nat.card (maximalIdeal R).generators = (maximalIdeal R).spanFinrank :=
      Submodule.FG.generators_ncard fg
    have := fin.to_subtype
    let e := (Finite.equivFinOfCardEq card).symm
    refine ⟨fun i => e i, ?_⟩
    have : (Set.range fun i => ((e i : (maximalIdeal R).generators) : R))
        = (maximalIdeal R).generators := by
      rw [← Function.comp_def, e.surjective.range_comp, Subtype.range_coe]
    rw [this]
    exact (maximalIdeal R).span_generators
  · rintro ⟨d, hd, x, hx⟩
    refine IsRegularLocalRing.of_spanFinrank_maximalIdeal_le R ?_
    rw [← hd, ← hx]
    have h1 := spanFinrank_span_le_ncard_of_finite (R := R) (Set.finite_range x)
    have h2 : (Set.range x).ncard ≤ d := by
      rw [← Set.image_univ]
      exact (Set.ncard_image_le Set.finite_univ).trans (by simp)
    exact_mod_cast h1.trans h2

/-- Step 2, the inequality: the maximal ideal is minimal over itself, so its height is at most
the number of its generators. -/
theorem dim_le : ringKrullDim R ≤ finrank (ResidueField R) (CotangentSpace R) := by
  obtain ⟨x, hx⟩ := (least (R := R)).1
  rw [← maximalIdeal_height_eq_ringKrullDim]
  have hmin : maximalIdeal R ∈ (Ideal.span (Set.range x)).minimalPrimes := by
    rw [hx, Ideal.minimalPrimes_eq_subsingleton_self]; rfl
  have h1 := Ideal.height_le_encard_of_mem_minimalPrimes_span hmin
  have h2 : (Set.range x).encard ≤ finrank (ResidueField R) (CotangentSpace R) := by
    rw [← Set.image_univ]
    exact (Set.encard_image_le _ _).trans (by simp)
  exact_mod_cast h1.trans h2

/-- Step 2, the case of equality. -/
theorem dim_eq_iff :
    (finrank (ResidueField R) (CotangentSpace R) : WithBot ℕ∞) = ringKrullDim R ↔
      HasDimGenerators R := by
  constructor
  · exact fun h => ⟨_, h, (least (R := R)).1⟩
  · rintro ⟨d, hd, hx⟩
    refine le_antisymm ?_ dim_le
    rw [← hd]
    exact_mod_cast (least (R := R)).2 hx

/-- ring.differentials.regular.proof -/
theorem certificate (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] :
    -- (a)
    (∀ (r : ℕ) (x : Fin r → maximalIdeal R),
      Ideal.span (Set.range fun i => (x i : R)) = maximalIdeal R ↔
      span (ResidueField R) (Set.range fun i => (maximalIdeal R).toCotangent (x i)) = ⊤) ∧
    IsLeast {r : ℕ | ∃ x : Fin r → R, Ideal.span (Set.range x) = maximalIdeal R}
      (finrank (ResidueField R) (CotangentSpace R)) ∧
    -- (b)
    ringKrullDim R ≤ finrank (ResidueField R) (CotangentSpace R) ∧
    ((finrank (ResidueField R) (CotangentSpace R) : WithBot ℕ∞) = ringKrullDim R ↔
      HasDimGenerators R) ∧
    (IsRegularLocalRing R ↔ HasDimGenerators R) :=
  ⟨fun _ x => generate_iff x, least, dim_le, dim_eq_iff, regular_iff⟩

end Arche.Lessons.Differentials.Regular
