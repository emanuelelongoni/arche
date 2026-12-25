import Arche.Lessons.First.W7Symmetry.Torsor

set_option autoImplicit false

namespace Arche.Developments.AsManyAsDegree.Claim4

/-!
Certificate for the claim `m4` of `dev.fld.symmetry.torsor.as-many-as-the-degree`, stated in the
section "Seen from the other side".

The minimal polynomial has its coefficients in `K`; `(minpoly K a).map (algebraMap K L)` is the same
polynomial, read over `L`.
-/

open Polynomial Arche.Lessons.First

/-- The claim `m4`. Let `L/K` be a finite extension such that only the elements of `K` are fixed by
all automorphisms of `L` over `K`, and let `a` be in `L`. -/
theorem certificate (K L : Type*) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    (h : ∀ x : L, (∀ g : L ≃ₐ[K] L, g x = x) → ∃ k : K, algebraMap K L k = x) (a : L) :
    -- `a` has finitely many different images, so that they can be written as a list
    (∃ (s : ℕ) (b : Fin s → L), Function.Injective b ∧
      Set.range b = {y | ∃ g : L ≃ₐ[K] L, y = g a}) ∧
    -- and if `b₁, …, b_s` is any list of the different images, the minimal polynomial of `a` over
    -- `K` is `(X - b₁)⋯(X - b_s)`
    ∀ (s : ℕ) (b : Fin s → L), Function.Injective b →
      Set.range b = {y | ∃ g : L ≃ₐ[K] L, y = g a} →
      (minpoly K a).map (algebraMap K L) = ∏ i, (X - C (b i)) := by
  have fin := (W7Symmetry.Torsor.card_aut_le K L).1
  constructor
  · have hf : {y | ∃ g : L ≃ₐ[K] L, y = g a}.Finite :=
      (Set.finite_range fun g : L ≃ₐ[K] L => g a).subset (by rintro _ ⟨g, rfl⟩; exact ⟨g, rfl⟩)
    have := hf.to_subtype
    let e := (Finite.equivFin {y | ∃ g : L ≃ₐ[K] L, y = g a}).symm
    exact ⟨_, fun i => (e i : L), Subtype.val_injective.comp e.injective, by
      rw [show (fun i => (e i : L)) = Subtype.val ∘ e from rfl, Set.range_comp, e.surjective.range_eq,
        Set.image_univ, Subtype.range_coe]⟩
  intro s b inj hb
  have mem (g : L ≃ₐ[K] L) : ∃ i, b i = g a := by
    have : g a ∈ Set.range b := hb ▸ ⟨g, rfl⟩
    exact this
  have im (i : Fin s) : ∃ g : L ≃ₐ[K] L, b i = g a := by
    have : b i ∈ {y | ∃ g : L ≃ₐ[K] L, y = g a} := hb ▸ ⟨i, rfl⟩
    exact this
  -- an automorphism permutes the images, and so it fixes the coefficients of the product
  have fix (g : L ≃ₐ[K] L) :
      (∏ i, (X - C (b i))).map (g : L →+* L) = ∏ i, (X - C (b i)) := by
    have hstep (i : Fin s) : ∃ j, b j = g (b i) := by
      obtain ⟨t, ht⟩ := im i
      rw [ht]
      exact mem (g * t)
    choose π hπ using hstep
    have hπi : Function.Injective π := fun i j e =>
      inj (g.injective (by rw [← hπ, ← hπ, e]))
    rw [Polynomial.map_prod,
      ← (Finite.injective_iff_bijective.mp hπi).prod_comp fun i => X - C (b i)]
    exact Finset.prod_congr rfl fun i _ => by
      rw [hπ, Polynomial.map_sub, map_X, map_C]
      rfl
  -- by the assumption they lie in `K`
  obtain ⟨q, hq⟩ : ∃ q : K[X], q.map (algebraMap K L) = ∏ i, (X - C (b i)) := by
    refine (mem_lifts _).mp ((lifts_iff_coeff_lifts _).mpr fun n => h _ fun g => ?_)
    have := congrArg (fun f : L[X] => f.coeff n) (fix g)
    exact (coeff_map (g : L →+* L) n).symm.trans this
  -- `a` is one of the images, so the minimal polynomial divides the product
  have hroot : aeval a q = 0 := by
    obtain ⟨i, hi⟩ := mem 1
    rw [← eval_map_algebraMap, hq, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi]; simp)
  -- each image is a root of the minimal polynomial, so the product divides it
  have hdvd : ∏ i, (X - C (b i)) ∣ (minpoly K a).map (algebraMap K L) := by
    refine Finset.prod_dvd_of_coprime (fun i _ j _ hij =>
      pairwise_coprime_X_sub_C inj hij) fun i _ => ?_
    obtain ⟨g, hg⟩ := im i
    rw [dvd_iff_isRoot, IsRoot, eval_map_algebraMap, hg, aeval_algHom_apply, minpoly.aeval,
      map_zero]
  exact eq_of_monic_of_associated ((minpoly.monic (Algebra.IsIntegral.isIntegral a)).map _)
    (monic_prod_X_sub_C _ _)
    (associated_of_dvd_dvd (hq ▸ Polynomial.map_dvd _ (minpoly.dvd K a hroot)) hdvd)

end Arche.Developments.AsManyAsDegree.Claim4
