import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.Tactic
import Arche.Lessons.Differentials.Sequences

/-!
# The sequences of differentials need not begin with zero

Certificate of `ring.differentials.false-left-exact.witness`.
-/

namespace Arche.Lessons.Differentials.FalseLeftExact

open Arche.Lessons.Differentials KaehlerDifferential TensorProduct Polynomial Sequences

universe u

variable (K : Type u) [Field K]

/-- `C ⊗ Ω[K[x]⁄K]` is free over `C = K[x]/I` with the basis `1 ⊗ dx`: the coordinate of `1 ⊗ dg`
is the class of `g'`. -/
theorem exists_coordinate (I : Ideal K[X]) :
    ∃ e : (K[X] ⧸ I) ⊗[K[X]] Ω[K[X]⁄K] ≃ₗ[K[X] ⧸ I] (K[X] ⧸ I),
      ∀ g, e (1 ⊗ₜ D K K[X] g) = Ideal.Quotient.mk I (derivative g) := by
  let D₀ : Derivation K K[X] (K[X] ⧸ I) :=
    (Algebra.linearMap K[X] (K[X] ⧸ I)).compDer Polynomial.derivative'
  obtain ⟨l, hl, -⟩ := oneD_universal K I _ D₀
  have hl' (g : K[X]) : l (1 ⊗ₜ D K K[X] g) = Ideal.Quotient.mk I (derivative g) := hl g
  let k : (K[X] ⧸ I) →ₗ[K[X] ⧸ I] (K[X] ⧸ I) ⊗[K[X]] Ω[K[X]⁄K] :=
    LinearMap.toSpanSingleton _ _ (1 ⊗ₜ D K K[X] X)
  have hk (g : K[X]) : k (Ideal.Quotient.mk I (derivative g)) = 1 ⊗ₜ D K K[X] g := by
    rw [KaehlerDifferential.polynomial_D_apply, TensorProduct.tmul_smul]
    exact algebraMap_smul (K[X] ⧸ I) (derivative g) _
  have h1 : k ∘ₗ l = LinearMap.id :=
    (oneD_universal K I _ (oneD K I)).unique
      (fun g => by rw [LinearMap.comp_apply, hl', hk]; rfl) (fun g => rfl)
  have h2 : l ∘ₗ k = LinearMap.id := LinearMap.ext_ring (by
    have h : (1 : K[X] ⧸ I) = Ideal.Quotient.mk I (derivative X) := by
      rw [derivative_X, map_one]
    rw [LinearMap.comp_apply, h, hk, hl']; rfl)
  exact ⟨LinearEquiv.ofLinearMap l k h2 h1, hl'⟩

/-- `Ω[K[x]/(x)⁄K] = 0`, because `K[x]/(x) = K`. -/
theorem point_differentials : Subsingleton Ω[(K[X] ⧸ Ideal.span {(X : K[X])})⁄K] := by
  have hd (c : K[X] ⧸ Ideal.span {(X : K[X])}) : D K _ c = 0 := by
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective c
    have h : Ideal.Quotient.mk (Ideal.span {(X : K[X])}) g = algebraMap K _ (g.coeff 0) := by
      refine Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (X_dvd_iff.2 ?_))
      rw [coeff_sub]
      exact sub_eq_zero.2 coeff_C_zero.symm
    rw [h, Derivation.map_algebraMap]
  refine (Submodule.subsingleton_iff (K[X] ⧸ Ideal.span {(X : K[X])})).1
    (subsingleton_of_bot_eq_top ?_)
  rw [← span_range_derivation, eq_comm, Submodule.span_eq_bot]
  rintro _ ⟨c, rfl⟩
  exact hd c

/-- *The first map*: `1 ⊗ dx` is not `0`, and its image is `0`. -/
theorem first_map :
    (1 : K[X] ⧸ Ideal.span {(X : K[X])}) ⊗ₜ[K[X]] D K K[X] X ≠ 0 ∧
    ¬ Function.Injective (mapBaseChange K K[X] (K[X] ⧸ Ideal.span {(X : K[X])})) := by
  have h : (1 : K[X] ⧸ Ideal.span {(X : K[X])}) ⊗ₜ[K[X]] D K K[X] X ≠ 0 := by
    obtain ⟨e, he⟩ := exists_coordinate K (Ideal.span {(X : K[X])})
    intro h0
    have h1 := he X
    rw [h0, map_zero, derivative_X, eq_comm, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton] at h1
    exact not_isUnit_X (isUnit_of_dvd_one h1)
  have := point_differentials K
  exact ⟨h, fun hinj => h (hinj (Subsingleton.elim _ _))⟩

theorem cube_mem : (X : K[X]) ^ 3 ∈ Ideal.span {(X : K[X]) ^ 2} :=
  Ideal.mem_span_singleton.2 (pow_dvd_pow X (by norm_num))

/-- *The second map*: the class of `x³` is not `0`, and `δ(x³) = 3x² ⊗ dx = 0`. -/
theorem second_map :
    (Ideal.span {(X : K[X]) ^ 2}).toCotangent ⟨X ^ 3, cube_mem K⟩ ≠ 0 ∧
    delta K (Ideal.span {(X : K[X]) ^ 2})
      ((Ideal.span {(X : K[X]) ^ 2}).toCotangent ⟨X ^ 3, cube_mem K⟩) = 0 := by
  constructor
  · rw [Ne, Ideal.toCotangent_eq_zero, Ideal.span_singleton_pow, ← pow_mul,
      Ideal.mem_span_singleton]
    intro h
    have := X_pow_dvd_iff.1 h 3 (by norm_num)
    rw [coeff_X_pow_self] at this
    exact one_ne_zero this
  · obtain ⟨e, he⟩ := exists_coordinate K (Ideal.span {(X : K[X]) ^ 2})
    apply e.injective
    rw [delta_apply, he, map_zero, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
      derivative_X_pow]
    exact Dvd.intro_left _ rfl

theorem second_not_injective :
    ¬ Function.Injective (delta K (Ideal.span {(X : K[X]) ^ 2})) := fun h =>
  (second_map K).1 (h ((second_map K).2.trans (map_zero _).symm))

/-- *What is true*: a section gives a left inverse, so `δ` is injective. -/
theorem injective_of_section {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] (I : Ideal B)
    (h : ∃ s : (B ⧸ I) →ₐ[A] (B ⧸ I ^ 2), (toQuot A I).comp s = AlgHom.id A (B ⧸ I)) :
    Function.Injective (delta A I) := by
  obtain ⟨r, hr⟩ := (leftInverse_iff_section A I).2 h
  exact Function.LeftInverse.injective (g := r) fun t => LinearMap.congr_fun hr t

/-- For the double point there is no section. -/
theorem no_section : ¬ ∃ s : (K[X] ⧸ Ideal.span {(X : K[X]) ^ 2}) →ₐ[K]
    (K[X] ⧸ Ideal.span {(X : K[X]) ^ 2} ^ 2), (toQuot K _).comp s = AlgHom.id K _ :=
  fun h => second_not_injective K (injective_of_section _ h)

/-- For the point there is one, the inclusion of `K`. -/
theorem point_section : ∃ s : (K[X] ⧸ Ideal.span {(X : K[X])}) →ₐ[K]
    (K[X] ⧸ Ideal.span {(X : K[X])} ^ 2), (toQuot K _).comp s = AlgHom.id K _ := by
  have h0 (g : K[X]) (hg : g ∈ Ideal.span {(X : K[X])}) :
      aeval (R := K) (0 : K[X] ⧸ Ideal.span {(X : K[X])} ^ 2) g = 0 := by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1 hg
    rw [map_mul, aeval_X, zero_mul]
  refine ⟨Ideal.Quotient.liftₐ _ (aeval 0) h0, ?_⟩
  refine Ideal.Quotient.algHom_ext K (Polynomial.algHom_ext ?_)
  change toQuot K _ (aeval 0 X) = Ideal.Quotient.mk _ X
  rw [aeval_X, map_zero, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)]

/-- The certificate of `ring.differentials.false-left-exact.witness`: both maps fail to be
injective for every field `K`, both halves of the claim are false, and the remarks under
*What is true*. -/
theorem certificate :
    (∀ (K : Type u) [Field K],
      ((1 : K[X] ⧸ Ideal.span {(X : K[X])}) ⊗ₜ[K[X]] D K K[X] X ≠ 0 ∧
        Subsingleton Ω[(K[X] ⧸ Ideal.span {(X : K[X])})⁄K] ∧
        ¬ Function.Injective (mapBaseChange K K[X] (K[X] ⧸ Ideal.span {(X : K[X])}))) ∧
      ((Ideal.span {(X : K[X]) ^ 2}).toCotangent ⟨X ^ 3, cube_mem K⟩ ≠ 0 ∧
        delta K (Ideal.span {(X : K[X]) ^ 2})
          ((Ideal.span {(X : K[X]) ^ 2}).toCotangent ⟨X ^ 3, cube_mem K⟩) = 0) ∧
      (¬ ∃ s : (K[X] ⧸ Ideal.span {(X : K[X]) ^ 2}) →ₐ[K]
        (K[X] ⧸ Ideal.span {(X : K[X]) ^ 2} ^ 2), (toQuot K _).comp s = AlgHom.id K _) ∧
      (∃ s : (K[X] ⧸ Ideal.span {(X : K[X])}) →ₐ[K]
        (K[X] ⧸ Ideal.span {(X : K[X])} ^ 2), (toQuot K _).comp s = AlgHom.id K _) ∧
      Function.Injective (delta K (Ideal.span {(X : K[X])}))) ∧
    (¬ ∀ (A B C : Type) [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra A C]
      [Algebra B C] [IsScalarTower A B C], Function.Injective (mapBaseChange A B C)) ∧
    (¬ ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B] (I : Ideal B),
      Function.Injective (delta A I)) :=
  ⟨fun K _ => ⟨⟨(first_map K).1, point_differentials K, (first_map K).2⟩, second_map K,
      no_section K, point_section K, injective_of_section _ (point_section K)⟩,
    fun h => (first_map ℚ).2 (h ℚ ℚ[X] _), fun h => second_not_injective ℚ (h ℚ ℚ[X] _)⟩

end Arche.Lessons.Differentials.FalseLeftExact
