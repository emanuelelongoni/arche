import Mathlib

namespace Arche.Lessons.CommutativeRings.Zariski

section
open Algebra
variable (A B C : Type*) [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
  [FiniteType A C] [Module.Finite B C]

lemma coefficients : ∃ D : Subalgebra A B, FiniteType A D ∧ Module.Finite D C := by
  classical
  obtain ⟨x,hx⟩ := (inferInstance : FiniteType A C).out
  obtain ⟨n,v,hv⟩ := Module.Finite.exists_fin (R := B) (M := C)
  let y : Option (Fin n) → C := fun i => i.elim 1 v
  have hy : Submodule.span B (Set.range y) = ⊤ := by
    apply top_unique
    rw [← hv]
    exact Submodule.span_mono (by rintro _ ⟨i,rfl⟩; exact ⟨some i,rfl⟩)
  have expand (u : C) : ∃ c : Option (Fin n) → B, ∑ i, c i • y i = u :=
    (Submodule.mem_span_range_iff_exists_fun B).mp (by rw [hy]; trivial)
  choose c hc using expand
  let S := (x : Set C) ∪ Set.range (fun ij : Option (Fin n) × Option (Fin n) =>
    y ij.1 * y ij.2)
  have hs : S.Finite := x.finite_toSet.union (Set.finite_range _)
  let T := Set.image2 c S Set.univ
  let D := adjoin A T
  have hd : FiniteType A D := FiniteType.adjoin_of_finite (hs.image2 c (Set.finite_univ))
  let W := Submodule.span D (Set.range y)
  have hw (u : C) (hu : u ∈ S) : u ∈ W := by
    apply (Submodule.mem_span_range_iff_exists_fun D).mpr
    exact ⟨fun i => ⟨c u i, subset_adjoin ⟨u,hu,i,trivial,rfl⟩⟩,hc u⟩
  have one : (1 : C) ∈ W := Submodule.subset_span ⟨none,rfl⟩
  have mul (u v : C) (hu : u ∈ W) (hv : v ∈ W) : u * v ∈ W := by
    refine Submodule.span_induction₂ (p := fun a b _ _ => a * b ∈ W)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ hu hv
    · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
      exact hw _ (.inr ⟨(i,j),rfl⟩)
    · simp
    · simp
    · intro a b d _ _ _ ha hb
      rw [add_mul]; exact W.add_mem ha hb
    · intro a b d _ _ _ ha hb
      rw [mul_add]; exact W.add_mem ha hb
    · intro r a b _ _ h
      rw [smul_mul_assoc]; exact W.smul_mem r h
    · intro r a b _ _ h
      rw [mul_smul_comm]; exact W.smul_mem r h
  have top : W = ⊤ := by
    apply top_unique
    intro u _
    have hu : u ∈ adjoin A (x : Set C) := by rw [hx]; trivial
    refine adjoin_induction (p := fun z _ => z ∈ W)
      (fun z hz => hw z (.inl hz)) ?_ (fun _ _ _ _ => W.add_mem)
      (fun a b _ _ => mul a b) hu
    intro r
    simpa [Algebra.smul_def, ← IsScalarTower.algebraMap_apply A D C] using
      W.smul_mem (algebraMap A D r) one
  exact ⟨D,hd,⟨⟨Finset.univ.image y, by simpa [W] using top⟩⟩⟩

-- Standalone copy of the coefficient argument for the cited Artin–Tate lemma.
theorem descent [IsNoetherianRing A] (hinj : Function.Injective (algebraMap B C)) :
    FiniteType A B := by
  obtain ⟨D,hd,hc⟩ := coefficients A B C
  have : IsNoetherianRing D := FiniteType.isNoetherianRing A D
  have : Module.Finite D B :=
    Module.Finite.of_injective (IsScalarTower.toAlgHom D B C).toLinearMap hinj
  exact hd.trans (inferInstance : FiniteType D B)

end

open MvPolynomial
open scoped nonZeroDivisors IntermediateField.algebraAdjoinAdjoin
variable (K L : Type*) [Field K] [Field L] [Algebra K L] [Algebra.FiniteType K L]

/-- ring.comm.zariski.proof-by-normalisation -/
theorem byNormalisation : Module.Finite K L := by
  obtain ⟨d,g,hi,hg⟩ := exists_integral_inj_algHom_of_fg K L
  let R := MvPolynomial (Fin d) K
  let : Algebra R L := g.toRingHom.toAlgebra
  have : IsScalarTower K R L := IsScalarTower.of_algebraMap_eq fun a => (g.commutes a).symm
  have : Algebra.IsIntegral R L := algebraMap_isIntegral_iff.mp hg
  have field : IsField R := isField_of_isIntegral_of_isField hi (Field.toIsField L)
  have empty : IsEmpty (Fin d) := by
    constructor
    intro i
    obtain ⟨q,hq⟩ := field.mul_inv_cancel (X_ne_zero i)
    have h := congrArg (eval (fun _ => (0 : K))) hq
    simp at h
  have : Module.Finite K R := Module.Finite.of_surjective
    (isEmptyAlgEquiv K (Fin d)).symm.toLinearMap (isEmptyAlgEquiv K (Fin d)).symm.surjective
  have h : Algebra.IsIntegral K L := .trans R
  exact Algebra.finite_iff_isIntegral_and_finiteType.mpr ⟨h,inferInstance⟩

section
variable {R E : Type*} [CommRing R] [Field E] [Algebra R E]
open IsLocalization

lemma powers (s : Finset E) (g : R) (hg : ∀ a ∈ s, IsInteger R (g • a))
    (x : E) (hx : x ∈ Algebra.adjoin R (s : Set E)) :
    ∃ n : ℕ, IsInteger R (g ^ n • x) := by
  induction hx using Algebra.adjoin_induction with
  | mem a ha => exact ⟨1,by simpa using hg a ha⟩
  | algebraMap a => exact ⟨0,by rw [pow_zero,one_smul]; exact ⟨a,rfl⟩⟩
  | add a b _ _ ha hb =>
    obtain ⟨m,hm⟩ := ha
    obtain ⟨n,hn⟩ := hb
    refine ⟨m+n,?_⟩
    rw [smul_add,pow_add]
    apply isInteger_add
    · rw [mul_comm,mul_smul]; exact isInteger_smul hm
    · rw [mul_smul]; exact isInteger_smul hn
  | mul a b _ _ ha hb =>
    obtain ⟨m,hm⟩ := ha
    obtain ⟨n,hn⟩ := hb
    refine ⟨m+n,?_⟩
    rw [pow_add,mul_smul,← mul_smul_comm,← smul_mul_assoc]
    exact isInteger_mul hm hn

lemma obstruction {ι : Type*} (i : ι) (E : Type*) [Field E]
    [Algebra (MvPolynomial ι K) E] [IsFractionRing (MvPolynomial ι K) E]
    [Algebra.FiniteType (MvPolynomial ι K) E] : False := by
  let P := MvPolynomial ι K
  obtain ⟨s,hs⟩ := (inferInstance : Algebra.FiniteType P E).out
  obtain ⟨g,hg⟩ := exist_integer_multiples_of_finset P⁰ s
  have gn : g.val ≠ 0 := nonZeroDivisors.ne_zero g.property
  have pos : 0 < (1 + X i * g.val).totalDegree := by
    have h : (1 : P).totalDegree < (X i * g.val).totalDegree := by
      rw [totalDegree_mul_of_isDomain (X_ne_zero _) gn]
      simp
    rw [totalDegree_add_eq_right_of_totalDegree_lt h]
    simpa using h
  obtain ⟨h,hh,hd⟩ := WfDvdMonoid.exists_irreducible_factor
    (fun hu => pos.ne' (isUnit_iff_totalDegree_of_isReduced.mp hu).2)
    (fun hz => by rw [hz] at pos; simp at pos)
  have cop : ¬ h ∣ g.val := by
    intro he
    exact hh.not_isUnit (isUnit_of_dvd_one ((dvd_add_left (dvd_mul_of_dvd_right he (X i))).mp hd))
  let j := algebraMap P E
  have inj := IsFractionRing.injective P E
  have hn : j h ≠ 0 := fun e => hh.ne_zero (inj (e.trans (map_zero j).symm))
  obtain ⟨n,b,hb⟩ := powers s g.val hg (j h)⁻¹ (by rw [hs]; trivial)
  change j b = g.val ^ n • (j h)⁻¹ at hb
  have div : h ∣ g.val ^ n := by
    refine ⟨b,inj ?_⟩
    change j _ = j _
    rw [map_mul,hb,Algebra.smul_def,mul_left_comm,mul_inv_cancel₀ hn,mul_one]
  exact cop ((UniqueFactorizationMonoid.irreducible_iff_prime.mp hh).dvd_of_dvd_pow div)
end

/-- ring.comm.zariski.proof-by-artin-tate -/
theorem byArtinTate : Module.Finite K L := by
  have alg : Algebra.IsAlgebraic K L := by
    by_contra hn
    obtain ⟨s,hs⟩ := (inferInstance : Algebra.FiniteType K L).out
    have : Algebra.IsAlgebraic (Algebra.adjoin K (s : Set L)) L := by
      rw [hs]
      exact ⟨fun x => IsIntegral.isAlgebraic (isIntegral_algebraMap
        (x := (⟨x,trivial⟩ : (⊤ : Subalgebra K L))))⟩
    obtain ⟨t,_,ht⟩ := exists_isTranscendenceBasis_subset (R := K) (s : Set L)
    obtain ⟨i⟩ := not_isEmpty_iff.mp (mt ht.isEmpty_iff_isAlgebraic.mp hn)
    let U := Set.range ((↑) : t → L)
    let E := IntermediateField.adjoin K U
    have halg : Algebra.IsAlgebraic E L := ht.isAlgebraic_field
    have : Module.Finite E L := Algebra.finite_iff_isIntegral_and_finiteType.mpr
      ⟨Algebra.isAlgebraic_iff_isIntegral.mp halg,
        Algebra.FiniteType.of_restrictScalars_finiteType K E L⟩
    have : Algebra.FiniteType K E := descent K E L (algebraMap E L).injective
    let P := MvPolynomial t K
    let B := Algebra.adjoin K U
    let e : P ≃ₐ[K] B := ht.1.aevalEquiv
    let φ := (IsScalarTower.toAlgHom K B E).comp e.toAlgHom
    let : Algebra P E := φ.toRingHom.toAlgebra
    have : IsScalarTower K P E := IsScalarTower.of_algebraMap_eq fun a => (φ.commutes a).symm
    have : IsFractionRing P E := IsFractionRing.of_ringEquiv_left e.toRingEquiv (fun _ => rfl)
    have : Algebra.FiniteType P E := Algebra.FiniteType.of_restrictScalars_finiteType K P E
    exact obstruction K i E
  exact Algebra.finite_iff_isIntegral_and_finiteType.mpr
    ⟨Algebra.isAlgebraic_iff_isIntegral.mp alg,inferInstance⟩

end Arche.Lessons.CommutativeRings.Zariski
