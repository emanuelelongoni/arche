import Arche.Lessons.TateThesis.Finite
import Arche.Lessons.TateThesis.Cosets
import Mathlib.Topology.Algebra.Group.Units

/-!
# The measure on the finite ideles

Step 1 of nt.tate.measure.proof: the units of `Ô` form a compact open group with countably many
cosets, which correspond to the fractional ideals. The invariant measure of total mass one on the
units is carried to each coset.
-/

open Set Filter Topology MeasureTheory IsDedekindDomain NumberField
open scoped RestrictedProduct NumberField.AdeleRing nonZeroDivisors
open Arche.Lessons.Adeles.Shared Arche.Lessons.Adeles.Completions
open Arche.Lessons.Adeles.ClassNumber Arche.Lessons.TateThesis.Shared
open Arche.Lessons.TateThesis.Finite
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.TateThesis.FiniteIdeles

variable {K : Type*} [Field K] [NumberField K]

/-- The group `J_f` of the finite parts of the ideles. -/
abbrev Jf (K : Type*) [Field K] [NumberField K] := 𝔸ᶠ[K]ˣ

instance : MeasurableSpace (Jf K) := borel _
instance : BorelSpace (Jf K) := ⟨rfl⟩

lemma countable_K : Countable K :=
  (Module.finBasis ℚ K).equivFun.injective.countable

lemma countable_places : Countable (FinPlace K) := by
  have h (n : ℕ) : {v : FinPlace K | Ideal.absNorm v.asIdeal ≤ n}.Countable :=
    (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (S := 𝓞 K) n).countable
  have : (univ : Set (FinPlace K)).Countable :=
    (countable_iUnion h).mono fun v _ => mem_iUnion.2 ⟨Ideal.absNorm v.asIdeal, le_refl (Ideal.absNorm v.asIdeal)⟩
  exact countable_univ_iff.1 this

lemma secondCountable_completion (v : FinPlace K) : SecondCountableTopology (v.adicCompletion K) := by
  have := countable_K (K := K)
  have : TopologicalSpace.SeparableSpace (v.adicCompletion K) :=
    ⟨⟨_, countable_range _, v.denseRange_algebraMap K⟩⟩
  exact UniformSpace.secondCountable_of_separable _

/-- `Ô` with the topology of the finite adeles is second countable. -/
lemma secondCountable_hat : SecondCountableTopology (hat (1 : Frac K) : Set 𝔸ᶠ[K]) := by
  have := countable_places (K := K)
  have := secondCountable_completion (K := K)
  have e := RestrictedProduct.isEmbedding_structureMap (𝓕 := cofinite)
    (R := fun v : FinPlace K => v.adicCompletion K)
    (A := fun v => (v.adicCompletionIntegers K : Set (v.adicCompletion K)))
  have h : range (RestrictedProduct.structureMap (fun v : FinPlace K => v.adicCompletion K)
      (fun v => (v.adicCompletionIntegers K : Set (v.adicCompletion K))) cofinite) =
      (hat (1 : Frac K) : Set 𝔸ᶠ[K]) := by
    rw [RestrictedProduct.range_structureMap]
    ext x
    exact (forall_congr' fun v => mem_integers_iff v _).trans mem_hat_one.symm
  have := e.toHomeomorph.symm.isEmbedding.secondCountableTopology
  rwa [h] at this

lemma secondCountable_finite : SecondCountableTopology 𝔸ᶠ[K] := by
  have := countable_K (K := K)
  have h0 := secondCountable_hat (K := K)
  let U : K → Set 𝔸ᶠ[K] := fun y => (fun x => x - fin y) ⁻¹' (hat (1 : Frac K) : Set 𝔸ᶠ[K])
  have (y : K) : SecondCountableTopology (U y) :=
    (Topology.IsEmbedding.secondCountableTopology (β := (hat (1 : Frac K) : Set 𝔸ᶠ[K]))
      ((Homeomorph.subRight (fin y)).sets rfl).isEmbedding)
  exact TopologicalSpace.secondCountableTopology_of_countable_cover (U := U)
    (fun y => (isOpen_hat 1).preimage (continuous_sub_right _))
    (eq_univ_of_forall fun x => mem_iUnion.2 (exists_fin_sub_mem x))

instance : SecondCountableTopology (Jf K) := by
  have := secondCountable_finite (K := K)
  have : SecondCountableTopology 𝔸ᶠ[K]ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology

/-- The group `Ô^×`. -/
def U (K : Type*) [Field K] [NumberField K] : Subgroup (Jf K) where
  carrier := {a | ∀ v : FinPlace K, ‖a.1 v‖ = 1}
  one_mem' v := norm_one (α := v.adicCompletion K)
  mul_mem' {a b} ha hb v := by
    change ‖a.1 v * b.1 v‖ = 1
    rw [norm_mul, ha v, hb v, one_mul]
  inv_mem' {a} ha v := by
    have h : a.1 v * a⁻¹.1 v = 1 := congrArg (fun x : 𝔸ᶠ[K] => x v) a.mul_inv
    have := congrArg norm h
    rwa [norm_mul, ha v, one_mul, norm_one] at this

lemma mem_U {a : Jf K} : a ∈ U K ↔ ∀ v : FinPlace K, ‖a.1 v‖ = 1 := Iff.rfl

lemma mem_U_iff {a : Jf K} : a ∈ U K ↔ a.1 ∈ hat (1 : Frac K) ∧ a⁻¹.1 ∈ hat (1 : Frac K) := by
  refine ⟨fun h => ⟨mem_hat_one.2 fun v => (h v).le, mem_hat_one.2 fun v =>
    (mem_U.1 (inv_mem h) v).le⟩, fun ⟨h1, h2⟩ v => le_antisymm (mem_hat_one.1 h1 v) ?_⟩
  have h : a.1 v * a⁻¹.1 v = 1 := congrArg (fun x : 𝔸ᶠ[K] => x v) a.mul_inv
  have := congrArg norm h
  rw [norm_mul, norm_one] at this
  nlinarith [mem_hat_one.1 h2 v, norm_nonneg (a.1 v), norm_nonneg (a⁻¹.1 v)]

lemma isOpen_U : IsOpen (U K : Set (Jf K)) := by
  have : (U K : Set (Jf K)) = Units.val ⁻¹' (hat (1 : Frac K) : Set 𝔸ᶠ[K]) ∩
      (fun a : Jf K => a⁻¹.1) ⁻¹' (hat (1 : Frac K) : Set 𝔸ᶠ[K]) := by
    ext a; exact mem_U_iff
  rw [this]
  exact ((isOpen_hat 1).preimage Units.continuous_val).inter
    ((isOpen_hat 1).preimage Units.continuous_coe_inv)

lemma t2 : T2Space 𝔸ᶠ[K] := by
  refine T2Space.of_injective_continuous
    (f := fun x : 𝔸ᶠ[K] => (fun v => x v : ∀ v : FinPlace K, v.adicCompletion K))
    DFunLike.coe_injective (continuous_pi fun v => RestrictedProduct.continuous_eval v)

lemma isCompact_hat : IsCompact (hat (1 : Frac K) : Set 𝔸ᶠ[K]) := by
  have e : (hat (1 : Frac K) : Set 𝔸ᶠ[K]) = {x | ∀ v, x v ∈ v.adicCompletionIntegers K} :=
    Set.ext fun x => mem_hat_one.trans (forall_congr' fun v => (mem_integers_iff v _).symm)
  rw [e]
  exact compact_box (R := fun v : FinPlace K => v.adicCompletion K)
    (A := fun v => (v.adicCompletionIntegers K : Set _)) (fun v => v.adicCompletionIntegers K)
    (fun v => (completions v).2.1) (Eventually.of_forall fun v => Subset.rfl)

/-- Step 1. The group `Ô^×` is compact. -/
lemma isCompact_U : IsCompact (U K : Set (Jf K)) := by
  have := t2 (K := K)
  have h := Units.isClosedEmbedding_embedProduct (α := 𝔸ᶠ[K]) |>.isCompact_preimage
    ((isCompact_hat (K := K)).prod ((isCompact_hat (K := K)).image MulOpposite.continuous_op))
  convert h using 1
  ext a
  refine mem_U_iff.trans ?_
  simp [Units.embedProduct]

instance : CompactSpace (U K) := isCompact_iff_compactSpace.1 isCompact_U

instance : Countable (Jf K ⧸ U K) := Cosets.countable_cosets (U K) isOpen_U

/-- Step 1. The invariant measure on `J_f`. -/
def muF (K : Type*) [Field K] [NumberField K] : Measure (Jf K) := Cosets.muf (U K)

instance : (muF K).IsMulLeftInvariant := inferInstanceAs (Cosets.muf (U K)).IsMulLeftInvariant

/-- Step 1. The measure on `J_f`: existence and uniqueness. -/
theorem existsUnique_muF : ∃! μ : Measure (Jf K), (∀ b : Jf K, μ.map (b * ·) = μ) ∧ μ (U K) = 1 :=
  ⟨muF K, ⟨Cosets.map_muf (U K), Cosets.muf_U (U K) isOpen_U⟩,
    fun μ h => Cosets.muf_unique (U K) isOpen_U μ h.1 h.2⟩

lemma muF_U : muF K (U K) = 1 := Cosets.muf_U (U K) isOpen_U

/-- The ideal of a finite idele. -/
def idl : Jf K →* Frac K where
  toFun a := ideal (MulEquiv.prodUnits.symm (1, a))
  map_one' := by rw [← Prod.one_eq_mk, map_one, map_one]
  map_mul' a b := by rw [← map_mul, ← map_mul]; simp

end Arche.Lessons.TateThesis.FiniteIdeles
