import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.Tactic
import Arche.Lessons.Differentials.Shared
import Arche.Lessons.Differentials.SquareZero

/-!
# The two exact sequences of differentials

Certificate of `ring.differentials.sequences.proof`. The maps are Mathlib's `mapBaseChange`
(`c ⊗ db ↦ c d(g b)`) and `map` (`dc ↦ dc`), and `δ`, which is constructed here. The exactness is
not taken from Mathlib: the cokernels are shown to have the universal property. For a formally
smooth algebra the identity is lifted to the ring `C ⊕ (C ⊗ Ω[B⁄A])`.
-/

namespace Arche.Lessons.Differentials.Sequences

open Arche.Lessons.Differentials KaehlerDifferential TensorProduct

universe u v w x

/-- If `X/U` with a derivation has the universal property of `Ω[C⁄R]` and the derivation is
compatible with `p : X → Ω[C⁄R]`, then `U` is the kernel of `p`. -/
theorem ker_eq_of_universal {R : Type u} {C X : Type v} [CommRing R] [CommRing C] [Algebra R C]
    [AddCommGroup X] [Module C X] [Module R X] [IsScalarTower R C X] (U : Submodule C X)
    (p : X →ₗ[C] Ω[C⁄R]) (hU : U ≤ LinearMap.ker p) (d : Derivation R C (X ⧸ U))
    (hd : IsUniversal.{u, v, v, v} d) (h : ∀ c, U.liftQ p hU (d c) = D R C c) :
    LinearMap.ker p = U := by
  obtain ⟨e, he⟩ := hd.equiv
  have h1 : (U.liftQ p hU).comp e.toLinearMap = LinearMap.id :=
    (isUniversal_D (Ω[C⁄R]) (D R C)).unique
      (fun c => by
        rw [LinearMap.comp_apply]
        exact (congrArg _ (he c)).trans (h c)) (fun c => rfl)
  refine le_antisymm (fun x hx => ?_) hU
  rw [← Submodule.Quotient.mk_eq_zero U]
  obtain ⟨y, hy⟩ := e.surjective (Submodule.Quotient.mk x)
  have h2 : U.liftQ p hU (e y) = y := LinearMap.congr_fun h1 y
  rw [hy, Submodule.liftQ_apply, LinearMap.mem_ker.1 hx] at h2
  rw [← hy, ← h2, map_zero]

section Chain

variable (A : Type u) (B : Type w) (C : Type v) [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra A C] [Algebra B C] [IsScalarTower A B C]

/-- Step 1: `Ω[C⁄A]/U` has the universal property of `Ω[C⁄B]`, where `U` is the image of the
first map. -/
theorem chain_universal :
    ∃ d : Derivation B C (Ω[C⁄A] ⧸ LinearMap.range (mapBaseChange A B C)),
      (∀ c, d c = Submodule.Quotient.mk (D A C c)) ∧ IsUniversal.{w, v, v, x} d := by
  set U := LinearMap.range (mapBaseChange A B C) with hUdef
  have hB (b : B) : D A C (algebraMap B C b) ∈ U :=
    ⟨1 ⊗ₜ D A B b, by rw [mapBaseChange_tmul, map_D, one_smul]⟩
  have hU : U = Submodule.span C (Set.range fun b : B => D A C (algebraMap B C b)) := by
    refine le_antisymm ?_ (Submodule.span_le.2 (by rintro _ ⟨b, rfl⟩; exact hB b))
    rintro _ ⟨t, rfl⟩
    induction t with
    | add s t hs ht => rw [map_add]; exact add_mem hs ht
    | tmul c y =>
      rw [mapBaseChange_tmul]
      refine Submodule.smul_mem _ c ?_
      have hy : y ∈ Submodule.span B (Set.range (D A B)) := by
        rw [span_range_derivation]; trivial
      induction hy using Submodule.span_induction with
      | mem y hy => obtain ⟨b, rfl⟩ := hy; rw [map_D]; exact Submodule.subset_span ⟨b, rfl⟩
      | zero => rw [map_zero]; exact zero_mem _
      | add s t _ _ hs ht => rw [map_add]; exact add_mem hs ht
      | smul b y _ hy =>
        rw [map_smul, ← algebraMap_smul C b]; exact Submodule.smul_mem _ _ hy
  let l : C →ₗ[B] (Ω[C⁄A] ⧸ U) :=
    { toFun := fun c => Submodule.Quotient.mk (D A C c)
      map_add' := fun x y => by rw [map_add, Submodule.Quotient.mk_add]
      map_smul' := fun b c => by
        rw [Algebra.smul_def, Derivation.leibniz, Submodule.Quotient.mk_add,
          Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul,
          (Submodule.Quotient.mk_eq_zero U).2 (hB b), smul_zero, add_zero, algebraMap_smul]
        rfl }
  let d : Derivation B C (Ω[C⁄A] ⧸ U) := Derivation.mk' l fun x y => by
    change Submodule.Quotient.mk (D A C (x * y)) = _
    rw [Derivation.leibniz]; rfl
  refine ⟨d, fun c => rfl, ?_⟩
  intro M _ _ _ _ D₀
  -- a derivation over `B` is a derivation over `A`
  let _ : Module A M := Module.compHom M (algebraMap A B)
  have : IsScalarTower A B M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower A C M := IsScalarTower.of_algebraMap_smul fun a m => by
    rw [IsScalarTower.algebraMap_apply A B C, algebraMap_smul]; rfl
  let D₁ : Derivation A C M := Derivation.mk' (D₀.toLinearMap.restrictScalars A) D₀.leibniz
  obtain ⟨l₁, h₁, hu⟩ := isUniversal_D M D₁
  have hle : U ≤ LinearMap.ker l₁ := by
    rw [hU, Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    exact (h₁ _).trans (D₀.map_algebraMap b)
  refine ⟨U.liftQ l₁ hle, h₁, fun l' hl' => ?_⟩
  refine Submodule.linearMap_qext _ ?_
  rw [Submodule.liftQ_mkQ]
  exact hu _ hl'

/-- **`ring.differentials.sequences` (a)**. -/
theorem chain_exact : Function.Exact (mapBaseChange A B C) (map A B C C) ∧
    Function.Surjective (map A B C C) := by
  obtain ⟨d, hd, hu⟩ := chain_universal A B C
  have hU : LinearMap.range (mapBaseChange A B C) ≤ LinearMap.ker (map A B C C) := by
    rintro _ ⟨t, rfl⟩
    induction t with
    | add s t hs ht => rw [map_add]; exact add_mem hs ht
    | tmul c y =>
      rw [mapBaseChange_tmul]
      refine Submodule.smul_mem _ c ?_
      have hy : y ∈ Submodule.span B (Set.range (D A B)) := by
        rw [span_range_derivation]; trivial
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨b, rfl⟩ := hy
        rw [LinearMap.mem_ker, map_D, map_D]
        exact (D B C).map_algebraMap b
      | zero => rw [map_zero]; exact zero_mem _
      | add s t _ _ hs ht => rw [map_add]; exact add_mem hs ht
      | smul b y _ hy =>
        rw [map_smul, ← algebraMap_smul C b]; exact Submodule.smul_mem _ _ hy
  constructor
  · rw [LinearMap.exact_iff]
    exact ker_eq_of_universal _ _ hU d hu fun c => by
      rw [hd, Submodule.liftQ_apply, map_D]; rfl
  · rw [← LinearMap.range_eq_top, eq_top_iff, ← span_range_derivation, Submodule.span_le]
    rintro _ ⟨c, rfl⟩
    exact ⟨D A C c, map_D A B C C c⟩

end Chain

section Quotient

variable (A : Type u) {B : Type v} [CommRing A] [CommRing B] [Algebra A B] (I : Ideal B)

theorem mk_smul_one (f : B) (hf : f ∈ I) (y : Ω[B⁄A]) :
    f • ((1 : B ⧸ I) ⊗ₜ[B] y) = 0 := by
  rw [TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
  have : algebraMap B (B ⧸ I) f = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hf
  rw [this, TensorProduct.zero_tmul]

/-- `f ↦ 1 ⊗ df` on `I` is linear: `1 ⊗ d(bf) = b ⊗ df + f ⊗ db = b ⊗ df`. -/
noncomputable def deltaI : I →ₗ[B] (B ⧸ I) ⊗[B] Ω[B⁄A] where
  toFun f := 1 ⊗ₜ D A B (f : B)
  map_add' x y := by rw [Submodule.coe_add, map_add, TensorProduct.tmul_add]
  map_smul' b f := by
    rw [Submodule.coe_smul, smul_eq_mul, Derivation.leibniz, TensorProduct.tmul_add,
      TensorProduct.tmul_smul, TensorProduct.tmul_smul, mk_smul_one A I f f.2, add_zero]
    rfl

/-- The map `δ : I/I² → C ⊗ Ω[B⁄A]` with `δ(f) = 1 ⊗ df`, linear over `C = B/I`. -/
noncomputable def delta : I.Cotangent →ₗ[B ⧸ I] (B ⧸ I) ⊗[B] Ω[B⁄A] :=
  LinearMap.extendScalarsOfSurjective (R := B) (S := B ⧸ I) Ideal.Quotient.mk_surjective
    (Ideal.Cotangent.lift (deltaI A I) fun x y => by
      change deltaI A I (x.1 • y) = 0
      rw [map_smul]
      exact mk_smul_one A I x x.2 _)

theorem delta_apply (f : I) : delta A I (I.toCotangent f) = 1 ⊗ₜ D A B (f : B) := rfl

/-- `b ↦ 1 ⊗ db`. -/
noncomputable def oneD : Derivation A B ((B ⧸ I) ⊗[B] Ω[B⁄A]) :=
  (TensorProduct.mk B (B ⧸ I) Ω[B⁄A] 1).compDer (D A B)

theorem oneD_apply (b : B) : oneD A I b = 1 ⊗ₜ D A B b := rfl

/-- The linear maps on `C ⊗ Ω[B⁄A]` correspond to the derivations of `B`. -/
theorem oneD_universal (M : Type x) [AddCommGroup M] [Module A M] [Module B M]
    [Module (B ⧸ I) M] [IsScalarTower B (B ⧸ I) M] [IsScalarTower A B M] (D₀ : Derivation A B M) :
    ∃! l : (B ⧸ I) ⊗[B] Ω[B⁄A] →ₗ[B ⧸ I] M, ∀ b, l (1 ⊗ₜ D A B b) = D₀ b := by
  obtain ⟨l₀, h₀, hu⟩ := isUniversal_D M D₀
  refine ⟨l₀.liftBaseChange (B ⧸ I), fun b => ?_, fun l hl => ?_⟩
  · rw [LinearMap.liftBaseChange_one_tmul, h₀]
  · apply (LinearMap.liftBaseChangeEquiv (B ⧸ I)).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    exact hu _ hl

/-- Step 2: the cokernel `W` of `δ` has the universal property of `Ω[C⁄A]`. -/
theorem quotient_universal :
    ∃ d : Derivation A (B ⧸ I) ((B ⧸ I) ⊗[B] Ω[B⁄A] ⧸ LinearMap.range (delta A I)),
      (∀ b, d (Ideal.Quotient.mk I b) = Submodule.Quotient.mk (1 ⊗ₜ D A B b)) ∧
      IsUniversal.{u, v, v, x} d := by
  set U := LinearMap.range (delta A I)
  obtain ⟨d, hd⟩ := exists_quotient_derivation (I := I)
    ((U.mkQ.restrictScalars B).compDer (oneD A I)) (fun f hf =>
      (Submodule.Quotient.mk_eq_zero U).2 ⟨I.toCotangent ⟨f, hf⟩, rfl⟩)
  have hd' (b : B) : d (Ideal.Quotient.mk I b) = Submodule.Quotient.mk (1 ⊗ₜ D A B b) := hd b
  refine ⟨d, hd', ?_⟩
  intro M _ _ _ _ D₀
  let _ : Module B M := Module.compHom M (Ideal.Quotient.mk I)
  have : IsScalarTower B (B ⧸ I) M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower A B M := IsScalarTower.of_algebraMap_smul fun a m =>
    algebraMap_smul (B ⧸ I) a m
  obtain ⟨D₁, h₁⟩ := exists_comp_quotient D₀
  obtain ⟨l₁, hl₁, hu⟩ := oneD_universal A I M D₁
  have hle : U ≤ LinearMap.ker l₁ := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨f, rfl⟩ := I.toCotangent_surjective t
    rw [LinearMap.mem_ker, delta_apply, hl₁, h₁, Ideal.Quotient.eq_zero_iff_mem.2 f.2, map_zero]
  refine ⟨U.liftQ l₁ hle, fun c => ?_, fun l' hl' => ?_⟩
  · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective c
    rw [hd', Submodule.liftQ_apply, hl₁, h₁]
  · refine Submodule.linearMap_qext _ ?_
    rw [Submodule.liftQ_mkQ]
    refine hu _ fun b => ?_
    rw [h₁, ← hl', hd']; rfl

/-- **`ring.differentials.sequences` (b)**. -/
theorem quotient_exact : Function.Exact (delta A I) (mapBaseChange A B (B ⧸ I)) ∧
    Function.Surjective (mapBaseChange A B (B ⧸ I)) := by
  obtain ⟨d, hd, hu⟩ := quotient_universal A I
  have hm (b : B) : mapBaseChange A B (B ⧸ I) (1 ⊗ₜ D A B b) =
      D A (B ⧸ I) (Ideal.Quotient.mk I b) := by
    rw [mapBaseChange_tmul, map_D, one_smul]; rfl
  constructor
  · rw [LinearMap.exact_iff]
    refine ker_eq_of_universal _ _ ?_ d hu fun c => ?_
    · rintro _ ⟨t, rfl⟩
      obtain ⟨f, rfl⟩ := I.toCotangent_surjective t
      rw [LinearMap.mem_ker, delta_apply, hm, Ideal.Quotient.eq_zero_iff_mem.2 f.2, map_zero]
    · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective c
      rw [hd, Submodule.liftQ_apply, hm]
  · rw [← LinearMap.range_eq_top, eq_top_iff, ← span_range_derivation, Submodule.span_le]
    rintro _ ⟨c, rfl⟩
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact ⟨1 ⊗ₜ D A B b, hm b⟩

theorem cotangent_mul (m m' : I.Cotangent) :
    I.cotangentToQuotientSquare m * I.cotangentToQuotientSquare m' = 0 := by
  obtain ⟨f, rfl⟩ := I.toCotangent_surjective m
  obtain ⟨g, rfl⟩ := I.toCotangent_surjective m'
  change Ideal.Quotient.mk (I ^ 2) f.1 * Ideal.Quotient.mk (I ^ 2) g.1 = 0
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, pow_two]
  exact Ideal.mul_mem_mul f.2 g.2

theorem cotangent_smul (b : B) (m : I.Cotangent) :
    I.cotangentToQuotientSquare (b • m) =
      Ideal.Quotient.mkₐ A (I ^ 2) b * I.cotangentToQuotientSquare m := by
  rw [map_smul, Algebra.smul_def]; rfl

/-- The map `B/I² → B/I`. -/
noncomputable def toQuot : (B ⧸ I ^ 2) →ₐ[A] (B ⧸ I) :=
  Ideal.Quotient.factorₐ A (Ideal.pow_le_self two_ne_zero)

theorem toQuot_mk (b : B) : toQuot A I (Ideal.Quotient.mk (I ^ 2) b) = Ideal.Quotient.mk I b := rfl

/-- Step 3, from a left inverse of `δ` to a section: `π - D` is `0` on `I`. -/
theorem section_of_leftInverse (r : (B ⧸ I) ⊗[B] Ω[B⁄A] →ₗ[B ⧸ I] I.Cotangent)
    (hr : r ∘ₗ delta A I = LinearMap.id) :
    ∃ s : (B ⧸ I) →ₐ[A] (B ⧸ I ^ 2), (toQuot A I).comp s = AlgHom.id A (B ⧸ I) := by
  let D₀ : Derivation A B I.Cotangent := (r.restrictScalars B).compDer (oneD A I)
  have hD (f : B) (hf : f ∈ I) : D₀ f = I.toCotangent ⟨f, hf⟩ :=
    LinearMap.congr_fun hr (I.toCotangent ⟨f, hf⟩)
  obtain ⟨χ, hχ⟩ := SquareZero.exists_algHom_add (Ideal.Quotient.mkₐ A (I ^ 2))
    I.cotangentToQuotientSquare.toAddMonoidHom (cotangent_smul A I) (cotangent_mul I) (-D₀)
  have h0 (f : B) (hf : f ∈ I) : χ f = 0 := by
    rw [hχ, neg_apply, map_neg, hD f hf]
    exact add_neg_cancel _
  refine ⟨Ideal.Quotient.liftₐ I χ h0, AlgHom.ext fun c => ?_⟩
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective c
  change toQuot A I (χ b) = Ideal.Quotient.mk I b
  obtain ⟨g, hg⟩ := I.toCotangent_surjective ((-D₀) b)
  rw [hχ, map_add, ← hg]
  change Ideal.Quotient.mk I b + Ideal.Quotient.mk I g.1 = _
  rw [Ideal.Quotient.eq_zero_iff_mem.2 g.2, add_zero]

/-- Step 3, from a section to a left inverse of `δ`: `D(b) = π(b) - s(b)`. -/
theorem leftInverse_of_section (s : (B ⧸ I) →ₐ[A] (B ⧸ I ^ 2))
    (hs : (toQuot A I).comp s = AlgHom.id A (B ⧸ I)) :
    ∃ r : (B ⧸ I) ⊗[B] Ω[B⁄A] →ₗ[B ⧸ I] I.Cotangent, r ∘ₗ delta A I = LinearMap.id := by
  have hs' (c : B ⧸ I) : toQuot A I (s c) = c := AlgHom.congr_fun hs c
  obtain ⟨D₀, hD⟩ := SquareZero.exists_derivation (Ideal.Quotient.mkₐ A (I ^ 2))
    (s.comp (Ideal.Quotient.mkₐ A I)) I.cotangentToQuotientSquare.toAddMonoidHom
    I.cotangentToQuotientSquare_injective (cotangent_smul A I) (cotangent_mul I) (fun b => by
      obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (s (Ideal.Quotient.mk I b))
      have hxb : x - b ∈ I := by
        rw [← Ideal.Quotient.eq, ← toQuot_mk A I x, hx, hs']
      refine ⟨I.toCotangent ⟨x - b, hxb⟩, ?_⟩
      change Ideal.Quotient.mk (I ^ 2) (x - b) = s (Ideal.Quotient.mk I b) - Ideal.Quotient.mk _ b
      rw [map_sub, hx])
  obtain ⟨r, hr, -⟩ := oneD_universal A I I.Cotangent (-D₀)
  refine ⟨r, LinearMap.ext fun t => ?_⟩
  obtain ⟨f, rfl⟩ := I.toCotangent_surjective t
  apply I.cotangentToQuotientSquare_injective
  rw [LinearMap.comp_apply, delta_apply, hr, neg_apply, map_neg]
  refine (congrArg Neg.neg (hD f)).trans ?_
  change -(s (Ideal.Quotient.mk I f.1) - Ideal.Quotient.mk (I ^ 2) f.1) =
    Ideal.Quotient.mk (I ^ 2) f.1
  rw [Ideal.Quotient.eq_zero_iff_mem.2 f.2, map_zero, zero_sub, neg_neg]

/-- **`ring.differentials.sequences` (c)**. -/
theorem leftInverse_iff_section :
    (∃ r : (B ⧸ I) ⊗[B] Ω[B⁄A] →ₗ[B ⧸ I] I.Cotangent, r ∘ₗ delta A I = LinearMap.id) ↔
    ∃ s : (B ⧸ I) →ₐ[A] (B ⧸ I ^ 2), (toQuot A I).comp s = AlgHom.id A (B ⧸ I) :=
  ⟨fun ⟨r, hr⟩ => section_of_leftInverse A I r hr, fun ⟨s, hs⟩ => leftInverse_of_section A I s hs⟩

end Quotient

section Smooth

variable (A : Type u) (B : Type w) (C : Type v) [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra B C]

/-- The ring `R = C ⊕ N` with `N = C ⊗ Ω[B⁄A]` and `(c, n)(c', n') = (cc', cn' + c'n)`. It is a
type of its own because its structure as a `B`-algebra is not the one of `TrivSqZeroExt`. -/
def Pairs : Type max v w := TrivSqZeroExt C (C ⊗[B] Ω[B⁄A])

noncomputable instance : CommRing (Pairs A B C) :=
  inferInstanceAs (CommRing (TrivSqZeroExt C (C ⊗[B] Ω[B⁄A])))

/-- The projection `R → C`. -/
noncomputable def fstR : Pairs A B C →+* C :=
  (TrivSqZeroExt.fstHom C C (C ⊗[B] Ω[B⁄A])).toRingHom

/-- The second component `R → N`. -/
noncomputable def sndR : Pairs A B C →+ C ⊗[B] Ω[B⁄A] :=
  (TrivSqZeroExt.sndHom C (C ⊗[B] Ω[B⁄A])).toAddMonoidHom

theorem sndR_mul (x y : Pairs A B C) :
    sndR A B C (x * y) = fstR A B C x • sndR A B C y + fstR A B C y • sndR A B C x :=
  (TrivSqZeroExt.snd_mul (M := C ⊗[B] Ω[B⁄A]) x y).trans
    (congrArg _ (op_smul_eq_smul (fstR A B C y) (sndR A B C x)))

/-- `N` is an ideal with the square `0`. -/
theorem ker_fstR_sq : RingHom.ker (fstR A B C) ^ 2 = ⊥ := by
  rw [eq_bot_iff, pow_two, Ideal.mul_le]
  intro x hx y hy
  rw [Ideal.mem_bot]
  refine TrivSqZeroExt.ext ?_ ?_
  · change fstR A B C (x * y) = 0
    rw [map_mul, RingHom.mem_ker.1 hx, zero_mul]
  · change sndR A B C (x * y) = 0
    rw [sndR_mul, RingHom.mem_ker.1 hx, RingHom.mem_ker.1 hy, zero_smul, zero_smul, add_zero]

variable [Algebra A C] [IsScalarTower A B C]

/-- `b ↦ (g b, 1 ⊗ db)` is a homomorphism `B → R`, because `b ↦ 1 ⊗ db` is a derivation. -/
theorem exists_structure : ∃ χ : B →+* Pairs A B C, ∀ b,
    fstR A B C (χ b) = algebraMap B C b ∧ sndR A B C (χ b) = 1 ⊗ₜ D A B b := by
  let j : C ⊗[B] Ω[B⁄A] →+ TrivSqZeroExt C (C ⊗[B] Ω[B⁄A]) :=
    (TrivSqZeroExt.inrHom C (C ⊗[B] Ω[B⁄A])).toAddMonoidHom
  let ψ : B →ₐ[A] TrivSqZeroExt C (C ⊗[B] Ω[B⁄A]) :=
    (TrivSqZeroExt.inlAlgHom A C (C ⊗[B] Ω[B⁄A])).comp (IsScalarTower.toAlgHom A B C)
  obtain ⟨χ, hχ⟩ := SquareZero.exists_algHom_add ψ j
    (fun b m => by
      rw [← algebraMap_smul C b m]
      exact (TrivSqZeroExt.inl_mul_inr (algebraMap B C b) m).symm)
    (fun m m' => TrivSqZeroExt.inr_mul_inr _ _ _)
    ((TensorProduct.mk B C Ω[B⁄A] 1).compDer (D A B))
  refine ⟨χ.toRingHom, fun b => ⟨?_, ?_⟩⟩
  · exact (congrArg TrivSqZeroExt.fst (hχ b)).trans (add_zero _)
  · exact (congrArg TrivSqZeroExt.snd (hχ b)).trans (zero_add _)

/-- A homomorphism `c ↦ (c, D c)` from `C` to `R` that is `b ↦ (g b, 1 ⊗ db)` on `B` gives an
`A`-derivation `D`, by the product in `R`. -/
theorem exists_derivation_of_section (s : C →+* Pairs A B C) (hs : ∀ c, fstR A B C (s c) = c)
    (hB : ∀ b, sndR A B C (s (algebraMap B C b)) = 1 ⊗ₜ D A B b) :
    ∃ D₀ : Derivation A C (C ⊗[B] Ω[B⁄A]), ∀ b, D₀ (algebraMap B C b) = 1 ⊗ₜ D A B b := by
  have hmul (x y : C) : sndR A B C (s (x * y)) =
      x • sndR A B C (s y) + y • sndR A B C (s x) := by
    rw [map_mul, sndR_mul, hs, hs]
  have hA (a : A) : sndR A B C (s (algebraMap A C a)) = 0 := by
    rw [IsScalarTower.algebraMap_apply A B C, hB, Derivation.map_algebraMap,
      TensorProduct.tmul_zero]
  let l : C →ₗ[A] C ⊗[B] Ω[B⁄A] :=
    { toFun := fun c => sndR A B C (s c)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun a c => by
        rw [Algebra.smul_def, hmul, hA, smul_zero, add_zero, algebraMap_smul, RingHom.id_apply] }
  exact ⟨Derivation.mk' l hmul, hB⟩

omit [Algebra A B] [Algebra A C] [IsScalarTower A B C] in
/-- Step 4, the lifting. A homomorphism `χ : B → R` over `C` makes `R` a `B`-algebra and
`π : R → R/N = C` a homomorphism of `B`-algebras. If `N² = 0`, the identity of `C` has a lifting
`C → R` that agrees with `χ` on `B`. -/
theorem exists_lift_id {R : Type x} [CommRing R] (h : Smooth'.{w, v, x} B C) (χ : B →+* R)
    (π : R →+* C) (hπ : Function.Surjective π) (hN : RingHom.ker π ^ 2 = ⊥)
    (hχ : ∀ b, π (χ b) = algebraMap B C b) :
    ∃ s : C →+* R, (∀ c, π (s c) = c) ∧ ∀ b, s (algebraMap B C b) = χ b := by
  let _ : Algebra B R := χ.toAlgebra
  let p : R →ₐ[B] C := { π with commutes' := hχ }
  let e : (R ⧸ RingHom.ker π) ≃ₐ[B] C := Ideal.quotientKerAlgEquivOfSurjective (f := p) hπ
  have he (x : R) : e (Ideal.Quotient.mk _ x) = π x := rfl
  obtain ⟨s, hs⟩ := h R (RingHom.ker π) hN e.symm.toAlgHom
  refine ⟨s.toRingHom, fun c => ?_, s.commutes⟩
  have h1 := congrArg e (hs c)
  rw [he] at h1
  exact h1.trans (e.apply_symm_apply c)

/-- **`ring.differentials.sequences` (d)**, step 4: the linear map `r` with `r(dc) = D(c)` is a
left inverse, since it sends `c d(g b)` to `c D(g b) = c ⊗ db`. -/
theorem leftInverse_of_smooth (h : Smooth'.{w, v, max v w} B C) :
    ∃ r : Ω[C⁄A] →ₗ[C] C ⊗[B] Ω[B⁄A], r ∘ₗ mapBaseChange A B C = LinearMap.id := by
  obtain ⟨χ, hχ⟩ := exists_structure A B C
  obtain ⟨s, hs, hsB⟩ := exists_lift_id B C h χ (fstR A B C) (fun c => ⟨TrivSqZeroExt.inl c, rfl⟩)
    (ker_fstR_sq A B C) fun b => (hχ b).1
  obtain ⟨D₀, hD⟩ := exists_derivation_of_section A B C s hs fun b => by rw [hsB, (hχ b).2]
  obtain ⟨r, hr, -⟩ := isUniversal_D _ D₀
  refine ⟨r, LinearMap.ext fun t => ?_⟩
  rw [LinearMap.comp_apply, LinearMap.id_apply]
  induction t with
  | add s t hs ht => rw [map_add, map_add, hs, ht]
  | tmul c y =>
    have hy : y ∈ Submodule.span B (Set.range (D A B)) := by
      rw [span_range_derivation]; trivial
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, rfl⟩ := hy
      rw [mapBaseChange_tmul, map_D, map_smul, hr, hD, TensorProduct.smul_tmul', smul_eq_mul,
        mul_one]
    | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero]
    | add s t _ _ hs ht => rw [TensorProduct.tmul_add, map_add, map_add, hs, ht]
    | smul b y _ hy =>
      rw [TensorProduct.tmul_smul, ← algebraMap_smul C b, map_smul, map_smul, hy]

end Smooth

/-- The certificate of `ring.differentials.sequences.proof`: parts (a) to (d). In (d) the liftings
are asked for test algebras in the universe of `C ⊗ Ω[B⁄A]`. -/
theorem certificate :
    (∀ (A : Type u) (B : Type w) (C : Type v) [CommRing A] [CommRing B] [CommRing C]
      [Algebra A B] [Algebra A C] [Algebra B C] [IsScalarTower A B C],
      (∀ (c : C) (b : B), mapBaseChange A B C (c ⊗ₜ D A B b) = c • D A C (algebraMap B C b)) ∧
      (∀ c : C, map A B C C (D A C c) = D B C c) ∧
      Function.Exact (mapBaseChange A B C) (map A B C C) ∧
      Function.Surjective (map A B C C)) ∧
    (∀ (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B] (I : Ideal B),
      (∀ f : I, delta A I (I.toCotangent f) = 1 ⊗ₜ D A B (f : B)) ∧
      Function.Exact (delta A I) (mapBaseChange A B (B ⧸ I)) ∧
      Function.Surjective (mapBaseChange A B (B ⧸ I)) ∧
      ((∃ r : (B ⧸ I) ⊗[B] Ω[B⁄A] →ₗ[B ⧸ I] I.Cotangent, r ∘ₗ delta A I = LinearMap.id) ↔
        ∃ s : (B ⧸ I) →ₐ[A] (B ⧸ I ^ 2), (toQuot A I).comp s = AlgHom.id A (B ⧸ I))) ∧
    (∀ (A : Type u) (B : Type w) (C : Type v) [CommRing A] [CommRing B] [CommRing C]
      [Algebra A B] [Algebra A C] [Algebra B C] [IsScalarTower A B C],
      Smooth'.{w, v, max v w} B C →
      (∃ r : Ω[C⁄A] →ₗ[C] C ⊗[B] Ω[B⁄A], r ∘ₗ mapBaseChange A B C = LinearMap.id) ∧
      Function.Injective (mapBaseChange A B C)) :=
  ⟨fun A B C _ _ _ _ _ _ _ => ⟨fun c b => by rw [mapBaseChange_tmul, map_D],
      fun c => map_D A B C C c, chain_exact A B C⟩,
    fun A B _ _ _ I => ⟨delta_apply A I, (quotient_exact A I).1, (quotient_exact A I).2,
      leftInverse_iff_section A I⟩,
    fun A B C _ _ _ _ _ _ _ h => by
      obtain ⟨r, hr⟩ := leftInverse_of_smooth A B C h
      exact ⟨⟨r, hr⟩, Function.LeftInverse.injective (g := r) (LinearMap.congr_fun hr)⟩⟩

end Arche.Lessons.Differentials.Sequences
