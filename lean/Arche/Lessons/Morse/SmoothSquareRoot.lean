import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic

/-! A smooth square root of a family of symmetric forms (step 2 of top.morse.lemma.proof).
-/
noncomputable section
namespace Arche.Lessons.Morse.SmoothSquareRoot
open Topology Set
open scoped ContDiff

/-- The inverse function theorem for smooth maps, with a smooth inverse on an open set. -/
lemma smoothInverse {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} (ho : IsOpen U) {f : E → F}
    (hf : ContDiffOn ℝ ∞ f U) {a : E} (ha : a ∈ U) (e : E ≃L[ℝ] F)
    (hd : HasFDerivAt f (e : E →L[ℝ] F) a) :
    ∃ W V, IsOpen W ∧ IsOpen V ∧ a ∈ W ∧ W ⊆ U ∧ f a ∈ V ∧ BijOn f W V ∧
      ∃ g, MapsTo g V W ∧ InvOn g f W V ∧ ContDiffOn ℝ ∞ g V := by
  have smooth {x} (hx : x ∈ U) : ContDiffAt ℝ ∞ f x := hf.contDiffAt (ho.mem_nhds hx)
  let φ := (smooth ha).toOpenPartialHomeomorph f hd (by simp)
  have aφ : a ∈ φ.source := (smooth ha).mem_toOpenPartialHomeomorph_source hd (by simp)
  have cont : ContinuousAt (fderiv ℝ f) a := (smooth ha).continuousAt_fderiv (by simp)
  have inv : ∀ᶠ x in 𝓝 a, (fderiv ℝ f x).IsInvertible := by
    refine cont.eventually (ContinuousLinearMap.IsInvertible.eventually_nhds ?_)
    rw [hd.fderiv]
    exact ⟨e,rfl⟩
  obtain ⟨O,hO,oO,aO⟩ := eventually_nhds_iff.mp inv
  let W := φ.source ∩ (U ∩ O)
  have oW : IsOpen W := φ.open_source.inter (ho.inter oO)
  have oV : IsOpen (φ '' W) := φ.isOpen_image_of_subset_source oW inter_subset_left
  have left : LeftInvOn φ.symm φ W := fun x hx => φ.left_inv hx.1
  refine ⟨W,φ '' W,oW,oV,⟨aφ,ha,aO⟩,fun x hx => hx.2.1,mem_image_of_mem φ ⟨aφ,ha,aO⟩,
    left.injOn.bijOn_image,φ.symm,?_,⟨left,?_⟩,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    rwa [left hx]
  · rintro _ ⟨x,hx,rfl⟩
    exact congrArg φ (left hx)
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨c,hc⟩ := hO x hx.2.2
    refine (φ.contDiffAt_symm (f₀' := c) (φ.map_source hx.1) ?_ ?_).contDiffWithinAt
    · rw [left hx,hc]
      exact ((smooth hx.2.1).differentiableAt (by simp)).hasFDerivAt
    · rw [left hx]
      exact smooth hx.2.1

/-! Matrices are operators on a Euclidean space, and the transpose is the adjoint operator. -/
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- The transpose, as a continuous linear map. -/
def transpose : (X →L[ℝ] X) →L[ℝ] (X →L[ℝ] X) where
  toFun := ContinuousLinearMap.adjoint
  map_add' := map_add _
  map_smul' c C := by simp
  cont := ContinuousLinearMap.adjoint.continuous

@[simp] lemma transpose_twice (C : X →L[ℝ] X) : transpose (transpose C) = C :=
  ContinuousLinearMap.adjoint_adjoint C

lemma transpose_comp (B C : X →L[ℝ] X) : transpose (B.comp C) = (transpose C).comp (transpose B) :=
  ContinuousLinearMap.adjoint_comp B C

/-- The space of the symmetric matrices. -/
def SymMat (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] :
    Submodule ℝ (X →L[ℝ] X) where
  carrier := {B | transpose B = B}
  add_mem' ha hb := (map_add _ _ _).trans (congrArg₂ _ ha hb)
  zero_mem' := map_zero _
  smul_mem' _ _ ha := (map_smul _ _ _).trans (congrArg _ ha)

lemma mem_sym {B : X →L[ℝ] X} : B ∈ SymMat X ↔ transpose B = B := Iff.rfl

/-- The space `W` of all `C` for which `B₀C` is symmetric. -/
def Good (B₀ : X →L[ℝ] X) : Submodule ℝ (X →L[ℝ] X) :=
  (SymMat X).comap (ContinuousLinearMap.compL ℝ X X X B₀ : _ →ₗ[ℝ] _)

lemma mem_good {B₀ C : X →L[ℝ] X} : C ∈ Good B₀ ↔ B₀.comp C ∈ SymMat X := Iff.rfl

/-- Half the sum of a matrix and its transpose. On symmetric matrices it is the identity. -/
def symmetrise : (X →L[ℝ] X) →L[ℝ] SymMat X :=
  ContinuousLinearMap.codRestrict ((1/2 : ℝ) • (ContinuousLinearMap.id ℝ (X →L[ℝ] X) + transpose))
    (SymMat X) fun B => mem_sym.mpr (by
      change transpose ((1/2 : ℝ) • (B + transpose B)) = (1/2 : ℝ) • (B + transpose B)
      rw [map_smul,map_add,transpose_twice,add_comm])

lemma symmetrise_apply (B : X →L[ℝ] X) :
    (symmetrise B).val = (1/2 : ℝ) • (B + transpose B) := rfl

lemma symmetrise_of {B : X →L[ℝ] X} (h : B ∈ SymMat X) : (symmetrise B).val = B := by
  rw [symmetrise_apply,mem_sym.mp h,← two_smul ℝ B,smul_smul]
  norm_num

/-- The matrix `CᵀB₀C`. -/
def square (B₀ C : X →L[ℝ] X) : X →L[ℝ] X := (transpose C).comp (B₀.comp C)

lemma square_sym {B₀ : X →L[ℝ] X} (h : B₀ ∈ SymMat X) (C : X →L[ℝ] X) : square B₀ C ∈ SymMat X := by
  rw [mem_sym,square,transpose_comp,transpose_comp,transpose_twice,mem_sym.mp h]
  rfl

/-- The derivative of `C ↦ CᵀB₀C` at `1` is `Y ↦ YᵀB₀ + B₀Y`. -/
lemma squareDeriv (B₀ : X →L[ℝ] X) : ∃ D : (X →L[ℝ] X) →L[ℝ] (X →L[ℝ] X),
    HasFDerivAt (square B₀) D (ContinuousLinearMap.id ℝ X) ∧
    ∀ Y, D Y = (transpose Y).comp B₀ + B₀.comp Y := by
  let L := ContinuousLinearMap.compL ℝ X X X B₀
  have h := (transpose (X := X)).hasFDerivAt.clm_comp
    (L.hasFDerivAt (x := ContinuousLinearMap.id ℝ X))
  refine ⟨_,h,fun Y => ?_⟩
  have one : transpose (ContinuousLinearMap.id ℝ X) = ContinuousLinearMap.id ℝ X :=
    ContinuousLinearMap.adjoint_id
  ext u
  simp [L,one,add_comm]

lemma squareSmooth (B₀ : X →L[ℝ] X) : ContDiff ℝ ∞ (square B₀) :=
  (transpose (X := X)).contDiff.clm_comp (ContinuousLinearMap.compL ℝ X X X B₀).contDiff

/-- As `B₀` is invertible, `Y ↦ 2B₀Y` is an isomorphism from `W` to the symmetric matrices. -/
lemma double {B₀ : X →L[ℝ] X} (inv : B₀.IsInvertible) : ∃ e : Good B₀ ≃L[ℝ] SymMat X,
    ∀ Y, (e Y).val = (2 : ℝ) • B₀.comp Y.val := by
  obtain ⟨β,rfl⟩ := inv
  let T : Good (β : X →L[ℝ] X) →L[ℝ] SymMat X :=
    (((2:ℝ) • ContinuousLinearMap.compL ℝ X X X (β : X →L[ℝ] X)).comp (Good _).subtypeL).codRestrict
      (SymMat X) fun Y => (SymMat X).smul_mem 2 Y.property
  let S : SymMat X →L[ℝ] Good (β : X →L[ℝ] X) :=
    (((1/2:ℝ) • ContinuousLinearMap.compL ℝ X X X (β.symm : X →L[ℝ] X)).comp
      (SymMat X).subtypeL).codRestrict (Good _) fun Y => by
        rw [mem_good]
        convert (SymMat X).smul_mem (1/2) Y.property using 1
        ext u
        simp
  refine ⟨ContinuousLinearEquiv.ofContinuousLinearMap T S ?_ ?_,fun Y => rfl⟩
  · ext Y u
    simp [T,S]
  · ext Y u
    simp [T,S]

/-- Step 2. For the symmetric matrices `B` near `B₀` there is `C = G(B)` that depends smoothly on `B`
with `CᵀB₀C = B`, and `G(B₀) = 1`. -/
theorem squareRoot {B₀ : X →L[ℝ] X} (h₀ : B₀ ∈ SymMat X) (inv : B₀.IsInvertible) :
    ∃ N : Set (X →L[ℝ] X), IsOpen N ∧ B₀ ∈ N ∧ ∃ G : (X →L[ℝ] X) → X →L[ℝ] X,
      ContDiffOn ℝ ∞ G N ∧ G B₀ = ContinuousLinearMap.id ℝ X ∧
      ∀ B ∈ N, B ∈ SymMat X → square B₀ (G B) = B := by
  obtain ⟨e,he⟩ := double inv
  obtain ⟨D,hD,hD'⟩ := squareDeriv B₀
  have closed : IsClosed (Good B₀ : Set (X →L[ℝ] X)) :=
    isClosed_eq (transpose.comp (ContinuousLinearMap.compL ℝ X X X B₀)).continuous
      (ContinuousLinearMap.compL ℝ X X X B₀).continuous
  have : CompleteSpace (Good B₀) := closed.completeSpace_coe
  let one : Good B₀ := ⟨ContinuousLinearMap.id ℝ X,h₀⟩
  let F : Good B₀ → SymMat X := fun C => symmetrise (square B₀ C.val)
  have hF (C) : (F C).val = square B₀ C.val := symmetrise_of (square_sym h₀ _)
  have val : ContDiff ℝ ∞ (fun C : Good B₀ => C.val) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Good B₀) (F := X →L[ℝ] X) (Good B₀).subtypeL
  have half : ContDiff ℝ ∞ (symmetrise (X := X)) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := X →L[ℝ] X) (F := SymMat X) symmetrise
  have smooth : ContDiff ℝ ∞ F := half.comp ((squareSmooth B₀).comp val)
  have deriv : HasFDerivAt F (e : Good B₀ →L[ℝ] SymMat X) one := by
    have h := symmetrise.hasFDerivAt.comp one
      (HasFDerivAt.comp one (g := square B₀) hD (Good B₀).subtypeL.hasFDerivAt)
    convert! h using 1
    ext1 Y
    apply Subtype.ext
    -- `YᵀB₀ = B₀Y`, as `B₀Y` and `B₀` are symmetric
    have a : (transpose Y.val).comp B₀ = B₀.comp Y.val := by
      have := mem_sym.mp (mem_good.mp Y.property)
      rwa [transpose_comp,mem_sym.mp h₀] at this
    have b : D Y.val = (2 : ℝ) • B₀.comp Y.val := by rw [hD',a,two_smul]
    change (e Y).val = (symmetrise (D Y.val)).val
    have s : (2 : ℝ) • B₀.comp Y.val ∈ SymMat X := (SymMat X).smul_mem 2 Y.property
    rw [he,b,symmetrise_of s]
  obtain ⟨W,V,_,oV,oneW,_,FV,_,g,_,inv,sg⟩ :=
    smoothInverse isOpen_univ smooth.contDiffOn (mem_univ one) e deriv
  have start : symmetrise B₀ = F one := by
    apply Subtype.ext
    rw [symmetrise_of h₀,hF,square]
    have : transpose (ContinuousLinearMap.id ℝ X) = ContinuousLinearMap.id ℝ X :=
      ContinuousLinearMap.adjoint_id
    rw [this]
    rfl
  refine ⟨symmetrise ⁻¹' V,oV.preimage symmetrise.continuous,?_,fun B => (g (symmetrise B)).val,
    ?_,?_,fun B hB sB => ?_⟩
  · rw [mem_preimage,start]
    exact FV
  · exact val.comp_contDiffOn (sg.comp half.contDiffOn fun _ h => h)
  · change (g (symmetrise B₀)).val = _
    rw [start,inv.1 oneW]
  · have := congrArg Subtype.val (inv.2 hB)
    rwa [hF,symmetrise_of sB] at this

end Arche.Lessons.Morse.SmoothSquareRoot
