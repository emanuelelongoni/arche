import Mathlib.LinearAlgebra.Alternating.DomCoprod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.Tactic

/-! The product of alternating maps, and the product rule for the exterior derivative in the
form in which forms on manifolds use it. Products of linear functions are determinants, and the
rules are the expansions of a determinant along a row. -/

set_option linter.unusedSectionVars false
noncomputable section
open Matrix Finset
open scoped TensorProduct
namespace Arche.Lessons.ManifoldForms.Wedge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {k l : ℕ}

/-- Alternating functions of `k` vectors. -/
abbrev Λ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) := E [⋀^Fin k]→L[ℝ] ℝ

lemma expand {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ ℝ E) (f : (ι → E) →ₘₗ[ℝ] ℝ) (v : ι → E) :
    f v = ∑ s : ι → κ, (∏ i, b.repr (v i) (s i)) * f (fun i => b (s i)) := by
  conv_lhs => rw [show v = fun i => ∑ j, b.repr (v i) j • b j from funext fun i => (b.sum_repr _).symm]
  rw [f.map_sum]
  exact sum_congr rfl fun s _ => by rw [f.map_smul_univ, smul_eq_mul]; rfl

lemma cont {ι : Type*} [Finite ι] (f : (ι → E) →ₘₗ[ℝ] ℝ) : Continuous f := by
  classical
  have := Fintype.ofFinite ι
  let b := Module.finBasis ℝ E
  rw [show (f : (ι → E) → ℝ) = _ from funext fun v => expand b f v]
  refine continuous_finsetSum _ fun s _ => (continuous_finsetProd _ fun i _ => ?_).mul continuous_const
  exact ((b.coord (s i)).continuous_of_finiteDimensional).comp (continuous_apply i)

/-- The product, the sum over the shuffles. -/
def wedge (ω : Λ E k) (η : Λ E l) : Λ E (k + l) where
  toMultilinearMap := (((LinearMap.mul' ℝ ℝ).compAlternatingMap
    (ω.toAlternatingMap.domCoprod η.toAlternatingMap)).domDomCongr finSumFinEquiv).toMultilinearMap
  cont := cont _
  map_eq_zero_of_eq' := (((LinearMap.mul' ℝ ℝ).compAlternatingMap
    (ω.toAlternatingMap.domCoprod η.toAlternatingMap)).domDomCongr finSumFinEquiv).map_eq_zero_of_eq'

lemma wedge_def (ω : Λ E k) (η : Λ E l) (v : Fin (k + l) → E) : wedge ω η v =
    LinearMap.mul' ℝ ℝ (ω.toAlternatingMap.domCoprod η.toAlternatingMap (v ∘ finSumFinEquiv)) := rfl

/-- The formula with all permutations. -/
lemma wedge_apply (ω : Λ E k) (η : Λ E l) (v : Fin (k + l) → E) :
    (k.factorial * l.factorial : ℝ) * wedge ω η v = ∑ σ : Equiv.Perm (Fin k ⊕ Fin l),
      (Equiv.Perm.sign σ : ℝ) * (ω (fun i => v (finSumFinEquiv (σ (.inl i)))) *
        η fun i => v (finSumFinEquiv (σ (.inr i)))) := by
  have h := congrArg (fun a => LinearMap.mul' ℝ ℝ (a (v ∘ finSumFinEquiv)))
    (MultilinearMap.domCoprod_alternatization_eq ω.toAlternatingMap η.toAlternatingMap)
  simp only [Fintype.card_fin, smul_apply, map_nsmul] at h
  rw [wedge_def, ← Nat.cast_mul, ← nsmul_eq_mul, ← h, MultilinearMap.alternatization_apply, map_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, map_zsmul]
  simp [zsmul_eq_mul]

lemma wedge_add_left (a b : Λ E k) (η : Λ E l) : wedge (a + b) η = wedge a η + wedge b η := by
  ext v
  have h := congrArg (fun a => LinearMap.mul' ℝ ℝ (a (v ∘ finSumFinEquiv)))
    (map_add AlternatingMap.domCoprod' (a.toAlternatingMap ⊗ₜ[ℝ] η.toAlternatingMap)
      (b.toAlternatingMap ⊗ₜ η.toAlternatingMap))
  rw [← TensorProduct.add_tmul] at h
  simpa [wedge_def] using h

lemma wedge_smul_left (c : ℝ) (a : Λ E k) (η : Λ E l) : wedge (c • a) η = c • wedge a η := by
  ext v
  have h := congrArg (fun a => LinearMap.mul' ℝ ℝ (a (v ∘ finSumFinEquiv)))
    (map_smul AlternatingMap.domCoprod' c (a.toAlternatingMap ⊗ₜ[ℝ] η.toAlternatingMap))
  rw [TensorProduct.smul_tmul'] at h
  exact h.trans (map_smul (LinearMap.mul' ℝ ℝ) c _)

lemma wedge_add_right (a : Λ E k) (η θ : Λ E l) : wedge a (η + θ) = wedge a η + wedge a θ := by
  ext v
  have h := congrArg (fun a => LinearMap.mul' ℝ ℝ (a (v ∘ finSumFinEquiv)))
    (map_add AlternatingMap.domCoprod' (a.toAlternatingMap ⊗ₜ[ℝ] η.toAlternatingMap)
      (a.toAlternatingMap ⊗ₜ θ.toAlternatingMap))
  rw [← TensorProduct.tmul_add] at h
  simpa [wedge_def] using h

lemma wedge_smul_right (c : ℝ) (a : Λ E k) (η : Λ E l) : wedge a (c • η) = c • wedge a η := by
  ext v
  have h := congrArg (fun a => LinearMap.mul' ℝ ℝ (a (v ∘ finSumFinEquiv)))
    (map_smul AlternatingMap.domCoprod' c (a.toAlternatingMap ⊗ₜ[ℝ] η.toAlternatingMap))
  rw [← TensorProduct.tmul_smul] at h
  exact h.trans (map_smul (LinearMap.mul' ℝ ℝ) c _)

instance : FiniteDimensional ℝ (Λ E k) :=
  FiniteDimensional.of_injective (V₂ := (Fin k → E) →ₘₗ[ℝ] ℝ)
    { toFun := fun a => a.toMultilinearMap, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    fun _ _ h => ContinuousAlternatingMap.ext fun v => congrArg (fun m => m v) h

/-- The product as a continuous bilinear map. -/
def wedgeL (k l : ℕ) : Λ E k →L[ℝ] Λ E l →L[ℝ] Λ E (k + l) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => LinearMap.toContinuousLinearMap
        { toFun := wedge a, map_add' := wedge_add_right a, map_smul' := fun c => wedge_smul_right c a }
      map_add' := fun a b => by ext1 η; exact wedge_add_left a b η
      map_smul' := fun c a => by ext1 η; exact wedge_smul_left c a η }

@[simp] lemma wedgeL_apply (a : Λ E k) (η : Λ E l) : wedgeL k l a η = wedge a η := rfl

/-- The product of linear functions. -/
def word (f : Fin k → E →L[ℝ] ℝ) : Λ E k where
  toMultilinearMap := (MultilinearMap.alternatization
    ((MultilinearMap.mkPiAlgebra ℝ (Fin k) ℝ).compLinearMap fun i => (f i : E →ₗ[ℝ] ℝ))).toMultilinearMap
  cont := cont _
  map_eq_zero_of_eq' := (MultilinearMap.alternatization
    ((MultilinearMap.mkPiAlgebra ℝ (Fin k) ℝ).compLinearMap fun i => (f i : E →ₗ[ℝ] ℝ))).map_eq_zero_of_eq'

lemma word_apply (f : Fin k → E →L[ℝ] ℝ) (v : Fin k → E) :
    word f v = det (of fun i j => f i (v j)) := by
  change MultilinearMap.alternatization ((MultilinearMap.mkPiAlgebra ℝ (Fin k) ℝ).compLinearMap
    fun i => (f i : E →ₗ[ℝ] ℝ)) v = _
  rw [MultilinearMap.alternatization_apply, ← det_transpose, det_apply]
  exact sum_congr rfl fun σ _ => rfl

lemma word_wedge (f : Fin k → E →L[ℝ] ℝ) (g : Fin l → E →L[ℝ] ℝ) :
    wedge (word f) (word g) = word (Fin.append f g) := by
  ext v
  rw [wedge_def]
  let a := (MultilinearMap.mkPiAlgebra ℝ (Fin k) ℝ).compLinearMap fun i => (f i : E →ₗ[ℝ] ℝ)
  let b := (MultilinearMap.mkPiAlgebra ℝ (Fin l) ℝ).compLinearMap fun i => (g i : E →ₗ[ℝ] ℝ)
  change LinearMap.mul' ℝ ℝ (AlternatingMap.domCoprod (MultilinearMap.alternatization a)
    (MultilinearMap.alternatization b) (v ∘ finSumFinEquiv)) = _
  rw [← MultilinearMap.domCoprod_alternatization, MultilinearMap.alternatization_apply, map_sum,
    word_apply, ← det_transpose, ← det_submatrix_equiv_self finSumFinEquiv, det_apply]
  refine sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, map_zsmul, Units.smul_def]
  congr 1
  simp only [Fintype.prod_sum_type, a, b, submatrix_apply, transpose_apply, of_apply,
    finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.append_left, Fin.append_right]
  rfl

lemma word_wedge_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (ω : Λ E k) (η : Λ E l) (A : F →L[ℝ] E) : (wedge ω η).compContinuousLinearMap A =
      wedge (ω.compContinuousLinearMap A) (η.compContinuousLinearMap A) := by
  ext v
  have hk : (k.factorial * l.factorial : ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hk
  rw [wedge_apply]
  exact wedge_apply ω η (A ∘ v)

/-- Every alternating function is a combination of products of coordinates. -/
lemma span_words {κ : Type*} [Fintype κ] (b : Module.Basis κ ℝ E) (ω : Λ E k) :
    ω = ∑ s : Fin k → κ, ((k.factorial : ℝ)⁻¹ * ω (fun i => b (s i))) •
      word fun i => LinearMap.toContinuousLinearMap (b.coord (s i)) := by
  classical
  ext v
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hk
  have h := congrArg (fun a => a v) (AlternatingMap.coe_alternatization ω.toAlternatingMap)
  simp only [Fintype.card_fin, smul_apply, nsmul_eq_mul] at h
  refine h.symm.trans ?_
  rw [MultilinearMap.alternatization_apply]
  have e (σ : Equiv.Perm (Fin k)) := expand b ω.toMultilinearMap (v ∘ σ)
  have : ∀ σ : Equiv.Perm (Fin k), (MultilinearMap.domDomCongr σ
      (ω.toAlternatingMap : (Fin k → E) →ₘₗ[ℝ] ℝ)) v =
      ω.toMultilinearMap (v ∘ σ) := fun σ => rfl
  simp only [this, e, sum_apply, smul_apply,
    word_apply, smul_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [← det_transpose, det_apply, smul_eq_mul, mul_sum, mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  simp only [Units.smul_def, zsmul_eq_mul, transpose_apply, of_apply, Function.comp_apply]
  have e2 : (∏ i, LinearMap.toContinuousLinearMap (b.coord (s i)) (v (σ i))) =
      ∏ i, b.repr (v (σ i)) (s i) := rfl
  rw [e2]
  field_simp
  rfl

/-- The linear map `u ↦ ξ(u)·α`. -/
def tens (ξ : E →L[ℝ] ℝ) (α : Λ E k) : E →L[ℝ] Λ E k := ξ.smulRight α

/-- Expansion along the row of `ξ`. -/
lemma uncurry_word (ξ : E →L[ℝ] ℝ) (f : Fin (k + 1) → E →L[ℝ] ℝ) (i : Fin (k + 1)) (hi : f i = ξ) :
    ContinuousAlternatingMap.alternatizeUncurryFin (tens ξ (word fun j => f (i.succAbove j))) =
      (-1 : ℝ) ^ (i : ℕ) • word f := by
  ext v
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, smul_apply,
    word_apply, det_succ_row _ i, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have h2 : ((-1 : ℝ) ^ (i : ℕ)) * (-1) ^ (i : ℕ) = 1 := by rw [← mul_pow]; simp
  simp only [tens, ContinuousLinearMap.smulRight_apply, smul_apply,
    word_apply, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, smul_eq_mul, of_apply, hi,
    pow_add]
  have : (of fun a b => (f (i.succAbove a)) (j.removeNth v b)) =
      (of fun a b => (f a) (v b)).submatrix i.succAbove j.succAbove := by ext; rfl
  rw [this]
  linear_combination (-((-1) ^ (j : ℕ) * (ξ (v j) * det ((of fun a b => (f a) (v b)).submatrix
    i.succAbove j.succAbove)))) * h2

lemma tens_sum {κ : Type*} [Fintype κ] (b : Module.Basis κ ℝ E) (A : E →L[ℝ] Λ E k) :
    A = ∑ i, tens (LinearMap.toContinuousLinearMap (b.coord i)) (A (b i)) := by
  ext1 u
  conv_lhs => rw [← b.sum_repr u, map_sum]
  simp only [map_smul, sum_apply]
  rfl

lemma tens_add (ξ : E →L[ℝ] ℝ) (α β : Λ E k) : tens ξ (α + β) = tens ξ α + tens ξ β := by
  ext1 u; exact smul_add (ξ u) α β
lemma tens_smul (ξ : E →L[ℝ] ℝ) (c : ℝ) (α : Λ E k) : tens ξ (c • α) = c • tens ξ α := by
  ext1 u; exact smul_comm (ξ u) c α

/-- Two linear maps that agree on `ξ ⊗ (product of linear functions)` agree. -/
lemma ext_tens {V : Type*} [AddCommGroup V] [Module ℝ V] {S T : (E →L[ℝ] Λ E k) →ₗ[ℝ] V}
    (h : ∀ ξ f, S (tens ξ (word f)) = T (tens ξ (word f))) (A : E →L[ℝ] Λ E k) : S A = T A := by
  let b := Module.finBasis ℝ E
  rw [tens_sum b A, map_sum, map_sum]
  refine sum_congr rfl fun i _ => ?_
  let L (ξ : E →L[ℝ] ℝ) : Λ E k →ₗ[ℝ] (E →L[ℝ] Λ E k) :=
    { toFun := tens ξ
      map_add' := tens_add ξ
      map_smul' := tens_smul ξ }
  change S (L _ _) = T (L _ _)
  rw [span_words b (A (b i))]
  simp only [map_sum, map_smul]
  exact sum_congr rfl fun s _ => congrArg _ (h _ _)

def castΛ {p q : ℕ} (h : p = q) (ω : Λ E p) : Λ E q := h ▸ ω

lemma castΛ_apply {p q : ℕ} (h : p = q) (ω : Λ E p) (v : Fin q → E) :
    castΛ h ω v = ω (v ∘ Fin.cast h) := by subst h; rfl

lemma castΛ_word {p q : ℕ} (h : p = q) (f : Fin p → E →L[ℝ] ℝ) :
    castΛ h (word f) = word (f ∘ Fin.cast h.symm) := by subst h; rfl

lemma castΛ_add {p q : ℕ} (h : p = q) (a b : Λ E p) : castΛ h (a + b) = castΛ h a + castΛ h b := by
  subst h; rfl
lemma castΛ_smul {p q : ℕ} (h : p = q) (c : ℝ) (a : Λ E p) : castΛ h (c • a) = c • castΛ h a := by
  subst h; rfl

lemma deg (k l : ℕ) : k + 1 + l = k + l + 1 := by omega

open ContinuousAlternatingMap (alternatizeUncurryFin alternatizeUncurryFin_add alternatizeUncurryFin_smul) in
/-- The factor on the left is differentiated. -/
lemma uncurry_left (A : E →L[ℝ] Λ E k) (η : Λ E l) :
    alternatizeUncurryFin ((wedgeL k l).flip η ∘L A) =
      castΛ (deg k l) (wedge (alternatizeUncurryFin A) η) := by
  let b := Module.finBasis ℝ E
  let S (η : Λ E l) : (E →L[ℝ] Λ E k) →ₗ[ℝ] Λ E (k + l + 1) :=
    { toFun := fun A => alternatizeUncurryFin ((wedgeL k l).flip η ∘L A)
      map_add' := fun A B => by rw [ContinuousLinearMap.comp_add, alternatizeUncurryFin_add]
      map_smul' := fun c A => by rw [ContinuousLinearMap.comp_smul, alternatizeUncurryFin_smul]; rfl }
  let T (η : Λ E l) : (E →L[ℝ] Λ E k) →ₗ[ℝ] Λ E (k + l + 1) :=
    { toFun := fun A => castΛ (deg k l) (wedge (alternatizeUncurryFin A) η)
      map_add' := fun A B => by rw [alternatizeUncurryFin_add, wedge_add_left, castΛ_add]
      map_smul' := fun c A => by rw [alternatizeUncurryFin_smul, wedge_smul_left, castΛ_smul]; rfl }
  refine ext_tens (S := S η) (T := T η) (fun ξ f => ?_) A
  change alternatizeUncurryFin ((wedgeL k l).flip η ∘L tens ξ (word f)) =
    castΛ (deg k l) (wedge (alternatizeUncurryFin (tens ξ (word f))) η)
  have e1 : (wedgeL k l).flip η ∘L tens ξ (word f) = tens ξ (wedge (word f) η) := by
    ext1 u; exact wedge_smul_left _ _ _
  rw [e1]
  let S' : Λ E l →ₗ[ℝ] Λ E (k + l + 1) :=
    { toFun := fun η => alternatizeUncurryFin (tens ξ (wedge (word f) η))
      map_add' := fun a c => by
        rw [wedge_add_right, tens_add, alternatizeUncurryFin_add]
      map_smul' := fun r a => by
        rw [wedge_smul_right, tens_smul, alternatizeUncurryFin_smul]; rfl }
  let T' : Λ E l →ₗ[ℝ] Λ E (k + l + 1) :=
    { toFun := fun η => castΛ (deg k l) (wedge (alternatizeUncurryFin (tens ξ (word f))) η)
      map_add' := fun a c => by rw [wedge_add_right, castΛ_add]
      map_smul' := fun r a => by rw [wedge_smul_right, castΛ_smul]; rfl }
  change S' η = T' η
  rw [span_words b η, map_sum, map_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [map_smul, map_smul]
  congr 1
  change alternatizeUncurryFin (tens ξ (wedge (word f) (word _))) =
    castΛ (deg k l) (wedge (alternatizeUncurryFin (tens ξ (word f))) (word _))
  have h0 := uncurry_word ξ (Fin.cons ξ f : Fin (k + 1) → E →L[ℝ] ℝ) 0 rfl
  simp only [Fin.succAbove_zero, Fin.cons_succ, Fin.val_zero, pow_zero, one_smul] at h0
  rw [h0, word_wedge, word_wedge, castΛ_word]
  set g := fun i => LinearMap.toContinuousLinearMap (b.coord (s i))
  have h1 := uncurry_word ξ (Fin.cons ξ (Fin.append f g) : Fin (k + l + 1) → E →L[ℝ] ℝ) 0 rfl
  simp only [Fin.succAbove_zero, Fin.cons_succ, Fin.val_zero, pow_zero, one_smul] at h1
  rw [h1, Fin.append_cons]
  rfl

open ContinuousAlternatingMap (alternatizeUncurryFin alternatizeUncurryFin_add alternatizeUncurryFin_smul) in
/-- The factor on the right is differentiated: `ξ` moves past `k` factors. -/
lemma uncurry_right (ω : Λ E k) (B : E →L[ℝ] Λ E l) :
    alternatizeUncurryFin (wedgeL k l ω ∘L B) =
      (-1 : ℝ) ^ k • wedge (l := l + 1) ω (alternatizeUncurryFin B) := by
  let b := Module.finBasis ℝ E
  let S : (E →L[ℝ] Λ E l) →ₗ[ℝ] Λ E (k + l + 1) :=
    { toFun := fun A => alternatizeUncurryFin (wedgeL k l ω ∘L A)
      map_add' := fun A B => by rw [ContinuousLinearMap.comp_add, alternatizeUncurryFin_add]
      map_smul' := fun c A => by rw [ContinuousLinearMap.comp_smul, alternatizeUncurryFin_smul]; rfl }
  let T : (E →L[ℝ] Λ E l) →ₗ[ℝ] Λ E (k + l + 1) :=
    { toFun := fun A => (-1 : ℝ) ^ k • wedge (l := l + 1) ω (alternatizeUncurryFin A)
      map_add' := fun A B => by rw [alternatizeUncurryFin_add, wedge_add_right]; exact smul_add _ _ _
      map_smul' := fun c A => by
        rw [alternatizeUncurryFin_smul, wedge_smul_right, RingHom.id_apply]
        exact smul_comm _ _ _ }
  refine ext_tens (S := S) (T := T) (fun ξ g => ?_) B
  change alternatizeUncurryFin (wedgeL k l ω ∘L tens ξ (word g)) =
    (-1 : ℝ) ^ k • wedge (l := l + 1) ω (alternatizeUncurryFin (tens ξ (word g)))
  have e1 : wedgeL k l ω ∘L tens ξ (word g) = tens ξ (wedge ω (word g)) := by
    ext1 u; exact wedge_smul_right _ _ _
  rw [e1]
  let S' : Λ E k →ₗ[ℝ] Λ E (k + l + 1) :=
    { toFun := fun ω => alternatizeUncurryFin (tens ξ (wedge ω (word g)))
      map_add' := fun a c => by
        rw [wedge_add_left, tens_add, alternatizeUncurryFin_add]
      map_smul' := fun r a => by
        rw [wedge_smul_left, tens_smul, alternatizeUncurryFin_smul]; rfl }
  let T' : Λ E k →ₗ[ℝ] Λ E (k + l + 1) :=
    { toFun := fun ω => (-1 : ℝ) ^ k •
        wedge (l := l + 1) ω (alternatizeUncurryFin (tens ξ (word g)))
      map_add' := fun a c => by rw [wedge_add_left]; exact smul_add _ _ _
      map_smul' := fun r a => by rw [wedge_smul_left]; exact smul_comm _ _ _ }
  change S' ω = T' ω
  rw [span_words b ω, map_sum, map_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [map_smul, map_smul]
  congr 1
  set f := fun i => LinearMap.toContinuousLinearMap (b.coord (s i))
  change alternatizeUncurryFin (tens ξ (wedge (word f) (word g))) =
    (-1 : ℝ) ^ k • wedge (l := l + 1) (word f) (alternatizeUncurryFin (tens ξ (word g)))
  have h0 := uncurry_word ξ (Fin.cons ξ g : Fin (l + 1) → E →L[ℝ] ℝ) 0 rfl
  simp only [Fin.succAbove_zero, Fin.cons_succ, Fin.val_zero, pow_zero, one_smul] at h0
  rw [h0, word_wedge, word_wedge]
  let F : Fin (k + l + 1) → E →L[ℝ] ℝ := Fin.append (n := l + 1) f (Fin.cons ξ g : Fin (l + 1) → E →L[ℝ] ℝ)
  let i : Fin (k + l + 1) := ⟨k, by omega⟩
  have hi : F i = ξ := by
    have : i = Fin.natAdd k (0 : Fin (l + 1)) := rfl
    rw [this]; exact Fin.append_right (n := l + 1) f _ 0
  have hs : (fun j => F (i.succAbove j)) = Fin.append f g := by
    funext j
    refine Fin.addCases (fun a => ?_) (fun a => ?_) j
    · have : i.succAbove (Fin.castAdd l a) = Fin.castAdd (l + 1) a := by
        apply Fin.ext; rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, i])]; rfl
      rw [this, Fin.append_left]; exact Fin.append_left (n := l + 1) f _ a
    · have : i.succAbove (Fin.natAdd k a) = Fin.natAdd k a.succ := by
        apply Fin.ext; rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def, i])]; rfl
      rw [this, Fin.append_right]; exact Fin.append_right (n := l + 1) f _ a.succ
  have h1 := uncurry_word ξ F i hi
  rw [hs] at h1
  exact h1

/-- The product rule. -/
theorem leibniz {ω : E → Λ E k} {η : E → Λ E l} {s : Set E} {x : E}
    (hω : DifferentiableWithinAt ℝ ω s x) (hη : DifferentiableWithinAt ℝ η s x)
    (hs : UniqueDiffWithinAt ℝ s x) :
    extDerivWithin (fun y => wedge (ω y) (η y)) s x =
      castΛ (deg k l) (wedge (extDerivWithin ω s x) (η x)) +
      (-1 : ℝ) ^ k • wedge (l := l + 1) (ω x) (extDerivWithin η s x) := by
  have h := ((wedgeL k l).hasFDerivWithinAt_of_bilinear hω.hasFDerivWithinAt
    hη.hasFDerivWithinAt).fderivWithin hs
  have h' : fderivWithin ℝ (fun y => wedge (ω y) (η y)) s x = _ := h
  rw [extDerivWithin, h', ContinuousAlternatingMap.alternatizeUncurryFin_add]
  refine (add_comm _ _).trans ?_
  exact congrArg₂ (· + ·) (uncurry_left (fderivWithin ℝ ω s x) (η x))
    (uncurry_right (ω x) (fderivWithin ℝ η s x))

/-- The derivative commutes with pullbacks (`ana.forms.derivative` (c)), also at the border. -/
lemma pullback {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {a : E → Λ E k} {f : F → E}
    {s : Set F} {t : Set E} {x : F} (ha : DifferentiableWithinAt ℝ a t (f x))
    (hf : ContDiffWithinAt ℝ (⊤ : ℕ∞) f s x) (hs : UniqueDiffOn ℝ s) (hxc : x ∈ closure (interior s))
    (hxs : x ∈ s) (hst : Set.MapsTo f s t) :
    extDerivWithin (fun x => (a (f x)).compContinuousLinearMap (fderivWithin ℝ f s x)) s x =
      (extDerivWithin a t (f x)).compContinuousLinearMap (fderivWithin ℝ f s x) :=
  extDerivWithin_pullback ha hf (by simp) hs hxc hxs hst

end Arche.Lessons.ManifoldForms.Wedge
