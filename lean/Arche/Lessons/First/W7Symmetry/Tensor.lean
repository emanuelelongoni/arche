import Arche.Lessons.Galois.Independence
import Arche.Lessons.Galois.Equivalent

/-!
# After a change of base a Galois extension is a product

Certifies `fld.symmetry.tensor.proof`. For a finite extension `L/K` with the group `G` of
automorphisms, `L ⊗ L → ∏_G L`, `a ⊗ b ↦ (a g(b))_g`, is a surjective homomorphism, and it is
bijective exactly if `L/K` is Galois.
-/

namespace Arche.Lessons.First.W7Symmetry.Tensor

open TensorProduct Module IntermediateField

section
variable (K L : Type*) [Field K] [Field L] [Algebra K L]

/-- Step 1. The expression `(a g(b))_g` is linear in `a` (over `L`) and in `b` (over `K`). -/
def pairing : L →ₗ[L] L →ₗ[K] ((L ≃ₐ[K] L) → L) :=
  LinearMap.mk₂' L K (fun a b g => a * g b)
    (fun a a' b => funext fun g => add_mul a a' (g b))
    (fun c a b => funext fun g => mul_assoc c a (g b))
    (fun a b b' => funext fun g => by simp [mul_add])
    (fun c a b => funext fun g => by simp [Algebra.smul_def, mul_left_comm])

/-- Step 1. The linear map on the tensor product that the bilinear map defines. -/
noncomputable def linear : L ⊗[K] L →ₗ[L] ((L ≃ₐ[K] L) → L) :=
  AlgebraTensorModule.lift (pairing K L)

theorem linear_tmul (a b : L) : linear K L (a ⊗ₜ b) = fun g => a * g b := rfl

/-- Step 1. The product goes to the product, first for pure tensors. -/
theorem linear_mul (x y : L ⊗[K] L) : linear K L (x * y) = linear K L x * linear K L y := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => rw [add_mul, map_add, map_add, hx, hx', add_mul]
  | tmul a b =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => rw [mul_add, map_add, map_add, hy, hy', mul_add]
    | tmul a' b' =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, linear_tmul, linear_tmul, linear_tmul]
      funext g
      simp only [Pi.mul_apply, map_mul]
      ring

/-- Step 1. The homomorphism `Φ` of rings, linear over `L`. -/
noncomputable def Φ : L ⊗[K] L →ₐ[L] ((L ≃ₐ[K] L) → L) :=
  AlgHom.ofLinearMap (linear K L)
    (by rw [Algebra.TensorProduct.one_def, linear_tmul]; funext g; simp) (linear_mul K L)

theorem Φ_tmul (a b : L) (g : L ≃ₐ[K] L) : Φ K L (a ⊗ₜ b) g = a * g b := rfl

variable [FiniteDimensional K L]

/-- Step 2. If the image `W` were not everything, a linear form `∑ c_g w_g ≠ 0` would vanish on it,
and the elements `Φ(1 ⊗ b)` would give a relation between the automorphisms. -/
theorem surjective : Function.Surjective (Φ K L) := by
  classical
  rw [← AlgHom.coe_toLinearMap, ← LinearMap.range_eq_top]
  by_contra hW
  obtain ⟨f, hf, hWf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hW)
  let c : (L ≃ₐ[K] L) → L := fun g => f (Pi.single g 1)
  have form (w : (L ≃ₐ[K] L) → L) : f w = ∑ g, c g * w g := by
    conv_lhs => rw [← Finset.univ_sum_single w]
    rw [map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    have : Pi.single g (w g) = w g • (Pi.single g 1 : (L ≃ₐ[K] L) → L) := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this, map_smul, smul_eq_mul, mul_comm]
  have relation (b : L) : ∑ g, c g * g b = 0 := by
    have h : f (Φ K L (1 ⊗ₜ b)) = 0 := hWf ⟨1 ⊗ₜ b, rfl⟩
    simpa [form, Φ_tmul] using h
  have hc := Galois.Independence.characters
    (fun g : L ≃ₐ[K] L => (g : L →* L))
    (fun _ _ e => AlgEquiv.ext fun x => DFunLike.congr_fun e x) Finset.univ c relation
  apply hf
  refine LinearMap.ext fun w => ?_
  rw [form, LinearMap.zero_apply]
  exact Finset.sum_eq_zero fun g hg => by rw [hc g hg, zero_mul]

/-- Step 3. The elements `1 ⊗ b_i` are a basis over `L`, so the dimension is `[L : K]`. -/
theorem dimension : finrank L (L ⊗[K] L) = finrank K L := by
  have b := Module.finBasis K L
  exact (finrank_eq_card_basis (Algebra.TensorProduct.basis L b)).trans
    (finrank_eq_card_basis b).symm

theorem dimension_target : finrank L ((L ≃ₐ[K] L) → L) = Nat.card (L ≃ₐ[K] L) := by
  rw [finrank_pi, Nat.card_eq_fintype_card]

/-- Step 3. A surjective linear map is bijective exactly if the dimensions are equal. -/
theorem bijective_iff_card :
    Function.Bijective (Φ K L) ↔ Nat.card (L ≃ₐ[K] L) = finrank K L := by
  constructor
  · intro h
    rw [← dimension K L, ← dimension_target K L]
    exact (LinearEquiv.ofBijective (Φ K L).toLinearMap h).finrank_eq.symm
  · intro h
    refine ⟨?_, surjective K L⟩
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (Φ K L).toLinearMap) ?_).2 (surjective K L)
    rw [dimension, dimension_target, h]

theorem bijective_iff_galois :
    Function.Bijective (Φ K L) ↔ fixedField (⊤ : Subgroup (L ≃ₐ[K] L)) = ⊥ :=
  (bijective_iff_card K L).trans ((Galois.Equivalent.equivalent K L).2.out 2 1)

end

/-! ### The example `ℂ/ℝ` -/

theorem complex_group (g : ℂ ≃ₐ[ℝ] ℂ) : g = AlgEquiv.refl ∨ g = Complex.conjAe := by
  rcases Complex.real_algHom_eq_id_or_conj (g : ℂ →ₐ[ℝ] ℂ) with h | h
  · exact Or.inl (AlgEquiv.ext fun z => DFunLike.congr_fun h z)
  · exact Or.inr (AlgEquiv.ext fun z => DFunLike.congr_fun h z)

theorem conj_ne : (AlgEquiv.refl : ℂ ≃ₐ[ℝ] ℂ) ≠ Complex.conjAe := by
  intro h
  have := congrArg Complex.im (DFunLike.congr_fun h Complex.I)
  norm_num at this

theorem complex_card : Nat.card (ℂ ≃ₐ[ℝ] ℂ) = 2 := by
  classical
  have : (Finset.univ : Finset (ℂ ≃ₐ[ℝ] ℂ)) = {AlgEquiv.refl, Complex.conjAe} := by
    ext g
    simpa using complex_group g
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, this, Finset.card_pair conj_ne]

/-- `a ⊗ b ↦ (a b, a b̄)` is an isomorphism `ℂ ⊗ ℂ ≅ ℂ × ℂ`. -/
theorem complex : ∃ e : ℂ ⊗[ℝ] ℂ ≃ₐ[ℂ] ℂ × ℂ,
    ∀ a b : ℂ, e (a ⊗ₜ b) = (a * b, a * (starRingEnd ℂ) b) := by
  classical
  have hΦ := (bijective_iff_card ℝ ℂ).2 (complex_card.trans Complex.finrank_real_complex.symm)
  let two : ((ℂ ≃ₐ[ℝ] ℂ) → ℂ) →ₐ[ℂ] ℂ × ℂ :=
    (Pi.evalAlgHom ℂ (fun _ => ℂ) AlgEquiv.refl).prod (Pi.evalAlgHom ℂ (fun _ => ℂ) Complex.conjAe)
  have htwo : Function.Bijective two := by
    refine ⟨fun v w h => funext fun g => ?_, fun z => ⟨fun g => if g = AlgEquiv.refl then z.1
      else z.2, Prod.ext (ite_eq_left rfl) (ite_eq_right conj_ne.symm)⟩⟩
    rcases complex_group g with rfl | rfl
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  exact ⟨AlgEquiv.ofBijective (two.comp (Φ ℝ ℂ)) (htwo.comp hΦ), fun _ _ => rfl⟩

/-- `fld.symmetry.tensor.proof`. There is exactly one additive map `Φ` with
`Φ(a ⊗ b) = (a g(b))_g`; it is a homomorphism of rings, linear over `L`, and surjective; and it is
bijective if and only if `L/K` is Galois, that is, if the elements fixed by all automorphisms are
those of `K`. The example `ℂ/ℝ` is included. -/
theorem tensor (K L : Type*) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] :
    (∃ Φ : L ⊗[K] L →ₐ[L] ((L ≃ₐ[K] L) → L),
      (∀ a b g, Φ (a ⊗ₜ b) g = a * g b) ∧
      (∀ Ψ : L ⊗[K] L →+ ((L ≃ₐ[K] L) → L), (∀ a b g, Ψ (a ⊗ₜ b) g = a * g b) →
        ∀ x, Ψ x = Φ x) ∧
      Function.Surjective Φ ∧
      (Function.Bijective Φ ↔ fixedField (⊤ : Subgroup (L ≃ₐ[K] L)) = ⊥) ∧
      (Function.Bijective Φ ↔ IsGalois K L)) ∧
    ((∀ g : ℂ ≃ₐ[ℝ] ℂ, g = AlgEquiv.refl ∨ g = Complex.conjAe) ∧
      ∃ e : ℂ ⊗[ℝ] ℂ ≃ₐ[ℂ] ℂ × ℂ,
        ∀ a b : ℂ, e (a ⊗ₜ b) = (a * b, a * (starRingEnd ℂ) b)) := by
  refine ⟨⟨Φ K L, Φ_tmul K L, fun Ψ h x => ?_, surjective K L, bijective_iff_galois K L,
    (bijective_iff_galois K L).trans (IsGalois.tfae.out 2 1)⟩, complex_group, complex⟩
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul a b => exact funext fun g => (h a b g).trans (Φ_tmul K L a b g).symm

end Arche.Lessons.First.W7Symmetry.Tensor
