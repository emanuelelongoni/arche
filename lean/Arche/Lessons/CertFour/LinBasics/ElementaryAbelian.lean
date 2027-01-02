import Arche.Lessons.CertFour.LinBasics.OrderByBases

namespace Arche.Lessons.CertFour.LinBasics.ElementaryAbelian

open Matrix Shared

variable {p n : ℕ} [Fact p.Prime]

/-- `C_p^n`, the direct product of `n` cyclic groups of order `p`, written multiplicatively. -/
abbrev C (p n : ℕ) := Fin n → Multiplicative (ZMod p)

/-- The additive notation: an element of `C_p^n` as a column vector of `𝔽_p^n`. -/
def vec (x : C p n) : Fin n → ZMod p := fun i => (x i).toAdd

omit [Fact p.Prime] in
theorem vec_bijective : Function.Bijective (vec : C p n → Fin n → ZMod p) :=
  ⟨fun _ _ h => h, fun v => ⟨fun i => Multiplicative.ofAdd (v i), rfl⟩⟩

/-- What the theorem says: each automorphism of `C_p^n` is `x ↦ Ax` for exactly one
`A ∈ GL_n(𝔽_p)`, each `A` gives an automorphism, the map from automorphisms to matrices is an
isomorphism of groups, and the order is `∏_{i<n} (p^n - p^i)`. -/
def Automorphisms (p n : ℕ) [Fact p.Prime] : Prop :=
  (∀ φ : MulAut (C p n), ∃! A : GL (Fin n) (ZMod p), ∀ x, vec (φ x) = A.val *ᵥ vec x) ∧
  (∀ A : GL (Fin n) (ZMod p), ∃ φ : MulAut (C p n), ∀ x, vec (φ x) = A.val *ᵥ vec x) ∧
  (∃ e : MulAut (C p n) ≃* GL (Fin n) (ZMod p), ∀ φ x, vec (φ x) = (e φ).val *ᵥ vec x) ∧
  Nat.card (MulAut (C p n)) = ∏ i ∈ Finset.range n, (p ^ n - p ^ i)

/-- The automorphism in additive notation: an additive bijection of `𝔽_p^n`. -/
def additive (φ : MulAut (C p n)) (v : Fin n → ZMod p) : Fin n → ZMod p :=
  vec (φ fun i => Multiplicative.ofAdd (v i))

theorem additive_add (φ : MulAut (C p n)) (v w : Fin n → ZMod p) :
    additive φ (v + w) = additive φ v + additive φ w :=
  congrArg vec (φ.map_mul (fun i => Multiplicative.ofAdd (v i)) fun i => Multiplicative.ofAdd (w i))

theorem additive_bijective (φ : MulAut (C p n)) : Function.Bijective (additive φ) :=
  vec_bijective.comp (φ.bijective.comp
    (⟨fun _ _ h => h, fun x => ⟨vec x, rfl⟩⟩ :
      Function.Bijective fun (v : Fin n → ZMod p) i => Multiplicative.ofAdd (v i)))

/-- Two matrices that act alike are equal. -/
theorem same_matrix {A B : Matrix (Fin n) (Fin n) (ZMod p)} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  Matrix.ext fun i j => by
    have := congrFun (h (Pi.single j 1)) i
    rwa [mulVec_single_one, mulVec_single_one] at this

/-- Composition goes to the product of matrices; with a matrix for each automorphism the map to
`GL_n(𝔽_p)` is therefore an isomorphism. -/
theorem finish (matrix : ∀ φ : MulAut (C p n),
    ∃ A : GL (Fin n) (ZMod p), ∀ v, additive φ v = A.val *ᵥ v) : Automorphisms p n := by
  have back : ∀ A : GL (Fin n) (ZMod p), ∃ φ : MulAut (C p n), ∀ x, vec (φ x) = A.val *ᵥ vec x := by
    intro A
    -- `x ↦ Ax` is additive, with inverse `x ↦ A⁻¹x`
    refine ⟨{ toFun := fun x i => Multiplicative.ofAdd ((A.val *ᵥ vec x) i)
              invFun := fun x i => Multiplicative.ofAdd (((A⁻¹).val *ᵥ vec x) i)
              left_inv := fun x => vec_bijective.1 ?_
              right_inv := fun x => vec_bijective.1 ?_
              map_mul' := fun x y => vec_bijective.1 (mulVec_add A.val (vec x) (vec y)) },
      fun _ => rfl⟩
    · change (A⁻¹).val *ᵥ A.val *ᵥ vec x = vec x
      rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
    · change A.val *ᵥ (A⁻¹).val *ᵥ vec x = vec x
      rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
  choose f hf using matrix
  have hf' : ∀ φ x, vec (φ x) = (f φ).val *ᵥ vec x := fun φ x => hf φ (vec x)
  have unique : ∀ φ (A : GL (Fin n) (ZMod p)), (∀ x, vec (φ x) = A.val *ᵥ vec x) → A = f φ := by
    intro φ A h
    refine Units.ext (same_matrix fun v => ?_)
    obtain ⟨x, rfl⟩ := vec_bijective.2 v
    rw [← h, ← hf']
  have mul : ∀ φ ψ, f (φ * ψ) = f φ * f ψ := by
    intro φ ψ
    refine (unique (φ * ψ) _ fun x => ?_).symm
    change vec (φ (ψ x)) = ((f φ).val * (f ψ).val) *ᵥ vec x
    rw [hf', hf', mulVec_mulVec]
  have bij : Function.Bijective f := by
    constructor
    · intro φ ψ h
      refine MulEquiv.ext fun x => vec_bijective.1 ?_
      rw [hf', hf', h]
    · intro A
      obtain ⟨φ, hφ⟩ := back A
      exact ⟨φ, (unique φ A hφ).symm⟩
  let e : MulAut (C p n) ≃* GL (Fin n) (ZMod p) := MulEquiv.mk' (Equiv.ofBijective f bij) mul
  refine ⟨fun φ => ⟨f φ, hf' φ, unique φ⟩, back, ⟨e, hf'⟩, ?_⟩
  rw [Nat.card_congr e.toEquiv, (OrderByBases.order (ZMod p) n).1, Nat.card_zmod]

/-- An additive map commutes with adding a vector to itself `m` times. -/
theorem multiples (φ : MulAut (C p n)) (m : ℕ) (v : Fin n → ZMod p) :
    additive φ (m • v) = m • additive φ v := by
  have zero : additive φ 0 = 0 := by
    have h := additive_add φ 0 0
    rw [add_zero] at h
    exact left_eq_add.mp h
  induction m with
  | zero => rw [zero_smul, zero_smul, zero]
  | succ m ih => rw [succ_nsmul, additive_add, ih, succ_nsmul]

/-- grp.linear.aut-of-elementary-abelian.proof-additive-maps-are-linear-over-the-prime-field.

`Automorphisms p n` for every prime `p` and every `n`. -/
theorem byLinearity (p n : ℕ) [Fact p.Prime] : Automorphisms p n := by
  refine finish fun φ => ?_
  -- a scalar `c` is the class of a whole number `m`, and `cx = mx`
  have linear : ∀ (c : ZMod p) (v : Fin n → ZMod p), additive φ (c • v) = c • additive φ v := by
    intro c v
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, (m : ZMod p) = c := ⟨c.val, ZMod.natCast_zmod_val c⟩
    rw [Nat.cast_smul_eq_nsmul, multiples, Nat.cast_smul_eq_nsmul]
  let T : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) :=
    { toFun := additive φ, map_add' := additive_add φ, map_smul' := linear }
  -- a linear map is `x ↦ Ax`, with `A` invertible because the map is bijective
  have rule : ∀ v, additive φ v = T.toMatrix' *ᵥ v := fun v => (LinearMap.toMatrix'_mulVec T v).symm
  have inj : Function.Injective (T.toMatrix' *ᵥ ·) := by
    intro v w h
    exact (additive_bijective φ).1 ((rule v).trans (h.trans (rule w).symm))
  exact ⟨(mulVec_injective_iff_isUnit.mp inj).unit, rule⟩

/-- An endomorphism is decided by where it sends `e₁, …, e_n`: `φ(x) = m₁ φ(e₁) + ⋯ + m_n φ(e_n)`,
where the whole numbers `m_j` are the entries of `x`. -/
theorem from_images (φ : MulAut (C p n)) (v : Fin n → ZMod p) :
    additive φ v = ∑ j, (v j).val • additive φ (Pi.single j 1) := by
  let g : (Fin n → ZMod p) →+ (Fin n → ZMod p) := AddMonoidHom.mk' (additive φ) (additive_add φ)
  have expand : v = ∑ j, (v j).val • (Pi.single j 1 : Fin n → ZMod p) := by
    simp only [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  calc additive φ v = g (∑ j, (v j).val • (Pi.single j 1 : Fin n → ZMod p)) := by rw [← expand]; rfl
    _ = ∑ j, (v j).val • g (Pi.single j 1) := by rw [map_sum]; simp only [map_nsmul]

/-- grp.linear.aut-of-elementary-abelian.proof-images-of-a-generating-tuple.

The same statement `Automorphisms p n`, by the images of the generators. -/
theorem byImages (p n : ℕ) [Fact p.Prime] : Automorphisms p n := by
  refine finish fun φ => ?_
  let a : Fin n → Fin n → ZMod p := fun j => additive φ (Pi.single j 1)
  -- the matrix with columns `a₁, …, a_n`
  have combination : ∀ v, (of a)ᵀ *ᵥ v = ∑ j, v j • a j := by
    intro v
    ext i
    simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have rule : ∀ v, additive φ v = (of a)ᵀ *ᵥ v := by
    intro v
    rw [combination, from_images]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  -- `φ` is onto, so the images span, so they are a basis
  have span : ⊤ ≤ Submodule.span (ZMod p) (Set.range a) := by
    intro w _
    obtain ⟨v, rfl⟩ := (additive_bijective φ).2 w
    rw [rule, combination]
    exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  have ind : LinearIndependent (ZMod p) a := linearIndependent_of_top_le_span_of_card_eq_finrank span
    (by rw [Module.finrank_fin_fun, Fintype.card_fin])
  have unit : IsUnit (of a)ᵀ := linearIndependent_col_iff_isUnit.mp ind
  exact ⟨unit.unit, rule⟩

end Arche.Lessons.CertFour.LinBasics.ElementaryAbelian
