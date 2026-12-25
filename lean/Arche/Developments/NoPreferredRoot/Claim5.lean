import Mathlib.CategoryTheory.Endomorphism
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false

namespace Arche.Developments.NoPreferredRoot.Claim5

/-!
Certificate for the claim `m5` of `dev.fld.embeddings.splitting-unique.no-preferred-root`, stated
in the section "What exactly is a matter of choice?" and in its margin note "Where have you seen
this?".

In Mathlib `e ≪≫ e'` is "first `e`, then `e'`", so `τ ∘ σ⁻¹` is `σ.symm ≪≫ τ`. `Aut A` is the group
of the isomorphisms from `A` to `A`, in which `σ₁ * σ₂` is "first `σ₂`, then `σ₁`".
-/

open CategoryTheory

/-- A basis of `V` with an order, as a list `v` of `n` vectors: it is linearly independent, and
it generates `V`. -/
def IsOrderedBasis (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}
    (v : Fin n → V) : Prop :=
  LinearIndependent K v ∧ Submodule.span K (Set.range v) = ⊤

/-- The action of the automorphisms of `A` on the isomorphisms from `A` to `B`, by
`σ · τ = τ ∘ σ⁻¹`. -/
@[instance_reducible]
def act {C : Type*} [Category C] (A B : C) : MulAction (Aut A) (A ≅ B) where
  smul σ τ := σ.asIso.symm ≪≫ τ
  one_smul τ := by
    apply Iso.ext
    change 𝟙 A ≫ τ.hom = τ.hom
    simp
  mul_smul σ₁ σ₂ τ := by
    apply Iso.ext
    change (σ₁.asIso.inv ≫ σ₂.asIso.inv) ≫ τ.hom = σ₁.asIso.inv ≫ σ₂.asIso.inv ≫ τ.hom
    simp

/-- The claim `m5`. -/
theorem certificate :
    -- isomorphic objects `A` and `B` of any category
    (∀ (C : Type*) [Category C] (A B : C), Nonempty (A ≅ B) →
      -- the isomorphisms from `A` to `B` are not empty,
      Nonempty (A ≅ B) ∧
      -- the group of the automorphisms of `A` acts on them by `σ · τ = τ ∘ σ⁻¹`,
      ∃ _ : MulAction (Aut A) (A ≅ B),
        (∀ (σ : Aut A) (τ : A ≅ B), σ • τ = σ.asIso.symm ≪≫ τ) ∧
        -- and `σ · τ = τ'` holds exactly for `σ = τ'⁻¹ ∘ τ`
        ∀ (τ τ' : A ≅ B) (σ : Aut A), σ • τ = τ' ↔ σ = Aut.of (τ ≪≫ τ'.symm)) ∧
    -- two sets with `n` elements have `n!` bijections
    (∀ (n : ℕ) (X Y : Type*) [Finite X] [Finite Y], Nat.card X = n → Nat.card Y = n →
      Nat.card (X ≃ Y) = n.factorial) ∧
    -- a vector space `V` of dimension `n` over `K`
    ∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (n : ℕ),
      Module.finrank K V = n →
      -- an isomorphism `K ^ n → V` corresponds to the basis that consists of the images of the
      -- unit vectors
      Set.BijOn (fun (φ : (Fin n → K) ≃ₗ[K] V) (i : Fin n) => φ (Pi.single i 1)) Set.univ
        {v | IsOrderedBasis K v} ∧
      -- and two bases differ by exactly one invertible matrix
      ∀ v w : Fin n → V, IsOrderedBasis K v → IsOrderedBasis K w →
        ∃! P : (Matrix (Fin n) (Fin n) K)ˣ, ∀ j, w j = ∑ i, P.val i j • v i := by
  refine ⟨fun C _ A B h => ⟨h, act A B, fun _ _ => rfl, fun τ τ' σ => ?_⟩,
    fun n X Y _ _ hX hY => ?_, fun K V _ _ _ _ n hn => ⟨⟨fun φ _ => ?_, fun φ _ ψ _ h => ?_, ?_⟩,
      fun v w hv hw => ?_⟩⟩
  · change σ.asIso.symm ≪≫ τ = τ' ↔ _
    constructor
    · rintro rfl
      apply Aut.ext
      apply Iso.ext
      simp
    · rintro rfl
      apply Iso.ext
      simp
  · classical
    have := Fintype.ofFinite X
    have := Fintype.ofFinite Y
    obtain ⟨e⟩ : Nonempty (X ≃ Y) := Finite.card_eq.mp (hX.trans hY.symm)
    rw [Nat.card_eq_fintype_card, Fintype.card_equiv e, ← Nat.card_eq_fintype_card, hX]
  · let b := (Pi.basisFun K (Fin n)).map φ
    have hb : (fun i => φ (Pi.single i 1)) = b := by
      ext i
      simp [b]
    change IsOrderedBasis K (fun i => φ (Pi.single i 1))
    rw [hb]
    exact ⟨b.linearIndependent, b.span_eq⟩
  · refine LinearEquiv.toLinearMap_injective ((Pi.basisFun K (Fin n)).ext fun i => ?_)
    simpa using congrFun h i
  · rintro v ⟨li, sp⟩
    refine ⟨(Pi.basisFun K (Fin n)).equiv (Module.Basis.mk li sp.ge) (Equiv.refl _),
      Set.mem_univ _, funext fun i => ?_⟩
    change (Pi.basisFun K (Fin n)).equiv (Module.Basis.mk li sp.ge) (Equiv.refl _) _ = _
    rw [← Pi.basisFun_apply, Module.Basis.equiv_apply]
    simp
  · let b := Module.Basis.mk hv.1 hv.2.ge
    let c := Module.Basis.mk hw.1 hw.2.ge
    have bv (i) : b i = v i := by simp [b]
    have cw (i) : c i = w i := by simp [c]
    refine ⟨⟨b.toMatrix c, c.toMatrix b, b.toMatrix_mul_toMatrix_flip c,
      c.toMatrix_mul_toMatrix_flip b⟩, fun j => ?_, fun P hP => Units.ext ?_⟩
    · have := b.sum_toMatrix_smul_self c j
      simp only [bv, cw] at this
      exact this.symm
    · ext i j
      change P.val i j = b.toMatrix c i j
      rw [Module.Basis.toMatrix_apply, cw, hP j]
      simp only [← bv, b.repr_sum_self]

end Arche.Developments.NoPreferredRoot.Claim5
