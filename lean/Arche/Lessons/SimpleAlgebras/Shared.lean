import Arche.Lessons.NoncommutativeRings.CentralTensor
import Arche.Lessons.NoncommutativeRings.SimpleAlgebra

/-! Auxiliary facts on central simple algebras that several atoms of `ring.simple-algebras` use:
homomorphisms from simple algebras between equal dimensions, the dimensions of a module over a simple
algebra and of its endomorphisms, and splittings of an algebra by an extension `L` of `K`.
The scalars `L` are written on the left: `L ⊗[K] A` in place of `A ⊗ L`. -/

namespace Arche.Lessons.SimpleAlgebras.Shared
open TensorProduct Module
open Arche.Lessons.NoncommutativeRings

section Maps
variable {K A B : Type*} [Field K] [Ring A] [Ring B] [Algebra K A] [Algebra K B]

/-- A homomorphism from a simple algebra to one of the same finite dimension is bijective. -/
theorem bijective [IsSimpleRing A] [Nontrivial B] [FiniteDimensional K A] [FiniteDimensional K B]
    (f : A →ₐ[K] B) (h : finrank K A = finrank K B) : Function.Bijective f := by
  have i : Function.Injective f := f.toRingHom.injective
  exact ⟨i, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h (f := f.toLinearMap)).mp i⟩

/-- `ring.noncomm.central-tensor` with the central factor on the right. -/
theorem simpleRight [IsSimpleRing A] [IsSimpleRing B] [Algebra.IsCentral K B] :
    IsSimpleRing (A ⊗[K] B) :=
  have : IsSimpleRing (B ⊗[K] A) := CentralTensor.simple
  .of_ringEquiv (Algebra.TensorProduct.comm K B A).toRingEquiv this

end Maps

section Modules
variable (K E M : Type*) [Field K] [Ring E] [Algebra K E] [FiniteDimensional K E] [IsSimpleRing E]
  [AddCommGroup M] [Module K M] [Module E M] [IsScalarTower K E M] [FiniteDimensional K M]

/-- Let `E` be a simple algebra, `S` its simple module and `δ = dim End S`. For a module `M ≅ S^k`
with `k ≥ 1` the endomorphisms form a matrix algebra of size `k` over the division ring `End S`, and with
`E ≅ S^r` we have `dim E = r²δ`, `dim M = krδ` and `dim End M = k²δ`. -/
theorem moduleCount [Nontrivial M] : IsSimpleRing (End E M) ∧
    ∃ r k δ : ℕ, finrank K E = r^2*δ ∧ finrank K M = k*r*δ ∧ finrank K (End E M) = k^2*δ := by
  classical
  have := SimpleAlgebra.regular K E
  have : Module.Finite E M := Module.Finite.of_restrictScalars_finite K E M
  obtain ⟨I,hI⟩ := IsAtomic.exists_atom (Ideal E)
  have := isSimpleModule_iff_isAtom.mpr hI
  obtain ⟨r,⟨e⟩⟩ := ((SimpleAlgebra.oneType K E).isIsotypicOfType E I).linearEquiv_fun
  obtain ⟨k,⟨f⟩⟩ := ((SimpleAlgebra.oneType K E).isIsotypicOfType M I).linearEquiv_fun
  have hk : NeZero k := ⟨by rintro rfl; exact not_subsingleton M f.toEquiv.subsingleton⟩
  -- `E ≅ End_E(E)ᵒᵖ`, a matrix algebra of size `r` over `End S`.
  have e1 : finrank K E = finrank K (Matrix (Fin r) (Fin r) (End E I)) := by
    rw [← ((e.conjAlgEquiv K).trans (endVecAlgEquivMatrixEnd ..)).toLinearEquiv.finrank_eq,
      ← (AlgEquiv.moduleEndSelf K (A := E)).toLinearEquiv.finrank_eq]
    exact (MulOpposite.opLinearEquiv K).finrank_eq
  let g := (f.conjAlgEquiv K).trans (endVecAlgEquivMatrixEnd (Fin k) K E I)
  have e2 := (e.restrictScalars K).finrank_eq
  have e3 := (f.restrictScalars K).finrank_eq
  rw [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at e2 e3
  rw [finrank_matrix, Fintype.card_fin] at e1
  have hr : r ≠ 0 := by
    rintro rfl
    exact (finrank_pos (R := K) (M := E)).ne' (by simpa using e2)
  refine ⟨.of_ringEquiv g.symm.toRingEquiv inferInstance, r, k, finrank K (End E I), ?_, ?_, ?_⟩
  · rw [e1]; ring
  · have : finrank K I = r * finrank K (End E I) := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hr)
      rw [← e2, e1]; ring
    rw [e3, this]; ring
  · rw [g.toLinearEquiv.finrank_eq, finrank_matrix, Fintype.card_fin]; ring

end Modules

section Splitting
variable (K A L : Type*) [Field K] [Ring A] [Algebra K A] [Field L] [Algebra K L]

/-- `L` splits `A` if `L ⊗ A` is a matrix algebra over `L`. -/
def Splits : Prop := ∃ n : ℕ, Nonempty (L ⊗[K] A ≃ₐ[L] Matrix (Fin n) (Fin n) L)

variable {K A L} {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Any finite index set may be used. -/
lemma Splits.of (φ : L ⊗[K] A ≃ₐ[L] Matrix ι ι L) : Splits K A L :=
  ⟨Fintype.card ι, ⟨φ.trans (Matrix.reindexAlgEquiv L L (Fintype.equivFin ι))⟩⟩

omit [DecidableEq ι] in
/-- The dimension does not change by an extension of the field. -/
lemma dimSplit (φ : L ⊗[K] A ≃ₐ[L] Matrix ι ι L) : finrank K A = Fintype.card ι ^ 2 := by
  rw [← finrank_baseChange (R := L), φ.toLinearEquiv.finrank_eq, finrank_matrix, finrank_self]
  ring

variable [IsSimpleRing A] [Algebra.IsCentral K A] [FiniteDimensional K A]

/-- The `L`-linear extension of a homomorphism from `A` to matrices over `L`. -/
noncomputable def liftHom (g : A →ₐ[K] Matrix ι ι L) : L ⊗[K] A →ₐ[L] Matrix ι ι L :=
  Algebra.TensorProduct.lift (Algebra.ofId L _) g
    (show ∀ l a, Commute (Algebra.ofId L (Matrix ι ι L) l) (g a) from fun l a => Algebra.commutes l (g a))

omit [IsSimpleRing A] [Algebra.IsCentral K A] [FiniteDimensional K A] in
lemma liftHom_tmul (g : A →ₐ[K] Matrix ι ι L) (l : L) (a : A) : liftHom g (l ⊗ₜ a) = l • g a := by
  rw [liftHom, Algebra.TensorProduct.lift_tmul, Algebra.smul_def]; rfl

/-- A representation of `A` by matrices of size `n` over `L` extends to `L ⊗ A → Mₙ(L)`, which is
injective because `L ⊗ A` is simple, and bijective if `dim A = n²`. -/
noncomputable def splitOfHom (g : A →ₐ[K] Matrix ι ι L) (h : finrank K A = Fintype.card ι ^ 2) :
    L ⊗[K] A ≃ₐ[L] Matrix ι ι L :=
  .ofBijective (liftHom g) <| by
    have : IsSimpleRing (L ⊗[K] A) := simpleRight
    have : Nonempty ι := by
      by_contra e
      rw [not_nonempty_iff] at e
      exact (finrank_pos (R := K) (M := A)).ne' (by simpa using h)
    apply bijective
    rw [finrank_baseChange, h, finrank_matrix, finrank_self]
    ring

@[simp] lemma splitOfHom_apply (g : A →ₐ[K] Matrix ι ι L) (h) (a : A) :
    splitOfHom g h (1 ⊗ₜ a) = g a := by
  change liftHom g (1 ⊗ₜ a) = _
  rw [liftHom_tmul, one_smul]

/-- A splitting by `L` extends to every field `L'` that contains `L`, without changing the matrices of
the elements `1 ⊗ a`. -/
theorem extend {L' : Type*} [Field L'] [Algebra K L'] (i : L →ₐ[K] L') (φ : L ⊗[K] A ≃ₐ[L] Matrix ι ι L) :
    ∃ ψ : L' ⊗[K] A ≃ₐ[L'] Matrix ι ι L', ∀ a : A, ψ (1 ⊗ₜ a) = (φ (1 ⊗ₜ a)).map i :=
  ⟨splitOfHom ((i.mapMatrix.comp (φ.toAlgHom.restrictScalars K)).comp Algebra.TensorProduct.includeRight)
    (dimSplit φ), fun a => by rw [splitOfHom_apply]; rfl⟩

end Splitting
end Arche.Lessons.SimpleAlgebras.Shared
