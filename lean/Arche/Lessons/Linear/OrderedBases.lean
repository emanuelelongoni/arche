import Mathlib

namespace Arche.Lessons.Linear.OrderedBases

open Module Matrix
variable {F : Type*} [Field F] {n : ℕ}

noncomputable section

abbrev Frames (F : Type*) [Field F] (n : ℕ) := Basis (Fin n) F (Fin n → F)

def linear : GL (Fin n) F ≃* ((Fin n → F) ≃ₗ[F] (Fin n → F)) :=
  Matrix.GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _)

def act (g : GL (Fin n) F) (b : Frames F n) := b.map (linear g)

theorem actionLaws (b : Frames F n) (g h : GL (Fin n) F) :
    act 1 b = b ∧ act (g*h) b = act g (act h b) := by
  constructor <;> ext i <;> simp [act, map_mul]

theorem uniqueChange (b c : Frames F n) : ∃! g : GL (Fin n) F, act g b = c := by
  let f := b.equiv c (Equiv.refl _)
  refine ⟨linear.symm f, ?_, ?_⟩
  · ext i
    simp [act, f]
  · intro g hg
    apply linear.injective
    rw [MulEquiv.apply_symm_apply]
    apply LinearEquiv.toLinearMap_injective
    apply b.ext
    intro i
    change linear g (b i) = f (b i)
    rw [← Basis.map_apply, show b.map (linear g) = c from hg]
    simp [f, Basis.equiv_apply]

theorem regularAndColumns (F : Type*) [Field F] (n : ℕ) :
    (∀ (b : Frames F n) (g h : GL (Fin n) F),
      act 1 b = b ∧ act (g*h) b = act g (act h b)) ∧
    (∀ b c : Frames F n, ∃! g : GL (Fin n) F, act g b = c) ∧
    Function.Bijective (fun g : GL (Fin n) F => act g (Pi.basisFun F (Fin n))) ∧
    ∀ (g : GL (Fin n) F) (i : Fin n), act g (Pi.basisFun F (Fin n)) i = g.val.col i := by
  refine ⟨actionLaws, uniqueChange, ⟨?_, ?_⟩, ?_⟩
  · intro g h eq
    exact (uniqueChange (Pi.basisFun F (Fin n)) (act h (Pi.basisFun F (Fin n)))).unique eq rfl
  · intro b
    exact (uniqueChange (Pi.basisFun F (Fin n)) b).exists
  · intro g i
    rw [act, Basis.map_apply, Pi.basisFun_apply]
    exact Matrix.mulVec_single_one g.val i

end
end Arche.Lessons.Linear.OrderedBases
