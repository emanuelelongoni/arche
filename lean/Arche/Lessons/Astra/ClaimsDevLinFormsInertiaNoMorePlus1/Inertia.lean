import Arche.Lessons.Forms.Inertia

namespace Arche.Lessons.Astra.ClaimsDevLinFormsInertiaNoMorePlus1.Inertia

open Arche.Lessons.Forms.Inertia
open QuadraticMap Module

variable {n : ℕ}

lemma weighted (d e : Fin n → ℝ) (hp : (pos d).card = (pos e).card)
    (hm : (negs d).card = (negs e).card) :
    Equivalent (weightedSumSquares ℝ d) (weightedSumSquares ℝ e) := by
  have hz : (zeros d).card = (zeros e).card := by
    have := total d
    have := total e
    omega
  let f := fun i => SignType.sign (d i)
  let g := fun i => SignType.sign (e i)
  have same (s : SignType) :
      Fintype.card {i // f i = s} = Fintype.card {i // g i = s} := by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    rcases s with _|_|_
    · change (Finset.univ.filter fun i => f i = 0).card =
        (Finset.univ.filter fun i => g i = 0).card
      simpa [f,g,sign_eq_zero_iff,zeros] using hz
    · change (Finset.univ.filter fun i => f i = -1).card =
        (Finset.univ.filter fun i => g i = -1).card
      simpa [f,g,sign_eq_neg_one_iff,negs] using hm
    · change (Finset.univ.filter fun i => f i = 1).card =
        (Finset.univ.filter fun i => g i = 1).card
      simpa [f,g,sign_eq_one_iff,pos] using hp
  let b := fun s => Fintype.equivOfCardEq (same s)
  let σ := Equiv.ofFiberEquiv b
  have key (i) : g (σ i) = f i := Equiv.ofFiberEquiv_map b i
  have middle : Equivalent (weightedSumSquares ℝ fun i => (f i : ℝ))
      (weightedSumSquares ℝ fun i => (g i : ℝ)) := by
    refine ⟨⟨LinearEquiv.funCongrLeft ℝ ℝ σ.symm,?_⟩⟩
    intro x
    change weightedSumSquares ℝ (fun i => (g i : ℝ)) (fun i => x (σ.symm i)) = _
    rw [weightedSumSquares_apply,weightedSumSquares_apply,← Equiv.sum_comp σ]
    simp only [key,Equiv.symm_apply_apply]
  exact Equivalent.trans ⟨QuadraticForm.isometryEquivSignWeightedSumSquares d⟩
    (middle.trans ⟨(QuadraticForm.isometryEquivSignWeightedSumSquares e).symm⟩)

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ V] in
lemma coord (Q : QuadraticForm ℝ V) (a : Basis (Fin n) ℝ V) (d : Fin n → ℝ)
    (h : ∀ x, Q x = ∑ i, d i * (a.repr x i)^2) :
    Equivalent Q (weightedSumSquares ℝ d) := by
  refine ⟨⟨a.equivFun,?_⟩⟩
  intro x
  rw [h,weightedSumSquares_apply]
  simp [_root_.sq]

theorem certificate (Q : QuadraticForm ℝ V) (R : QuadraticForm ℝ W)
    (a : Basis (Fin n) ℝ V) (b : Basis (Fin n) ℝ W) (d e : Fin n → ℝ)
    (h : ∀ x, Q x = ∑ i, d i * (a.repr x i)^2)
    (k : ∀ x, R x = ∑ i, e i * (b.repr x i)^2) :
    Equivalent Q R ↔ (pos d).card = (pos e).card ∧ (negs d).card = (negs e).card := by
  constructor
  · rintro ⟨f⟩
    have repr (x : V) : Q x = ∑ i, e i * ((b.map f.toLinearEquiv.symm).repr x i)^2 := by
      rw [← f.map_app x,k]
      simp only [Basis.map_repr,LinearEquiv.symm_symm]; rfl
    have t := inertia a Q d h (b.map f.toLinearEquiv.symm) e repr
    exact ⟨t.2.1,t.2.2.1⟩
  · rintro ⟨hp,hm⟩
    exact (coord Q a d h).trans ((weighted d e hp hm).trans (coord R b e k).symm)

end Arche.Lessons.Astra.ClaimsDevLinFormsInertiaNoMorePlus1.Inertia
