import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevLinInvariantDiagonalTwiceIsNothing1.Split
open Matrix
variable {ι : Type*}

def Decomp {R : Type*} [Ring R] (A : Matrix ι ι R)
    (p : Matrix ι ι R × Matrix ι ι R) : Prop :=
  p.1ᵀ = p.1 ∧ p.2ᵀ = -p.2 ∧ A = p.1 + p.2

lemma two (A : Matrix ι ι (ZMod 2)) : (∃ p, Decomp A p) ↔ Aᵀ = A := by
  constructor
  · rintro ⟨⟨S,K⟩,hs,hk,e⟩
    change Sᵀ = S at hs
    change Kᵀ = -K at hk
    have eq : -K = K := by
      have h : ∀ a : ZMod 2, -a = a := by decide
      ext i j
      exact h (K i j)
    change A = S + K at e
    rw [e, transpose_add, hs, hk, eq]
  · exact fun h => ⟨(A,0),h,by simp,by simp⟩

lemma three (A : Matrix ι ι (ZMod 3)) : ∃! p, Decomp A p := by
  let S := -(A + Aᵀ)
  let K := -(A - Aᵀ)
  have half (M : Matrix ι ι (ZMod 3)) : -(M + M) = M := by
    have h : ∀ a : ZMod 3, -(a+a) = a := by decide
    ext i j
    exact h (M i j)
  refine ⟨(S,K), ⟨?_,?_,?_⟩, ?_⟩
  · simp [S,add_comm]
  · simp [K]
  · change A = -(A + Aᵀ) + -(A - Aᵀ)
    calc
      A = -(A+A) := (half A).symm
      _ = _ := by abel
  · rintro ⟨B,C⟩ ⟨hb,hc,e⟩
    change Bᵀ = B at hb
    change Cᵀ = -C at hc
    change A = B+C at e
    apply Prod.ext
    · change B = -(A + Aᵀ)
      rw [e,transpose_add,hb,hc,show B+C+(B + -C) = B+B by abel,half]
    · change C = -(A - Aᵀ)
      rw [e,transpose_add,hb,hc,show B+C-(B + -C) = C+C by abel,half]

theorem certificate (ι : Type*) :
    (∀ A : Matrix ι ι (ZMod 2), (∃ p, Decomp A p) ↔ Aᵀ = A) ∧
    (∀ A : Matrix ι ι (ZMod 3), ∃! p, Decomp A p) :=
  ⟨two,three⟩

end Arche.Lessons.Astra.ClaimsDevLinInvariantDiagonalTwiceIsNothing1.Split
