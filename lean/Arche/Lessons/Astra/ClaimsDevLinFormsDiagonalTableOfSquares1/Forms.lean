import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinFormsDiagonalTableOfSquares1.Forms

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Throughout this reading a quadratic form means the diagonal of a
symmetric bilinear form, including when the characteristic is two. -/
def DiagonalForm (q : V → K) : Prop :=
  ∃ b : V →ₗ[K] V →ₗ[K] K, (∀ x y, b x y = b y x) ∧ ∀ x, q x = b x x

lemma expand {q : V → K} {b : V →ₗ[K] V →ₗ[K] K}
    (symm : ∀ x y, b x y = b y x) (diag : ∀ x, q x = b x x) (x y : V) :
    q (x+y) = q x + (1+1)*b x y + q y := by
  rw [diag,diag,diag,map_add b,LinearMap.add_apply,map_add,map_add,symm y x]
  ring

theorem characteristicTwo :
    ((1:K)+1 = 0 → ∀ q : V → K, DiagonalForm q → ∀ x y, q (x+y) = q x + q y) ∧
    (∀ k : ℕ, ∀ a : Fin k → ZMod 2, ∀ l : Fin k → ((ZMod 2 × ZMod 2) →ₗ[ZMod 2] ZMod 2),
      ¬ ∀ v : ZMod 2 × ZMod 2, v.1 * v.2 = ∑ i, a i * (l i v)^2) := by
  constructor
  · rintro h q ⟨b,s,d⟩ x y
    rw [expand s d,h,zero_mul,add_zero]
  · intro k a l h
    let x : ZMod 2 × ZMod 2 := (1,0)
    let y : ZMod 2 × ZMod 2 := (0,1)
    have sq (u v : ZMod 2) : (u+v)^2 = u^2+v^2 := by
      rw [add_sq,show (2:ZMod 2) = 0 by decide,zero_mul,zero_mul,add_zero]
    have e := h (x+y)
    simp_rw [map_add,sq,mul_add,Finset.sum_add_distrib,← h x,← h y] at e
    exact (by decide : (x+y).1 * (x+y).2 ≠ x.1*x.2+y.1*y.2) e

theorem basisTest {ι : Type*} [LinearOrder ι] (two : (1:K)+1 ≠ 0)
    (e : Module.Basis ι K V) (q : V → K) (hq : DiagonalForm q)
    (single : ∀ i, q (e i) = 0)
    (pairs : ∀ i j, i < j → q (e i + e j) = 0) : q = 0 := by
  obtain ⟨b,s,d⟩ := hq
  have cross (i j : ι) (h : i < j) : b (e i) (e j) = 0 := by
    have z := pairs i j h
    rw [expand s d,single,single,zero_add,add_zero] at z
    exact (mul_eq_zero.mp z).resolve_left two
  have hb : b = 0 := by
    apply e.ext
    intro i
    apply e.ext
    intro j
    change b (e i) (e j) = 0
    rcases lt_trichotomy i j with h|rfl|h
    · exact cross i j h
    · exact (d _).symm.trans (single i)
    · exact (s _ _).trans (cross j i h)
  funext x
  rw [d,hb]
  rfl

end Arche.Lessons.Astra.ClaimsDevLinFormsDiagonalTableOfSquares1.Forms
