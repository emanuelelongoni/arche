import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinFormsFiniteCircleOnAClock2.Seven

abbrev K := ZMod 7
abbrev V := K × K
def norm (v : V) := v.1^2 + v.2^2
def Same (q : V → K) := ∃ e : V ≃ₗ[K] V, ∀ v, norm (e v) = q v

def change (a b c d i : K) (h : i*(a*d-b*c) = 1) : V ≃ₗ[K] V where
  toFun v := (a*v.1+b*v.2, c*v.1+d*v.2)
  invFun v := (i*(d*v.1-b*v.2), i*(a*v.2-c*v.1))
  map_add' x y := by ext <;> simp <;> ring
  map_smul' r x := by ext <;> simp <;> ring
  left_inv v := by
    apply Prod.ext
    · dsimp
      linear_combination v.1*h
    · dsimp
      linear_combination v.2*h
  right_inv v := by
    apply Prod.ext
    · dsimp
      linear_combination v.1*h
    · dsimp
      linear_combination v.2*h

lemma obstruction (q : V → K) (v : V) (hv : v ≠ 0) (hq : q v = 0) : ¬ Same q := by
  rintro ⟨e, he⟩
  have anis : ∀ w : V, norm w = 0 → w = 0 := by decide +kernel
  exact hv (e.injective ((anis _ ((he v).trans hq)).trans e.map_zero.symm))

theorem answers :
    Same (fun v => 3*v.1^2 + 3*v.2^2) ∧ Same (fun v => v.1^2 + 2*v.2^2) ∧
    ¬ Same (fun v => v.1^2 - v.2^2) ∧ ¬ Same (fun v => v.1^2 + 3*v.2^2) ∧
    ¬ Same (fun v => v.1*v.2) := by
  refine ⟨⟨change 1 3 (-3) 1 5 (by decide), ?_⟩,
    ⟨change 1 0 0 3 5 (by decide), ?_⟩, ?_, ?_, ?_⟩
  · intro v
    simp only [norm, change, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    have h : (10 : K) = 3 := by decide
    linear_combination (v.1^2+v.2^2)*h
  · intro v
    simp only [norm, change, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    have h : (9 : K) = 2 := by decide
    linear_combination v.2^2*h
  · exact obstruction _ (1,1) (by decide) (by decide)
  · exact obstruction _ (2,1) (by decide) (by decide)
  · exact obstruction _ (1,0) (by decide) (by decide)

end Arche.Lessons.Astra.ClaimsDevLinFormsFiniteCircleOnAClock2.Seven
