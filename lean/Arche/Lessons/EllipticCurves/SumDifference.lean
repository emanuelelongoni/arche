import Arche.Lessons.EllipticCurves.TwoTorsion

namespace Arche.Lessons.EllipticCurves.SumDifference
open WeierstrassCurve Affine TwoTorsion
variable {K : Type*} [Field K] [DecidableEq K] {a b : K}

omit [DecidableEq K] in
/-- Changing the sign of the second coordinate gives the opposite point. -/
lemma negPoint {x y : K} (h : (E a b).Nonsingular x y) :
    ∃ k : (E a b).Nonsingular x (-y), -Point.some x y h = Point.some x (-y) k := by
  have e : (E a b).negY x y = -y := by simp [negY,E]
  have k := (nonsingular_neg x y).mpr h
  simp only [e] at k
  refine ⟨k,?_⟩
  rw [Point.neg_some]
  simp only [e]

/-- Step 1. The two coordinates, from the slope of the line and with `y₂` replaced by `-y₂`. -/
lemma coordinates {x₁ y₁ x₂ y₂ : K} (h₁ : (E a b).Nonsingular x₁ y₁)
    (h₂ : (E a b).Nonsingular x₂ y₂) (ne : x₁ ≠ x₂) :
    (∃ y H, Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ =
      Point.some ((y₁-y₂)^2/(x₁-x₂)^2-(x₁+x₂)) y H) ∧
    (∃ y H, Point.some x₁ y₁ h₁ - Point.some x₂ y₂ h₂ =
      Point.some ((y₁+y₂)^2/(x₁-x₂)^2-(x₁+x₂)) y H) := by
  have plus {z : K} (k : (E a b).Nonsingular x₂ z) :
      ∃ y H, Point.some x₁ y₁ h₁ + Point.some x₂ z k =
        Point.some ((y₁-z)^2/(x₁-x₂)^2-(x₁+x₂)) y H := by
    obtain ⟨H,e⟩ := chord h₁ k (fun t => ne t.1)
    have r : ((y₁-z)/(x₁-x₂))^2-x₁-x₂ = (y₁-z)^2/(x₁-x₂)^2-(x₁+x₂) := by
      rw [div_pow]; ring
    simp only [ite_eq_right ne,r] at e
    exact ⟨_,_,e⟩
  refine ⟨plus h₂,?_⟩
  obtain ⟨k,e⟩ := negPoint h₂
  have := plus k
  rwa [← e,← sub_eq_add_neg,sub_neg_eq_add] at this

/-- nt.elliptic.sum-and-difference.proof. The sum and the product of the first
coordinates of `P₁+P₂` and `P₁-P₂`. -/
theorem sumDifference {x₁ y₁ x₂ y₂ : K} (h₁ : (E a b).Nonsingular x₁ y₁)
    (h₂ : (E a b).Nonsingular x₂ y₂) (ne : x₁ ≠ x₂) :
    ∃ xp yp Hp xm ym Hm,
      Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ = Point.some xp yp Hp ∧
      Point.some x₁ y₁ h₁ - Point.some x₂ y₂ h₂ = Point.some xm ym Hm ∧
      xp+xm = (2*(x₁+x₂)*(x₁*x₂+a)+4*b)/(x₁-x₂)^2 ∧
      xp*xm = ((x₁*x₂-a)^2-4*b*(x₁+x₂))/(x₁-x₂)^2 := by
  obtain ⟨⟨yp,Hp,ep⟩,⟨ym,Hm,em⟩⟩ := coordinates h₁ h₂ ne
  refine ⟨_,yp,Hp,_,ym,Hm,ep,em,?_⟩
  have c₁ := eqn.mp h₁.1
  have c₂ := eqn.mp h₂.1
  have d : x₁-x₂ ≠ 0 := sub_ne_zero.mpr ne
  generalize hs : x₁+x₂ = σ
  generalize hp : x₁*x₂ = π
  generalize hD : (x₁-x₂)^2 = Δ
  have nD : Δ ≠ 0 := hD ▸ pow_ne_zero 2 d
  have delta : Δ = σ^2-4*π := by rw [← hD,← hs,← hp]; ring
  have squares : y₁^2+y₂^2 = σ^3-3*σ*π+a*σ+2*b := by
    rw [← hs,← hp]; linear_combination c₁+c₂
  constructor
  · -- Step 2. The sum.
    have s : Δ*(((y₁-y₂)^2/Δ-σ)+((y₁+y₂)^2/Δ-σ)) = 2*σ*π+2*a*σ+4*b := by
      calc
        _ = 2*(y₁^2+y₂^2)-2*σ*Δ := by field_simp; ring
        _ = _ := by rw [squares,delta]; ring
    rw [eq_div_iff nD,mul_comm,s]
    ring
  · -- Step 3. The product.
    have diff : y₁^2-y₂^2 = (x₁-x₂)*(x₁^2+x₁*x₂+x₂^2+a) := by
      linear_combination c₁-c₂
    have diff2 : (y₁^2-y₂^2)^2 = Δ*(σ^2-π+a)^2 := by
      rw [diff,← hD,← hs,← hp]; ring
    have m : Δ*(((y₁-y₂)^2/Δ-σ)*((y₁+y₂)^2/Δ-σ)) = π^2-2*a*π+a^2-4*b*σ := by
      calc
        _ = (y₁^2-y₂^2)^2/Δ-2*σ*(y₁^2+y₂^2)+σ^2*Δ := by field_simp; ring
        _ = (σ^2-π+a)^2-2*σ*(σ^3-3*σ*π+a*σ+2*b)+(σ^4-4*σ^2*π) := by
          rw [diff2,squares,mul_div_cancel_left₀ _ nD,delta]; ring
        _ = _ := by ring
    rw [eq_div_iff nD,mul_comm,m]
    ring

end Arche.Lessons.EllipticCurves.SumDifference
