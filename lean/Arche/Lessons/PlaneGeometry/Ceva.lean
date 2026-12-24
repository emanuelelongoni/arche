import Mathlib

namespace Arche.Lessons.PlaneGeometry.Ceva
variable {K : Type*} [Field K]

-- In the affine frame ABC, weight 1 represents points and weight 0 vectors.
def ray (w x a b c : K) : Prop :=
  ∃ s, a = w-s ∧ b = s*(1-x) ∧ c = s*x

def common (w x y z : K) : Prop :=
  ∃ a b c, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧
    ray w x a b c ∧ ray w y b c a ∧ ray w z c a b

def equations (x y z a b c : K) : Prop :=
  x*b = (1-x)*c ∧ y*c = (1-y)*a ∧ z*a = (1-z)*b

lemma step1 (w x a b c : K) :
    ray w x a b c ↔ a+b+c = w ∧ x*b = (1-x)*c := by
  constructor
  · rintro ⟨s,rfl,rfl,rfl⟩
    constructor <;> ring
  · rintro ⟨h,k⟩
    exact ⟨b+c, by linear_combination h, by linear_combination k,
      by linear_combination -k⟩

lemma incidence (w x y z : K) :
    common w x y z ↔ ∃ a b c, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧
      a+b+c = w ∧ equations x y z a b c := by
  simp only [common, step1, equations]
  refine exists_congr fun a => exists_congr fun b => exists_congr fun c => ?_
  rw [show b+c+a = a+b+c by ring, show c+a+b = a+b+c by ring]
  tauto

lemma normalize {x y z a b c : K} (h : equations x y z a b c)
    (hs : a+b+c ≠ 0) : common 1 x y z := by
  let s := a+b+c
  have sum : a/s+b/s+c/s = 1 := by rw [← add_div, ← add_div, div_self hs]
  apply (incidence ..).mpr
  refine ⟨a/s,b/s,c/s,?_,sum,?_⟩
  · by_contra! h0
    simp [h0.1,h0.2.1,h0.2.2] at sum
  · unfold equations at *
    simp only [← mul_div_assoc, h.1, h.2.1, h.2.2, and_self]

lemma solution {x y z : K} (h : x*y*z = (1-x)*(1-y)*(1-z)) :
    equations x y z ((1-z)*(1-x)) (z*(1-x)) (x*z) := by
  refine ⟨by ring, ?_, by ring⟩
  linear_combination h

/-- geo.plane.ceva.proof. Common point or nonzero common direction. -/
theorem ceva (x y z : K) (hx : x ≠ 0) (_hy : y ≠ 0) (hz : z ≠ 0)
    (ix : x ≠ 1) (iy : y ≠ 1) (iz : z ≠ 1) :
    common 1 x y z ∨ common 0 x y z ↔ x/(1-x)*(y/(1-y))*(z/(1-z)) = 1 := by
  have X := sub_ne_zero.mpr (Ne.symm ix)
  have Y := sub_ne_zero.mpr (Ne.symm iy)
  have Z := sub_ne_zero.mpr (Ne.symm iz)
  rw [div_mul_div_comm, div_mul_div_comm, div_eq_iff (mul_ne_zero (mul_ne_zero X Y) Z),
    one_mul]
  constructor
  · have product (w : K) (hw : common w x y z) : x*y*z = (1-x)*(1-y)*(1-z) := by
      obtain ⟨a,b,c,hn,_,h,k,l⟩ := (incidence ..).mp hw
      have ha : a ≠ 0 := by
        intro e
        have hb := (mul_eq_zero.mp (l.symm.trans (by rw [e,mul_zero]))).resolve_left Z
        have hc := (mul_eq_zero.mp (h.symm.trans (by rw [hb,mul_zero]))).resolve_left X
        simp [e,hb,hc] at hn
      have hb := right_ne_zero_of_mul (l ▸ mul_ne_zero hz ha : (1-z)*b ≠ 0)
      have hc := right_ne_zero_of_mul (h ▸ mul_ne_zero hx hb : (1-x)*c ≠ 0)
      apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero ha hb) hc)
      calc
        _ = (x*b)*(y*c)*(z*a) := by ring
        _ = _ := by rw [h,k,l]; ring
    exact fun h => h.elim (product 1) (product 0)
  · intro h
    have sol := solution h
    by_cases hs : (1-z)*(1-x)+z*(1-x)+x*z = 0
    · exact Or.inr ((incidence ..).mpr ⟨_,_,_,Or.inr (Or.inr (mul_ne_zero hx hz)),hs,sol⟩)
    · exact Or.inl (normalize sol hs)

end Arche.Lessons.PlaneGeometry.Ceva
