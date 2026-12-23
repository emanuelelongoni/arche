import Mathlib

namespace Arche.Lessons.PlaneGeometry.Menelaus
open Matrix
variable {K : Type*} [Field K]

-- In the frame ABC the last two columns give ordinary affine coordinates.
def aligned (M : Matrix (Fin 3) (Fin 3) K) : Prop :=
  ∃ v ≠ (0 : Fin 3 → K), v 0 + v 1 + v 2 = 0 ∧
    (v ᵥ* M) 1 = 0 ∧ (v ᵥ* M) 2 = 0

lemma rowCriterion (M : Matrix (Fin 3) (Fin 3) K)
    (s : ∀ i, M i 0 + M i 1 + M i 2 = 1) : aligned M ↔ M.det = 0 := by
  rw [← exists_vecMul_eq_zero_iff]
  unfold aligned
  refine exists_congr fun v => and_congr_right fun _ => ?_
  have total : (v ᵥ* M) 0 + (v ᵥ* M) 1 + (v ᵥ* M) 2 = v 0 + v 1 + v 2 := by
    simp only [vecMul, dotProduct, Fin.sum_univ_succ, 
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    linear_combination v 0 * s 0 + v 1 * s 1 + v 2 * s 2
  constructor
  · rintro ⟨h,k,l⟩
    ext i
    fin_cases i
    · change (v ᵥ* M) 0 = 0
      linear_combination total + h - k - l
    · exact k
    · exact l
  · intro h
    rw [h] at total ⊢
    simp_all

def sides (x y z : K) : Matrix (Fin 3) (Fin 3) K :=
  !![0,1-x,x; y,0,1-y; 1-z,z,0]

/-- geo.plane.menelaus.proof-by-coordinates. Affine dependence of the side points. -/
theorem coordinates (x y z : K) (_hx : x ≠ 0) (_hy : y ≠ 0) (_hz : z ≠ 0)
    (ix : x ≠ 1) (iy : y ≠ 1) (iz : z ≠ 1) :
    aligned (sides x y z) ↔ x/(1-x)*(y/(1-y))*(z/(1-z)) = -1 := by
  have sums : ∀ i, sides x y z i 0 + sides x y z i 1 + sides x y z i 2 = 1 := by
    intro i
    fin_cases i <;> simp [sides]
  have det : (sides x y z).det = (1-x)*(1-y)*(1-z)+x*y*z := by
    simp [sides, Matrix.det_fin_three]
  rw [rowCriterion _ sums, det, div_mul_div_comm, div_mul_div_comm,
    div_eq_iff (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ix.symm)
      (sub_ne_zero.mpr iy.symm)) (sub_ne_zero.mpr iz.symm))]
  constructor <;> intro h <;> linear_combination h

-- A line is the zero set of an affine functional with values a,b,c at A,B,C.
def onLine (x y z : K) : Prop :=
  ∃ a b c : K, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧
    (1-x)*b+x*c = 0 ∧ (1-y)*c+y*a = 0 ∧ (1-z)*a+z*b = 0

def factor (x : K) := -(1-x)/x
def hom (d t p : K) := d+t*(p-d)

lemma sends (x b c : K) (hx : x ≠ 0) :
    hom ((1-x)*b+x*c) (factor x) b = c := by
  unfold hom factor
  field_simp
  ring

-- Evaluate the actual composition through any affine functional.
lemma fixes (x y z a b c : K) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (p : K) :
    hom ((1-z)*a+z*b) (factor z)
      (hom ((1-y)*c+y*a) (factor y) (hom ((1-x)*b+x*c) (factor x) p)) =
    b + factor x * factor y * factor z * (p-b) := by
  have h := sends x b c hx
  have k := sends y c a hy
  have l := sends z a b hz
  unfold hom at *
  linear_combination factor z * factor y * h + factor z * k + l

lemma forward (x y z : K) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (iz : z ≠ 1) (h : onLine x y z) : factor x * factor y * factor z = 1 := by
  obtain ⟨a,b,c,hn,d,e,f⟩ := h
  have hb : b ≠ 0 := by
    intro h0
    rw [h0,mul_zero,zero_add] at d
    rw [h0,mul_zero,add_zero] at f
    have hc := (mul_eq_zero.mp d).resolve_left hx
    have ha := (mul_eq_zero.mp f).resolve_left (sub_ne_zero.mpr iz.symm)
    simp [ha,h0,hc] at hn
  have H := fixes x y z a b c hx hy hz 0
  rw [d,e,f] at H
  simp only [hom, sub_zero, mul_zero, add_zero] at H
  apply mul_right_cancel₀ hb
  linear_combination H

lemma backward (x y z : K) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (iz : z ≠ 1) (h : factor x * factor y * factor z = 1) : onLine x y z := by
  -- Pick a functional vanishing at D,E, scaled so that B has value -x².
  let a := -(1-y)*(1-x)*x/y
  let b := -x^2
  let c := x*(1-x)
  have d : (1-x)*b+x*c = 0 := by
    dsimp [b,c]
    ring
  have e : (1-y)*c+y*a = 0 := by dsimp [a,c]; field_simp; ring
  refine ⟨a,b,c,Or.inr (Or.inl (neg_ne_zero.mpr (pow_ne_zero 2 hx))),d,e,?_⟩
  let F := (1-z)*a+z*b
  have nz : factor z ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr iz.symm)) hz
  have inverse (p : K) : hom F (factor z)⁻¹ p =
      hom ((1-y)*c+y*a) (factor y) (hom ((1-x)*b+x*c) (factor x) p) := by
    have identity := fixes x y z a b c hx hy hz p
    rw [h,one_mul,add_sub_cancel] at identity
    change hom F (factor z) _ = p at identity
    conv => lhs; arg 3; rw [← identity]
    unfold hom
    rw [add_sub_cancel_left,← mul_assoc,inv_mul_cancel₀ nz,one_mul,add_sub_cancel]
  -- A point on DE has functional value zero. Its inverse image also has
  -- value zero, forcing the centre onto DE since the inverse ratio is not one.
  have stable := inverse 0
  rw [d,e] at stable
  simp only [hom, sub_zero, mul_zero, add_zero, zero_sub] at stable
  have nontrivial : 1-(factor z)⁻¹ ≠ 0 := by
    apply sub_ne_zero.mpr
    rw [ne_comm,Ne,inv_eq_one]
    unfold factor
    rw [div_eq_iff hz]
    intro eq
    apply one_ne_zero (α := K)
    linear_combination -eq
  exact (mul_eq_zero.mp (show (1-(factor z)⁻¹)*F = 0 by
    linear_combination stable)).resolve_left nontrivial

/-- geo.plane.menelaus.proof-by-homotheties. Compose the three centred maps. -/
theorem homotheties (x y z : K) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (ix : x ≠ 1) (iy : y ≠ 1) (iz : z ≠ 1) :
    onLine x y z ↔ x/(1-x)*(y/(1-y))*(z/(1-z)) = -1 := by
  rw [show onLine x y z ↔ factor x * factor y * factor z = 1 from
    ⟨forward x y z hx hy hz iz, backward x y z hx hy hz iz⟩]
  unfold factor
  rw [div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,
    div_eq_iff (mul_ne_zero (mul_ne_zero hx hy) hz),
    div_eq_iff (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ix.symm)
      (sub_ne_zero.mpr iy.symm)) (sub_ne_zero.mpr iz.symm))]
  constructor <;> intro h <;> linear_combination -h

end Arche.Lessons.PlaneGeometry.Menelaus
