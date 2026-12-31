import Mathlib

noncomputable section
open MvPolynomial
namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids2.Cyclic

abbrev Form := MvPolynomial (Fin 2) ℂ
abbrev Rel := MvPolynomial (Fin 3) ℂ

def x : Form := X 0
def y : Form := X 1

def diag (ζ : ℂ) : Form →ₐ[ℂ] Form := aeval ![C ζ * x, C ζ⁻¹ * y]

@[simp] lemma diag_x (ζ : ℂ) : diag ζ x = C ζ * x := by simp [diag,x]
@[simp] lemma diag_y (ζ : ℂ) : diag ζ y = C ζ⁻¹ * y := by simp [diag,y]

lemma mono (d : Fin 2 →₀ ℕ) (c : ℂ) :
    monomial d c = C c * (x ^ d 0 * y ^ d 1) := by
  rw [monomial_eq, d.prod_fintype _ fun _ => pow_zero _, Fin.prod_univ_two]; rfl

lemma monoAct (ζ : ℂ) (d : Fin 2 →₀ ℕ) (c : ℂ) :
    diag ζ (monomial d c) = C (ζ ^ d 0 * (ζ⁻¹) ^ d 1) * monomial d c := by
  rw [mono, map_mul, show diag ζ (C c) = C c from (diag ζ).commutes _, map_mul,
    map_pow, map_pow, diag_x, diag_y, mul_pow,mul_pow, map_mul C, map_pow, map_pow]
  ring

lemma coeff_diag (ζ : ℂ) (p : Form) (d : Fin 2 →₀ ℕ) :
    (diag ζ p).coeff d = (ζ ^ d 0 * (ζ⁻¹) ^ d 1) * p.coeff d := by
  conv_lhs => rw [p.as_sum, map_sum, coeff_sum]
  simp only [monoAct, coeff_C_mul, coeff_monomial]
  by_cases h : d ∈ p.support
  · simp [h]
  · simp [h,notMem_support_iff.mp h]

variable {m : ℕ} {ζ : ℂ}

lemma powered (hm : 2 ≤ m) (hζ : IsPrimitiveRoot ζ m)
    (a b : ℕ) (hab : b ≤ a) (h : ζ ^ a = ζ ^ b) : ∃ k, a = m * k + b := by
  have hn : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hp : ζ ^ (a-b) = 1 := by
    apply mul_right_cancel₀ (pow_ne_zero b hn)
    rw [← pow_add, Nat.sub_add_cancel hab, one_mul,h]
  obtain ⟨k,hk⟩ := hζ.dvd_of_pow_eq_one _ hp
  exact ⟨k,by omega⟩

lemma shape (hm : 2 ≤ m) (hζ : IsPrimitiveRoot ζ m) {p : Form} (hp : diag ζ p = p)
    {d : Fin 2 →₀ ℕ} (hd : d ∈ p.support) :
    (∃ k, d 0 = m * k + d 1) ∨ ∃ k, d 1 = m * k + d 0 := by
  have h := coeff_diag ζ p d
  rw [hp] at h
  have hn : ζ ≠ 0 := hζ.ne_zero (by omega)
  have e : ζ ^ d 0 * (ζ⁻¹) ^ d 1 = 1 :=
    mul_right_cancel₀ (mem_support_iff.mp hd) (h.symm.trans (one_mul _).symm)
  rw [inv_pow, ← div_eq_mul_inv, div_eq_one_iff_eq (pow_ne_zero _ hn)] at e
  exact (le_total (d 1) (d 0)).imp (fun q => powered hm hζ _ _ q e)
    (fun q => powered hm hζ _ _ q e.symm)

lemma fixed_adj (σ : Form →ₐ[ℂ] Form) {a b c p : Form}
    (ha : σ a = a) (hb : σ b = b) (hc : σ c = c)
    (h : p ∈ Algebra.adjoin ℂ ({a,b,c} : Set Form)) : σ p = p := by
  induction h using Algebra.adjoin_induction with
  | mem q h =>
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl|rfl|rfl <;> assumption
  | algebraMap r => exact σ.commutes r
  | add x y _ _ u v => rw [map_add,u,v]
  | mul x y _ _ u v => rw [map_mul,u,v]

lemma invariants (hm : 2 ≤ m) (hζ : IsPrimitiveRoot ζ m) (p : Form) :
    diag ζ p = p ↔ p ∈ Algebra.adjoin ℂ ({x^m,y^m,x*y} : Set Form) := by
  let S := Algebra.adjoin ℂ ({x^m,y^m,x*y} : Set Form)
  have A : x^m ∈ S := Algebra.subset_adjoin (by simp)
  have B : y^m ∈ S := Algebra.subset_adjoin (by simp)
  have D : x*y ∈ S := Algebra.subset_adjoin (by simp)
  constructor
  · intro h
    rw [p.as_sum]
    apply sum_mem
    intro d hd
    have hc : C (p.coeff d) ∈ S := S.algebraMap_mem _
    rw [mono]
    apply mul_mem hc
    rcases shape hm hζ h hd with ⟨k,hk⟩|⟨k,hk⟩
    · rw [hk,pow_add,pow_mul,mul_assoc, ← mul_pow]
      exact mul_mem (pow_mem A _) (pow_mem D _)
    · rw [hk,add_comm,pow_add,pow_mul, ← mul_assoc, ← mul_pow]
      exact mul_mem (pow_mem D _) (pow_mem B _)
  · have hn := hζ.ne_zero (by omega)
    apply fixed_adj
    · rw [map_pow,diag_x,mul_pow,← map_pow,hζ.pow_eq_one,map_one,one_mul]
    · rw [map_pow,diag_y,mul_pow,← map_pow,inv_pow,hζ.pow_eq_one,inv_one,map_one,one_mul]
    · rw [map_mul,diag_x,diag_y,mul_mul_mul_comm,← map_mul,mul_inv_cancel₀ hn,map_one,one_mul]

def rel (m : ℕ) : Rel := X 0 * X 1 - X 2 ^ m
def substXY (m : ℕ) : Rel →ₐ[ℂ] Form := aeval ![x^m,y^m,x*y]

/-- The surviving basis monomial is either A^i C^k or B^j C^k. Read it
back from the two exponents after substitution, extended linearly. -/
def normal (m : ℕ) : Form →ₗ[ℂ] Rel :=
  (basisMonomials (Fin 2) ℂ).constr ℂ (fun d =>
     X 0 ^ ((d 0 - d 1) / m) * X 1 ^ ((d 1 - d 0) / m) * X 2 ^ min (d 0) (d 1))

lemma back (m a b : ℕ) (c : ℂ) :
    normal m (C c * (x^a * y^b)) =
      C c * (X 0 ^ ((a-b)/m) * X 1 ^ ((b-a)/m) * X 2 ^ min a b) := by
  let d : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![a,b]
  have da : d 0 = a := by simp [d]
  have db : d 1 = b := by simp [d]
  have e : C c * (x^a * y^b) = c • (basisMonomials (Fin 2) ℂ) d := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul,mul_one,mono,da,db]
  rw [e,map_smul, normal, Module.Basis.constr_basis,da,db,smul_eq_C_mul]


lemma reduce (hm : 2 ≤ m) (i j k : ℕ) (c : ℂ) :
    rel m ∣ C c * (X 0 ^ i * X 1 ^ j * X 2 ^ k) -
      normal m (substXY m (C c * (X 0 ^ i * X 1 ^ j * X 2 ^ k))) := by
  have ev : substXY m (C c * (X 0 ^ i * X 1 ^ j * X 2 ^ k)) =
      C c * (x ^ (m*i+k) * y ^ (m*j+k)) := by
    simp [substXY,pow_add,pow_mul,mul_pow,mul_comm,mul_assoc,mul_left_comm]
  have ab : (m*i+k - (m*j+k)) / m = i-j := by
    rw [Nat.add_sub_add_right, ← Nat.mul_sub, Nat.mul_div_cancel_left _ (by omega)]
  have ba : (m*j+k - (m*i+k)) / m = j-i := by
    rw [Nat.add_sub_add_right, ← Nat.mul_sub, Nat.mul_div_cancel_left _ (by omega)]
  have mn : min (m*i+k) (m*j+k) = m * min i j + k := by
    rcases le_total i j with h|h
    · rw [min_eq_left (by gcongr), min_eq_left h]
    · rw [min_eq_right (by gcongr), min_eq_right h]
  rw [ev,back,ab,ba,mn]
  let r := min i j
  have h : rel m ∣ (X 0 * X 1)^r - (X 2 ^ m)^r := sub_dvd_pow_sub_pow _ _ _
  have hi : X (0 : Fin 3) ^ i = (X 0 : Rel) ^ (i-j+r) :=
    congrArg (fun n : ℕ => (X 0 : Rel)^n) (by unfold r; omega)
  have hj : X (1 : Fin 3) ^ j = (X 1 : Rel) ^ (j-i+r) :=
    congrArg (fun n : ℕ => (X 1 : Rel)^n) (by unfold r; omega)
  convert! dvd_mul_of_dvd_right h (C c * X 0 ^ (i-j) * X 1 ^ (j-i) * X 2 ^ k) using 1
  rw [hi,hj]
  simp only [r, pow_add, mul_pow, pow_mul]
  ring

lemma normal_form (hm : 2 ≤ m) (q : Rel) : rel m ∣ q - normal m (substXY m q) := by
  induction q using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [monomial_eq, d.prod_fintype _ fun _ => pow_zero _, Fin.prod_univ_three]
    exact reduce hm _ _ _ _
  | add p q hp hq =>
    rw [map_add,map_add,add_sub_add_comm]
    exact dvd_add hp hq

lemma kernel (hm : 2 ≤ m) (q : Rel) : substXY m q = 0 ↔ rel m ∣ q := by
  constructor
  · intro h
    simpa [h] using normal_form hm q
  · rintro ⟨w,rfl⟩
    have hz : substXY m (rel m) = 0 := by simp [substXY,rel,mul_pow]
    rw [map_mul,hz,zero_mul]

theorem certificate (hm : 2 ≤ m) (hζ : IsPrimitiveRoot ζ m) :
    (x^m).IsHomogeneous m ∧ (y^m).IsHomogeneous m ∧ (x*y).IsHomogeneous 2 ∧
    (∀ p : Form, diag ζ p = p ↔ p ∈ Algebra.adjoin ℂ ({x^m,y^m,x*y} : Set Form)) ∧
    x^m*y^m = (x*y)^m ∧ (∀ q : Rel, substXY m q = 0 ↔ rel m ∣ q) := by
  refine ⟨?_,?_,(isHomogeneous_X ℂ 0).mul (isHomogeneous_X ℂ 1),invariants hm hζ,
    (mul_pow _ _ _).symm,kernel hm⟩
  · simpa [x] using (isHomogeneous_X ℂ (0 : Fin 2)).pow m
  · simpa [y] using (isHomogeneous_X ℂ (1 : Fin 2)).pow m

end Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids2.Cyclic
