import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids2.Cyclic

noncomputable section
open MvPolynomial
namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids2.Binary
open Cyclic

def flip : Form →ₐ[ℂ] Form := aeval ![y, -x]
def A (n : ℕ) := C (1/2) * (x*y) * (x^(2*n) - y^(2*n))
def B (n : ℕ) := C (Complex.I/2) * (x^(2*n) + y^(2*n))
def Z := (x*y)^2
def S (n : ℕ) := Algebra.adjoin ℂ ({A n, B n, Z} : Set Form)

@[simp] lemma flip_x : flip x = y := by simp [flip,x]
@[simp] lemma flip_y : flip y = -x := by simp [flip,y]

variable {n : ℕ} {ζ : ℂ}

lemma unscale {a : ℂ} (ha : a ≠ 0) {p : Form} (hp : C a * p ∈ S n) : p ∈ S n := by
  have h : C a⁻¹ * (C a * p) ∈ S n := mul_mem ((S n).algebraMap_mem _) hp
  rwa [← mul_assoc,← map_mul, inv_mul_cancel₀ ha,map_one,one_mul] at h

lemma sum_mem_S (n : ℕ) : x^(2*n) + y^(2*n) ∈ S n := by
  apply unscale (a := Complex.I/2) (by simp)
  exact (show B n ∈ S n from Algebra.subset_adjoin (by simp))

lemma diff_mem_S (n : ℕ) : x*y * (x^(2*n) - y^(2*n)) ∈ S n := by
  apply unscale (a := 1/2) (by norm_num)
  rw [← mul_assoc]
  exact (show A n ∈ S n from Algebra.subset_adjoin (by simp))

lemma prod_mem_S (n : ℕ) : x^(2*n) * y^(2*n) ∈ S n := by
  have hz : Z ∈ S n := Algebra.subset_adjoin (by simp)
  rw [← mul_pow,pow_mul]
  exact pow_mem hz _

def symm (p : Form) : Form := p + flip p

lemma lift_two {u : Form} (h : symm u ∈ S n) : symm (u * (x*y)^2) ∈ S n := by
  have hz : Z ∈ S n := Algebra.subset_adjoin (by simp)
  have e : symm (u * (x*y)^2) = symm u * Z := by
    simp [symm,Z,mul_comm]; ring
  rw [e]
  exact mul_mem h hz

lemma lift_pow {u : Form} (h : symm u ∈ S n) (h' : symm (u * (x*y)) ∈ S n)
    (k : ℕ) : symm (u * (x*y)^k) ∈ S n := by
  induction k using Nat.twoStepInduction with
  | zero => simpa using h
  | one => simpa using h'
  | more k ih _ =>
    rw [pow_add,← mul_assoc]
    exact lift_two ih

lemma flip_pow_x (n : ℕ) : flip (x^(2*n)) = y^(2*n) := by simp
lemma flip_pow_y (n : ℕ) : flip (y^(2*n)) = x^(2*n) := by simp [pow_mul]

/-- The symmetric and antisymmetric powers satisfy the same second-order
recurrence, with coefficients X+Y and XY. -/
lemma powers {U V : Form} (hU : flip U = V)
    (s : U+V ∈ S n) (d : x*y * (U-V) ∈ S n) (p : U*V ∈ S n) (j k : ℕ) :
    symm (U^j * (x*y)^k) ∈ S n := by
  induction j using Nat.twoStepInduction with
  | zero =>
    apply lift_pow
    · simp [symm,show (1:Form) + 1 ∈ S n from add_mem (one_mem _) (one_mem _)]
    · simp [symm, mul_comm]
  | one =>
    apply lift_pow
    · simpa [symm,hU] using s
    · rw [show symm (U^1 * (x*y)) = x*y * (U-V) by simp [symm,hU]; ring]
      exact d
  | more j ih ih' =>
    have e : symm (U^(j+2) * (x*y)^k) =
        (U+V) * symm (U^(j+1) * (x*y)^k) - (U*V) * symm (U^j * (x*y)^k) := by
      simp only [symm,map_mul,map_pow,hU,pow_add]
      ring
    rw [e]
    exact sub_mem (mul_mem s ih') (mul_mem p ih)

lemma both (hn : 2 ≤ n) (hζ : IsPrimitiveRoot ζ (2*n)) (p : Form)
    (hd : diag ζ p = p) (hf : flip p = p) : p ∈ S n := by
  have e : p + flip p = C 2 * p := by rw [hf,map_ofNat,two_mul]
  apply unscale (a := 2) (by norm_num)
  rw [← e, p.as_sum,map_sum,← Finset.sum_add_distrib]
  apply sum_mem
  intro d hd'
  rw [mono,map_mul,show flip (C (p.coeff d)) = _ from flip.commutes _]
  rw [algebraMap_eq, ← mul_add]
  apply mul_mem ((S n).algebraMap_mem _)
  change symm _ ∈ S n
  rcases shape (by omega) hζ hd hd' with ⟨k,hk⟩|⟨k,hk⟩
  · rw [hk,pow_add,pow_mul,mul_assoc,← mul_pow]
    exact powers (flip_pow_x n) (sum_mem_S n) (diff_mem_S n) (prod_mem_S n) _ _
  · rw [hk,pow_add,pow_mul,mul_left_comm,← mul_pow]
    refine powers (flip_pow_y n) ?_ ?_ ?_ _ _
    · rw [add_comm]; exact sum_mem_S n
    · rw [← neg_sub, mul_neg]; exact neg_mem (diff_mem_S n)
    · rw [mul_comm]; exact prod_mem_S n

lemma converse (hn : 2 ≤ n) (hζ : IsPrimitiveRoot ζ (2*n)) (p : Form)
    (hp : p ∈ S n) : diag ζ p = p ∧ flip p = p := by
  have hx := (invariants (by omega) hζ (x^(2*n))).mpr (Algebra.subset_adjoin (by simp))
  have hy := (invariants (by omega) hζ (y^(2*n))).mpr (Algebra.subset_adjoin (by simp))
  have ht := (invariants (by omega) hζ (x*y)).mpr (Algebra.subset_adjoin (by simp))
  have f : flip (x*y) = -(x*y) := by simp [mul_comm]
  have cc (σ : Form →ₐ[ℂ] Form) (a : ℂ) : σ (C a) = C a := σ.commutes a
  constructor
  · refine fixed_adj _ ?_ ?_ ?_ hp
    · rw [A,map_mul,map_mul,cc,ht,map_sub,hx,hy]
    · rw [B,map_mul,cc,map_add,hx,hy]
    · rw [Z,map_pow,ht]
  · refine fixed_adj _ ?_ ?_ ?_ hp
    · rw [A,map_mul,map_mul,cc,f,map_sub,flip_pow_x,flip_pow_y]; ring
    · rw [B,map_mul,cc,map_add,flip_pow_x,flip_pow_y,add_comm]
    · rw [Z,map_pow,f,neg_sq]

lemma relation (n : ℕ) : A n ^ 2 + B n ^ 2 * Z + Z ^ (n+1) = 0 := by
  have e : (C (Complex.I/2) : Form) ^ 2 = -(C (1/2) : Form) ^ 2 := by
    rw [← map_pow,← map_pow,← map_neg,div_pow,Complex.I_sq,div_pow,one_pow,neg_div]
  have h : (C (1/2) : Form) ^ 2 * 4 = 1 := by
    rw [← map_pow, ← map_ofNat C 4,← map_mul,show (1/2 : ℂ)^2 * 4 = 1 by norm_num,map_one]
  have k : Z ^ (n+1) = x^(2*n)*y^(2*n)*Z := by
    rw [pow_succ,← mul_pow,pow_mul];rfl
  rw [k,A,B,mul_pow,mul_pow,mul_pow (C (Complex.I/2)),e,Z]
  linear_combination - (x^(2*n) * y^(2*n) * (x*y)^2) * h

theorem certificate (hn : 2 ≤ n) (hζ : IsPrimitiveRoot ζ (2*n)) :
    (A n).IsHomogeneous (2*n+2) ∧ (B n).IsHomogeneous (2*n) ∧ Z.IsHomogeneous 4 ∧
    (∀ p : Form, diag ζ p = p ∧ flip p = p ↔ p ∈ Algebra.adjoin ℂ ({A n,B n,Z} : Set Form)) ∧
    A n ^ 2 + B n ^ 2 * Z + Z ^ (n+1) = 0 := by
  have hx : (x ^ (2*n)).IsHomogeneous (2*n) := by
    simpa [x] using (isHomogeneous_X ℂ (0 : Fin 2)).pow (2*n)
  have hy : (y ^ (2*n)).IsHomogeneous (2*n) := by
    simpa [y] using (isHomogeneous_X ℂ (1 : Fin 2)).pow (2*n)
  have ht : (x*y).IsHomogeneous 2 := (isHomogeneous_X ℂ 0).mul (isHomogeneous_X ℂ 1)
  refine ⟨?_, (hx.add hy).C_mul _, ht.pow 2,
    fun p => ⟨fun h => both hn hζ p h.1 h.2,converse hn hζ p⟩,relation n⟩
  rw [add_comm]
  exact (ht.C_mul _).mul (hx.sub hy)

end Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids2.Binary
