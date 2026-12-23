import Mathlib
namespace Arche.Lessons.Invariants.Invariant
noncomputable section
open MvPolynomial Finset
variable {K G σ : Type*} [Field K] [Group G]
local notation "P" => MvPolynomial σ K

/-- The contragredient action in coordinates. Each row gives the coefficients
of the corresponding coordinate of the inverse transformation. -/
def pullback [Fintype σ] (M : Matrix σ σ K) : P →ₐ[K] P :=
  aeval fun i => ∑ j, C (M i j) * X j

/-- Linear substitutions, expressed directly on the coordinate ring. -/
structure Action (K G σ : Type*) [Field K] [Group G] where
  act : G →* (MvPolynomial σ K →ₐ[K] MvPolynomial σ K)
  linear : ∀ g i, (act g (X i)).IsHomogeneous 1

/-- The action associated to a matrix representation, using inverse
substitution even over finite fields where evaluation is not injective. -/
def ofMatrices [Fintype σ] [DecidableEq σ]
    (ρ : G →* Matrix.GeneralLinearGroup σ K) : Action K G σ where
  act := {
    toFun := fun g => pullback (ρ g⁻¹).val
    map_one' := by
      ext i : 1
      simp [pullback, Matrix.one_apply]
    map_mul' := by
      intro g h
      ext i : 1
      change pullback (ρ (g*h)⁻¹).val (X i) =
        pullback (ρ g⁻¹).val (pullback (ρ h⁻¹).val (X i))
      simp only [mul_inv_rev, map_mul, Units.val_mul, pullback, aeval_X,
        map_sum, aeval_C, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [sum_comm]
      rfl
  }
  linear g i := by
    change (pullback (ρ g⁻¹).val (X i)).IsHomogeneous 1
    rw [pullback,aeval_X]
    exact IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _

variable (A : Action K G σ)

def fixed : Subalgebra K P where
  carrier := {p | ∀ g, A.act g p = p}
  add_mem' ha hb g := by rw [map_add, ha g, hb g]
  mul_mem' ha hb g := by rw [map_mul, ha g, hb g]
  algebraMap_mem' r g := (A.act g).commutes r

lemma graded (g : G) {p : P} {d : ℕ} (hp : p.IsHomogeneous d) :
    (A.act g p).IsHomogeneous d := by
  have e : aeval (fun i => A.act g (X i)) = A.act g := by ext; simp
  simpa only [e, one_mul] using hp.aeval _ (A.linear g)

lemma commute (g : G) (d : ℕ) (p : P) :
    A.act g (homogeneousComponent d p) = homogeneousComponent d (A.act g p) := by
  rw [← sum_homogeneousComponent p, map_sum, map_sum, map_sum, map_sum]
  apply sum_congr rfl
  intro i _
  have h := homogeneousComponent_isHomogeneous i p
  rw [homogeneousComponent_of_mem h, homogeneousComponent_of_mem (graded A g h)]
  split <;> simp

lemma parts {p : P} (hp : p ∈ fixed A) (d : ℕ) :
    homogeneousComponent d p ∈ fixed A :=
  fun g => by rw [commute, show A.act g p = p from hp g]

def positive : Set P := {p | p ∈ fixed A ∧ ∃ d : ℕ, 0 < d ∧ p.IsHomogeneous d}

structure Reynolds where
  R : P →ₗ[K] P
  inv : ∀ p, R p ∈ fixed A
  deg : ∀ {p d}, IsHomogeneous p d → IsHomogeneous (R p) d
  unit : R 1 = 1
  factor : ∀ {p}, p ∈ fixed A → ∀ q, R (p*q) = p * R q

variable [Fintype G]

def average : P →ₗ[K] P :=
  (Fintype.card G : K)⁻¹ • ∑ g, (A.act g).toLinearMap

lemma avg (p : P) : average A p = C (Fintype.card G : K)⁻¹ * ∑ g, A.act g p := by
  simp [average, LinearMap.sum_apply, smul_eq_C_mul]

lemma orbit (p : P) : (∑ g, A.act g p) ∈ fixed A := by
  intro h
  rw [map_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => by simp

def reynolds (hc : (Fintype.card G : K) ≠ 0) : Reynolds A where
  R := average A
  inv p := by rw [avg]; exact (fixed A).mul_mem ((fixed A).algebraMap_mem _) (orbit A p)
  deg {p d} h := by
    rw [avg]
    exact (IsHomogeneous.sum _ _ d fun g _ => graded A g h).C_mul _
  unit := by
    rw [avg]
    simp only [map_one, sum_const, card_univ, nsmul_eq_mul, mul_one]
    rw [← map_natCast C, ← map_mul, inv_mul_cancel₀ hc, map_one]
  factor {p} h q := by
    rw [avg, avg]
    simp_rw [map_mul, show ∀ g, A.act g p = p from h, ← Finset.mul_sum]
    ring
end
end Arche.Lessons.Invariants.Invariant

