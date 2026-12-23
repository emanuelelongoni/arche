import Arche.Lessons.Invariants.Invariant
namespace Arche.Lessons.Invariants.Molien
noncomputable section
open MvPolynomial Finset Arche.Lessons.Invariants.Invariant
variable {G σ : Type*} [Group G] (A : Action ℂ G σ)
local notation "P" => MvPolynomial σ ℂ

/-- The induced representation on forms of a single degree. -/
def forms (d : ℕ) : Representation ℂ G (homogeneousSubmodule σ ℂ d) where
  toFun g := (A.act g).toLinearMap.restrict (p := homogeneousSubmodule σ ℂ d)
    (q := homogeneousSubmodule σ ℂ d) (fun _ h => graded A g h)
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change A.act 1 x.val = x.val
    rw [map_one]; rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change A.act (g*h) x.val = A.act g (A.act h x.val)
    rw [map_mul]; rfl

lemma fixed_iff (d : ℕ) (p : homogeneousSubmodule σ ℂ d) :
    p ∈ (forms A d).invariants ↔ p.val ∈ fixed A :=
  ⟨fun h g => congrArg Subtype.val (h g), fun h g => Subtype.ext (h g)⟩

/-- A product of eigenforms has the corresponding product eigenvalue. -/
lemma monomialEigen (g : G) (x : σ → P) (μ : σ → ℂ)
    (hx : ∀ i, A.act g (x i) = μ i • x i) (a : σ →₀ ℕ) :
    A.act g (a.prod fun i k => x i ^ k) =
      (a.prod fun i k => μ i ^ k) • (a.prod fun i k => x i ^ k) := by
  simp only [Finsupp.prod,map_prod,map_pow,hx,smul_eq_C_mul,mul_pow,prod_mul_distrib]

/-- The formal geometric series for one eigenvalue. -/
def geometric (z : ℂ) : PowerSeries ℂ := PowerSeries.mk fun i => z^i

lemma geometric_identity (z : ℂ) :
    geometric z * (1 - PowerSeries.C z * PowerSeries.X) = 1 := by
  rw [mul_sub,mul_one,← mul_assoc,mul_comm _ (PowerSeries.C z)]
  ext d
  cases d <;> simp [geometric,pow_succ,mul_comm]

lemma geometric_product [Fintype σ] (μ : σ → ℂ) :
    (∏ i, geometric (μ i)) * ∏ i, (1 - PowerSeries.C (μ i) * PowerSeries.X) = 1 := by
  rw [← prod_mul_distrib]
  simp [geometric_identity]

variable [Finite σ] [Fintype G]

local instance finiteForms (d : ℕ) :
    Module.Finite ℂ (homogeneousSubmodule σ ℂ d) :=
  Module.Finite.of_fg (homogeneousSubmodule_fg σ ℂ d)

def traceSeries (g : G) : PowerSeries ℂ :=
  PowerSeries.mk fun d => (forms A d).character g

def dimensions : PowerSeries ℂ :=
  PowerSeries.mk fun d => (Module.finrank ℂ (forms A d).invariants : ℂ)

/-- ring.invariants.molien.proof, step 2 only. The fixed-space formula
applied degree by degree followed by reindexing by inversion. -/
theorem averageTrace :
    dimensions A = (Fintype.card G : ℂ)⁻¹ • ∑ g, traceSeries A g⁻¹ := by
  let : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (by exact_mod_cast Nat.card_pos.ne')
  ext d
  rw [dimensions, PowerSeries.coeff_mk, PowerSeries.coeff_smul, map_sum]
  simp only [traceSeries,PowerSeries.coeff_mk,smul_eq_mul]
  rw [← Representation.card_inv_mul_sum_char_eq_finrank, Nat.card_eq_fintype_card]
  congr 1
  exact Fintype.sum_equiv (Equiv.inv G) _ _ (by simp)

end
end Arche.Lessons.Invariants.Molien
