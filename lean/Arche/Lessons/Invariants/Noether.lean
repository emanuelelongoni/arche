import Arche.Lessons.Invariants.Invariant
namespace Arche.Lessons.Invariants.Noether
open Arche.Lessons.Invariants.Invariant
noncomputable section
open MvPolynomial Finset
variable {K G σ : Type*} [Field K] [Group G]
local notation "P" => MvPolynomial σ K
variable (A : Action K G σ)

variable [Fintype G] [CharZero K]
local notation "m" => Fintype.card G

omit [Group G] in
lemma powers (B : Subalgebra K (MvPolynomial G K))
    (h : ∀ i ≤ m, psum G K i ∈ B) (p : MvPolynomial G K) (hp : p.IsSymmetric) :
    p ∈ B := by
  classical
  obtain ⟨q,hq⟩ := esymmAlgHom_surjective K (le_refl m) ⟨p,hp⟩
  have elem : ∀ i ≤ m, esymm G K i ∈ B := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi
      by_cases z : i = 0
      · simp [z]
      have mem : (i : MvPolynomial G K) * esymm G K i ∈ B := by
        rw [mul_esymm_eq_sum]
        apply B.mul_mem (B.pow_mem (B.neg_mem B.one_mem) _)
        apply B.sum_mem
        intro a ha
        obtain ⟨ha,lt⟩ := mem_filter.mp ha
        have eq := mem_antidiagonal.mp ha
        exact B.mul_mem (B.mul_mem (B.pow_mem (B.neg_mem B.one_mem) _)
          (ih _ lt (by omega))) (h _ (by omega))
      have e := B.mul_mem (B.algebraMap_mem (i : K)⁻¹) mem
      change C _ * _ ∈ B at e
      rw [← mul_assoc, ← map_natCast C, ← map_mul, inv_mul_cancel₀ (by exact_mod_cast z),
        map_one, one_mul] at e
      exact e
  change (⟨p,hp⟩ : symmetricSubalgebra G K).val ∈ B
  rw [← hq]
  clear hq
  induction q using MvPolynomial.induction_on with
  | C a => simpa [esymmAlgHom] using B.algebraMap_mem a
  | add p q hp hq => rw [map_add]; exact B.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul]
    apply B.mul_mem hp
    simpa [esymmAlgHom] using elem (i.val+1) i.isLt

variable [Fintype σ]
local notation "T" => MvPolynomial σ (MvPolynomial σ K)

def coeffRing (B : Subalgebra K P) : Subalgebra K T where
  carrier := {p | ∀ a, p.coeff a ∈ B}
  add_mem' hp hq a := by exact B.add_mem (hp _) (hq _)
  mul_mem' hp hq a := by
    classical
    rw [coeff_mul]
    exact B.sum_mem fun i _ => B.mul_mem (hp _) (hq _)
  algebraMap_mem' r a := by
    classical
    rw [IsScalarTower.algebraMap_apply K P T]
    change (C (σ := σ) (algebraMap K P r)).coeff a ∈ B
    rw [coeff_C]
    split <;> first | exact B.zero_mem | exact B.algebraMap_mem _

def y (g : G) : T := ∑ i, A.act g (X i) • (X i : T)

omit [CharZero K] in
lemma expansion (a : σ →₀ ℕ) (k : ℕ) :
    (aeval (y A) (psum G K k)).coeff a =
    if a.degree = k then (a.multinomial : P) * ∑ g, A.act g (monomial a 1) else 0 := by
  classical
  simp only [psum, map_sum, map_pow, aeval_X, coeff_sum, y,
    coeff_linearCombination_X_pow_of_fintype]
  simp only [Finsupp.degree_apply, Finsupp.sum]
  split
  · rename_i h
    simp [h, Finset.mul_sum, monomial_eq, Finsupp.prod, -prod_X_pow_eq_monomial]
  · rename_i h
    simp [h]

def low : Set P := {p | ∃ a : σ →₀ ℕ, a.degree ≤ m ∧ p = average A (monomial a 1)}

/-- ring.invariants.noether.proof. Averages of the indicated monomials
are homogeneous of bounded degree and generate all the invariants. -/
theorem bound :
    (∀ p ∈ low A, p ∈ fixed A ∧ ∃ d ≤ m, IsHomogeneous p d) ∧
    Algebra.adjoin K (low A) = fixed A := by
  classical
  have hc : (m : K) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  let R := reynolds A hc
  have good : ∀ p ∈ low A, p ∈ fixed A ∧ ∃ d ≤ m, IsHomogeneous p d := by
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨R.inv _,_,ha,R.deg (isHomogeneous_monomial _ rfl)⟩
  refine ⟨good, le_antisymm (Algebra.adjoin_le fun _ h => (good _ h).1) ?_⟩
  let B := Algebra.adjoin K (low A)
  let D := (coeffRing B).comap (aeval (y A) : MvPolynomial G K →ₐ[K] T)
  have init : ∀ i ≤ m, psum G K i ∈ D := by
    intro i hi a
    change (aeval (y A) (psum G K i)).coeff a ∈ B
    rw [expansion]
    split
    · rename_i h
      have ha : average A (monomial a 1) ∈ B :=
        Algebra.subset_adjoin ⟨a,h.le.trans hi,rfl⟩
      rw [avg] at ha
      have e := B.mul_mem (B.algebraMap_mem (m : K)) ha
      change C (m : K) * _ ∈ B at e
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul] at e
      exact B.mul_mem (B.natCast_mem _) e
    · exact B.zero_mem
  have allAvg (a : σ →₀ ℕ) : average A (monomial a 1) ∈ B := by
    have e : (aeval (y A) (psum G K a.degree)).coeff a ∈ B :=
      powers D init _ (psum_isSymmetric G K _) a
    rw [expansion, ite_eq_left rfl] at e
    have pos : 0 < a.multinomial := Nat.multinomial_pos _ _
    have nz : (a.multinomial : K) ≠ 0 := by exact_mod_cast pos.ne'
    have h := B.mul_mem (B.algebraMap_mem (a.multinomial : K)⁻¹) e
    change C _ * _ ∈ B at h
    rw [← mul_assoc, ← map_natCast C, ← map_mul, inv_mul_cancel₀ nz, map_one, one_mul] at h
    rw [avg]
    exact B.mul_mem (B.algebraMap_mem _) h
  intro p hp
  have e : average A p = p := by change R.R p = p; simpa [R.unit] using R.factor hp 1
  rw [← e, as_sum p, map_sum]
  apply B.sum_mem
  intro a _
  have aux : monomial a (p.coeff a) = p.coeff a • (monomial a (1 : K)) := by
    rw [smul_eq_C_mul, C_mul_monomial, mul_one]
  rw [aux,map_smul]
  exact B.smul_mem (allAvg a) _

end
end Arche.Lessons.Invariants.Noether
