import Mathlib
namespace Arche.Lessons.Galois.FalsePrimitive
noncomputable section
open IntermediateField MvPolynomial Module
open scoped nonZeroDivisors
variable (p : ℕ) [Fact p.Prime]
abbrev R := MvPolynomial Bool (ZMod p)
abbrev L := FractionRing (R p)
abbrev emb := algebraMap (R p) (L p)
def x (i : Bool) := emb p (X i)
def K := Subfield.closure (Set.range fun i => x p i ^ p)

lemma polynomial_mem (B : Subfield (L p)) (f : L p →+* L p)
    (h : ∀ i, f (x p i) ∈ B) (a : R p) : f (emb p a) ∈ B := by
  induction a using MvPolynomial.induction_on with
  | C a =>
    have e := ZMod.natCast_zmod_val a
    rw [← e,map_natCast,map_natCast,map_natCast]
    exact natCast_mem B _
  | add a b ha hb => rw [map_add,map_add]; exact add_mem ha hb
  | mul_X a i ha => rw [map_mul,map_mul]; exact mul_mem ha (h i)

lemma rational_mem (B : Subfield (L p)) (f : L p →+* L p)
    (h : ∀ i, f (x p i) ∈ B) (a : L p) : f a ∈ B := by
  obtain ⟨b,c,_,rfl⟩ := IsFractionRing.div_surjective (R p) a
  rw [map_div₀]
  exact div_mem (polynomial_mem p B f h _) (polynomial_mem p B f h _)

lemma power (a : L p) : a^p ∈ K p :=
  rational_mem p (K p) (frobenius (L p) p) (fun i => Subfield.subset_closure ⟨i,rfl⟩) a

lemma roots (a : K p) : ∃ b : L p, b^p = a.val := by
  have le : K p ≤ (frobenius (L p) p).fieldRange := by
    apply Subfield.closure_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨x p i,rfl⟩
  exact le a.property

abbrev I := Bool → Fin p
def exp (i : I p) : Bool →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun b => (i b).val)
def m (i : I p) : R p := monomial (exp p i) 1

omit [Fact p.Prime] in
lemma disjoint (i j : I p) (h : i ≠ j) (a b : Bool →₀ ℕ) :
    p • a + exp p i ≠ p • b + exp p j := by
  intro e
  apply h
  funext k
  apply Fin.ext
  have eq := congrArg (fun w : Bool →₀ ℕ => w k % p) e
  simpa [exp,Finsupp.smul_apply,Nat.add_mod,Nat.mod_eq_of_lt (i k).isLt,
    Nat.mod_eq_of_lt (j k).isLt] using eq

lemma polynomial_independent (a : I p → R p) (h : ∑ i, a i^p * m p i = 0) :
    ∀ i, a i = 0 := by
  classical
  have hp := (Fact.out : Nat.Prime p).ne_zero
  have ex (i : I p) : a i ^ p = expand p (a i) := by
    simpa [ZMod.card] using (FiniteField.MvPolynomial.expand_card (a i)).symm
  simp_rw [ex] at h
  intro i
  ext d
  have e := congrArg (fun w : R p => w.coeff (p • d + exp p i)) h
  rw [coeff_sum,Finset.sum_eq_single i] at e
  · simpa [m,coeff_mul_monomial,coeff_expand_smul p hp] using e
  · intro j _ hj
    unfold m
    rw [coeff_mul_monomial']
    split_ifs with le
    · rw [mul_one]
      by_contra hn
      obtain ⟨b,_,hb⟩ := Finset.mem_image.mp
        (support_expand_subset _ (mem_support_iff.mpr hn))
      exact disjoint p i j hj.symm d b (by rw [hb,tsub_add_cancel_of_le le])
    · rfl
  · simp

lemma independent : LinearIndependent (K p) (fun i => emb p (m p i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  choose b hb using fun i => roots p (c i)
  obtain ⟨D,hD⟩ := IsLocalization.exist_integer_multiples_of_finite (R p)⁰ b
  choose a ha using hD
  have nz : emb p D.val ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors D.property
  have eq : ∑ i, a i ^ p * m p i = 0 := by
    apply IsFractionRing.injective (R p) (L p)
    rw [map_sum,map_zero]
    have eq := congrArg (fun z => emb p D.val ^ p * z) hc
    simp only [Finset.mul_sum,mul_zero,Algebra.smul_def] at eq
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) eq
    rw [map_mul,map_pow,ha,Algebra.smul_def,mul_pow,hb,mul_assoc]
    rfl
  intro i
  have hi := ha i
  rw [polynomial_independent p a eq i,map_zero,Algebra.smul_def] at hi
  have z := (mul_eq_zero.mp hi.symm).resolve_left nz
  apply Subtype.ext
  change (c i).val = 0
  rw [← hb,z,zero_pow (Fact.out : Nat.Prime p).ne_zero]

lemma simple (B : Type*) [Field B] [Algebra B (L p)] (z : L p)
    (h : ∃ b : B, algebraMap B (L p) b = z^p) :
    0 < finrank B B⟮z⟯ ∧ finrank B B⟮z⟯ ≤ p := by
  obtain ⟨b,hb⟩ := h
  have mon := Polynomial.monic_X_pow_sub_C b (Fact.out : Nat.Prime p).ne_zero
  have ev : Polynomial.aeval z (Polynomial.X^p-Polynomial.C b) = 0 := by simp [hb]
  have hi : IsIntegral B z := ⟨_,mon,ev⟩
  rw [adjoin.finrank hi]
  exact ⟨minpoly.natDegree_pos hi,(Polynomial.natDegree_le_natDegree
    (minpoly.min B z mon ev)).trans (Polynomial.natDegree_X_pow_sub_C ..).le⟩

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 600000
lemma bound : 0 < finrank (K p) (L p) ∧ finrank (K p) (L p) ≤ p^2 := by
  let B := (K p)⟮x p false⟯
  have gen : B⟮x p true⟯ = ⊤ := by
    rw [← restrictScalars_eq_top_iff (K := K p),adjoin_simple_adjoin_simple]
    apply top_unique
    intro a _
    exact rational_mem p ((K p)⟮x p false,x p true⟯).toSubfield (RingHom.id _) (by
      intro i
      apply subset_adjoin
      cases i <;> simp) a
  have lo : 0 < finrank (K p) B ∧ finrank (K p) B ≤ p :=
    simple p (K p) _ ⟨⟨_,power p _⟩,rfl⟩
  have hi := simple p B (x p true) ⟨algebraMap (K p) B ⟨_,power p _⟩,by
    rw [← IsScalarTower.algebraMap_apply]; rfl⟩
  rw [gen,finrank_top'] at hi
  rw [← finrank_mul_finrank (K p) B (L p),pow_two]
  exact ⟨Nat.mul_pos lo.1 hi.1,Nat.mul_le_mul lo.2 hi.2⟩

/-- fld.galois.false-primitive.witness. The p² residue classes force a nonsimple extension. -/
theorem witness :
    FiniteDimensional (K p) (L p) ∧ finrank (K p) (L p) = p^2 ∧
    ∀ a : L p, a^p ∈ K p ∧ finrank (K p) (K p)⟮a⟯ ≤ p ∧ (K p)⟮a⟯ ≠ ⊤ := by
  have fd := FiniteDimensional.of_finrank_pos (bound p).1
  have low := (independent p).fintype_card_le_finrank
  simp [I] at low
  have eq := (bound p).2.antisymm low
  refine ⟨fd,eq,fun a => ?_⟩
  have le := (simple p (K p) a ⟨⟨_,power p a⟩,rfl⟩).2
  refine ⟨power p a,le,fun h => ?_⟩
  rw [h,finrank_top',eq] at le
  nlinarith [(Fact.out : Nat.Prime p).two_le]


/-- fld.galois.false-primitive.witness, the spanning assertion. -/
theorem spanning : Submodule.span (K p) (Set.range fun i => emb p (m p i)) = ⊤ := by
  have := (witness p).1
  apply (independent p).span_eq_top_of_card_eq_finrank
  rw [(witness p).2.1]
  simp [I]

def line (c : K p) := (K p)⟮x p false + c.val * x p true⟯

/-- fld.galois.false-primitive.witness, the family of distinct intermediate fields. -/
theorem lines : Function.Injective (line p) ∧ Infinite (K p) := by
  have := (witness p).1
  constructor
  · intro c d h
    by_contra hn
    let B := line p c
    have hc : x p false + c.val*x p true ∈ B := mem_adjoin_simple_self _ _
    have hd : x p false + d.val*x p true ∈ B := by
      unfold B; rw [h]; exact mem_adjoin_simple_self _ _
    have hy : x p true ∈ B := by
      have hcd : c.val-d.val ≠ 0 := sub_ne_zero.mpr (mt Subtype.ext hn)
      have eq : (x p false+c.val*x p true-(x p false+d.val*x p true))/(c.val-d.val) =
          x p true := by field_simp; ring
      rw [← eq]
      exact div_mem (sub_mem hc hd) (B.algebraMap_mem (c-d))
    have hx : x p false ∈ B := by
      simpa using sub_mem hc (mul_mem (show c.val ∈ B from B.algebraMap_mem c) hy)
    apply ((witness p).2.2 (x p false+c.val*x p true)).2.2
    apply top_unique
    intro a _
    exact rational_mem p B.toSubfield (RingHom.id _) (by
      intro i; cases i; exact hx; exact hy) a
  · have inf : Infinite (L p) := Infinite.of_injective _ (IsFractionRing.injective (R p) (L p))
    by_contra! h
    have : Finite (L p) := Module.finite_of_finite (K p)
    exact not_finite (L p)

