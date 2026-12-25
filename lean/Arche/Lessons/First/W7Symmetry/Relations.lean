import Arche.Lessons.First.W7Extensions.Finite

/-!
# Symmetries preserve all relations between the roots

Certifies `fld.symmetry.relations.proof`.
-/

namespace Arche.Lessons.First.W7Symmetry.Relations

open Polynomial IntermediateField

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}

/-- Step 1. (a) implies (b): `P(σ(r₁), …, σ(rₙ)) = σ(P(r₁, …, rₙ)) = σ(0) = 0`. -/
theorem step1 {r : Fin n → L} {π : Equiv.Perm (Fin n)} (σ : L ≃ₐ[K] L)
    (h : ∀ i, σ (r i) = r (π i)) (P : MvPolynomial (Fin n) K) (hP : MvPolynomial.aeval r P = 0) :
    MvPolynomial.aeval (fun i => r (π i)) P = 0 := by
  have key (P : MvPolynomial (Fin n) K) :
      MvPolynomial.aeval (fun i => σ (r i)) P = σ (MvPolynomial.aeval r P) := by
    induction P using MvPolynomial.induction_on with
    | C c => simp
    | add P Q hP hQ => rw [map_add, map_add, map_add, hP, hQ]
    | mul_X P i hP => rw [map_mul, map_mul, map_mul, hP, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  simp only [← h]
  rw [key, hP, map_zero]

section Step2

variable {r s : Fin n → L}

/-- By `fld.extensions.finite` every element of `L` is a polynomial in the roots. -/
theorem expression {f : K[X]} (h0 : f ≠ 0) (hf : IsSplittingField K L f)
    (hr : Set.range r = f.rootSet L) (x : L) :
    ∃ P : MvPolynomial (Fin n) K, MvPolynomial.aeval r P = x := by
  have halg (i : Fin n) : IsAlgebraic K (r i) :=
    ⟨f, h0, (mem_rootSet.mp (hr ▸ Set.mem_range_self i)).2⟩
  have htop : adjoin K (Set.range r) = ⊤ := by
    rw [hr]; exact (isSplittingField_iff_intermediateField.mp hf).2
  exact (W7Extensions.Finite.finite.2.1 n r htop fun i =>
    W7Extensions.MinimalPolynomial.algebraic_over _ (halg i)).2.2 x

variable (hex : ∀ x : L, ∃ P : MvPolynomial (Fin n) K, MvPolynomial.aeval r P = x)
  (hb : ∀ P : MvPolynomial (Fin n) K, MvPolynomial.aeval r P = 0 → MvPolynomial.aeval s P = 0)

include hb in
/-- Two expressions for one element have the same value after the permutation, because their
difference is a relation. -/
theorem well_defined {P Q : MvPolynomial (Fin n) K}
    (h : MvPolynomial.aeval r P = MvPolynomial.aeval r Q) :
    MvPolynomial.aeval s P = MvPolynomial.aeval s Q := by
  have := hb (P - Q) (by rw [map_sub, h, sub_self])
  rwa [map_sub, sub_eq_zero] at this

/-- The rule `P(r) ↦ P(s)`, with a chosen expression for each element. -/
noncomputable def rule (s : Fin n → L) (x : L) : L := MvPolynomial.aeval s (hex x).choose

include hb in
theorem rule_val (P : MvPolynomial (Fin n) K) :
    rule hex s (MvPolynomial.aeval r P) = MvPolynomial.aeval s P :=
  well_defined hb (hex _).choose_spec

/-- Step 2. The rule respects sums and products, because the substitution does. -/
noncomputable def hom : L →+* L where
  toFun := rule hex s
  map_one' := by simpa using rule_val hex hb 1
  map_zero' := by simpa using rule_val hex hb 0
  map_add' x y := by
    obtain ⟨P, rfl⟩ := hex x
    obtain ⟨Q, rfl⟩ := hex y
    rw [← map_add, rule_val hex hb, rule_val hex hb, rule_val hex hb, map_add]
  map_mul' x y := by
    obtain ⟨P, rfl⟩ := hex x
    obtain ⟨Q, rfl⟩ := hex y
    rw [← map_mul, rule_val hex hb, rule_val hex hb, rule_val hex hb, map_mul]

include hex hb in
/-- Step 2, the statement. -/
theorem step2 : ∃ σ : L →+* L, ∀ P : MvPolynomial (Fin n) K,
    σ (MvPolynomial.aeval r P) = MvPolynomial.aeval s P :=
  ⟨hom hex hb, rule_val hex hb⟩

end Step2

/-- Step 3. The map fixes `K` (constant polynomials) and sends `r_i` to `r_{π(i)}` (the polynomial
`X_i`). It is injective as a map of fields. Its image is a field that contains `K` and all roots, so
it is `L`. -/
theorem step3 {r : Fin n → L} (π : Equiv.Perm (Fin n)) (hgen : adjoin K (Set.range r) = ⊤)
    (σ : L →+* L) (hσ : ∀ P : MvPolynomial (Fin n) K,
      σ (MvPolynomial.aeval r P) = MvPolynomial.aeval (fun i => r (π i)) P) :
    ∃ τ : L ≃ₐ[K] L, (∀ x, τ x = σ x) ∧ ∀ i, τ (r i) = r (π i) := by
  have hK (c : K) : σ (algebraMap K L c) = algebraMap K L c := by
    simpa using hσ (MvPolynomial.C c)
  have hX (i : Fin n) : σ (r i) = r (π i) := by simpa using hσ (MvPolynomial.X i)
  let σ' : L →ₐ[K] L := { σ with commutes' := hK }
  have hle : adjoin K (Set.range r) ≤ σ'.fieldRange := by
    rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨r (π.symm i), (hX _).trans (by rw [Equiv.apply_symm_apply])⟩
  rw [hgen] at hle
  exact ⟨AlgEquiv.ofBijective σ' ⟨σ.injective, fun x => hle (mem_top (x := x))⟩, fun _ => rfl, hX⟩

/-- `fld.symmetry.relations.proof`. Let `L` be a splitting field of the nonconstant `f` over `K`,
and let `r₁, …, rₙ` be the different roots of `f` in `L`. A permutation `π` of the indices comes from
an automorphism of `L/K` exactly if each polynomial relation between the roots over `K` stays true
after the permutation. -/
theorem relations {f : K[X]} (hpos : 0 < f.natDegree) (hf : IsSplittingField K L f)
    (r : Fin n → L) (_ : Function.Injective r) (hr : Set.range r = f.rootSet L)
    (π : Equiv.Perm (Fin n)) :
    (∃ σ : L ≃ₐ[K] L, ∀ i, σ (r i) = r (π i)) ↔
      ∀ P : MvPolynomial (Fin n) K, MvPolynomial.aeval r P = 0 →
        MvPolynomial.aeval (fun i => r (π i)) P = 0 := by
  constructor
  · rintro ⟨σ, h⟩
    exact step1 σ h
  · intro hb
    obtain ⟨σ, hσ⟩ := step2 (expression (ne_zero_of_natDegree_gt hpos) hf hr) hb
    obtain ⟨τ, -, hτ⟩ := step3 π
      (by rw [hr]; exact (isSplittingField_iff_intermediateField.mp hf).2) σ hσ
    exact ⟨τ, hτ⟩

end Arche.Lessons.First.W7Symmetry.Relations
