import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.Tower
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! Roman IV, Theorem 1.11 with two finite bases.
The upper index comes first. The lower vector acts on the upper vector
by multiplication through the inclusion K → E. -/

noncomputable section
namespace Arche.TowerBasis

open Module IntermediateField

section Rows
variable {F K E I J : Type*} [Field F] [Field K] [Field E]
    [Algebra F K] [Algebra K E] [Algebra F E] [IsScalarTower F K E]
    [Fintype I] [Fintype J] (a : Basis I K E) (b : Basis J F K)

/-- Each row contributes one K-letter. -/
theorem regroup (c : I × J → F) :
    ∑ p, c p • (b p.2 • a p.1) = ∑ i, (∑ j, c (i, j) • b j) • a i := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_smul, smul_assoc]

/-- Test the upper coefficients over K, then each row over F. -/
theorem testZero : LinearIndependent F (fun p : I × J => b p.2 • a p.1) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc p => ?_
  rw [regroup a b] at hc
  have rows := Fintype.linearIndependent_iff.mp a.linearIndependent _ hc
  exact Fintype.linearIndependent_iff.mp b.linearIndependent (fun j => c (p.1, j))
    (rows p.1) p.2

theorem fill (x : E) :
    ∑ p : I × J, b.repr (a.repr x p.1) p.2 • (b p.2 • a p.1) = x := by
  rw [regroup a b (fun p => b.repr (a.repr x p.1) p.2)]
  simp only [b.sum_repr, a.sum_repr]

theorem spanning : Submodule.span F (Set.range (fun p : I × J => b p.2 • a p.1)) = ⊤ := by
  apply top_unique
  rw [Submodule.top_le_span_range_iff_forall_exists_fun]
  exact fun x => ⟨fun p => b.repr (a.repr x p.1) p.2, fill a b x⟩

def key : Basis (I × J) F E :=
  Basis.mk (testZero a b) (spanning a b).ge

theorem key_apply (p : I × J) : key a b p = b p.2 • a p.1 := by
  simp [key]

theorem product :
    Function.Injective (fun p : I × J => b p.2 • a p.1) ∧
    LinearIndependent F (fun p : I × J => b p.2 • a p.1) ∧
    Submodule.span F (Set.range (fun p : I × J => b p.2 • a p.1)) = ⊤ ∧
    (∀ x : E, ∃! c : I × J → F, ∑ p, c p • (b p.2 • a p.1) = x) := by
  refine ⟨(testZero a b).injective, testZero a b, spanning a b, fun x => ?_⟩
  let d := key a b
  simp_rw [← key_apply a b, ← Basis.equivFun_symm_apply]
  exact ⟨d.equivFun x, d.equivFun.symm_apply_apply x,
    fun c hc => d.equivFun.symm.injective (hc.trans (d.equivFun.symm_apply_apply x).symm)⟩

include a b in
theorem degrees : finrank F E = finrank K E * finrank F K := by
  rw [finrank_eq_card_basis (key a b), Fintype.card_prod,
    finrank_eq_card_basis a, finrank_eq_card_basis b]

end Rows

theorem countMessages (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Finite F] [FiniteDimensional F E] :
    Finite E ∧ Nat.card E = Nat.card F ^ finrank F E := by
  let b := Module.finBasis F E
  refine ⟨Finite.of_injective _ b.equivFun.injective, ?_⟩
  rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_fun, Nat.card_fin]

section Relay
variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    {K E : IntermediateField F Ω}

/-- The containing field alone has to be finite over F. -/
theorem obstruction [FiniteDimensional F E] (h : K ≤ E) : finrank F K ∣ finrank F E := by
  let := (inclusion h).toRingHom.toAlgebra
  have : IsScalarTower F K E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional F K := FiniteDimensional.left F K E
  have : FiniteDimensional K E := FiniteDimensional.right F K E
  exact dvd_iff_exists_eq_mul_left.mpr
    ⟨finrank K E, degrees (finBasis K E) (finBasis F K)⟩

theorem relay [Finite F] [FiniteDimensional F K] [FiniteDimensional F E]
    (q : Nat.card F = 2) (hk : finrank F K = 3) (he : finrank F E = 8) :
    Nat.card K = 8 ∧ ¬ K ≤ E ∧ Nat.card E = 256 ∧ Nat.card K < Nat.card E := by
  have bad : ¬ K ≤ E := by
    intro h
    have d := obstruction h
    rw [hk, he] at d
    exact (by decide : ¬ 3 ∣ 8) d
  rw [(countMessages F K).2, (countMessages F E).2, q, hk, he]
  exact ⟨rfl, bad, rfl, by decide⟩

end Relay

open Polynomial in
theorem quadratic {z : ℂ} (r : ℚ) (hs : z ^ 2 = r) (hn : z ∉ (algebraMap ℚ ℂ).range) :
    FiniteDimensional ℚ ℚ⟮z⟯ ∧ finrank ℚ ℚ⟮z⟯ = 2 := by
  let p : ℚ[X] := X ^ 2 - C r
  have monic : p.Monic := monic_X_pow_sub_C r (by decide)
  have root : aeval z p = 0 := by
    simp [p, hs]
  have hi : IsIntegral ℚ z := ⟨p, monic, root⟩
  have upper := natDegree_le_of_dvd (minpoly.dvd ℚ z root) monic.ne_zero
  rw [show p.natDegree = 2 from natDegree_X_pow_sub_C r] at upper
  refine ⟨adjoin.finiteDimensional hi, ?_⟩
  rw [adjoin.finrank hi]
  exact upper.antisymm ((minpoly.two_le_natDegree_iff hi).mpr hn)

theorem nonReal : ¬ ℚ⟮Complex.I⟯ ≤ ℚ⟮(↑(Real.sqrt 2) : ℂ)⟯ := by
  let f : ℝ →ₐ[ℚ] ℂ := { Complex.ofRealHom with commutes' := fun r => by simp }
  have inside : ℚ⟮(↑(Real.sqrt 2) : ℂ)⟯ ≤ f.fieldRange :=
    adjoin_simple_le_iff.mpr ⟨Real.sqrt 2, rfl⟩
  intro h
  obtain ⟨r, hr⟩ := inside (h (mem_adjoin_simple_self ℚ Complex.I))
  change (r : ℂ) = Complex.I at hr
  simpa using congrArg Complex.im hr

theorem proposal :
    Infinite ℚ ∧ FiniteDimensional ℚ ℚ⟮Complex.I⟯ ∧
    FiniteDimensional ℚ ℚ⟮(↑(Real.sqrt 2) : ℂ)⟯ ∧
    finrank ℚ ℚ⟮Complex.I⟯ = 2 ∧ finrank ℚ ℚ⟮(↑(Real.sqrt 2) : ℂ)⟯ = 2 ∧
    finrank ℚ ℚ⟮Complex.I⟯ ∣ finrank ℚ ℚ⟮(↑(Real.sqrt 2) : ℂ)⟯ ∧
    ¬ ℚ⟮Complex.I⟯ ≤ ℚ⟮(↑(Real.sqrt 2) : ℂ)⟯ := by
  have ni : Complex.I ∉ (algebraMap ℚ ℂ).range := by
    rintro ⟨r, hr⟩
    simpa using congrArg Complex.im hr
  have ns : (↑(Real.sqrt 2) : ℂ) ∉ (algebraMap ℚ ℂ).range := by
    rintro ⟨r, hr⟩
    apply irrational_sqrt_two.ne_rat r
    simpa using congrArg Complex.re hr.symm
  obtain ⟨fi, di⟩ := quadratic (-1) (by simp [Complex.I_sq] : Complex.I ^ 2 = _) ni
  obtain ⟨fs, ds⟩ := quadratic 2 (by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num) ns
  exact ⟨inferInstance, fi, fs, di, ds, by rw [di, ds], nonReal⟩

theorem message {F K E : Type*} [Field F] [Field K] [Field E]
    [Algebra F K] [Algebra K E] [Algebra F E] [IsScalarTower F K E]
    (u : K) (v w : E) (A : Basis (Fin 3) K E) (B : Basis (Fin 2) F K)
    (hu : ⇑A = ![1, v, w]) (hl : ⇑B = ![1, u]) :
    (∑ p : Fin 3 × Fin 2, (![![1,1], ![1,-1], ![0,1]] p.1 p.2 : F) •
      (B p.2 • A p.1)) =
      (1 + u) • (1 : E) + (1 - u) • v + u • w ∧
    finrank F E = 6 ∧
    (Finite F → Nat.card E = Nat.card F ^ 6 ∧ (Nat.card F = 2 → Nat.card E = 64)) := by
  have six : finrank F E = 6 := by
    rw [degrees A B, finrank_eq_card_basis A, finrank_eq_card_basis B,
      Fintype.card_fin, Fintype.card_fin]
  refine ⟨?_, six, fun hf => ?_⟩
  · rw [regroup A B (fun p => ![![1,1], ![1,-1], ![0,1]] p.1 p.2)]
    simp [Fin.sum_univ_three, Fin.sum_univ_two, hu, hl, sub_eq_add_neg]
  · have := Module.Finite.of_basis (key A B)
    rw [(countMessages F E).2, six]
    exact ⟨rfl, fun h => by rw [h]; decide⟩

end Arche.TowerBasis
