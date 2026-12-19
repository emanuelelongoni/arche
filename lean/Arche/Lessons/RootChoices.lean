import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.NormNum.Irrational

/-! Roman IV §2, equation (2.10) and the simple step of 2.11.
The target's K-algebra structure is the chosen coefficient embedding σ.
The other statements concern two particular polynomials. -/

noncomputable section
namespace Arche.RootChoices
open Polynomial IntermediateField

section Simple
variable {K E L : Type*} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
    {a : E}

/-- The compulsory image test, even when the target is too small. -/
theorem forced (f : K⟮a⟯ →ₐ[K] L) :
    aeval (f (AdjoinSimple.gen K a)) (minpoly K a) = 0 := by
  rw [aeval_algHom_apply, aeval_gen_minpoly, map_zero]

/-- Linear substitution using the power coordinates in increasing order. -/
def substitute (h : IsIntegral K a) (b : L) : K⟮a⟯ →ₗ[K] L :=
  (adjoin.powerBasis h).basis.constr K (fun i => b ^ (i : ℕ))

/-- fld.choices.remainder.proof, coordinates. Expand, distribute, then read each basis value. -/
lemma shortWord (h : IsIntegral K a) (b : L) (r : K[X])
    (hr : r.natDegree < (minpoly K a).natDegree) :
    substitute h b (aeval (AdjoinSimple.gen K a) r) = aeval b r := by
  let d := (minpoly K a).natDegree
  let x := AdjoinSimple.gen K a
  have expand := aeval_eq_sum_range' hr x
  have linear : substitute h b (∑ i ∈ Finset.range d, r.coeff i • x ^ i) =
      ∑ i ∈ Finset.range d, r.coeff i • substitute h b (x ^ i) := by
    simp only [map_sum, map_smul]
  have power (i : ℕ) (hi : i < d) : substitute h b (x ^ i) = b ^ i := by
    let j : Fin (adjoin.powerBasis h).dim := ⟨i, hi⟩
    change substitute h b ((adjoin.powerBasis h).gen ^ (j : ℕ)) = b ^ (j : ℕ)
    rw [← (adjoin.powerBasis h).basis_eq_pow j, substitute, Module.Basis.constr_basis]
  rw [expand, linear, aeval_eq_sum_range' hr b]
  exact Finset.sum_congr rfl fun i hi => congrArg (r.coeff i • ·) (power i (Finset.mem_range.mp hi))

/-- fld.choices.remainder.proof, divide at both roots before applying coordinates. -/
theorem longWord (h : IsIntegral K a) {b : L} (hb : aeval b (minpoly K a) = 0)
    (p : K[X]) : substitute h b (aeval (AdjoinSimple.gen K a) p) = aeval b p := by
  have bound := natDegree_modByMonic_lt p (minpoly.monic h) (minpoly.irreducible h).ne_one
  rw [← aeval_modByMonic_eq_self_of_root (aeval_gen_minpoly K a),
    ← aeval_modByMonic_eq_self_of_root hb]
  exact shortWord h b _ bound

theorem product (h : IsIntegral K a) {b : L} (hb : aeval b (minpoly K a) = 0)
    (x y : K⟮a⟯) : substitute h b (x * y) = substitute h b x * substitute h b y := by
  obtain ⟨p, rfl⟩ := (adjoin.powerBasis h).exists_eq_aeval' x
  obtain ⟨q, rfl⟩ := (adjoin.powerBasis h).exists_eq_aeval' y
  rw [adjoin.powerBasis_gen, ← map_mul, longWord h hb, map_mul, longWord h hb, longWord h hb]

/-- fld.choices.unique.proof, unique. Substitution follows from the map laws. -/
lemma competitor {b : L} (f : K⟮a⟯ →ₐ[K] L) (hf : f (AdjoinSimple.gen K a) = b) (p : K[X]) :
    f (aeval (AdjoinSimple.gen K a) p) = aeval b p := by
  rw [← aeval_algHom_apply, hf]

/-- fld.choices.unique.proof, constants, map, generator and uniqueness on representatives. -/
theorem extendOnce (h : IsIntegral K a) {b : L} (hb : aeval b (minpoly K a) = 0) :
    ∃! f : K⟮a⟯ →ₐ[K] L, f (AdjoinSimple.gen K a) = b ∧
      Function.Injective f ∧ ∀ p : K[X], f (aeval (AdjoinSimple.gen K a) p) = aeval b p := by
  have constants (k : K) :
      substitute h b (algebraMap K K⟮a⟯ k) = algebraMap K L k := by
    simpa only [aeval_C] using longWord h hb (C k)
  let f : K⟮a⟯ →ₐ[K] L :=
    { substitute h b with
      map_zero' := by simp
      map_one' := by simpa using constants 1
      map_mul' := product h hb
      commutes' := constants }
  have gen : f (AdjoinSimple.gen K a) = b := by
    change substitute h b _ = b
    simpa only [aeval_X] using longWord h hb X
  refine ⟨f, ⟨gen, f.injective, longWord h hb⟩, ?_⟩
  intro g hg
  apply AlgHom.ext
  intro x
  obtain ⟨p, rfl⟩ := (adjoin.powerBasis h).exists_eq_aeval' x
  rw [adjoin.powerBasis_gen]
  exact (hg.2.2 p).trans (longWord h hb p).symm

/-- fld.choices.count.proof, read, build and invert using the substitution rule. -/
def choices (L : Type*) [Field L] [Algebra K L] (h : IsIntegral K a) :
    (K⟮a⟯ →ₐ[K] L) ≃ (minpoly K a).rootSet L := by
  have lift (b : (minpoly K a).rootSet L) :=
    extendOnce h (aeval_eq_zero_of_mem_rootSet b.property)
  refine {
    toFun := fun f => ⟨f (AdjoinSimple.gen K a), (mem_rootSet_of_ne (minpoly.ne_zero h)).mpr (forced f)⟩
    invFun := fun b => (lift b).exists.choose
    left_inv := ?_
    right_inv := fun b => Subtype.ext (lift b).exists.choose_spec.1 }
  intro f
  let b : (minpoly K a).rootSet L :=
    ⟨_, (mem_rootSet_of_ne (minpoly.ne_zero h)).mpr (forced f)⟩
  exact (lift b).unique (lift b).exists.choose_spec ⟨rfl, f.injective, competitor f rfl⟩

/-- fld.choices.count.proof, count and retain both formulas of the equivalence. -/
theorem count (L : Type*) [Field L] [Algebra K L] (h : IsIntegral K a) :
    Finite (K⟮a⟯ →ₐ[K] L) ∧
    Nat.card (K⟮a⟯ →ₐ[K] L) = Fintype.card ((minpoly K a).rootSet L) ∧
    ∃ e : (K⟮a⟯ →ₐ[K] L) ≃ (minpoly K a).rootSet L,
      (∀ f, (e f : L) = f (AdjoinSimple.gen K a)) ∧
      ∀ b (p : K[X]), e.symm b (aeval (AdjoinSimple.gen K a) p) = aeval (b : L) p :=
  ⟨Finite.of_equiv _ (choices L h).symm, (Nat.card_congr (choices L h)).trans
    Nat.card_eq_fintype_card, choices L h, fun _ => rfl,
    fun b => (extendOnce h (aeval_eq_zero_of_mem_rootSet b.property)).exists.choose_spec.2.2⟩

/-- fld.choices.split.proof. Replace maps by roots, then apply the split count. -/
theorem splitCount (h : IsIntegral K a) (s : ((minpoly K a).map (algebraMap K L)).Splits) :
    Nat.card (K⟮a⟯ →ₐ[K] L) = (minpoly K a).natSepDegree ∧
    (Nat.card (K⟮a⟯ →ₐ[K] L) = Module.finrank K K⟮a⟯ ↔ (minpoly K a).Separable) := by
  classical
  rw [(count L h).2.1, adjoin.finrank h]
  refine ⟨?_, card_rootSet_eq_natDegree_iff_of_splits (minpoly.ne_zero h) s⟩
  simp only [rootSet_def, Finset.coe_sort_coe, Fintype.card_coe,
    natSepDegree_eq_of_splits _ s]

theorem closedCount (L : Type*) [Field L] [Algebra K L] [IsAlgClosed L] (h : IsIntegral K a) :
    Nonempty (K⟮a⟯ →ₐ[K] L) ∧ Nat.card (K⟮a⟯ →ₐ[K] L) = (minpoly K a).natSepDegree := by
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_aeval_eq_zero L (minpoly K a) (minpoly.degree_pos h).ne'
  exact ⟨⟨(extendOnce h hb).exists.choose⟩, (splitCount h (L := L) (IsAlgClosed.splits _)).1⟩

end Simple

section RealTarget

def realCube : ℝ := 2 ^ (1 / 3 : ℝ)
def cubic : ℚ[X] := X ^ 3 - C 2

theorem cubeValue : realCube ^ 3 = 2 := by
  simpa [realCube, one_div] using
    Real.rpow_inv_natCast_pow (x := 2) (by norm_num) (n := 3) (by decide)

theorem oneReal {b : ℝ} (hb : b ^ 3 = 2) : b = realCube :=
  (show Odd 3 by decide).pow_injective (hb.trans cubeValue.symm)

theorem noFraction (x : ℚ) : x ^ 3 ≠ 2 := by
  intro hx
  have irr : Irrational realCube := by unfold realCube; norm_num
  exact irr ⟨x, oneReal (by exact_mod_cast hx)⟩

theorem cubeMinimum :
    IsIntegral ℚ realCube ∧ minpoly ℚ realCube = cubic ∧ cubic.Separable := by
  have irr : Irreducible cubic := irreducible_X_pow_sub_C_of_prime (by decide) noFraction
  have mon : cubic.Monic := monic_X_pow_sub_C _ (by decide)
  have van : aeval realCube cubic = 0 := by simp [cubic, cubeValue]
  exact ⟨⟨cubic, mon, van⟩,
    (minpoly.eq_of_irreducible_of_monic irr van mon).symm, irr.separable⟩

/-- fld.choices.cube-test.proof. The three targets of the real cube root. -/
theorem threeTargets :
    minpoly ℚ realCube = cubic ∧ cubic.Separable ∧
    Module.finrank ℚ ℚ⟮realCube⟯ = 3 ∧
    IsEmpty (ℚ⟮realCube⟯ →ₐ[ℚ] ℚ) ∧
    Nat.card (ℚ⟮realCube⟯ →ₐ[ℚ] ℝ) = 1 ∧
    Nat.card (ℚ⟮realCube⟯ →ₐ[ℚ] ℂ) = 3 ∧
    ¬ (cubic.map (algebraMap ℚ ℝ)).Splits ∧
    ¬ (cubic.map (algebraMap ℚ ℚ⟮realCube⟯)).Splits ∧
    ¬ Normal ℚ ℚ⟮realCube⟯ := by
  obtain ⟨h, hm, sep⟩ := cubeMinimum
  have d : Module.finrank ℚ ℚ⟮realCube⟯ = 3 := by
    rw [adjoin.finrank h, hm, cubic, natDegree_X_pow_sub_C]
  have zero : IsEmpty (ℚ⟮realCube⟯ →ₐ[ℚ] ℚ) := by
    refine ⟨fun f => noFraction (f (AdjoinSimple.gen ℚ realCube)) ?_⟩
    simpa [hm, cubic, sub_eq_zero] using forced f
  have one : Nat.card (ℚ⟮realCube⟯ →ₐ[ℚ] ℝ) = 1 := by
    rw [(count ℝ h).2.1, Fintype.card_eq_one_iff]
    refine ⟨⟨realCube, (mem_rootSet_of_ne (minpoly.ne_zero h)).mpr (minpoly.aeval _ _)⟩, ?_⟩
    intro b
    apply Subtype.ext
    apply oneReal
    simpa [hm, cubic, sub_eq_zero] using aeval_eq_zero_of_mem_rootSet b.property
  have full (L : Type) [Field L] [Algebra ℚ L]
      (s : (cubic.map (algebraMap ℚ L)).Splits) : Nat.card (ℚ⟮realCube⟯ →ₐ[ℚ] L) = 3 := by
    rw [← hm] at s
    exact ((splitCount h s).2.mpr (hm.symm ▸ sep)).trans d
  have three := full ℂ (IsAlgClosed.splits _)
  have missing (s : (cubic.map (algebraMap ℚ ℝ)).Splits) : False := by
    exact (by decide : (1 : ℕ) ≠ 3) (one.symm.trans (full ℝ s))
  have home (s : (cubic.map (algebraMap ℚ ℚ⟮realCube⟯)).Splits) : False := by
    apply missing
    simpa only [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] using
      s.map (algebraMap ℚ⟮realCube⟯ ℝ)
  refine ⟨hm, sep, d, zero, one, three, missing, home, fun normal => home ?_⟩
  simpa only [minpoly_gen, hm] using normal.splits (AdjoinSimple.gen ℚ realCube)

end RealTarget

section Double

abbrev Base := RatFunc (ZMod 2)
abbrev Ω := AlgebraicClosure Base
def squareTest : Base[X] := X ^ 2 - C RatFunc.X

/-- Degree of numerator minus degree of denominator detects the nonsquare. -/
theorem noSquare (f : Base) : f ^ 2 ≠ RatFunc.X := by
  intro eq
  have nz : f ≠ 0 := by
    intro hf
    apply RatFunc.X_ne_zero (K := ZMod 2)
    simp [← eq, hf]
  have deg := congrArg RatFunc.intDegree eq
  rw [sq, RatFunc.intDegree_mul nz nz, RatFunc.intDegree_X] at deg
  omega

theorem squareMinimum {b : Ω} (hb : b ^ 2 = algebraMap Base Ω RatFunc.X) :
    IsIntegral Base b ∧ minpoly Base b = squareTest ∧ Module.finrank Base Base⟮b⟯ = 2 := by
  have irr : Irreducible squareTest := irreducible_X_pow_sub_C_of_prime (by decide) noSquare
  have mon : squareTest.Monic := monic_X_pow_sub_C _ (by decide)
  have van : aeval b squareTest = 0 := by simp [squareTest, hb]
  have h : IsIntegral Base b := ⟨squareTest, mon, van⟩
  have hm := (minpoly.eq_of_irreducible_of_monic irr van mon).symm
  exact ⟨h, hm, by rw [adjoin.finrank h, hm, squareTest, natDegree_X_pow_sub_C]⟩

theorem doubleFactor {b : Ω} (hb : b ^ 2 = algebraMap Base Ω RatFunc.X) :
    squareTest.map (algebraMap Base Ω) = (X - C b)^2 := by
  rw [squareTest, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, ← hb, map_pow,
    sub_pow_char]

/-- The repeated root of squareTest is the only possible image of b. -/
theorem singleImage {b : Ω} (h : IsIntegral Base b) (hm : minpoly Base b = squareTest)
    (fac : squareTest.map (algebraMap Base Ω) = (X - C b)^2) :
    Nat.card (Base⟮b⟯ →ₐ[Base] Ω) = 1 := by
  rw [(count Ω h).2.1, Fintype.card_eq_one_iff]
  refine ⟨⟨b, (mem_rootSet_of_ne (minpoly.ne_zero h)).mpr (minpoly.aeval _ _)⟩, ?_⟩
  rintro ⟨y, mem⟩
  have hy := aeval_eq_zero_of_mem_rootSet mem
  rw [hm, aeval_def, ← eval_map, fac, eval_pow, eval_sub, eval_X, eval_C] at hy
  exact Subtype.ext (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hy))

theorem squareCase {b : Ω} (hb : b ^ 2 = algebraMap Base Ω RatFunc.X) :
    minpoly Base b = squareTest ∧ Module.finrank Base Base⟮b⟯ = 2 ∧
    squareTest.map (algebraMap Base Ω) = (X - C b)^2 ∧
    Nat.card (Base⟮b⟯ →ₐ[Base] Ω) = 1 ∧
    ¬ squareTest.Separable ∧ IsPurelyInseparable Base Base⟮b⟯ ∧ Normal Base Base⟮b⟯ := by
  obtain ⟨h, hm, d⟩ := squareMinimum hb
  have fac := doubleFactor hb
  have one := singleImage h hm fac
  have s : ((minpoly Base b).map (algebraMap Base Ω)).Splits := by
    rw [hm, fac]
    exact (Splits.X_sub_C b).pow _
  have bad : ¬ squareTest.Separable := by
    intro sep
    have := (splitCount h s).2.mpr (hm.symm ▸ sep)
    exact (by decide : (1 : ℕ) ≠ 2) (one.symm.trans (this.trans d))
  have pure : IsPurelyInseparable Base Base⟮b⟯ :=
    (isPurelyInseparable_adjoin_simple_iff_pow_mem Base Ω 2).mpr
      ⟨1, RatFunc.X, by rw [pow_one, hb]⟩
  exact ⟨hm, d, fac, one, bad, pure, IsPurelyInseparable.normal Base Base⟮b⟯⟩

theorem repeated :
    ∃ b : AlgebraicClosure (RatFunc (ZMod 2)),
      b ^ 2 = algebraMap Base (AlgebraicClosure Base) RatFunc.X ∧
      minpoly Base b = squareTest ∧
      Module.finrank Base Base⟮b⟯ = 2 ∧
      (squareTest.map (algebraMap Base (AlgebraicClosure Base))) = (X - C b)^2 ∧
      Nat.card (Base⟮b⟯ →ₐ[Base] AlgebraicClosure Base) = 1 ∧
      ¬ squareTest.Separable ∧ IsPurelyInseparable Base Base⟮b⟯ ∧ Normal Base Base⟮b⟯ := by
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap Base Ω RatFunc.X)
    (show 0 < 2 by decide)
  exact ⟨b, hb, squareCase hb⟩

theorem diagnose {b : Ω} (hb : b ^ 2 = algebraMap Base Ω RatFunc.X) :
    Nat.card (ℚ⟮realCube⟯ →ₐ[ℚ] ℝ) = 1 ∧ Nat.card (ℚ⟮realCube⟯ →ₐ[ℚ] ℂ) = 3 ∧
    Nat.card (Base⟮b⟯ →ₐ[Base] Ω) = 1 := by
  obtain ⟨_, _, _, _, one, three, _⟩ := threeTargets
  exact ⟨one, three, (squareCase hb).2.2.2.1⟩

end Double

end Arche.RootChoices
