import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.Tactic
namespace Arche.Lessons.InverseGalois.FrobeniusCycles
noncomputable section
open Polynomial NumberField Module

/-- An integer polynomial with rational coefficients. -/
abbrev overQ (f : ℤ[X]) : ℚ[X] := f.map (Int.castRingHom ℚ)
/-- An integer polynomial modulo a number. -/
abbrev modulo (f : ℤ[X]) (p : ℕ) : (ZMod p)[X] := f.map (Int.castRingHom (ZMod p))

attribute [local instance] Ideal.Quotient.field in
/-- The part of nt.frobenius.cycle-type that is needed. If a monic integer polynomial is separable
modulo `p`, then some element of its Galois group permutes the roots as the `p`-th power permutes
the roots of the reduced polynomial in a finite field in which it splits. -/
theorem frobenius (f : ℤ[X]) (mon : f.Monic) (p : ℕ) [hp : Fact p.Prime]
    (sep : (modulo f p).Separable) :
    ∃ (κ : Type) (_ : Field κ) (_ : Finite κ) (_ : Algebra (ZMod p) κ) (σ : (overQ f).Gal)
      (ρ : (overQ f).rootSet (overQ f).SplittingField ≃ (modulo f p).rootSet κ),
      ∀ r, (ρ (σ • r) : κ) = (ρ r : κ)^p := by
  let N := (overQ f).SplittingField
  let R := 𝓞 N
  have : NumberField N := ⟨⟩
  have sepQ : IsGalois ℚ N := by
    have : Normal ℚ N := Normal.of_isSplittingField (overQ f)
    exact ⟨⟩
  -- a prime ideal above `p`
  have prime : (Ideal.span {(p:ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.out.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hp.out)
  have max : (Ideal.span {(p:ℤ)}).IsMaximal := prime.isMaximal (by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hp.out.ne_zero)
  obtain ⟨P, hP, ov⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := R)
    (Ideal.span {(p:ℤ)})
  have under : P.under ℤ = Ideal.span {(p:ℤ)} := ov.over.symm
  have pP : (p : R) ∈ P := by
    have : (p:ℤ) ∈ P.under ℤ := under ▸ Ideal.mem_span_singleton_self _
    simpa using this
  have P0 : P ≠ ⊥ := by
    rintro rfl
    exact hp.out.ne_zero (by exact_mod_cast (Ideal.mem_bot.mp pP))
  have fin : Finite (R ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient P0
  let κ := R ⧸ P
  have char : CharP κ p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    have := Ideal.Quotient.eq_zero_iff_mem.mpr pP
    simpa using this)
  let alg : Algebra (ZMod p) κ := ZMod.algebra κ p
  have card : Nat.card (ℤ ⧸ P.under ℤ) = p := by
    rw [under, Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv, Nat.card_zmod]
  let π : R →+* κ := Ideal.Quotient.mk P
  -- the polynomial splits over the ring of integers
  let g : R[X] := f.map (algebraMap ℤ R)
  have mg : g.Monic := mon.map _
  have gN : g.map (algebraMap R N) = (overQ f).map (algebraMap ℚ N) := by
    simp only [g, overQ, Polynomial.map_map]
    congr 1
  have gκ : g.map π = (modulo f p).map (algebraMap (ZMod p) κ) := by
    simp only [g, modulo, Polynomial.map_map]
    congr 1
    exact RingHom.ext_int _ _
  have integral (r : N) (hr : aeval r (overQ f) = 0) : IsIntegral ℤ r := by
    refine ⟨f, mon, ?_⟩
    rw [aeval_def, eval₂_map] at hr
    rw [← hr]
    congr 1
  have root (y : R) : aeval (y : N) (overQ f) = 0 ↔ y ∈ g.roots := by
    rw [mem_roots mg.ne_zero, IsRoot, ← eval_map_algebraMap, ← gN]
    change eval (algebraMap R N y) _ = 0 ↔ _
    rw [eval_map_apply, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective R N)]
  have spl : g.Splits := by
    apply Splits.of_splits_map_of_injective (i := algebraMap R N)
      (FaithfulSMul.algebraMap_injective R N)
    · rw [gN]; exact SplittingField.splits (overQ f)
    · intro r hr
      rw [gN] at hr
      have hr' : aeval r (overQ f) = 0 := by
        rw [← eval_map_algebraMap]; exact (mem_roots'.mp hr).2
      exact ⟨⟨r, integral r hr'⟩, rfl⟩
  -- reduction is a bijection between the roots, because the reduced polynomial is separable
  have m0 : g.map π ≠ 0 := (mg.map π).ne_zero
  have rootsκ : (g.map π).roots = g.roots.map π := spl.roots_map_of_ne_zero m0
  have nodup : (g.roots.map π).Nodup := by
    rw [← rootsκ, gκ]
    exact nodup_roots ((separable_map _).mpr sep)
  have rootκ (z : κ) : aeval z (modulo f p) = 0 ↔ ∃ y ∈ g.roots, π y = z := by
    rw [← eval_map_algebraMap, ← gκ, ← Multiset.mem_map, ← rootsκ, mem_roots m0, IsRoot]
  let lift : (overQ f).rootSet N → R := fun r => ⟨r, integral r (mem_rootSet.mp r.property).2⟩
  have lift_mem (r) : lift r ∈ g.roots := (root _).mp (mem_rootSet.mp r.property).2
  have mod0 : modulo f p ≠ 0 := (mon.map _).ne_zero
  let red : (overQ f).rootSet N → (modulo f p).rootSet κ := fun r =>
    ⟨π (lift r), mem_rootSet.mpr ⟨mod0, (rootκ _).mpr ⟨_, lift_mem r, rfl⟩⟩⟩
  have bij : Function.Bijective red := by
    constructor
    · intro r s h
      have h' : π (lift r) = π (lift s) := congrArg Subtype.val h
      have := Multiset.inj_on_of_nodup_map nodup _ (lift_mem r) _ (lift_mem s) h'
      exact Subtype.ext (congrArg (fun y : R => (y : N)) this)
    · rintro ⟨z, hz⟩
      obtain ⟨y, hy, rfl⟩ := (rootκ z).mp (mem_rootSet.mp hz).2
      exact ⟨⟨y, mem_rootSet.mpr ⟨(mon.map _).ne_zero, (root y).mpr hy⟩⟩, rfl⟩
  -- the Frobenius element
  let σ : N ≃ₐ[ℚ] N := arithFrobAt ℤ (N ≃ₐ[ℚ] N) P
  have frob := IsArithFrobAt.arithFrobAt ℤ (N ≃ₐ[ℚ] N) P
  refine ⟨κ, inferInstance, fin, alg, σ, Equiv.ofBijective red bij, fun r => ?_⟩
  have key : π (σ • lift r) = π (lift r) ^ p := by
    have := frob.mk_apply (lift r)
    rwa [card] at this
  exact key

/-- The roots of an irreducible polynomial over the field with `p` elements form one cycle under
the `p`-th power. -/
theorem one_cycle (p : ℕ) [hp : Fact p.Prime] (κ : Type) [Field κ] [Finite κ] [Algebra (ZMod p) κ]
    (g : (ZMod p)[X]) (irr : Irreducible g) (x y : κ) (hx : aeval x g = 0) (hy : aeval y g = 0) :
    ∃ i : ℕ, x^(p^i) = y := by
  have fd : FiniteDimensional (ZMod p) κ := Module.Finite.of_finite
  have same : minpoly (ZMod p) y = minpoly (ZMod p) x := by
    rw [← minpoly.eq_of_irreducible irr hx, ← minpoly.eq_of_irreducible irr hy]
  obtain ⟨τ, hτ⟩ := (Normal.minpoly_eq_iff_mem_orbit κ).mp same
  obtain ⟨i, rfl⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod p) κ).2 τ
  refine ⟨i, ?_⟩
  have h := congrFun (FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate (ZMod p) κ i) x
  rw [← AlgEquiv.coe_pow, ZMod.card] at h
  exact h.symm.trans hτ

/-- An element that is equal to its `p`-th power lies in the field with `p` elements. -/
theorem in_base (p : ℕ) [hp : Fact p.Prime] (κ : Type) [Field κ] [Finite κ] [Algebra (ZMod p) κ]
    (x : κ) (hx : x^p = x) : ∃ c : ZMod p, algebraMap (ZMod p) κ c = x := by
  have fd : FiniteDimensional (ZMod p) κ := Module.Finite.of_finite
  apply (IsGalois.mem_range_algebraMap_iff_fixed x).mpr
  intro τ
  obtain ⟨i, rfl⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod p) κ).2 τ
  have h := congrFun (FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate (ZMod p) κ i) x
  rw [← AlgEquiv.coe_pow, ZMod.card] at h
  refine h.trans ?_
  induction (i:ℕ) with
  | zero => simp
  | succ i ih => rw [pow_succ, pow_mul, ih, hx]

end
end Arche.Lessons.InverseGalois.FrobeniusCycles
