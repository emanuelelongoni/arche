import Arche.Developments.SumOfTwoRoots.Claim2
import Arche.Lessons.First.W7Extensions.SumOfRoots
import Arche.Lessons.First.W7Extensions.Transitive

set_option autoImplicit false

namespace Arche.Developments.SumOfTwoRoots.Claim6

/-!
Certificate for the claim `m6` of `dev.fld.extensions.algebraic-elements.sum-of-two-roots`, stated
in the section "Twice gives nothing new". The bound 30 is found as in the reading, in the tower of
`ℚ`, `M = ℚ(√2, ∛3)` and `M(a)`.
-/

open Polynomial Module IntermediateField
open Arche.Lessons.First.W7Extensions

/-- The field of the elements of `L` that are algebraic over the subfield `K`. -/
noncomputable def closure {L : Type*} [Field L] (K : Subfield L) : Subfield L :=
  (algebraicClosure K L).toSubfield

/-- `closure K` consists of the elements that are algebraic over `K`. -/
theorem mem_closure {L : Type*} [Field L] (K : Subfield L) (x : L) :
    x ∈ closure K ↔ IsAlgebraic K x := mem_algebraicClosure_iff

/-- An equation over a smaller subfield is an equation over a larger one. -/
theorem larger {L : Type*} [Field L] {K K' : Subfield L} (h : K ≤ K') {x : L}
    (hx : IsAlgebraic K x) : IsAlgebraic K' x := by
  obtain ⟨p, p0, hp⟩ := hx
  refine ⟨p.map (Subfield.inclusion h),
    (Polynomial.map_ne_zero_iff (Subfield.inclusion h).injective).mpr p0, ?_⟩
  rw [aeval_def, eval₂_map]
  exact hp

/-- The claim `m6`. -/
theorem certificate :
    -- a root of `X⁵ - √2 X + ∛3`
    (∃ r : ℝ, r = (3 : ℝ) ^ (1 / 3 : ℝ) ∧ r ^ 3 = 3 ∧
      ∀ a : ℂ, a ^ 5 - (√2 : ℝ) * a + r = 0 →
        ∃ p : ℚ[X], p ≠ 0 ∧ p.natDegree ≤ 30 ∧ aeval a p = 0) ∧
    -- the three properties of a closure
    ∀ (L : Type*) [Field L], ∃ cl : Subfield L → Subfield L,
      (∀ K x, x ∈ cl K ↔ IsAlgebraic K x) ∧
      (∀ K, K ≤ cl K) ∧ (∀ K K', K ≤ K' → cl K ≤ cl K') ∧ ∀ K, cl (cl K) = cl K := by
  constructor
  · obtain ⟨square, cube, -⟩ := SumOfRoots.sum_of_roots
    refine ⟨_, rfl, cube, fun a ha => ?_⟩
    generalize (3 : ℝ) ^ (1 / 3 : ℝ) = r at cube ha
    let M := ℚ⟮((√2 : ℝ) : ℂ), (r : ℂ)⟯
    obtain ⟨-, -, least, fin, six, -⟩ := Claim2.certificate ((√2 : ℝ) : ℂ) (r : ℂ)
      (X ^ 2 - C 2 : ℚ[X]) (X ^ 3 - C 3) 2 3 (by compute_degree!) (by compute_degree!)
      (by norm_num) (by norm_num)
      (by rw [map_sub, map_pow, aeval_X, aeval_C, ← Complex.ofReal_pow, square]; simp)
      (by rw [map_sub, map_pow, aeval_X, aeval_C, ← Complex.ofReal_pow, cube]; simp)
    change FiniteDimensional ℚ M at fin
    change finrank ℚ M ≤ 2 * 3 at six
    -- the equation has its coefficients in `M`
    let f : M[X] := X ^ 5 - C ⟨_, least.1.1⟩ * X + C ⟨_, least.1.2⟩
    have deg : f.natDegree = 5 := by simp only [f]; compute_degree!
    have root : aeval a f = 0 := by
      simp only [f, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C]
      exact ha
    obtain ⟨ia, five⟩ := AlgebraicElements.degree_le (ne_zero_of_natDegree_gt (n := 0)
      (by omega)) root
    rw [deg] at five
    have finM : FiniteDimensional M M⟮a⟯ := adjoin.finiteDimensional ia
    -- the degrees multiply
    have finQ : FiniteDimensional ℚ (M⟮a⟯.restrictScalars ℚ) := FiniteDimensional.trans ℚ M M⟮a⟯
    have mult : finrank ℚ M * finrank M M⟮a⟯ = finrank ℚ (M⟮a⟯.restrictScalars ℚ) :=
      finrank_mul_finrank ℚ M M⟮a⟯
    obtain ⟨p, p0, dp, hp⟩ := Claim2.room (M⟮a⟯.restrictScalars ℚ) (c := a)
      (mem_adjoin_simple_self M a)
    exact ⟨p, p0, dp.trans (mult ▸ Nat.mul_le_mul six five), hp⟩
  · intro L _
    have sub (K : Subfield L) : K ≤ closure K := fun x hx =>
      (mem_closure K x).mpr (isAlgebraic_algebraMap (⟨x, hx⟩ : K))
    refine ⟨closure, mem_closure, sub, fun K K' h x hx => ?_, fun K => le_antisymm ?_ (sub _)⟩
    · exact (mem_closure K' x).mpr (larger h ((mem_closure K x).mp hx))
    · exact fun x hx => Transitive.transitive.2.2 x ((mem_closure (closure K) x).mp hx)

end Arche.Developments.SumOfTwoRoots.Claim6
