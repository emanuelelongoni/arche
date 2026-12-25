import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Tactic

/-!
# Sums cannot tell the plane from the line

`set.match.line-and-plane.proof`: match a basis of the line with a basis of the plane, over the
rational numbers.
-/

namespace Arche.Lessons.Next.N8Sizes.LinePlane

open Module Cardinal

variable {ι : Type}

/-- Step 1. A basis of `ℝ` over `ℚ` is infinite: otherwise the line would be a copy of the countable
set `ℚⁿ`. -/
theorem basis_infinite (b : Basis ι ℚ ℝ) : Infinite ι := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  have := Fintype.ofFinite ι
  -- the coordinates give a bijection between the line and `ℚⁿ`
  have e : ℝ ≃ (ι → ℚ) := b.equivFun.toEquiv
  have : Countable ℝ := e.injective.countable
  exact Cardinal.not_countable_real Set.countable_univ

/-- The two copies `(b, 0)` and `(0, b)` of the basis. -/
def copies (b : ι → ℝ) : ι ⊕ ι → ℝ × ℝ := Sum.elim (fun i => (b i, 0)) (fun i => (0, b i))

/-- Step 2, first half. To write `(x, y)` with the two copies means to write `x` and `y` with `b`:
the coefficients of `(x, y)` are exactly those of `x`, followed by those of `y`. -/
theorem combination (b : Basis ι ℚ ℝ) (q : ι ⊕ ι →₀ ℚ) (x y : ℝ) :
    Finsupp.linearCombination ℚ (copies b) q = (x, y) ↔
      Finsupp.linearCombination ℚ b (Finsupp.sumFinsuppEquivProdFinsupp q).1 = x ∧
      Finsupp.linearCombination ℚ b (Finsupp.sumFinsuppEquivProdFinsupp q).2 = y := by
  have key : ∀ q : ι ⊕ ι →₀ ℚ, Finsupp.linearCombination ℚ (copies b) q =
      (Finsupp.linearCombination ℚ b (Finsupp.sumFinsuppEquivProdFinsupp q).1,
        Finsupp.linearCombination ℚ b (Finsupp.sumFinsuppEquivProdFinsupp q).2) := by
    intro q
    obtain ⟨⟨u, v⟩, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective q
    rw [Equiv.apply_symm_apply]
    change Finsupp.linearCombination ℚ (copies b) (Finsupp.sumElim u v) = _
    rw [Finsupp.linearCombination_apply, Finsupp.sum_sumElim]
    ext
    · simp [copies, Finsupp.linearCombination_apply, Finsupp.sum, Prod.fst_sum]
    · simp [copies, Finsupp.linearCombination_apply, Finsupp.sum, Prod.snd_sum]
  rw [key, Prod.mk.injEq]

/-- Step 2, first half, concluded. Every point of the plane is a combination of the two copies in
exactly one way. -/
theorem unique_combination (b : Basis ι ℚ ℝ) :
    Function.Bijective (Finsupp.linearCombination ℚ (copies b)) := by
  have hb : Function.Bijective (Finsupp.linearCombination ℚ b) := by
    rw [← b.coe_repr_symm]
    exact b.repr.symm.bijective
  constructor
  · intro q r h
    have hr := (combination b r _ _).mp rfl
    have hq := (combination b q _ _).mp h
    exact Finsupp.sumFinsuppEquivProdFinsupp.injective
      (Prod.ext (hb.1 (hq.1.trans hr.1.symm)) (hb.1 (hq.2.trans hr.2.symm)))
  · rintro ⟨x, y⟩
    obtain ⟨u, rfl⟩ := hb.2 x
    obtain ⟨v, rfl⟩ := hb.2 y
    refine ⟨Finsupp.sumFinsuppEquivProdFinsupp.symm (u, v), (combination b _ _ _).mpr ?_⟩
    simp

/-- The two copies as a basis of the plane. -/
noncomputable def planeBasis (b : Basis ι ℚ ℝ) : Basis (ι ⊕ ι) ℚ (ℝ × ℝ) :=
  Basis.ofRepr (LinearEquiv.ofBijective _ (unique_combination b)).symm

theorem planeBasis_apply (b : Basis ι ℚ ℝ) (i : ι ⊕ ι) : planeBasis b i = copies b i := by
  change (LinearEquiv.ofBijective _ (unique_combination b)) (Finsupp.single i 1) = _
  simp

/-- Step 2, second half. Two disjoint copies of an infinite set have the size of the set. -/
theorem same_size [Infinite ι] : Nonempty (ι ≃ ι ⊕ ι) := by
  rw [← Cardinal.eq, Cardinal.mk_sum, Cardinal.lift_id,
    Cardinal.add_eq_self (Cardinal.aleph0_le_mk ι)]

/-- Step 3. A bijection `β` between two bases gives the bijection `∑ q_b b ↦ ∑ q_b β(b)`, and it
respects sums. -/
theorem match_bases {κ : Type} (b : Basis ι ℚ ℝ) (c : Basis κ ℚ (ℝ × ℝ)) (β : ι ≃ κ) :
    ∃ h : ℝ ≃+ ℝ × ℝ, ∀ q : ι →₀ ℚ,
      h (q.sum fun i a => a • b i) = q.sum fun i a => a • c (β i) := by
  let φ : ℝ → ℝ × ℝ := fun x => (b.repr x).sum fun i a => a • c (β i)
  let ψ : ℝ × ℝ → ℝ := fun v => (c.repr v).sum fun k a => a • b (β.symm k)
  -- well defined: a real number has only one row of coefficients
  have hφ : ∀ q : ι →₀ ℚ, φ (q.sum fun i a => a • b i) = q.sum fun i a => a • c (β i) := by
    intro q
    have : b.repr (q.sum fun i a => a • b i) = q := b.repr_linearCombination q
    simp only [φ, this]
  have hψ : ∀ q : κ →₀ ℚ, ψ (q.sum fun k a => a • c k) = q.sum fun k a => a • b (β.symm k) := by
    intro q
    have : c.repr (q.sum fun k a => a • c k) = q := c.repr_linearCombination q
    simp only [ψ, this]
  refine ⟨⟨⟨φ, ψ, ?_, ?_⟩, ?_⟩, hφ⟩
  · intro x
    have h := hψ ((b.repr x).mapDomain β)
    rw [Finsupp.sum_mapDomain_index (by simp) (by intros; rw [add_smul]),
      Finsupp.sum_mapDomain_index (by simp) (by intros; rw [add_smul])] at h
    simp only [Equiv.symm_apply_apply] at h
    exact h.trans (b.linearCombination_repr x)
  · intro v
    have h := hφ ((c.repr v).mapDomain β.symm)
    rw [Finsupp.sum_mapDomain_index (by simp) (by intros; rw [add_smul]),
      Finsupp.sum_mapDomain_index (by simp) (by intros; rw [add_smul])] at h
    simp only [Equiv.apply_symm_apply] at h
    exact h.trans (c.linearCombination_repr v)
  · intro x y
    change φ (x + y) = φ x + φ y
    simp only [φ, map_add]
    exact Finsupp.sum_add_index' (by simp) (by intros; rw [add_smul])

/-- Step 4, first half. A continuous map that respects sums is `x ↦ x h(1)`. -/
theorem on_a_line (h : ℝ →+ ℝ × ℝ) (hc : Continuous h) (x : ℝ) : h x = x • h 1 := by
  have rational : ∀ q : ℚ, h q = (q : ℝ) • h 1 := by
    intro q
    have := map_rat_smul h q 1
    rw [Rat.smul_def, mul_one] at this
    rw [this, Rat.cast_smul_eq_qsmul]
  -- every real number is a limit of rational ones
  have := Rat.denseRange_cast (𝕜 := ℝ) |>.equalizer hc
    (continuous_id.smul continuous_const : Continuous fun x : ℝ => x • h 1) (funext rational)
  exact congrFun this x

/-- Step 4. The values of a continuous one lie on one line, so it is not surjective. -/
theorem not_continuous (h : ℝ ≃+ ℝ × ℝ) : ¬ Continuous h := by
  intro hc
  have line := on_a_line h.toAddMonoidHom hc
  obtain ⟨x, hx⟩ := h.surjective (1, 0)
  obtain ⟨y, hy⟩ := h.surjective (0, 1)
  have hx' := (line x).symm.trans hx
  have hy' := (line y).symm.trans hy
  simp only [Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hx' hy'
  rcases mul_eq_zero.mp hx'.2 with h0 | h0
  · rw [h0, zero_mul] at hx'
    exact zero_ne_one hx'.1
  · rw [h0, mul_zero] at hy'
    exact zero_ne_one hy'.2

/-- `set.match.line-and-plane.proof`. The additive groups of the line and of the plane are isomorphic,
and no isomorphism between them is continuous. -/
theorem line_and_plane :
    Nonempty (ℝ ≃+ ℝ × ℝ) ∧ ∀ h : ℝ ≃+ ℝ × ℝ, ¬ Continuous h := by
  refine ⟨?_, not_continuous⟩
  let b := Basis.ofVectorSpace ℚ ℝ
  have := basis_infinite b
  obtain ⟨β⟩ := same_size (ι := Basis.ofVectorSpaceIndex ℚ ℝ)
  obtain ⟨h, -⟩ := match_bases b (planeBasis b) β
  exact ⟨h⟩

end Arche.Lessons.Next.N8Sizes.LinePlane
