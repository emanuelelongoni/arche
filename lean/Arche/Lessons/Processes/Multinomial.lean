import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic

/-!
The multinomial formula: how many of `n` independent points fall into each of finitely many disjoint
cells. It is used for uniform points in intervals and for the colours of events.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
namespace Arche.Lessons.Processes.Multinomial
noncomputable section

/-- The number of the maps from `A` to `ι` that take each value `i` exactly `k i` times. -/
lemma card_maps {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq A] [DecidableEq ι] (k : ι → ℕ)
    (h : ∑ i, k i = Fintype.card A) :
    #{f : A → ι | ∀ i, #{a | f a = i} = k i} = Nat.multinomial univ k := by
  let K : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm k
  -- the coefficient of `∏ Xᵢ^(k i)` in `(∑ Xᵢ)^|A|`
  have e₁ : (∑ i, MvPolynomial.X i : MvPolynomial ι ℕ) ^ Fintype.card A =
      ∑ f : A → ι, MvPolynomial.monomial (∑ a, Finsupp.single (f a) 1) 1 := by
    rw [← card_univ, ← prod_const, prod_univ_sum, Fintype.piFinset_univ]
    refine sum_congr rfl fun f _ => ?_
    rw [MvPolynomial.monomial_sum_one]; rfl
  have e₂ := sum_pow_eq_sum_piAntidiag (univ : Finset ι) (fun i => (MvPolynomial.X i : MvPolynomial ι ℕ))
    (Fintype.card A)
  have mon (l : ι → ℕ) : ∏ i, (MvPolynomial.X i : MvPolynomial ι ℕ) ^ l i =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm l) 1 := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp)]
    rfl
  have c := congrArg (fun p : MvPolynomial ι ℕ => p.coeff K) (e₁.symm.trans e₂)
  simp only [mon, ← nsmul_eq_mul, MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_smul,
    smul_apply, MvPolynomial.coeff_monomial] at c
  rw [sum_eq_single k] at c
  · rw [card_filter]
    convert c using 1
    · refine sum_congr rfl fun f _ => ?_
      congr 1
      rw [eq_iff_iff, DFunLike.ext_iff]
      refine forall_congr' fun i => ?_
      rw [sum_apply, card_filter, eq_comm]
      simp only [K, Finsupp.single_apply, Finsupp.equivFunOnFinite_symm_apply_apply]
      exact iff_of_eq (congrArg _ (sum_congr rfl fun a _ => by congr 1; exact propext eq_comm))
    · simp [K]
  · intro l _ hl
    rw [ite_eq_right fun e => hl (Finsupp.equivFunOnFinite.symm.injective e.symm)]
    simp
  · intro hk; exact absurd (by simpa [mem_piAntidiag] using h) hk

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω}

/-- **The multinomial formula.** Independent points `X a`, `a ∈ A`, each in the cell `C i` with the
probability `q i`. The probability that for all `i` the cell `C i` contains `k i` of the `n = ∑ k i`
points is `n!/∏ (k i)! · ∏ (q i)^(k i)`. -/
theorem cells {A ι : Type*} [Fintype A] [Fintype ι] {X : A → Ω → E}
    (hX : ∀ a, Measurable (X a)) (ind : iIndepFun X P) {C : ι → Set E}
    (hC : ∀ i, MeasurableSet (C i)) (dis : Pairwise fun i j => Disjoint (C i) (C j)) {q : ι → ℝ≥0∞}
    (hq : ∀ a i, P (X a ⁻¹' C i) = q i) (k : ι → ℕ) (h : ∑ i, k i = Fintype.card A) :
    P {ω | ∀ i, {a | X a ω ∈ C i}.ncard = k i} = Nat.multinomial univ k * ∏ i, q i ^ k i := by
  classical
  let F : Finset (A → ι) := {f | ∀ i, #{a | f a = i} = k i}
  -- say in which cell each point lies
  have e : {ω | ∀ i, {a | X a ω ∈ C i}.ncard = k i} = ⋃ f ∈ F, ⋂ a, X a ⁻¹' C (f a) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage, exists_prop, F,
      mem_filter, mem_univ, true_and]
    constructor
    · intro hk
      have ex : ∀ a, ∃ i, X a ω ∈ C i := by
        have d : Set.PairwiseDisjoint (univ : Finset ι) fun i => ({a | X a ω ∈ C i} : Finset A) :=
          fun i _ j _ hij => disjoint_left.mpr fun a ha hb =>
            Set.disjoint_left.mp (dis hij) (by simpa using ha) (by simpa using hb)
        have c := card_biUnion d
        have k' (i : ι) : #{a | X a ω ∈ C i} = k i := by
          rw [← hk i, ← Set.ncard_coe_finset]; simp
        rw [sum_congr rfl fun i _ => k' i, h, card_eq_iff_eq_univ] at c
        intro a
        have := mem_univ a
        rw [← c] at this
        simpa using this
      choose f hf using ex
      refine ⟨f, fun i => ?_, hf⟩
      rw [← hk i, ← Set.ncard_coe_finset]
      congr 1; ext a
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      exact ⟨fun e => e ▸ hf a, fun hi => by_contra fun ne =>
        Set.disjoint_left.mp (dis ne) (hf a) hi⟩
    · rintro ⟨f, hf, hc⟩ i
      rw [← hf i, ← Set.ncard_coe_finset]
      congr 1; ext a
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      exact ⟨fun hi => by_contra fun ne => Set.disjoint_left.mp (dis ne) (hc a) hi,
        fun e => e ▸ hc a⟩
  rw [e, measure_biUnion_finset]
  · have v (f : A → ι) (hf : f ∈ F) : P (⋂ a, X a ⁻¹' C (f a)) = ∏ i, q i ^ k i := by
      have := ind.measure_inter_preimage_eq_mul univ (sets := fun a => C (f a)) fun a _ => hC _
      simp only [mem_univ, Set.iInter_true] at this
      rw [this]
      simp only [hq]
      rw [← prod_fiberwise univ f fun a => q (f a)]
      refine prod_congr rfl fun i _ => ?_
      rw [prod_congr rfl fun a ha => by rw [(mem_filter.mp ha).2], prod_const,
        (mem_filter.mp hf).2 i]
    rw [sum_congr rfl v, sum_const, card_maps k h, nsmul_eq_mul]
  · intro f _ g _ hfg
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hfg
    exact Set.disjoint_left.mpr fun ω h₁ h₂ =>
      Set.disjoint_left.mp (dis ha) (Set.mem_iInter.mp h₁ a) (Set.mem_iInter.mp h₂ a)
  · exact fun f _ => .iInter fun a => hX a (hC _)

/-- The factor `n!/∏ (k i)!`. -/
lemma multinomial_real {ι : Type*} [Fintype ι] (k : ι → ℕ) :
    (Nat.multinomial univ k : ℝ) = (∑ i, k i).factorial / ∏ i, ((k i).factorial : ℝ) := by
  rw [eq_div_iff (by positivity), mul_comm]
  exact_mod_cast Nat.multinomial_spec univ k

/-- The number of the points in a cell is a random variable. -/
lemma measurable_number {A : Type*} [Finite A] {X : A → Ω → E} (hX : ∀ a, Measurable (X a))
    {C : Set E} (hC : MeasurableSet C) : Measurable fun ω => {a | X a ω ∈ C}.ncard := by
  classical
  have := Fintype.ofFinite A
  have : (fun ω => {a | X a ω ∈ C}.ncard) = fun ω => ∑ a, (X a ⁻¹' C).indicator (fun _ => 1) ω := by
    funext ω
    rw [show {a | X a ω ∈ C} = ((Finset.univ.filter fun a => X a ω ∈ C : Finset A) : Set A) by simp,
      Set.ncard_coe_finset, card_filter]
    rfl
  rw [this]
  exact Finset.measurable_sum _ fun a _ => measurable_const.indicator (hX a hC)

omit [MeasurableSpace E] in
/-- The number of the points in a cell does not depend on their order. -/
lemma number_perm {A : Type*} (v : A → E) (σ : Equiv.Perm A) (C : Set E) :
    {a | (v ∘ σ) a ∈ C}.ncard = {a | v a ∈ C}.ncard := by
  rw [← Set.ncard_image_of_injective _ σ.injective]
  congr 1; ext a
  exact ⟨fun ⟨b, h, e⟩ => e ▸ h, fun h => ⟨σ.symm a, by simpa using h, by simp⟩⟩

end
end Arche.Lessons.Processes.Multinomial
