import Arche.Lessons.Symmetric.Classification
import Arche.Lessons.Symmetric.CycleSums

/-!
# Tabloid modules of sequences

The labels are distributed to `m` rows such that row `i` gets `α i` of them, for any sequence `α`.
The permutation character is a coefficient of a product of power sums, and dominance restricts the
Specht modules that occur (step 1 of `grp.symmetric.frobenius.proof`).
-/
namespace Arche.Lessons.Symmetric.TabloidModules
open Arche.Lessons.Symmetric.Standard Arche.Lessons.Symmetric.Rational
open Arche.Lessons.Symmetric.Submodule Arche.Lessons.Symmetric.Shared
open Arche.Lessons.Symmetric.Classification Finset Module
open Arche.Lessons.TableauxAndPaths.Tableaux (Y Shape f)
open Representation (IsIrreducible IntertwiningMap)
noncomputable section
open Classical
set_option linter.unusedSectionVars false
variable {n m : ℕ}

/-- The ways to put the labels into `m` rows such that row `i` gets `α i` of them. -/
abbrev Dist (n : ℕ) (α : Fin m → ℕ) := {r : Fin n → Fin m // ∀ i, #{x | r x = i} = α i}

/-- The action on the distributions. -/
def shift {α : Fin m → ℕ} (p : G n) : Dist n α ≃ Dist n α where
  toFun r := ⟨r.val ∘ ⇑p⁻¹, fun i => by
    rw [← r.property i]
    exact card_equiv p⁻¹ (by simp)⟩
  invFun r := ⟨r.val ∘ p, fun i => by
    rw [← r.property i]
    exact card_equiv p (by simp)⟩
  left_inv r := Subtype.ext (funext fun x => by simp)
  right_inv r := Subtype.ext (funext fun x => by simp)

variable (K : Type) [Field K]

/-- The tabloid module `M^α`. -/
def mrep (α : Fin m → ℕ) : Representation K (G n) (Dist n α →₀ K) where
  toFun p := (Finsupp.domLCongr (shift p)).toLinearMap
  map_one' := by
    ext r : 2
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearEquiv.coe_toLinearMap,
      Finsupp.domLCongr_single]
    rfl
  map_mul' p q := by
    ext r : 2
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearEquiv.coe_toLinearMap,
      Finsupp.domLCongr_single, mul_apply_eq_comp]
    rfl

lemma mrep_single (α : Fin m → ℕ) (p : G n) (r : Dist n α) (c : K) :
    mrep K α p (Finsupp.single r c) = Finsupp.single (shift p r) c :=
  Finsupp.domLCongr_single _ _ _

/-- The permutation character counts the distributions that are constant on the cycles. -/
lemma mrep_char (α : Fin m → ℕ) (p : G n) :
    (mrep K α).character p = #{r : Fin n → Fin m | r ∘ p = r ∧ ∀ i, #{x | r x = i} = α i} := by
  rw [Representation.character, LinearMap.trace_eq_matrix_trace K Finsupp.basisSingleOne,
    Matrix.trace]
  have h (r : Dist n α) : Matrix.diag (LinearMap.toMatrix Finsupp.basisSingleOne
      Finsupp.basisSingleOne (mrep K α p)) r = if r.val ∘ p = r.val then 1 else 0 := by
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Finsupp.coe_basisSingleOne, mrep_single]
    change Finsupp.single (shift p r) (1 : K) r = _
    rw [Finsupp.single_apply]
    have e : shift p r = r ↔ r.val ∘ p = r.val := by
      rw [← Equiv.eq_symm_apply, Subtype.ext_iff]
      exact eq_comm
    by_cases h : r.val ∘ p = r.val
    · rw [ite_eq_left h, ite_eq_left (e.mpr h).symm]
    · rw [ite_eq_right h, ite_eq_right fun g => h (e.mp g.symm)]
  refine (sum_congr rfl fun r _ => h r).trans ?_
  rw [sum_boole]
  congr 1
  refine card_bij (fun r _ => r.val) ?_ (fun _ _ _ _ e => Subtype.ext e) ?_
  · intro r hr
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hr).2, r.property⟩
  · intro r hr
    exact ⟨⟨r, (mem_filter.mp hr).2.2⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hr).2.1⟩, rfl⟩

/-- `grp.symmetric.frobenius.proof`, step 1: the coefficient of `x^α` in the product of the power
sums is the character of `M^α`. -/
theorem coeff_char (a : Fin m →₀ ℕ) (p : G n) :
    (CycleSums.prodCycles p fun k => ∑ i, (MvPolynomial.X i : MvPolynomial (Fin m) K) ^ k).coeff a =
      (mrep K a).character p := by
  rw [CycleSums.power_sums, mrep_char, MvPolynomial.coeff_sum]
  have h (r : Fin n → Fin m) : (∏ j, (MvPolynomial.X (r j) : MvPolynomial (Fin m) K)).coeff a =
      if ∀ i, #{x | r x = i} = a i then 1 else 0 := by
    have e : ∏ j, (MvPolynomial.X (r j) : MvPolynomial (Fin m) K) =
        MvPolynomial.monomial (∑ j, Finsupp.single (r j) 1) 1 := by
      rw [MvPolynomial.monomial_sum_one]
      rfl
    have c (i : Fin m) : (∑ j, Finsupp.single (r j) 1 : Fin m →₀ ℕ) i = #{x | r x = i} := by
      rw [sum_apply, card_filter]
      refine sum_congr rfl fun j _ => ?_
      rw [Finsupp.single_apply]
      by_cases h : r j = i
      · rw [ite_eq_left h, ite_eq_left h.symm]
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    rw [e, MvPolynomial.coeff_monomial]
    have i : (∑ j, Finsupp.single (r j) 1 : Fin m →₀ ℕ) = a ↔ ∀ i, #{x | r x = i} = a i := by
      rw [Finsupp.ext_iff]
      simp only [c]
    by_cases g : ∀ i, #{x | r x = i} = a i
    · rw [ite_eq_left g, ite_eq_left (i.mpr g).symm]
    · rw [ite_eq_right g, ite_eq_right fun e => g (i.mp e.symm)]
  simp only [h]
  rw [sum_boole, filter_filter]
  congr!

/-! ### The Specht modules in `M^α` -/

/-- A distribution as a row function. -/
def row {α : Fin m → ℕ} (r : Dist n α) : Row n := fun x => (r.val x).val

lemma row_inj {α : Fin m → ℕ} : Function.Injective (row (n := n) (α := α)) := fun _ _ h =>
  Subtype.ext (funext fun x => Fin.ext (congrFun h x))

lemma row_shift {α : Fin m → ℕ} (p : G n) (r : Dist n α) :
    row (shift p r) = relabel p (row r) := rfl

lemma row_top {α : Fin m → ℕ} (r : Dist n α) (i : ℕ) :
    #(topRows (row r) i) = ∑ j : Fin m with j.val < i, α j := by
  rw [card_eq_sum_card_fiberwise (f := r.val) (t := univ.filter fun j : Fin m => j.val < i)]
  · refine sum_congr rfl fun j hj => ?_
    rw [← r.property j]
    congr 1
    ext x
    simp only [topRows, mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      change (r.val x).val < i
      rw [h]
      exact (mem_filter.mp hj).2
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩

/-- `M^α` as a space of combinations of row functions. -/
def into (α : Fin m → ℕ) : (Dist n α →₀ K) →ₗ[K] V K n := Finsupp.lmapDomain K K row

lemma into_inj (α : Fin m → ℕ) : Function.Injective (into (n := n) K α) :=
  Finsupp.mapDomain_injective row_inj

lemma into_act (α : Fin m → ℕ) (p : G n) (x : Dist n α →₀ K) :
    into K α (mrep K α p x) = act K p (into K α x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single r c =>
    rw [mrep_single]
    simp only [into, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, act_single]
    rfl

lemma into_support {α : Fin m → ℕ} {x : Dist n α →₀ K} {r : Row n}
    (h : r ∈ (into K α x).support) : ∃ s : Dist n α, row s = r := by
  obtain ⟨s, _, e⟩ := mem_image.mp (Finsupp.mapDomain_support h)
  exact ⟨s, e⟩

variable [CharZero K] {μ : Shape n} {α : Fin m → ℕ}

lemma comp_act (g : (srep K μ).IntertwiningMap (mrep K α)) (p : G n) (x : Sp K μ) :
    (into K α).comp g.toLinearMap (srep K μ p x) =
      act K p ((into K α).comp g.toLinearMap x) := by
  change into K α (g (srep K μ p x)) = act K p (into K α (g x))
  rw [g.isIntertwining, into_act]

lemma comp_ne {g : (srep K μ).IntertwiningMap (mrep K α)} (ne : g ≠ 0) :
    (into K α).comp g.toLinearMap ≠ 0 := fun z => ne
  (DFunLike.ext _ _ fun x => into_inj K α ((LinearMap.congr_fun z x).trans (map_zero _).symm))

/-- `grp.symmetric.frobenius.proof`, step 1: if `S^μ` occurs in `M^α`, then `μ` dominates `α`. -/
theorem dominates (g : (srep K μ).IntertwiningMap (mrep K α)) (ne : g ≠ 0) (i : ℕ) :
    ∑ j : Fin m with j.val < i, α j ≤ top μ i := by
  obtain ⟨t, ht⟩ := fills_ex μ
  obtain ⟨r, hr, h⟩ := tabloid_ex K μ ht _ (comp_act K g) (comp_ne K ne)
  obtain ⟨s, rfl⟩ := into_support K hr
  rw [← row_top s, ← top_fills ht]
  exact dominance' K t h i

/-- The first rows of a diagram. -/
lemma top_sum (a : Shape n) (h : ∀ i, m ≤ i → a.val.rowLen i = 0) (i : ℕ) :
    top a i = ∑ j : Fin m with j.val < i, a.val.rowLen j := by
  have all (i : ℕ) : top a i = ∑ j ∈ range i, a.val.rowLen j := by
    induction i with
    | zero => simp [top]
    | succ i ih => rw [top_succ, ih, sum_range_succ]
  rw [all]
  symm
  refine sum_bij_ne_zero (fun j _ _ => j.val) ?_ ?_ ?_ fun _ _ _ => rfl
  · intro j hj _
    exact mem_range.mpr (mem_filter.mp hj).2
  · intro j _ _ k _ _ e
    exact Fin.ext e
  · intro j hj ne
    have : j < m := by
      by_contra! l
      exact ne (h j l)
    exact ⟨⟨j, this⟩, mem_filter.mpr ⟨mem_univ _, mem_range.mp hj⟩, ne, rfl⟩

/-- The lengths of the rows have the sum `n`. -/
lemma rows_sum (a : Shape n) (h : ∀ i, m ≤ i → a.val.rowLen i = 0) :
    ∑ j : Fin m, a.val.rowLen j = n := by
  have h1 := top_sum a h m
  rw [filter_true_of_mem fun j _ => j.isLt] at h1
  rw [← h1, top, filter_true_of_mem]
  · exact a.property
  · intro c hc
    by_contra! l
    have := YoungDiagram.mem_iff_lt_rowLen.mp ((YoungDiagram.mem_cells _).mp hc)
    rw [h _ l] at this
    omega

/-- A combination of row functions restricted to `M^α`. -/
def back (α : Fin m → ℕ) : V K n →ₗ[K] (Dist n α →₀ K) := Finsupp.lcomapDomain row row_inj

lemma back_apply (x : V K n) (r : Dist n α) : back K α x r = x (row r) := rfl

lemma mrep_apply (p : G n) (x : Dist n α →₀ K) (r : Dist n α) :
    mrep K α p x r = x ((shift p).symm r) := rfl

lemma back_act (p : G n) (x : V K n) : back K α (act K p x) = mrep K α p (back K α x) := by
  apply Finsupp.ext
  intro r
  rw [back_apply, atRow, mrep_apply, back_apply]
  rfl

/-- The restriction to `M^α` as a homomorphism from the Specht module. -/
def restr (μ : Shape n) (α : Fin m → ℕ) : (srep K μ).IntertwiningMap (mrep K α) :=
  ⟨(back K α).comp (inc K μ), fun p => LinearMap.ext fun x => back_act K p (inc K μ x)⟩

lemma restr_apply (x : Sp K μ) (s : Dist n α) : restr K μ α x s = inc K μ x (row s) := rfl

lemma pos_of_ne {V W : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup W]
    [Module K W] [FiniteDimensional K W] (ρ : Representation K (G n) V)
    (σ : Representation K (G n) W) (g : ρ.IntertwiningMap σ) (ne : g ≠ 0) :
    0 < finrank K (ρ.IntertwiningMap σ) := by
  have : Nontrivial (ρ.IntertwiningMap σ) := ⟨_, _, ne⟩
  exact finrank_pos

/-- The restriction to `M^α` is not `0` on `S^μ` if a tabloid of `μ` is a distribution. -/
lemma occurs {t : Numbering n} (ht : Fills t μ) (s : Dist n α) (hs : row s = t.row) :
    0 < finrank K ((srep K μ).IntertwiningMap (mrep K α)) := by
  have ne : restr K μ α ≠ 0 := by
    intro z
    have e := restr_apply K (α := α) (pt K ht) s
    rw [z, hs, inc_pt, poly_self] at e
    exact zero_ne_one e
  exact pos_of_ne K _ _ _ ne

/-- `grp.symmetric.frobenius.proof`, step 1: `M^λ` contains `S^λ` once. -/
theorem once (a : Shape n) (h : ∀ i, m ≤ i → a.val.rowLen i = 0) :
    finrank K ((srep K a).IntertwiningMap (mrep K fun i : Fin m => a.val.rowLen i)) = 1 := by
  obtain ⟨t, ht⟩ := fills_ex a
  let α : Fin m → ℕ := fun i => a.val.rowLen i
  apply le_antisymm
  · -- the value on `e_t` is a multiple of `e_t`
    let E : (srep K a).IntertwiningMap (mrep K α) →ₗ[K] V K n :=
      { toFun := fun g => into K α (g (pt K ht))
        map_add' := fun g h => map_add (into K α) (g (pt K ht)) (h (pt K ht))
        map_smul' := fun c g => map_smul (into K α) c (g (pt K ht)) }
    have inj : Function.Injective E := by
      rw [injective_iff_map_eq_zero]
      intro g z
      by_contra ne
      exact ne_on_pt K a ht _ (comp_act K g) (comp_ne K ne) z
    have line : LinearMap.range E ≤ K ∙ poly K t := by
      rintro _ ⟨g, rfl⟩
      change (into K α).comp g.toLinearMap (pt K ht) ∈ _
      rw [value K a ht _ (comp_act K g), Submodule.expand, Finsupp.linearCombination_apply]
      refine Submodule.sum_mem _ fun r hr => Submodule.smul_mem _ _ ?_
      obtain ⟨s, rfl⟩ := into_support K hr
      have same : Same t (row s) := fun i => by rw [row_top, top_fills ht, top_sum a h]
      have self := Submodule.mem_span_singleton_self (R := K) (poly K t)
      rcases alternatives K t _ same with e | e | e
      · rw [e]; exact Submodule.zero_mem _
      · rw [e]; exact self
      · rw [e]; exact Submodule.neg_mem _ self
    rw [← LinearMap.finrank_range_of_inj inj]
    exact (Submodule.finrank_mono line).trans (finrank_span_singleton (poly_ne K t)).le
  · -- the inclusion
    have short (x : Fin n) : t.row x < m := by
      by_contra! l
      have := (ht _).mpr ⟨x, rfl⟩
      rw [cell, YoungDiagram.mem_iff_lt_rowLen, h _ l] at this
      omega
    let s : Dist n α := ⟨fun x => ⟨t.row x, short x⟩, fun i => by
      have h1 := top_fills ht i.val
      have h2 := top_fills ht (i.val + 1)
      rw [top_succ, ← h1] at h2
      have h3 : topRows t.row (i.val + 1) = topRows t.row i ∪ univ.filter fun x => t.row x = i := by
        ext x
        simp only [topRows, mem_union, mem_filter, mem_univ, true_and]
        omega
      rw [h3, card_union_of_disjoint] at h2
      · simp only [Fin.ext_iff]
        exact Nat.add_left_cancel h2
      · rw [disjoint_left]
        intro x h4 h5
        have := (mem_filter.mp h4).2
        have := (mem_filter.mp h5).2
        omega⟩
    exact occurs K ht s rfl

end
end Arche.Lessons.Symmetric.TabloidModules
