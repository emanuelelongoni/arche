import Arche.Lessons.Examples.SharedTrees
import Arche.Lessons.Examples.SharedUnlabelled
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Rooted trees without labels (`comb.species.eg-unlabelled-trees`)

The isomorphism `A ≅ X · (E ∘ A)` is in `SharedTrees`; the unlabelled series of a product and of a
set of structures are in `SharedUnlabelled`.
-/
namespace Arche.Lessons.Examples.UnlabelledTrees
open Shared Shared.Species SharedTrees SharedUnlabelled
open PowerSeries (coeff)
noncomputable section

/-- `x · exp (f(x) + f(x²)/2 + f(x³)/3 + ⋯)`. -/
def rhs (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.X * (PowerSeries.exp ℚ).subst (spread f)

/-- The equation of the unlabelled series. -/
lemma equation : ut A = rhs (ut A) := by
  conv_lhs => rw [ut_iso rootedTrees, ut_prod, ut_X, ut_comp num_A]
  rfl

/-! ### The recursion -/

lemma spread_zero (f : PowerSeries ℚ) : PowerSeries.constantCoeff (spread f) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [spread]

lemma exp_zero (f : PowerSeries ℚ) : coeff 0 ((PowerSeries.exp ℚ).subst (spread f)) = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact Partitions.ExpLog.ec (spread_zero f)

/-- `(n+1) yₙ₊₁ = ∑ yᵢ (j+1) pⱼ₊₁` for `y = exp p`, the sum over `i + j = n`. -/
lemma exp_succ (f : PowerSeries ℚ) (n : ℕ) :
    coeff (n + 1) ((PowerSeries.exp ℚ).subst (spread f)) * (n + 1) =
      ∑ i ∈ Finset.range (n + 1), coeff i ((PowerSeries.exp ℚ).subst (spread f)) *
        (coeff (n - i + 1) (spread f) * ((n - i : ℕ) + 1)) := by
  have h := congrArg (coeff n) (Partitions.ExpLog.de (spread_zero f))
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp only [PowerSeries.coeff_derivative] at h
  exact h

/-- The coefficient of `xⁿ⁺¹` on the right depends on the coefficients up to `xⁿ` only. -/
lemma depends (f g : PowerSeries ℚ) (n : ℕ) (h : ∀ i ≤ n, coeff i f = coeff i g) :
    coeff (n + 1) (rhs f) = coeff (n + 1) (rhs g) := by
  have hs (i : ℕ) (hi : i ≤ n) : coeff i (spread f) = coeff i (spread g) := by
    rw [coeff_spread, coeff_spread]
    exact Finset.sum_congr rfl fun k _ => by rw [h _ ((Nat.div_le_self i k).trans hi)]
  have key : ∀ i ≤ n, coeff i ((PowerSeries.exp ℚ).subst (spread f)) =
      coeff i ((PowerSeries.exp ℚ).subst (spread g)) := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      cases i with
      | zero => rw [exp_zero, exp_zero]
      | succ i =>
        have : ((i : ℚ) + 1) ≠ 0 := by positivity
        refine mul_right_cancel₀ this ?_
        rw [exp_succ, exp_succ]
        refine Finset.sum_congr rfl fun j hj => ?_
        have := Finset.mem_range.mp hj
        rw [ih j (by omega) (by omega), hs _ (by omega)]
  rw [rhs, rhs, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, key n le_rfl]

/-- So the equation determines the series. -/
lemma unique (f : PowerSeries ℚ) (h : f = rhs f) : f = ut A := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [h, equation]; simp [rhs]
    | succ n =>
      rw [h, equation]
      exact depends _ _ n fun i hi => ih i (by omega)

/-- The first coefficients, one after another. -/
lemma values : coeff 0 (ut A) = 0 ∧ coeff 1 (ut A) = 1 ∧ coeff 2 (ut A) = 1 ∧ coeff 3 (ut A) = 2 ∧
    coeff 4 (ut A) = 4 ∧ coeff 5 (ut A) = 9 ∧ coeff 6 (ut A) = 20 ∧ coeff 7 (ut A) = 48 := by
  set y := (PowerSeries.exp ℚ).subst (spread (ut A)) with hy
  have a (n : ℕ) : coeff (n + 1) (ut A) = coeff n y := by
    conv_lhs => rw [equation, rhs, PowerSeries.coeff_succ_X_mul]
  have a0 : coeff 0 (ut A) = 0 := by rw [equation]; simp [rhs]
  have y0 : coeff 0 y = 1 := exp_zero _
  have s := exp_succ (ut A)
  rw [← hy] at s
  have p := coeff_spread (ut A)
  have a1 : coeff 1 (ut A) = 1 := (a 0).trans y0
  have p1 : coeff 1 (spread (ut A)) = 1 := by rw [p]; simp [a1]
  have y1 : coeff 1 y = 1 := by
    have := s 0; simp [y0, p1] at this; linarith
  have a2 : coeff 2 (ut A) = 1 := (a 1).trans y1
  have p2 : coeff 2 (spread (ut A)) = 3 / 2 := by
    rw [p]; simp [Finset.sum_Icc_succ_top, a1, a2]; norm_num
  have y2 : coeff 2 y = 2 := by
    have := s 1; norm_num [Finset.sum_range_succ, y0, y1, p1, p2] at this; linarith
  have a3 : coeff 3 (ut A) = 2 := (a 2).trans y2
  have p3 : coeff 3 (spread (ut A)) = 7 / 3 := by
    rw [p]; norm_num [Finset.sum_Icc_succ_top, a1, a3]
  have y3 : coeff 3 y = 4 := by
    have := s 2; norm_num [Finset.sum_range_succ, y0, y1, y2, p1, p2, p3] at this; linarith
  have a4 : coeff 4 (ut A) = 4 := (a 3).trans y3
  have p4 : coeff 4 (spread (ut A)) = 19 / 4 := by
    rw [p]; norm_num [Finset.sum_Icc_succ_top, a1, a2, a4]
  have y4 : coeff 4 y = 9 := by
    have := s 3; norm_num [Finset.sum_range_succ, y0, y1, y2, y3, p1, p2, p3, p4] at this; linarith
  have a5 : coeff 5 (ut A) = 9 := (a 4).trans y4
  have p5 : coeff 5 (spread (ut A)) = 46 / 5 := by
    rw [p]; norm_num [Finset.sum_Icc_succ_top, a1, a5]
  have y5 : coeff 5 y = 20 := by
    have := s 4
    norm_num [Finset.sum_range_succ, y0, y1, y2, y3, y4, p1, p2, p3, p4, p5] at this; linarith
  have a6 : coeff 6 (ut A) = 20 := (a 5).trans y5
  have p6 : coeff 6 (spread (ut A)) = 43 / 2 := by
    rw [p]; norm_num [Finset.sum_Icc_succ_top, a1, a2, a3, a6]
  have y6 : coeff 6 y = 48 := by
    have := s 5
    norm_num [Finset.sum_range_succ, y0, y1, y2, y3, y4, y5, p1, p2, p3, p4, p5, p6] at this
    linarith
  exact ⟨a0, a1, a2, a3, a4, a5, a6, (a 6).trans y6⟩

/-! ### The four trees with four vertices -/

/-- The graph and the root of the four trees: the path `0 - 1 - 2 - 3` with the root at the end `0`
or inside at `1`, and the star with the centre `0` and the root in the centre `0` or at the leaf
`1`. -/
def shape : Fin 4 → SimpleGraph (Fin 4) × Fin 4
  | 0 => (SimpleGraph.pathGraph 4, 0)
  | 1 => (SimpleGraph.pathGraph 4, 1)
  | 2 => (SimpleGraph.starGraph 0, 0)
  | 3 => (SimpleGraph.starGraph 0, 1)

lemma shape_tree : ∀ i, (shape i).1.IsTree
  | 0 | 1 => SimpleGraph.isTree_pathGraph.mpr (by decide)
  | 2 | 3 => SimpleGraph.isTree_starGraph 0

def four (i : Fin 4) : A.S (Fin 4) := ⟨shape i, shape_tree i⟩

/-- The edges of the four trees. -/
def adj (i u v : Fin 4) : Bool :=
  if i.val < 2 then u.val + 1 = v.val || v.val + 1 = u.val else u ≠ v && (u = 0 || v = 0)

lemma adj_iff (i u v : Fin 4) : (shape i).1.Adj u v ↔ adj i u v = true := by
  fin_cases i <;> simp [shape, adj, SimpleGraph.pathGraph_adj, SimpleGraph.starGraph_adj]

lemma no_iso : ∀ i j : Fin 4, i ≠ j → ∀ σ : Equiv.Perm (Fin 4),
    σ (if i.val % 2 = 0 then 0 else 1) = (if j.val % 2 = 0 then 0 else 1) →
    ¬ ∀ u v, adj i u v = adj j (σ u) (σ v) := by decide +kernel

lemma four_inj {i j : Fin 4} {σ : Equiv.Perm (Fin 4)} (h : A.map σ (four i) = four j) : i = j := by
  by_contra ne
  have hr (i : Fin 4) : (shape i).2 = if i.val % 2 = 0 then 0 else 1 := by fin_cases i <;> rfl
  have h1 : ((shape i).1.map σ.toEmbedding, σ (shape i).2) = shape j := congrArg Subtype.val h
  refine no_iso i j ne σ ?_ fun u v => ?_
  · rw [← hr, ← hr, ← h1]
  · rw [Bool.eq_iff_iff, ← adj_iff, ← adj_iff, ← h1]
    exact SimpleGraph.map_adj_apply.symm

/-- Every rooted tree with four vertices is one of the four, and only one. -/
lemma four_all (U : Type) [Finite U] (hU : Nat.card U = 4) (t : A.S U) :
    ∃! i, ∃ σ : Fin 4 ≃ U, A.map σ (four i) = t := by
  have hc : Nat.card (Quotient (orb A 4)) = 4 := by
    have := values.2.2.2.2.1
    rw [ut, PowerSeries.coeff_mk] at this
    exact_mod_cast this
  let f : Fin 4 → Quotient (orb A 4) := fun i => Quotient.mk _ (four i)
  have bij : Function.Bijective f := (Nat.bijective_iff_injective_and_card f).mpr
    ⟨fun i j h => (Quotient.exact h).elim fun _ => four_inj, by rw [hc, Nat.card_fin]⟩
  let e : U ≃ Fin 4 := Finite.equivFinOfCardEq hU
  obtain ⟨i, hi⟩ := bij.2 (Quotient.mk _ (A.map e t))
  obtain ⟨σ, hσ⟩ := Quotient.exact hi
  refine ⟨i, ⟨σ.trans e.symm, ?_⟩, ?_⟩
  · rw [A.map_comp, hσ]; exact (A.tr e).symm_apply_apply t
  · rintro j ⟨τ, hτ⟩
    refine four_inj (σ := (τ.trans e).trans σ.symm) ?_
    rw [A.map_comp, A.map_comp, hτ, ← hσ]
    exact (A.tr σ).symm_apply_apply _

open scoped PowerSeries.WithPiTopology in
/-- `comb.species.eg-unlabelled-trees`. The equation for rooted trees without labels, the numbers
that it determines, and the four trees with four vertices. -/
theorem unlabelledTrees :
    -- the species of rooted trees and its labelled series
    (Nonempty (Iso A (prod X (comp E A))) ∧
      A.egs = PowerSeries.X * (PowerSeries.exp ℚ).subst A.egs ∧ ut X = PowerSeries.X) ∧
    -- the equation of the unlabelled series: the exponent `P` is the sum of all `Ã(xᵏ)/k`, `k ≥ 1`
    (∃ P : PowerSeries ℚ,
      HasSum (fun k : ℕ => (1 / (k + 1 : ℚ)) •
        (ut A).subst (PowerSeries.X ^ (k + 1) : PowerSeries ℚ)) P ∧
      ut A = PowerSeries.X * (PowerSeries.exp ℚ).subst P) ∧
    -- the coefficient of `xⁿ⁺¹` on the right depends on the coefficients up to `xⁿ` only,
    -- and so the equation determines the series
    (∀ (f g : PowerSeries ℚ) (n : ℕ), (∀ i ≤ n, coeff i f = coeff i g) →
      coeff (n + 1) (PowerSeries.X * (PowerSeries.exp ℚ).subst (spread f)) =
        coeff (n + 1) (PowerSeries.X * (PowerSeries.exp ℚ).subst (spread g))) ∧
    (∀ f : PowerSeries ℚ, f = PowerSeries.X * (PowerSeries.exp ℚ).subst (spread f) ↔ f = ut A) ∧
    -- the first coefficients
    (coeff 0 (ut A) = 0 ∧ coeff 1 (ut A) = 1 ∧ coeff 2 (ut A) = 1 ∧ coeff 3 (ut A) = 2 ∧
      coeff 4 (ut A) = 4 ∧ coeff 5 (ut A) = 9 ∧ coeff 6 (ut A) = 20 ∧ coeff 7 (ut A) = 48) ∧
    -- the four trees with four vertices
    ((∀ i, (four i).1 = shape i) ∧ ∀ (U : Type) [Finite U], Nat.card U = 4 → ∀ t : A.S U,
      ∃! i, ∃ σ : Fin 4 ≃ U, A.map σ (four i) = t) := by
  refine ⟨⟨⟨rootedTrees⟩, egs_A, ut_X⟩, ⟨spread (ut A), spread_hasSum _ ?_, equation⟩, depends,
    fun f => ⟨unique f, ?_⟩, values, fun _ => rfl, four_all⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact values.1
  · rintro rfl; exact equation

end
end Arche.Lessons.Examples.UnlabelledTrees
