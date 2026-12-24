import Arche.Lessons.IsingModel.GibbsExistence
import Arche.Lessons.IsingModel.Fkg
import Arche.Lessons.IsingModel.PhaseTransition

/-!
# One phase or several phases

Every Gibbs measure lies between the minus measure and the plus measure, and there is only one
Gibbs measure exactly if the spontaneous magnetisation is zero.
-/

noncomputable section
namespace Arche.Lessons.IsingModel.Uniqueness
open Finset MeasureTheory Filter Topology
open Arche.Lessons.IsingModel.Monotone Arche.Lessons.IsingModel.Gibbs
open Arche.Lessons.IsingModel.GibbsExistence
open Arche.Lessons.IsingModel.Magnetisation (cube cube_mono mag tendsto_mag mag_nonneg mean_eq
  zero_mem)
open Arche.Lessons.IsingModel.Consistent (cyl)

variable {d : ℕ}

/-! ### Step 1: between minus and plus -/

/-- Larger boundary spins give larger averages of increasing functions of the spins in `Λ`. -/
lemma boundary_mono {β : ℝ} (hβ : 0 ≤ β) {Λ A : Finset (Fin d → ℤ)} (sub : A ⊆ Λ)
    {f : Conf d → ℝ} (hf : On A f) (mono : Monotone f) {η η' : Conf d} (h : η ≤ η') :
    gav Λ β η f ≤ gav Λ β η' f := by
  have e : (fun τ => f (glue Λ τ η)) = fun τ => f (glue Λ τ η') := funext fun τ =>
    hf _ _ fun x hx => by rw [glue_in _ _ (sub hx), glue_in _ _ (sub hx)]
  rw [gav, gav, e]
  exact Fkg.larger_fields (fun x y _ => by split_ifs <;> simp [hβ])
    (fun x => mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => Fkg.sp_mono (h y)) hβ)
    (mono.comp (glue_mono η'))

/-- Step 1, which is part (a). -/
theorem between {β : ℝ} (hβ : 0 ≤ β) {μ : Measure (Conf d)} (hμ : IsGibbs β μ)
    {f : Conf d → ℝ} (hf : Local f) (mono : Monotone f) :
    ∫ s, f s ∂muMinus d β ≤ ∫ s, f s ∂μ ∧ ∫ s, f s ∂μ ≤ ∫ s, f s ∂muPlus d β := by
  have := hμ.1
  obtain ⟨A, hA⟩ := id hf
  obtain ⟨N, hN⟩ := exists_cube A
  have int (n : ℕ) := (hf.gav (cube d n) β).integrable μ
  constructor
  · refine le_of_tendsto ((muMinus_limit d hβ).2 f hf) ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have key := integral_mono (integrable_const (gav (cube d n) β minus f)) (int n) fun η =>
      boundary_mono hβ (hN.trans (cube_mono d hn)) hA mono (η := minus) (η' := η)
        fun _ => Bool.false_le _
    rw [← hμ.2 _ f hf] at key
    simpa using key
  · refine ge_of_tendsto ((muPlus_limit d hβ).2 f hf) ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have key := integral_mono (int n) (integrable_const (gav (cube d n) β plus f)) fun η =>
      boundary_mono hβ (hN.trans (cube_mono d hn)) hA mono (η := η) (η' := plus)
        fun _ => Bool.le_true _
    rw [← hμ.2 _ f hf] at key
    simpa using key

/-! ### Step 2: zero magnetisation -/

/-- The function `(1 + σ_x) / 2`, with the values 0 and 1. -/
def u (x : Fin d → ℤ) (s : Conf d) : ℝ := (1 + sp (s x)) / 2

/-- The product of the functions `u x` with `x ∈ A`. -/
def U (A : Finset (Fin d → ℤ)) (s : Conf d) : ℝ := ∏ x ∈ A, u x s

lemma u_nonneg (x : Fin d → ℤ) (s : Conf d) : 0 ≤ u x s := by unfold u; linarith [le_sp (s x)]
lemma u_le (x : Fin d → ℤ) (s : Conf d) : u x s ≤ 1 := by unfold u; linarith [sp_le (s x)]
lemma u_mono (x : Fin d → ℤ) : Monotone (u x) := fun s t h => by
  unfold u; linarith [Fkg.sp_mono (h x)]
lemma U_mono (A : Finset (Fin d → ℤ)) : Monotone (U A) := fun s _ h =>
  prod_le_prod₀ (fun x _ => u_nonneg x s) fun x _ => u_mono x h

lemma U_local (A : Finset (Fin d → ℤ)) : Local (U A) :=
  ⟨A, fun σ τ h => prod_congr rfl fun x hx => by rw [u, u, h x hx]⟩
lemma u_local (x : Fin d → ℤ) : Local (u x) :=
  ⟨{x}, fun σ τ h => by rw [u, u, h x (mem_singleton_self x)]⟩

/-- The function `∑ u_x - u_A`. -/
def g (A : Finset (Fin d → ℤ)) (s : Conf d) : ℝ := ∑ x ∈ A, u x s - U A s

lemma g_local (A : Finset (Fin d → ℤ)) : Local (g A) := ⟨A, fun σ τ h => by
  have e : ∀ x ∈ A, u x σ = u x τ := fun x hx => by rw [u, u, h x hx]
  rw [g, g, U, U, sum_congr rfl e, prod_congr rfl e]⟩

/-- It is increasing: when some spins of `A` change from -1 to 1, the sum grows by at least 1 and
`u_A` by at most 1. -/
lemma g_mono (A : Finset (Fin d → ℤ)) : Monotone (g A) := by
  intro s t h
  by_cases same : ∀ x ∈ A, u x s = u x t
  · rw [g, g, U, U, sum_congr rfl same, prod_congr rfl same]
  · push Not at same
    obtain ⟨x, hx, ne⟩ := same
    -- the spin at `x` changes
    have vals : u x s = 0 ∧ u x t = 1 := by
      have := h x
      unfold u at *
      cases a : s x <;> cases b : t x <;> simp_all
      exact absurd this (by simp)
    have sums : u x t - u x s ≤ ∑ y ∈ A, u y t - ∑ y ∈ A, u y s := by
      rw [← sum_sub_distrib]
      exact single_le_sum (f := fun y => u y t - u y s)
        (fun y _ => sub_nonneg.2 (u_mono y h)) hx
    have top : U A t ≤ 1 := prod_le_one₀ (fun y _ => u_nonneg y t) fun y _ => u_le y t
    have bot : 0 ≤ U A s := prod_nonneg fun y _ => u_nonneg y s
    unfold g; linarith [vals.1, vals.2]

/-- The spins have the average `m(β)` under the plus measure. -/
lemma plus_spin {β : ℝ} (hβ : 0 ≤ β) (x : Fin d → ℤ) :
    ∫ s, sp (s x) ∂muPlus d β = mag d β := by
  have p := muPlus_limit d hβ
  have inv := mon_invariant hβ p x {0}
  simp only [move, map_singleton, addRightEmbedding_apply, zero_add, mon_singleton] at inv
  rw [inv]
  refine tendsto_nhds_unique ?_ (tendsto_mag d hβ)
  refine (p.2 _ ⟨_, mon_on {0}⟩).congr' (.of_forall fun n => ?_) |>.trans_eq ?_
  · exact (gav_mon (singleton_subset_iff.2 (zero_mem d n)) β plus).trans (mean_eq d n β).symm
  · simp only [mon_singleton]

lemma sp_local (x : Fin d → ℤ) : Local fun s : Conf d => sp (s x) :=
  ⟨{x}, fun _ _ h => congrArg sp (h x (mem_singleton_self x))⟩

lemma minus_spin {β : ℝ} (hβ : 0 ≤ β) (x : Fin d → ℤ) :
    ∫ s, sp (s x) ∂muMinus d β = -mag d β := by
  rw [(existence d hβ).2.2.1 _ (sp_local x), ← plus_spin hβ x, ← integral_neg]
  simp only [neg, sp_not]

lemma integral_u (μ : Measure (Conf d)) [IsProbabilityMeasure μ] (x : Fin d → ℤ) :
    ∫ s, u x s ∂μ = (1 + ∫ s, sp (s x) ∂μ) / 2 := by
  unfold u
  rw [integral_div, integral_add (integrable_const _) ((sp_local x).integrable μ)]
  simp

/-- The two extreme measures give the same value to `u_A` if the magnetisation is 0. -/
lemma U_equal {β : ℝ} (hβ : 0 ≤ β) (hm : mag d β = 0) (A : Finset (Fin d → ℤ)) :
    ∫ s, U A s ∂muMinus d β = ∫ s, U A s ∂muPlus d β := by
  have p := (muPlus_limit d hβ).gibbs
  have m := (muMinus_limit d hβ).gibbs
  have := p.1
  have := m.1
  have low := (between hβ m (U_local A) (U_mono A)).2
  have high := (between hβ m (g_local A) (g_mono A)).2
  have split (μ : Measure (Conf d)) [IsProbabilityMeasure μ] :
      ∫ s, g A s ∂μ = ∑ x ∈ A, ∫ s, u x s ∂μ - ∫ s, U A s ∂μ := by
    unfold g
    rw [integral_sub (integrable_finsetSum _ fun x _ => (u_local x).integrable μ)
      ((U_local A).integrable μ), integral_finsetSum _ fun x _ => (u_local x).integrable μ]
  have diff : ∑ x ∈ A, ∫ s, u x s ∂muPlus d β - ∑ x ∈ A, ∫ s, u x s ∂muMinus d β =
      ∑ x ∈ A, ∫ s, sp (s x) ∂muPlus d β := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [integral_u, integral_u, minus_spin hβ, plus_spin hβ]; ring
  have zero : ∑ x ∈ A, ∫ s, sp (s x) ∂muPlus d β = 0 :=
    sum_eq_zero fun x _ => by rw [plus_spin hβ, hm]
  rw [split, split] at high
  linarith

/-- The indicator of a cylinder is a linear combination of functions `u_B`. -/
lemma ind_U (A : Finset (Fin d → ℤ)) (ε : A → Bool) :
    ∃ (S : Finset (Finset (Fin d → ℤ))) (c : Finset (Fin d → ℤ) → ℝ)
      (P : Finset (Fin d → ℤ) → Finset (Fin d → ℤ)),
      ∀ s, ind A ε s = ∑ B ∈ S, c B * U (P B) s := by
  set e := glue A ε plus
  set N := A.filter fun x => ¬e x = true
  set P := A.filter fun x => e x = true
  refine ⟨N.powerset, fun B => (-1) ^ #B, fun B => P ∪ B, fun s => ?_⟩
  have factor : ind A ε s = (∏ x ∈ P, u x s) * ∏ x ∈ N, (1 + -u x s) := by
    rw [ind_prod, ← prod_filter_mul_prod_filter_not A fun x => e x = true]
    congr 1
    · refine prod_congr rfl fun x hx => ?_
      rw [show glue A ε plus x = true from (mem_filter.1 hx).2, sp_true, one_mul, u]
    · refine prod_congr rfl fun x hx => ?_
      rw [show glue A ε plus x = false from Bool.eq_false_iff.2 (mem_filter.1 hx).2, sp_false, u]
      ring
  rw [factor, prod_one_add, mul_sum]
  refine sum_congr rfl fun B hB => ?_
  have dis : Disjoint P B := disjoint_left.2 fun x h k =>
    (mem_filter.1 (mem_powerset.1 hB k)).2 (mem_filter.1 h).2
  rw [U, prod_union dis, prod_neg]
  ring

/-- Step 2: with magnetisation 0 the plus measure is the only Gibbs measure. -/
lemma only {β : ℝ} (hβ : 0 ≤ β) (hm : mag d β = 0) {μ : Measure (Conf d)} (hμ : IsGibbs β μ) :
    μ = muPlus d β := by
  have := hμ.1
  have := (muPlus_limit d hβ).1
  have eq (A : Finset (Fin d → ℤ)) : ∫ s, U A s ∂μ = ∫ s, U A s ∂muPlus d β := by
    have b := between hβ hμ (U_local A) (U_mono A)
    exact le_antisymm b.2 (U_equal hβ hm A ▸ b.1)
  refine Consistent.unique fun A ε => (measureReal_eq_measureReal_iff).1 ?_
  obtain ⟨S, c, P, h⟩ := ind_U A ε
  rw [← integral_ind, ← integral_ind]
  simp only [h]
  rw [integral_finsetSum _ fun B _ => ((U_local _).integrable _).const_mul _,
    integral_finsetSum _ fun B _ => ((U_local _).integrable _).const_mul _]
  simp only [integral_const_mul, eq]

/-! ### Step 3: positive magnetisation -/

lemma differ {β : ℝ} (hβ : 0 ≤ β) (hm : mag d β ≠ 0) : muPlus d β ≠ muMinus d β := by
  intro h
  have pos := lt_of_le_of_ne (mag_nonneg d hβ) hm.symm
  have p := plus_spin hβ (0 : Fin d → ℤ)
  rw [h, minus_spin hβ] at p
  linarith

/-- Part (b). -/
theorem one_iff (d : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    (∃! μ : Measure (Conf d), IsGibbs β μ) ↔ mag d β = 0 := by
  have p := (muPlus_limit d hβ).gibbs
  have m := (muMinus_limit d hβ).gibbs
  constructor
  · intro h
    by_contra hm
    exact differ hβ hm (h.unique p m)
  · exact fun hm => ⟨_, p, fun μ hμ => only hβ hm hμ⟩

/-- `prob.ising.uniqueness.proof`. (a) Every Gibbs measure lies between the minus measure and the
plus measure on increasing local functions. (b) There is exactly one Gibbs measure if and only if
the spontaneous magnetisation is 0. In the plane there is a critical value `βc` between `1/4` and
`1`, with magnetisation 0 below and positive magnetisation above it; there is one Gibbs measure
for `β < βc`, and there are at least two for `β > βc`. -/
theorem uniqueness :
    (∀ (d : ℕ) (β : ℝ), 0 ≤ β →
      (∀ μ : Measure (Conf d), IsGibbs β μ → ∀ f, Local f → Monotone f →
        ∫ s, f s ∂muMinus d β ≤ ∫ s, f s ∂μ ∧ ∫ s, f s ∂μ ≤ ∫ s, f s ∂muPlus d β) ∧
      ((∃! μ : Measure (Conf d), IsGibbs β μ) ↔ mag d β = 0)) ∧
    ∃ βc : ℝ, (1 / 4 ≤ βc ∧ βc ≤ 1) ∧
      (∀ β, 0 ≤ β → β < βc → mag 2 β = 0 ∧ ∃! μ : Measure (Conf 2), IsGibbs β μ) ∧
      ∀ β, βc < β → 0 < mag 2 β ∧
        ∃ μ ν : Measure (Conf 2), IsGibbs β μ ∧ IsGibbs β ν ∧ μ ≠ ν := by
  refine ⟨fun d β hβ => ⟨fun μ hμ f hf mono => between hβ hμ hf mono, one_iff d hβ⟩, ?_⟩
  obtain ⟨βc, bounds, low, high⟩ := PhaseTransition.certificate.2
  refine ⟨βc, bounds, fun β hβ h => ⟨low β hβ h, (one_iff 2 hβ).2 (low β hβ h)⟩, fun β h => ?_⟩
  have hβ : 0 ≤ β := by linarith [bounds.1]
  exact ⟨high β h, _, _, (muPlus_limit 2 hβ).gibbs, (muMinus_limit 2 hβ).gibbs,
    differ hβ (high β h).ne'⟩

end Arche.Lessons.IsingModel.Uniqueness
