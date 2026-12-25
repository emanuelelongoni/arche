import Arche.Lessons.Next.N12Chance.Waiting

/-!
# Conditional chances and independence on a countable space

The definitions of `prob.independence.definition`, on the spaces with weights in `[0, ∞]` of
`N12Chance.Waiting`. Chances are numbers of `[0, ∞]` which are at most `1`; real expectations are
the sums of `X ω * p ω` over the outcomes.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Independence.Shared
open Finset
open scoped ENNReal
export Arche.Lessons.Next.N12Chance.Waiting (Space P)

variable {Ω : Type} (p : Space Ω)

/-- The conditional probability `P(A | B)`, used for `P(B) > 0`. Write `Shared.cond`,
since `cond` also has a meaning for `Bool`. -/
def cond (A B : Set Ω) : ℝ≥0∞ := P p (A ∩ B) / P p B

/-- Two variables are independent. -/
def Indep {S T : Type*} (X : Ω → S) (Y : Ω → T) : Prop :=
  ∀ s t, P p {ω | X ω = s ∧ Y ω = t} = P p {ω | X ω = s} * P p {ω | Y ω = t}

/-- Finitely many variables, with values in any sets, are independent. -/
def IndepAll {ι : Type*} [Fintype ι] {S : ι → Type*} (X : ∀ i, Ω → S i) : Prop :=
  ∀ x : ∀ i, S i, P p {ω | ∀ i, X i ω = x i} = ∏ i, P p {ω | X i ω = x i}

/-- Any number of variables are independent if any finitely many of them are. -/
def IndepFamily {ι : Type*} {S : ι → Type*} (X : ∀ i, Ω → S i) : Prop :=
  ∀ J : Finset ι, IndepAll p fun i : J => X i

/-- Two events are independent if their indicator variables are. -/
def IndepEvents (A B : Set Ω) : Prop :=
  Indep p (A.indicator fun _ => (1 : ℝ)) (B.indicator fun _ => (1 : ℝ))

/-- The real weight of an outcome. -/
def weight (ω : Ω) : ℝ := (p.w ω).toReal

/-- `X` has an expectation: its sum converges absolutely. -/
def HasMean (X : Ω → ℝ) : Prop := Summable fun ω => X ω * weight p ω

/-- The expectation of a real variable. -/
def E (X : Ω → ℝ) : ℝ := ∑' ω, X ω * weight p ω

/-- The conditional expectation `E(X | B)`: the sum of `X ω * P({ω} | B)`. -/
def condE (X : Ω → ℝ) (B : Set Ω) : ℝ := ∑' ω, X ω * (cond p {ω} B).toReal

/-! ## Sums of weights -/

theorem P_univ : P p Set.univ = 1 := by simp [P, p.total]

theorem P_mono {A B : Set Ω} (h : A ⊆ B) : P p A ≤ P p B :=
  tsum_le_tsum fun ω => Set.indicator_le_indicator_of_subset h (fun _ => zero_le) ω

theorem P_le_one (A : Set Ω) : P p A ≤ 1 := P_univ p ▸ P_mono p (Set.subset_univ A)

theorem P_ne_top (A : Set Ω) : P p A ≠ ∞ := ((P_le_one p A).trans_lt ENNReal.one_lt_top).ne

theorem P_empty : P p ∅ = 0 := by simp [P]

theorem P_single (ω : Ω) : P p {ω} = p.w ω := by
  rw [P, tsum_eq_single ω (fun a h => by simp [h])]
  simp

theorem w_ne_top (ω : Ω) : p.w ω ≠ ∞ := P_single p ω ▸ P_ne_top p _

theorem weight_nonneg (ω : Ω) : 0 ≤ weight p ω := ENNReal.toReal_nonneg

/-- An event and the rest. -/
theorem P_split (A B : Set Ω) : P p (A ∩ B) + P p (A \ B) = P p A := by
  classical
  rw [P, P, P, ← tsum_add]
  refine tsum_congr fun ω => ?_
  by_cases a : ω ∈ A <;> by_cases b : ω ∈ B <;> simp [a, b]

theorem P_compl (A : Set Ω) : P p A + P p Aᶜ = 1 := by
  rw [← P_univ p, ← P_split p Set.univ A, Set.univ_inter, Set.compl_eq_univ_sdiff]

/-- The weights may be added in groups: the values of `X` cut the event `A` into pieces. -/
theorem P_pieces {S : Type*} (X : Ω → S) (A : Set Ω) :
    ∑' s, P p {ω | X ω = s ∧ ω ∈ A} = P p A := by
  classical
  simp only [P]
  rw [tsum_comm]
  refine tsum_congr fun ω => ?_
  rw [tsum_eq_single (X ω) (fun s h => by simp [h.symm])]
  simp [Set.indicator_apply]

/-- All values of `X` together have the chance one. -/
theorem P_values {S : Type*} (X : Ω → S) : ∑' s, P p {ω | X ω = s} = 1 := by
  simpa [P_univ] using P_pieces p X Set.univ

/-- The chance that `X` has a value in `A` is the sum of the chances of these values. -/
theorem P_preimage {S : Type*} (X : Ω → S) (A : Set S) :
    P p {ω | X ω ∈ A} = ∑' s, A.indicator (fun s => P p {ω | X ω = s}) s := by
  classical
  rw [← P_pieces p X]
  refine tsum_congr fun s => ?_
  by_cases h : s ∈ A
  · rw [Set.indicator_of_mem h]
    congr 1; ext ω; simp only [Set.mem_ofPred_eq]
    exact ⟨fun a => a.1, fun a => ⟨a, a ▸ h⟩⟩
  · rw [Set.indicator_of_notMem h, ← P_empty p]
    congr 1; ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun a => h (a.1 ▸ a.2)

/-! ## Real sums -/

theorem weight_summable : Summable (weight p) :=
  ENNReal.summable_toReal (by rw [p.total]; exact ENNReal.one_ne_top)

/-- The chance of an event as a sum of real numbers. -/
theorem P_real (A : Set Ω) : (P p A).toReal = ∑' ω, A.indicator (weight p) ω := by
  classical
  rw [P, ENNReal.tsum_toReal_eq fun ω => ?_]
  · refine tsum_congr fun ω => ?_
    by_cases h : ω ∈ A <;> simp [h, weight]
  · by_cases h : ω ∈ A <;> simp [h, w_ne_top]

/-- A bounded variable has an expectation. -/
theorem hasMean_of_bounded {X : Ω → ℝ} {C : ℝ} (h : ∀ ω, |X ω| ≤ C) : HasMean p X := by
  refine Summable.of_norm_bounded ((weight_summable p).mul_left C) fun ω => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weight_nonneg p ω)]
  exact mul_le_mul_of_nonneg_right (h ω) (weight_nonneg p ω)

/-- An absolutely convergent sum over the outcomes may be taken in groups, here by the values of
any variable `Z`. -/
theorem E_pieces {S : Type*} (Z : Ω → S) {X : Ω → ℝ} (h : HasMean p X) :
    HasSum (fun s => ∑' ω, {ω | Z ω = s}.indicator (fun ω => X ω * weight p ω) ω) (E p X) := by
  have h' := (Equiv.sigmaFiberEquiv Z).summable_iff.mpr h
  have key := h'.hasSum.sigma fun s => (h'.sigma_factor s).hasSum
  have whole := (Equiv.sigmaFiberEquiv Z).tsum_eq fun ω => X ω * weight p ω
  convert key using 1
  swap
  · exact whole.symm
  funext s
  exact (tsum_subtype {ω | Z ω = s} fun ω => X ω * weight p ω).symm

/-- The expectation of `F(Z)` from the law of `Z`. -/
theorem E_law {S : Type*} (Z : Ω → S) (F : S → ℝ) (h : HasMean p fun ω => F (Z ω)) :
    HasSum (fun s => F s * (P p {ω | Z ω = s}).toReal) (E p fun ω => F (Z ω)) := by
  classical
  convert E_pieces p Z h using 2 with s
  rw [P_real, ← tsum_mul_left]
  refine tsum_congr fun ω => ?_
  by_cases e : Z ω = s <;> simp [e]

/-- The expectation of an indicator is the chance. -/
theorem E_indicator (A : Set Ω) : E p (A.indicator fun _ => 1) = (P p A).toReal := by
  classical
  rw [P_real, E]
  refine tsum_congr fun ω => ?_
  by_cases e : ω ∈ A <;> simp [e]

/-! ## Two events -/

/-- Two events are independent if and only if `P(A ∩ B) = P(A) P(B)`. -/
theorem indepEvents_iff (A B : Set Ω) : IndepEvents p A B ↔ P p (A ∩ B) = P p A * P p B := by
  classical
  have one (C : Set Ω) : {ω | C.indicator (fun _ => (1 : ℝ)) ω = 1} = C := by
    ext ω; by_cases h : ω ∈ C <;> simp [h]
  have zero (C : Set Ω) : {ω | C.indicator (fun _ => (1 : ℝ)) ω = 0} = Cᶜ := by
    ext ω; by_cases h : ω ∈ C <;> simp [h]
  have none (C : Set Ω) (s : ℝ) (h1 : s ≠ 1) (h0 : s ≠ 0) :
      {ω | C.indicator (fun _ => (1 : ℝ)) ω = s} = ∅ := by
    ext ω; by_cases h : ω ∈ C <;> simp [h, h1.symm, h0.symm]
  -- the equation for `A` and `B` gives the one for `A` and the complement of `B`
  have step (C D : Set Ω) (h : P p (C ∩ D) = P p C * P p D) :
      P p (C ∩ Dᶜ) = P p C * P p Dᶜ := by
    have a : P p (C ∩ D) + P p (C ∩ Dᶜ) = P p (C ∩ D) + P p C * P p Dᶜ := by
      rw [← Set.sdiff_eq, P_split, h, ← mul_add, P_compl, mul_one]
    exact (ENNReal.add_right_inj (P_ne_top p _)).mp a
  constructor
  · intro h
    have := h 1 1
    rwa [Set.ofPred_and, one, one] at this
  · intro h s t
    rw [Set.ofPred_and]
    by_cases s1 : s = 1
    · subst s1
      by_cases t1 : t = 1
      · subst t1; rw [one, one, h]
      by_cases t0 : t = 0
      · subst t0; rw [one, zero, step A B h]
      · rw [none B t t1 t0, Set.inter_empty, P_empty, mul_zero]
    by_cases s0 : s = 0
    · subst s0
      have h' : P p (Aᶜ ∩ B) = P p Aᶜ * P p B := by
        rw [Set.inter_comm, step B A (by rw [Set.inter_comm, h, mul_comm]), mul_comm]
      by_cases t1 : t = 1
      · subst t1; rw [zero, one, h']
      by_cases t0 : t = 0
      · subst t0; rw [zero, zero, step _ B h']
      · rw [none B t t1 t0, Set.inter_empty, P_empty, mul_zero]
    · rw [none A s s1 s0, Set.empty_inter, P_empty, zero_mul]

end Arche.Lessons.Next.N12Independence.Shared
