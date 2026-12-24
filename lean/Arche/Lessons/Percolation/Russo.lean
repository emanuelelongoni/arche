import Mathlib
import Arche.Lessons.Percolation.Shared

/-! Russo's formula. Each of finitely many edges gets its own probability, so that the probability
of an event is a polynomial in several variables. -/

noncomputable section
open MeasureTheory unitInterval Set
open scoped Classical
namespace Arche.Lessons.Percolation.Russo
open Arche.Lessons.Percolation.Shared

/-- The edge `e` is pivotal for `A`: the event holds if `e` is opened and fails if `e` is closed. -/
def Pivotal {E : Type*} (A : Set (E → Bool)) (e : E) (ω : E → Bool) : Prop :=
  Function.update ω e true ∈ A ∧ Function.update ω e false ∉ A

/-! ### Finitely many edges with different probabilities -/

section Finite
variable {F : Type*} [Fintype F]

/-- The probability of the state `b` of an edge that is open with the probability `t`. -/
def side (t : ℝ) (b : Bool) : ℝ := if b then t else 1 - t

/-- The probability of `A` if the edge `i` is open with the probability `q i`: a polynomial in the
numbers `q i`. -/
def P (q : F → ℝ) (A : Set (F → Bool)) : ℝ :=
  ∑ x : F → Bool, (∏ i, side (q i) (x i)) * if x ∈ A then 1 else 0

/-- The event that `A` holds after the state of `i` has been changed to `b`. -/
def after (i : F) (b : Bool) (A : Set (F → Bool)) : Set (F → Bool) := {x | Function.update x i b ∈ A}

/-- The sum over the states of all edges, with the state of `i` taken last. -/
lemma P_split (q : F → ℝ) (A : Set (F → Bool)) (i : F) :
    P q A = ∑ b, side (q i) b * ∑ r : {j // j ≠ i} → Bool, (∏ j : {j // j ≠ i}, side (q j) (r j)) *
      if (Equiv.funSplitAt i Bool).symm (b, r) ∈ A then 1 else 0 := by
  unfold P
  rw [← Equiv.sum_comp (Equiv.funSplitAt i Bool).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, ← mul_assoc]
  congr 2
  · simp [Equiv.funSplitAt, Equiv.piSplitAt]
  · refine Finset.prod_congr rfl fun j _ => ?_
    simp [Equiv.funSplitAt, Equiv.piSplitAt, j.2]

lemma P_after (q : F → ℝ) (A : Set (F → Bool)) (i : F) (b : Bool) :
    P q (after i b A) = ∑ r : {j // j ≠ i} → Bool, (∏ j : {j // j ≠ i}, side (q j) (r j)) *
      if (Equiv.funSplitAt i Bool).symm (b, r) ∈ A then 1 else 0 := by
  have h : ∀ c r, ((Equiv.funSplitAt i Bool).symm (c, r) ∈ after i b A) =
      ((Equiv.funSplitAt i Bool).symm (b, r) ∈ A) := by
    intro c r
    refine congrArg (· ∈ A) (funext fun j => ?_)
    by_cases hj : j = i
    · subst hj; simp [Equiv.funSplitAt, Equiv.piSplitAt]
    · simp [Equiv.funSplitAt, Equiv.piSplitAt, hj]
  rw [P_split q _ i]
  simp only [h, ← Finset.sum_mul]
  simp [side]

/-- Step 1: `P(A) = p_i P(A⁺) + (1 - p_i) P(A⁻)`, also after `p_i` has been changed, since `A⁺` and
`A⁻` do not depend on the edge `i`. -/
lemma P_update (q : F → ℝ) (A : Set (F → Bool)) (i : F) (t : ℝ) :
    P (Function.update q i t) A = t * P q (after i true A) + (1 - t) * P q (after i false A) := by
  rw [P_split _ _ i, P_after, P_after]
  have h : ∀ j : {j // j ≠ i}, Function.update q i t j = q j :=
    fun j => Function.update_of_ne j.2 _ _
  simp [h, side]

/-- Step 1: `P(A⁺) - P(A⁻)` is the probability that the edge is pivotal, since `A⁻ ⊆ A⁺`. -/
lemma P_pivotal (q : F → ℝ) {A : Set (F → Bool)} (hA : IsUpperSet A) (i : F) :
    P q (after i true A) - P q (after i false A) = P q {x | Pivotal A i x} := by
  unfold P
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_sub]
  congr 1
  have sub : Function.update x i false ∈ A → Function.update x i true ∈ A :=
    hA (Function.update_mono (Bool.false_le true))
  by_cases a : Function.update x i true ∈ A <;> by_cases b : Function.update x i false ∈ A
  · simp [after, Pivotal, a, b]
  · simp [after, Pivotal, a, b]
  · exact absurd (sub b) a
  · simp [after, Pivotal, a, b]

/-- Step 1: the partial derivative. -/
lemma partial_derivative (q : F → ℝ) {A : Set (F → Bool)} (hA : IsUpperSet A) (i : F) :
    HasDerivAt (fun t => P (Function.update q i t) A) (P q {x | Pivotal A i x}) (q i) := by
  rw [← P_pivotal q hA i]
  simp only [P_update]
  have h := ((hasDerivAt_id (q i)).mul_const (P q (after i true A))).add
    (((hasDerivAt_id (q i)).const_sub 1).mul_const (P q (after i false A)))
  simp only [id_eq] at h
  convert h using 1
  ring

lemma differentiable_P (A : Set (F → Bool)) : Differentiable ℝ fun q => P q A := by
  unfold P side
  refine Differentiable.fun_sum fun x _ => Differentiable.mul_const ?_ _
  have : ∀ i, Differentiable ℝ fun q : F → ℝ => if x i = true then q i else 1 - q i := fun i => by
    cases x i
    · simpa using (differentiable_apply (𝕜 := ℝ) (F' := fun _ : F => ℝ) i).const_sub (1 : ℝ)
    · simpa using differentiable_apply (𝕜 := ℝ) (F' := fun _ : F => ℝ) i
  fun_prop

/-- Step 2: the chain rule along `p_1 = … = p_n = p`. -/
lemma derivative_diagonal (p : ℝ) {A : Set (F → Bool)} (hA : IsUpperSet A) :
    HasDerivAt (fun t => P (fun _ : F => t) A) (∑ i, P (fun _ => p) {x | Pivotal A i x}) p := by
  have D := (differentiable_P A (fun _ => p)).hasFDerivAt
  set L := fderiv ℝ (fun q => P q A) (fun _ => p)
  have part : ∀ i, L (Pi.single i 1) = P (fun _ => p) {x | Pivotal A i x} := fun i => by
    have u := hasDerivAt_update (fun _ : F => p) i p
    have e : Function.update (fun _ : F => p) i p = fun _ => p := Function.update_eq_self i _
    have D' : HasFDerivAt (fun q => P q A) L (Function.update (fun _ : F => p) i p) := by rwa [e]
    exact (HasFDerivAt.comp_hasDerivAt p D' u).unique (partial_derivative (fun _ => p) hA i)
  have diag : HasDerivAt (fun t : ℝ => fun _ : F => t) (fun _ => 1) p :=
    hasDerivAt_pi.mpr fun _ => hasDerivAt_id p
  have c := HasFDerivAt.comp_hasDerivAt p D diag
  have one : (fun _ : F => (1 : ℝ)) = ∑ i, Pi.single i 1 := (Finset.univ_sum_single _).symm
  rw [one, map_sum] at c
  simp only [part] at c
  exact c

lemma law_eq_P (p : I) (A : Set (F → Bool)) : (law F p).real A = P (fun _ => (p : ℝ)) A := by
  have s : ∀ x : F → Bool, (law F p).real {x} = ∏ i, side p (x i) := fun x => by
    rw [measureReal_def, law, Measure.infinitePi_singleton_of_fintype, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases x i
    · rw [coin_false, ENNReal.toReal_ofReal (sub_nonneg.mpr p.2.2)]; rfl
    · rw [coin_true, ENNReal.toReal_ofReal p.2.1]; rfl
  have h := sum_measureReal_singleton (μ := law F p) (Finset.univ.filter (· ∈ A))
  rw [Finset.coe_filter_univ] at h
  change _ = (law F p).real A at h
  rw [← h, Finset.sum_filter, P]
  exact Finset.sum_congr rfl fun x _ => by rw [s]; split_ifs <;> simp

end Finite

/-! ### Events of a percolation -/

variable {E : Type*}

/-- The configuration that is `x` on `S` and closed on the other edges. -/
def extend (S : Finset E) (x : S → Bool) : E → Bool := fun e => if h : e ∈ S then x ⟨e, h⟩ else false

lemma law_restrict (S : Finset E) (p : I) {A : Set (E → Bool)} (hS : DependsOn (· ∈ A) S) :
    (law E p).real A = (law S p).real {x | extend S x ∈ A} := by
  rw [measureReal_def, measureReal_def, ← map_reindex (E := E) (j := ((↑) : S → E))
    Subtype.val_injective, Measure.map_apply (by fun_prop) (Set.toFinite _).measurableSet]
  congr 2
  ext ω
  exact (hS fun e he => by simp [extend, Finset.mem_coe.mp he]).to_iff

lemma dependsOn_pivotal {S : Finset E} {A : Set (E → Bool)} (hS : DependsOn (· ∈ A) S) (e : E) :
    DependsOn (· ∈ {ω | Pivotal A e ω}) S := by
  intro x y h
  have u : ∀ b, (Function.update x e b ∈ A) = (Function.update y e b ∈ A) := fun b =>
    hS fun i hi => by
      by_cases c : i = e
      · subst c; simp
      · simp [c, h i hi]
  simp only [mem_ofPred_eq, Pivotal, u]

/-- prob.percolation.russo.proof. The derivative is one-sided at the ends of `[0,1]`. -/
theorem russo {A : Set (E → Bool)} (hA : IsUpperSet A) (S : Finset E)
    (hS : DependsOn (· ∈ A) S) (p : I) :
    HasDerivWithinAt (fun t : ℝ => (law E (projIcc 0 1 zero_le_one t)).real A)
      (∑ e ∈ S, (law E p).real {ω | Pivotal A e ω}) (Icc 0 1) p := by
  set B : Set (S → Bool) := {x | extend S x ∈ A}
  have hB : IsUpperSet B := fun x y h => hA fun e => by
    by_cases he : e ∈ S
    · simpa [extend, he] using h ⟨e, he⟩
    · simp [extend, he]
  have piv : ∀ e : S, (law E p).real {ω | Pivotal A e ω} =
      P (fun _ => (p : ℝ)) {x | Pivotal B e x} := fun e => by
    rw [law_restrict S p (dependsOn_pivotal hS e), law_eq_P]
    congr 1
    ext x
    have u : ∀ b, extend S (Function.update x e b) = Function.update (extend S x) e b := fun b => by
      funext i
      by_cases c : i = e
      · subst c; simp [extend]
      · by_cases hi : i ∈ S
        · have : (⟨i, hi⟩ : S) ≠ e := fun h => c (congrArg Subtype.val h)
          simp [extend, hi, c, this]
        · simp [extend, hi, c]
    change (_ ∧ _) ↔ (extend S _ ∈ A ∧ extend S _ ∉ A)
    rw [← u, ← u]
    congr!
  rw [← Finset.sum_coe_sort]
  simp only [piv]
  refine (derivative_diagonal (p : ℝ) hB).hasDerivWithinAt.congr (fun t ht => ?_) ?_
  · rw [projIcc_of_mem _ ht, law_restrict S _ hS, law_eq_P]
  · rw [projIcc_of_mem _ p.2, law_restrict S _ hS, law_eq_P]

/-- For `0 < p < 1` this is the derivative in the usual sense. -/
theorem russo_interior {A : Set (E → Bool)} (hA : IsUpperSet A) (S : Finset E)
    (hS : DependsOn (· ∈ A) S) (p : I) (h0 : 0 < p) (h1 : p < 1) :
    HasDerivAt (fun t : ℝ => (law E (projIcc 0 1 zero_le_one t)).real A)
      (∑ e ∈ S, (law E p).real {ω | Pivotal A e ω}) p :=
  (russo hA S hS p).hasDerivAt (Icc_mem_nhds h0 h1)

end Arche.Lessons.Percolation.Russo
