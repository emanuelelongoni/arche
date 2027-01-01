import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevAnaNearUnitBallNoDents1.Steps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}

/-- A walk of at most n steps from the origin. Repeating a step is allowed. -/
def Within (S : Set E) (n : ℕ) (v : E) : Prop :=
  ∃ l : List E, l.length ≤ n ∧ (∀ x ∈ l, x ∈ S) ∧ l.sum = v

lemma contains_zero (ne : S.Nonempty) (symm : ∀ x ∈ S, -x ∈ S) :
    (0 : E) ∈ convexHull ℝ S := by
  obtain ⟨x,hx⟩ := ne
  have h := convex_convexHull ℝ S (subset_convexHull ℝ S hx)
    (subset_convexHull ℝ S (symm x hx)) (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  simpa using h

/-- Average the next step and the previous average with weights 1/(n+1)
    and n/(n+1). The empty walk can be padded with zeroes from the hull. -/
lemma inside (zero : (0 : E) ∈ convexHull ℝ S) (n : ℕ) (v : E) (h : Within S n v) :
    ∃ y ∈ convexHull ℝ S, (n : ℝ) • y = v := by
  obtain ⟨l,len,mem,rfl⟩ := h
  induction n generalizing l with
  | zero =>
    have : l = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨0,zero,by simp [this]⟩
  | succ n ih =>
    cases l with
    | nil => exact ⟨0,zero,by simp⟩
    | cons x l =>
      obtain ⟨y,hy,eq⟩ := ih l (by simpa using len) (fun z hz => mem z (by simp [hz]))
      have pos : 0 < (n : ℝ) + 1 := by positivity
      have hx := subset_convexHull ℝ S (mem x (by simp))
      refine ⟨_,convex_convexHull ℝ S hx hy (by positivity : (0 : ℝ) ≤ 1/(n+1 : ℝ))
        (by positivity : (0 : ℝ) ≤ n/(n+1 : ℝ)) (by field_simp; ring), ?_⟩
      rw [Nat.cast_succ, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ pos.ne',
        mul_div_cancel₀ _ pos.ne', one_smul, eq, List.sum_cons]

/-- A natural multiplicity for each vector gives a list of the corresponding length. -/
lemma repeated {ι : Type*} (z : ι → E) (f : ι → ℕ) (hz : ∀ i, z i ∈ S) (t : Finset ι) :
    Within S (∑ i ∈ t, f i) (∑ i ∈ t, (f i : ℝ) • z i) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨[],by simp⟩
  | @insert i t hi ih =>
    obtain ⟨l,len,mem,eq⟩ := ih
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    refine ⟨List.replicate (f i) (z i) ++ l,by simp [len],?_,?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · rw [(List.mem_replicate.mp hx).2]
        exact hz i
      · exact mem x hx
    · rw [List.sum_append, List.sum_replicate, eq, Nat.cast_smul_eq_nsmul]

/-- Rounding n times each convex weight down costs less than one copy of
    each vector, so the unscaled error is bounded independently of n. -/
lemma approximate (h : E) (hh : h ∈ convexHull ℝ S) (e : ℝ) (he : 0 < e) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ v, Within S n v ∧ ‖(n : ℝ)⁻¹ • v - h‖ ≤ e := by
  rw [mem_convexHull_iff_exists_fintype] at hh
  obtain ⟨ι,fi,w,z,hw,sum,hz,eq⟩ := hh
  obtain ⟨N,hN⟩ := exists_nat_gt ((∑ i, ‖z i‖) / e)
  refine ⟨N, fun n hn => ?_⟩
  have big := hN.trans_le (show (N : ℝ) ≤ n by exact_mod_cast hn)
  have pos : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) big
  let f (i : ι) := ⌊(n : ℝ) * w i⌋₊
  have le (i : ι) : (f i : ℝ) ≤ n * w i := Nat.floor_le (mul_nonneg pos.le (hw i))
  have count : (∑ i, f i) ≤ n := by
    have b : (∑ i, (f i : ℝ)) ≤ n := calc
      _ ≤ ∑ i, n * w i := Finset.sum_le_sum fun i _ => le i
      _ = n := by rw [← Finset.mul_sum, sum, mul_one]
    exact_mod_cast b
  let v := ∑ i, (f i : ℝ) • z i
  obtain ⟨l,len,mem,el⟩ := repeated z f hz Finset.univ
  refine ⟨v, ⟨l,len.trans count,mem,el⟩, ?_⟩
  have bound : ‖v - (n : ℝ) • h‖ ≤ ∑ i, ‖z i‖ := by
    unfold v
    rw [← eq, Finset.smul_sum, ← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    refine Finset.sum_le_sum fun i _ => ?_
    rw [smul_smul, ← sub_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr (le i))]
    apply mul_le_of_le_one_left (norm_nonneg _)
    have lt : n * w i < (f i : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  rw [← inv_smul_smul₀ pos.ne' h, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr pos), inv_mul_le_iff₀ pos]
  exact bound.trans ((div_lt_iff₀ he).mp big).le

/-- Claim m12 for any nonempty symmetric step set in a real normed space.
    Membership in nH is expressed by the existence of y in H with n • y = v. -/
theorem certificate (S : Set E) (ne : S.Nonempty) (symm : ∀ x ∈ S, -x ∈ S) :
    (∀ n v, Within S n v → ∃ y ∈ convexHull ℝ S, (n : ℝ) • y = v) ∧
    ∀ h ∈ convexHull ℝ S, ∀ e : ℝ, 0 < e →
      ∃ N : ℕ, ∀ n ≥ N, ∃ v, Within S n v ∧ ‖(n : ℝ)⁻¹ • v - h‖ ≤ e :=
  ⟨inside (contains_zero ne symm), approximate⟩

end Arche.Lessons.Astra.ClaimsDevAnaNearUnitBallNoDents1.Steps
