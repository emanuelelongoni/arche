import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinRankRowsThousandRows1.Shift

def Rec {K : Type*} [Field K] (a : ℕ → K) (r : ℕ) : Prop :=
  ∃ c : Fin r → K, ∀ n : ℕ, a (n+r) = ∑ i : Fin r, c i * a (n+i.val)

theorem square : IsLeast {r | Rec (fun n => (n:ℚ)^2) r} 3 := by
  constructor
  · refine ⟨![1,-3,3], fun n => ?_⟩
    simp [Fin.sum_univ_succ]
    ring
  · rintro r ⟨c,h⟩
    by_contra! lt
    interval_cases r
    · have := h 1
      norm_num at this
    · have := h 0
      norm_num [Fin.sum_univ_succ] at this
    · have h0 := h 0
      have h1 := h 1
      have h2 := h 2
      norm_num [Fin.sum_univ_succ] at h0 h1 h2
      linarith


open Submodule Module
variable {K : Type*} [Field K] (a : ℕ → K)

def shift (j n : ℕ) := a (n+j)
def space := span K (Set.range (shift a))
def first (r : ℕ) := span K (Set.range (fun i : Fin r => shift a i.val))

lemma upto (r : ℕ) : first a r ≤ space a :=
  span_mono (by rintro _ ⟨i,rfl⟩;exact ⟨i.val,rfl⟩)

lemma rec_iff (r : ℕ) : Rec a r ↔ shift a r ∈ first a r := by
  rw [first,mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c,h⟩
    exact ⟨c,funext fun n => by simpa [Finset.sum_apply,shift] using (h n).symm⟩
  · rintro ⟨c,h⟩
    exact ⟨c,fun n => by simpa [Finset.sum_apply,shift] using congrFun h.symm n⟩

lemma spans {r : ℕ} (h : Rec a r) : space a = first a r := by
  refine le_antisymm (span_le.mpr ?_) (upto a r)
  rintro _ ⟨j,rfl⟩
  obtain ⟨c,h⟩ := h
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hj : j < r
    · exact subset_span ⟨⟨j,hj⟩,rfl⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt hj)
    have eq : shift a (k+r) = ∑ i : Fin r, c i • shift a (k+i.val) := by
      funext n
      simpa [shift,Finset.sum_apply,add_assoc] using h (n+k)
    rw [eq]
    exact sum_mem fun i _ => smul_mem _ _ (ih _ (Nat.add_lt_add_left i.isLt k))

lemma lower {r : ℕ} (h : ∀ j < r, ¬ Rec a j) : r ≤ finrank K (first a r) := by
  induction r with
  | zero => omega
  | succ r ih =>
    have le : first a r ≤ first a (r+1) :=
      span_mono (by rintro _ ⟨i,rfl⟩;exact ⟨i.castSucc,rfl⟩)
    have lt : first a r < first a (r+1) := by
      refine lt_of_le_not_ge le fun back => h r (by omega) ((rec_iff a r).mpr ?_)
      exact back (subset_span ⟨Fin.last r,rfl⟩)
    have : FiniteDimensional K (first a (r+1)) :=
      FiniteDimensional.span_of_finite K (Set.finite_range _)
    exact Nat.succ_le_of_lt ((ih fun j hj => h j (by omega)).trans_lt (finrank_lt_finrank_of_lt lt))

lemma upper {r : ℕ} (h : Rec a r) : finrank K (space a) ≤ r := by
  rw [spans a h]
  exact (finrank_range_le_card (R := K) (fun i : Fin r => shift a i.val)).trans (Fintype.card_fin r).le

lemma least (hf : FiniteDimensional K (space a)) : IsLeast {r | Rec a r} (finrank K (space a)) := by
  refine ⟨?_,fun _ h => upper a h⟩
  let d := finrank K (space a)
  change Rec a d
  by_contra bad
  have none : ∀ j < d+1, ¬ Rec a j := by
    intro j hj recj
    have le : d ≤ j := upper a recj
    exact bad ((show j = d by omega) ▸ recj)
  exact Nat.not_succ_le_self d ((lower a none).trans (finrank_mono (upto a _)))

lemma finite_iff : FiniteDimensional K (space a) ↔ ∃ r, Rec a r := by
  refine ⟨fun hf => ⟨_,(least a hf).1⟩,?_⟩
  rintro ⟨r,h⟩
  rw [spans a h]
  exact FiniteDimensional.span_of_finite K (Set.finite_range _)

theorem certificate (ha : a ≠ 0) :
    (FiniteDimensional K (space a) ↔ ∃ r, Rec a r) ∧
    (FiniteDimensional K (space a) → 0 < finrank K (space a) ∧
      IsLeast {r | Rec a r} (finrank K (space a))) ∧
    (FiniteDimensional ℚ (space (fun n => (n:ℚ)^2)) ∧
      finrank ℚ (space (fun n => (n:ℚ)^2)) = 3) := by
  have f := (finite_iff (fun n => (n:ℚ)^2)).mpr ⟨3,square.1⟩
  refine ⟨finite_iff a,fun hf => ⟨?_,least a hf⟩,f,(least _ f).unique square⟩
  by_contra! h
  have rec0 : Rec a 0 := (Nat.eq_zero_of_le_zero h) ▸ (show Rec a (finrank K (space a)) from (least a hf).1)
  obtain ⟨c,hc⟩ := rec0
  exact ha (funext fun n => by simpa using hc n)

end Arche.Lessons.Astra.ClaimsDevLinRankRowsThousandRows1.Shift
