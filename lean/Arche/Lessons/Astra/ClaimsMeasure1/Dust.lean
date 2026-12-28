import Mathlib

noncomputable section
open Set MeasureTheory Filter Topology
namespace Arche.Lessons.Astra.ClaimsMeasure1.Dust
set_option autoImplicit false

/-- Length of one surviving stick after m rounds. -/
def len (m : ℕ) : ℝ := ((1/2)^m + (1/4)^m)/2

lemma pos (m : ℕ) : 0 < len m := by unfold len; positivity

theorem gap (m : ℕ) : len m - 2*len (m+1) = (1/4)^(m+1) := by
  unfold len
  rw [pow_succ,pow_succ]
  ring

lemma sep (m : ℕ) : 2*len (m+1) < len m :=
  sub_pos.mp (by rw [gap]; positivity)

/-- From the stick at depth m beginning at a, perform n more rounds.
The two children share the outer endpoints with the parent. -/
def stage : ℕ → ℕ → ℝ → Set ℝ
  | 0,m,a => Icc a (a+len m)
  | n+1,m,a => stage n (m+1) a ∪ stage n (m+1) (a+len m-len (m+1))

def dust := ⋂ n, stage n 0 0

lemma nested (m : ℕ) (a : ℝ) : Antitone (fun n => stage n m a) := by
  apply antitone_nat_of_succ_le
  intro n
  induction n generalizing m a with
  | zero =>
    simp only [stage]
    apply union_subset
    · exact Icc_subset_Icc_right (by linarith [sep m,pos (m+1)])
    · exact Icc_subset_Icc (by linarith [sep m,pos (m+1)]) (by linarith)
  | succ n ih =>
    rw [stage,stage (n+1) m]
    exact union_subset_union (ih _ _) (ih _ _)

lemma bounds (n m : ℕ) (a : ℝ) : stage n m a ⊆ Icc a (a+len m) :=
  nested m a (Nat.zero_le n)

lemma closed (n m : ℕ) (a : ℝ) : IsClosed (stage n m a) := by
  induction n generalizing m a with
  | zero => exact isClosed_Icc
  | succ n ih => exact (ih _ _).union (ih _ _)

lemma measure (n m : ℕ) (a : ℝ) :
    volume (stage n m a) = ENNReal.ofReal (2^n * len (n+m)) := by
  induction n generalizing m a with
  | zero => simp [stage,Real.volume_Icc]
  | succ n ih =>
    have dis : Disjoint (stage n (m+1) a) (stage n (m+1) (a+len m-len (m+1))) := by
      rw [Set.disjoint_left]
      intro x hx hy
      linarith [(bounds _ _ _ hx).2,(bounds _ _ _ hy).1,sep m]
    rw [stage,measure_union dis (closed _ _ _).measurableSet,ih,ih,
      ← ENNReal.ofReal_add (mul_nonneg (by positivity) (pos _).le)
        (mul_nonneg (by positivity) (pos _).le),pow_succ,
      show n+1+m = n+(m+1) by omega]
    congr 1
    ring

lemma narrow (n m : ℕ) (a x y : ℝ) (xy : x ≤ y) (sub : Icc x y ⊆ stage n m a) :
    y-x ≤ len (n+m) := by
  induction n generalizing m a with
  | zero =>
    rw [zero_add]
    linarith [(bounds _ _ _ (sub (left_mem_Icc.mpr xy))).1,
      (bounds _ _ _ (sub (right_mem_Icc.mpr xy))).2]
  | succ n ih =>
    rw [show n+1+m = n+(m+1) by omega]
    rw [stage] at sub
    let mid := a+len m/2
    have left (t) (ht : t ∈ stage n (m+1) a) : t < mid := by
      unfold mid
      linarith [(bounds _ _ _ ht).2,sep m]
    have right (t) (ht : t ∈ stage n (m+1) (a+len m-len (m+1))) : mid < t := by
      unfold mid
      linarith [(bounds _ _ _ ht).1,sep m]
    have miss : mid ∉ Icc x y := by
      intro h
      rcases sub h with h|h
      · exact lt_irrefl _ (left _ h)
      · exact lt_irrefl _ (right _ h)
    rcases lt_or_ge mid x with h|h
    · apply ih (m+1) (a+len m-len (m+1))
      intro t ht
      exact (sub ht).resolve_left fun l => (left t l).not_ge (h.le.trans ht.1)
    · have h' : y < mid := lt_of_not_ge (fun e => miss ⟨h,e⟩)
      apply ih (m+1) a
      intro t ht
      exact (sub ht).resolve_right fun r => (right t r).not_ge (ht.2.trans h'.le)

end Arche.Lessons.Astra.ClaimsMeasure1.Dust
