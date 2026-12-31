import Arche.Lessons.Astra.TopSurgeryFourDimensions1.Core
import Arche.Lessons.Astra.TopSurgeryFourDimensions1.Tree

namespace Arche.Lessons.Astra.TopSurgeryFourDimensions1.Strips
noncomputable section

open Set Metric Filter Function Module
open scoped ContDiff Topology Manifold
open Arche.Lessons.Astra.TopSurgeryFourDimensions1 Arche.Lessons.Astra.TopSurgeryFourDimensions1.Shared
variable {n : ℕ}

open Rims Core Paths Arche.Lessons.Astra.TopSurgeryFourDimensions1.Tree

def c (i : Fin n) : ℝ := i.val + (1/2:ℝ)

lemma unit_bounds (i : Fin n) : (0:ℝ) ≤ i.val ∧ (i.val:ℝ)+1 ≤ n :=
  ⟨by positivity,by exact_mod_cast i.isLt⟩

lemma other {i j : Fin n} {u : ℝ} (h : i ≠ j) (lo : (i.val:ℝ) ≤ u)
    (hi : u ≤ (i.val:ℝ)+1) : 1/2 ≤ |u-c j| := by
  have ne : i.val ≠ j.val := fun e => h (Fin.ext e)
  rcases lt_or_gt_of_ne ne with a|a
  · have l : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt a
    apply le_trans _ (neg_le_abs _)
    unfold c
    linarith
  · have l : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast Nat.succ_le_of_lt a
    apply le_trans _ (le_abs_self _)
    unfold c
    linarith

def clear (n : ℕ) (u : ℝ) : Prop := ∀ j : Fin n, 1/6 < |u-c j|
def T (n : ℕ) : Set (core n) := {q | q.val.2 < 1/2 ∨ clear n q.val.1}
def B (j : Fin n) : Set (core n) :=
  {q | 5/12 < q.val.2 ∧ (j.val:ℝ) < q.val.1 ∧ q.val.1 < (j.val:ℝ)+1}

lemma clear_cell {i : Fin n} {u : ℝ} (lo : (i.val:ℝ) ≤ u) (hi : u ≤ (i.val:ℝ)+1)
    (a : 1/6 < |u-c i|) : clear n u := by
  intro j
  by_cases h : i = j
  · exact h ▸ a
  exact lt_of_lt_of_le (by norm_num) (other h lo hi)

lemma far_zero (n : ℕ) : clear n 0 := by
  intro j
  apply lt_of_lt_of_le _ (neg_le_abs _)
  unfold c
  linarith [(unit_bounds j).1]

lemma safe {u v : ℝ} (h : -1 ≤ u) (k : u ≤ (n:ℝ)+1) (a : -1 ≤ v) (b : v ≤ 2)
    (m : v ≤ 1/3 ∨ 2/3 ≤ v ∨ ∀ j : Fin n, 1/6 ≤ |u-c j|) : (u,v) ∈ core n := by
  intro i
  cases i with
  | none => exact (outside _ _).mpr ⟨h,k,a,b⟩
  | some i =>
    apply (core_inside _ i).mpr
    rcases m with l|l|l
    · exact .inr (le_trans (by dsimp; linarith) (neg_le_abs _))
    · exact .inr (le_trans (by dsimp; linarith) (le_abs_self _))
    · exact .inl (l i)

lemma bounds (q : core n) : -1 ≤ q.val.1 ∧ q.val.1 ≤ (n:ℝ)+1 ∧
    -1 ≤ q.val.2 ∧ q.val.2 ≤ 2 := (outside _ _).mp (q.property none)

lemma low (q : core n) (h : q.val.2 < 1/2) :
    q.val.2 ≤ 1/3 ∨ ∀ j : Fin n, 1/6 ≤ |q.val.1-c j| := by
  by_cases l : q.val.2 ≤ 1/3
  · exact .inl l
  right
  intro i
  exact ((core_inside _ i).mp (q.property (some i))).resolve_right
    (not_le_of_gt (abs_lt.mpr ⟨by linarith, by linarith⟩))

lemma high (q : core n) (h : 5/12 < q.val.2) :
    2/3 ≤ q.val.2 ∨ ∀ j : Fin n, 1/6 ≤ |q.val.1-c j| := by
  by_cases l : 2/3 ≤ q.val.2
  · exact .inl l
  right
  intro i
  exact ((core_inside _ i).mp (q.property (some i))).resolve_right
    (not_le_of_gt (abs_lt.mpr ⟨by linarith, by linarith⟩))

theorem cover (q : core n) : T n ∈ 𝓝 q ∨ ∃ j, B j ∈ 𝓝 q := by
  have t : IsOpen (T n) := by
    have m : IsOpen {x : core n | x.val.2 < 1/2} := isOpen_lt (by fun_prop) continuous_const
    refine IsOpen.union (s₂ := {x : core n | clear n x.val.1}) m ?_
    change IsOpen {x : core n | ∀ j : Fin n, 1/6 < |x.val.1-c j|}
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite (fun _ => isOpen_lt continuous_const (by fun_prop))
  by_cases h : q ∈ T n
  · exact .inl (t.mem_nhds h)
  change ¬ (q.val.2 < 1/2 ∨ ∀ j : Fin n, 1/6 < |q.val.1-c j|) at h
  push Not at h
  obtain ⟨m,j,hj⟩ := h
  obtain ⟨a,b⟩ := abs_le.mp hj
  unfold c at a b
  have o : IsOpen (B j) := by
    have a₁ : IsOpen {x : core n | 5/12 < x.val.2} := isOpen_lt continuous_const (by fun_prop)
    have a₂ : IsOpen {x : core n | (j.val:ℝ) < x.val.1} := isOpen_lt continuous_const (by fun_prop)
    have a₃ : IsOpen {x : core n | x.val.1 < (j.val:ℝ)+1} := isOpen_lt (by fun_prop) continuous_const
    exact a₁.inter (a₂.inter a₃)
  exact .inr ⟨j,o.mem_nhds ⟨by linarith,by linarith,by linarith⟩⟩

lemma disjoint (i j : Fin n) (x : core n) (a : x ∈ B i) (b : x ∈ B j) : i = j := by
  by_contra ne
  have e := other ne a.2.1.le a.2.2.le
  apply e.not_gt
  unfold c
  exact abs_lt.mpr ⟨by linarith [b.2.1], by linarith [b.2.2]⟩

lemma no_middle {j : Fin n} {x : core n} (h : x ∈ T n ∩ B j) : 1/6 ≤ |x.val.1-c j| := by
  rcases h with ⟨u,v⟩
  rcases u with u|u
  · exact ((low _ u).resolve_left (by linarith [v.1])) j
  · exact (u j).le

noncomputable def side (j : Fin n) (x : core n) := decide (c j < x.val.1)

theorem sep (j : Fin n) {x y : core n} (p : Path x y) (hp : stays p (T n ∩ B j)) :
    side j x = side j y := by
  have a : Continuous (fun t => (p t).val.1) := by fun_prop
  have e (t) : (p t).val.1 ≠ c j := by
    intro g
    have d := no_middle (hp t)
    rw [g,sub_self,abs_zero] at d
    norm_num at d
  unfold side
  apply decide_eq_decide.mpr
  constructor
  · intro l
    by_contra! h
    obtain ⟨t,et⟩ := intermediate_value_univ (1:unitInterval) 0 a
      (show c j ∈ Icc (p 1).val.1 (p 0).val.1 by simpa using And.intro h l.le)
    exact e t et
  · intro l
    by_contra! h
    obtain ⟨t,et⟩ := intermediate_value_univ (0:unitInterval) 1 a
      (show c j ∈ Icc (p 0).val.1 (p 1).val.1 by simpa using And.intro h l.le)
    exact e t et

end
end Arche.Lessons.Astra.TopSurgeryFourDimensions1.Strips
