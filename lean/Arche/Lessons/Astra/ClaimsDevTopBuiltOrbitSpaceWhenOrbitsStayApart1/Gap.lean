import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsDevTopBuiltOrbitSpaceWhenOrbitsStayApart1.Gap
open Set

def near (T x r : ℝ) : Set ℝ := ⋃ k : ℤ, Metric.ball (x + k*T) r

def invariant (T : ℝ) (U : Set ℝ) : Prop :=
  ∀ z ∈ U, ∀ j : ℤ, z + j*T ∈ U

lemma stable (T x r : ℝ) : IsOpen (near T x r) ∧ invariant T (near T x r) := by
  refine ⟨isOpen_iUnion fun _ => Metric.isOpen_ball, ?_⟩
  intro z hz j
  obtain ⟨k,hk⟩ := mem_iUnion.mp hz
  apply mem_iUnion.mpr
  refine ⟨k+j,?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at hk ⊢
  rw [Int.cast_add,show z + j*T - (x + ((k : ℝ)+j)*T) = z - (x + k*T) by ring]
  exact hk

def leastGap (T x y g : ℝ) : Prop :=
  IsLeast (range fun k : ℤ => |x-y-k*T|) g

lemma attain {T : ℝ} (ht : 0 < T) (x y : ℝ) :
    ∃ g, leastGap T x y g ∧ g ≤ T/2 := by
  let u := (x-y)/T
  have eq (k : ℤ) : |x-y-k*T| = |u-k| * T := by
    calc
      _ = |(u-k)*T| := by rw [sub_mul,show u*T = x-y by exact div_mul_cancel₀ _ ht.ne']
      _ = _ := by rw [abs_mul,abs_of_pos ht]
  refine ⟨_,⟨⟨round u,rfl⟩,?_⟩,?_⟩
  · rintro _ ⟨k,rfl⟩
    simp only [eq]
    exact mul_le_mul_of_nonneg_right (round_le u k) ht.le
  · simp only [eq]
    linarith [mul_le_mul_of_nonneg_right (abs_sub_round u) ht.le]

lemma separate {T x y g : ℝ} (h : leastGap T x y g) :
    Disjoint (near T x (g/2)) (near T y (g/2)) := by
  apply disjoint_left.mpr
  intro z hx hy
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp hy
  have lo : g ≤ |x-y-((j-i : ℤ) : ℝ)*T| := h.2 ⟨j-i,rfl⟩
  rw [Int.cast_sub,show x-y-((j : ℝ)-i)*T = (x+i*T)-(y+j*T) by ring,← Real.dist_eq] at lo
  rw [Metric.mem_ball,dist_comm] at hi
  rw [Metric.mem_ball] at hj
  exact (lo.trans (dist_triangle _ z _)).not_gt (by linarith)

lemma meet {T x y g r : ℝ} (h : leastGap T x y g) (hr : g/2 < r) :
    (near T x r ∩ near T y r).Nonempty := by
  obtain ⟨k,hk⟩ := h.1
  let v := y + k*T
  have e : |x-v| = g := by unfold v; rw [← sub_sub]; exact hk
  refine ⟨(x+v)/2,mem_iUnion.mpr ⟨0,?_⟩,mem_iUnion.mpr ⟨k,?_⟩⟩
  · rw [Metric.mem_ball,Real.dist_eq,Int.cast_zero,zero_mul,add_zero,
      show (x+v)/2-x = -(x-v)/2 by ring,abs_div,abs_neg,e,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact hr
  · change dist ((x+v)/2) v < r
    rw [Real.dist_eq,show (x+v)/2-v = (x-v)/2 by ring,abs_div,e,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact hr

theorem certificate (n : ℕ) (hn : 0 < n) (x y : ℝ) :
    let T := 1/(n : ℝ)
    (∃ g, leastGap T x y g) ∧
    (∀ g, leastGap T x y g → g ≤ 1/(2*(n : ℝ)) ∧ (0 < g →
      (IsOpen (near T x (g/2)) ∧ invariant T (near T x (g/2))) ∧
      (IsOpen (near T y (g/2)) ∧ invariant T (near T y (g/2))) ∧
      Disjoint (near T x (g/2)) (near T y (g/2)) ∧
      ∀ r > g/2, (near T x r ∩ near T y r).Nonempty)) ∧
    Nonempty ((ℝ ⧸ AddSubgroup.zmultiples T) ≃ₜ Circle) := by
  intro T
  have ht : 0 < T := by unfold T; positivity
  obtain ⟨g,hg,bound⟩ := attain ht x y
  refine ⟨⟨g,hg⟩,?_,⟨AddCircle.homeomorphCircle ht.ne'⟩⟩
  intro t h
  have e : t = g := IsLeast.unique h hg
  refine ⟨?_,fun _ => ⟨stable _ _ _,stable _ _ _,separate h,fun _ => meet h⟩⟩
  rw [e,show 1/(2*(n : ℝ)) = T/2 by unfold T; ring]
  exact bound

example : (0 : ℝ) ∈ near 1 1 (1/4) :=
  mem_iUnion.mpr ⟨-1,by norm_num [Metric.mem_ball]⟩

end Arche.Lessons.Astra.ClaimsDevTopBuiltOrbitSpaceWhenOrbitsStayApart1.Gap
