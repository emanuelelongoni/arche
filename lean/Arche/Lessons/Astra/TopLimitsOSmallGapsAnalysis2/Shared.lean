import Mathlib

namespace Arche.Lessons.Astra.TopLimitsOSmallGapsAnalysis2.Shared
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open scoped Classical
variable {a b c d m M x y z u v t : ℝ} {D E H : Finset ℝ} {f g : ℝ → ℝ}

/-- Consecutive members of a finite ordered set, in increasing order. -/
structure Next (D : Finset ℝ) (x y : ℝ) : Prop where
  left : x ∈ D
  right : y ∈ D
  lt : x < y
  gap : ∀ z ∈ D, x < z → z < y → False

def Adj (D : Finset ℝ) (x y : ℝ) := Next D x y ∨ Next D y x

lemma Next.unique (h : Next D x y) (k : Next D x z) : y = z :=
  le_antisymm (le_of_not_gt (h.gap z k.right k.lt)) (le_of_not_gt (k.gap y h.right h.lt))

lemma Next.unique' (h : Next D y x) (k : Next D z x) : y = z :=
  le_antisymm (le_of_not_gt fun e => k.gap y h.left e h.lt)
    (le_of_not_gt fun e => h.gap z k.left e k.lt)

lemma Adj.symm (h : Adj D x y) : Adj D y x := Or.symm h
lemma Adj.ne (h : Adj D x y) : x ≠ y := h.elim (fun h => h.lt.ne) (fun h => h.lt.ne')
lemma Adj.inc (h : Adj D x y) (e : x < y) : Next D x y :=
  h.resolve_right fun k => e.not_ge k.lt.le

/-- A finite subdivision is specified by its set of cut points. -/
structure Mesh (a b : ℝ) (D : Finset ℝ) : Prop where
  lo : a ∈ D
  hi : b ∈ D
  inside : ∀ x ∈ D, x ∈ Icc a b

/-- An affine restriction with nonzero slope. -/
def Straight (f : ℝ → ℝ) (x y : ℝ) :=
  ∃ A B : ℝ, A ≠ 0 ∧ ∀ z ∈ Icc x y, f z = A*z+B

/-- The input hypothesis, with no heights prescribed in advance. -/
def Broken (a b : ℝ) (f : ℝ → ℝ) :=
  ∃ D : Finset ℝ, Mesh a b D ∧ ∀ x y, Next D x y → Straight f x y

structure Refined (a b : ℝ) (f : ℝ → ℝ) (D H : Finset ℝ) : Prop where
  mesh : Mesh a b D
  straight : ∀ x y, Next D x y → Straight f x y
  consecutive : ∀ x y, Next D x y → Adj H (f x) (f y)

lemma Refined.adj (h : Refined a b f D H) (e : Adj D x y) : Adj H (f x) (f y) :=
  e.elim (h.consecutive x y) fun k => (h.consecutive _ _ k).symm

lemma Straight.inj (h : Straight f x y) : Set.InjOn f (Icc x y) := by
  obtain ⟨A,B,n,r⟩ := h
  intro u hu v hv e
  rw [r u hu, r v hv] at e
  exact mul_left_cancel₀ n (add_right_cancel e)

lemma Straight.mono (h : Straight f x y) (hxu : x ≤ u) (hvy : v ≤ y) :
    Straight f u v := by
  obtain ⟨A,B,n,r⟩ := h
  exact ⟨A,B,n, fun z hz => r _ (Icc_subset_Icc hxu hvy hz)⟩

lemma Straight.strict (h : Straight f x y) :
    StrictMonoOn f (Icc x y) ∨ StrictAntiOn f (Icc x y) := by
  obtain ⟨A,B,n,r⟩ := h
  rcases n.lt_or_gt with lt|gt
  · right
    intro u hu v hv e
    rw [r u hu, r v hv]
    exact add_lt_add_left (mul_lt_mul_of_neg_left e lt) _
  · left
    intro u hu v hv e
    rw [r u hu, r v hv]
    exact add_lt_add_left (mul_lt_mul_of_pos_left e gt) _

def line (x y t : ℝ) := (1-t)*x + t*y

lemma line_mem (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (ht : t ∈ Icc (0:ℝ) 1) :
    line x y t ∈ Icc a b := by
  simpa only [smul_eq_mul, line] using convex_Icc a b hx hy (sub_nonneg.mpr ht.2) ht.1
    (sub_add_cancel 1 t)

lemma Straight.line_eq (h : Straight f x y) (hu : u ∈ Icc x y) (hv : v ∈ Icc x y)
    (ht : t ∈ Icc (0:ℝ) 1) : f (line u v t) = line (f u) (f v) t := by
  obtain ⟨A,B,_,r⟩ := h
  rw [r _ (line_mem hu hv ht), r _ hu, r _ hv]
  unfold line
  ring

lemma Refined.line_eq (h : Refined a b f D H) (e : Adj D x y) (ht : t ∈ Icc (0:ℝ) 1) :
    f (line x y t) = line (f x) (f y) t := by
  rcases e with k|k
  · exact (h.straight _ _ k).line_eq (left_mem_Icc.mpr k.lt.le) (right_mem_Icc.mpr k.lt.le) ht
  · exact (h.straight _ _ k).line_eq (right_mem_Icc.mpr k.lt.le) (left_mem_Icc.mpr k.lt.le) ht
end
end Arche.Lessons.Astra.TopLimitsOSmallGapsAnalysis2.Shared
