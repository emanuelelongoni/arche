import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Winds

/-! Strips and the subdivision of each side at its corners. The parameter is x, y, -x, -y respectively, so it increases on counterclockwise traversal. -/

noncomputable section
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Shared

open Set Metric Filter Topology
open scoped ContDiff ComplexConjugate Classical
open Arche.Lessons.VectorFields.Rotation Arche.Lessons.VectorFields.RotationSum
open Winds
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000


structure Band extends Strip where
  gap : ∀ t ∈ Ioo a b, l t < u t
  lower : ∀ t ∈ Ioo a b, ContDiffAt ℝ ∞ l t
  upper : ∀ t ∈ Ioo a b, ContDiffAt ℝ ∞ u t

namespace Band
variable (s : Band)

def lo : Fin 4 → ℝ := ![s.a,s.l s.b,-s.b,-s.u s.a]
def hi : Fin 4 → ℝ := ![s.b,s.u s.b,-s.a,-s.l s.a]
def pt (j : Fin 4) (t : ℝ) : ℂ :=
  ![(⟨t,s.l t⟩ : ℂ),⟨s.b,t⟩,⟨-t,s.u (-t)⟩,⟨s.a,-t⟩] j

def param (j : Fin 4) (z : ℂ) : ℝ := ![z.re,z.im,-z.re,-z.im] j

lemma read (j : Fin 4) (t : ℝ) : param j (s.pt j t) = t := by
  fin_cases j <;> simp [param,pt]

lemma linear (j : Fin 4) : Differentiable ℝ (param j) := by
  fin_cases j
  · exact Complex.reCLM.differentiable
  · exact Complex.imCLM.differentiable
  · exact Complex.reCLM.differentiable.neg
  · exact Complex.imCLM.differentiable.neg

lemma left : s.a ∈ Icc s.a s.b := left_mem_Icc.mpr s.ab.le
lemma right : s.b ∈ Icc s.a s.b := right_mem_Icc.mpr s.ab.le

lemma order (j : Fin 4) : s.lo j ≤ s.hi j := by
  fin_cases j <;> simp [lo,hi,s.ab.le,(s.bounds _ s.left).2.1,(s.bounds _ s.right).2.1]

def rim := s.region \ s.inside

lemma along (j : Fin 4) : MapsTo (s.pt j) (Icc (s.lo j) (s.hi j)) s.rim := by
  intro t ht
  fin_cases j
  · have h : t ∈ Icc s.a s.b := ht
    exact ⟨⟨h,le_rfl,(s.bounds _ h).2.1⟩,fun e => lt_irrefl _ e.2.1⟩
  · exact ⟨⟨s.right,ht⟩,fun e => lt_irrefl _ e.1.2⟩
  · have h : -t ∈ Icc s.a s.b := ⟨le_neg.mp ht.2,neg_le.mp ht.1⟩
    exact ⟨⟨h,(s.bounds _ h).2.1,le_rfl⟩,fun e => lt_irrefl _ e.2.2⟩
  · exact ⟨⟨s.left,le_neg.mp ht.2,neg_le.mp ht.1⟩,fun e => lt_irrefl _ e.1.1⟩

lemma path (j : Fin 4) : ContinuousOn (s.pt j) (Icc (s.lo j) (s.hi j)) := by
  have mk {f g : ℝ → ℝ} {S : Set ℝ} (hf : ContinuousOn f S) (hg : ContinuousOn g S) :
      ContinuousOn (fun x => (⟨f x,g x⟩ : ℂ)) S := by
    simp_rw [Complex.mk_eq_add_mul_I]
    exact (Complex.continuous_ofReal.comp_continuousOn hf).add
      ((Complex.continuous_ofReal.comp_continuousOn hg).mul continuousOn_const)
  fin_cases j
  · exact mk continuousOn_id s.cl
  · exact mk continuousOn_const continuousOn_id
  · exact mk continuousOn_id.neg (s.cu.comp continuousOn_id.neg
      (fun _ ht => ⟨le_neg.mp ht.2,neg_le.mp ht.1⟩))
  · exact mk continuousOn_const continuousOn_id.neg

/-- A side of zero length has no pieces. In particular neither collapsed side
of a lens contributes an extra incidence. -/
structure Division (j : Fin 4) where
  n : ℕ
  cut : ℕ → ℝ
  start : cut 0 = s.lo j
  stop : cut n = s.hi j
  inc : ∀ i < n, cut i < cut (i+1)

namespace Division
variable {s : Band} {j : Fin 4} (D : s.Division j)

lemma mono : StrictMonoOn D.cut (Iic D.n) := by
  intro a ha b hb ab
  change b ≤ D.n at hb
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ab) with rfl|h
    · exact D.inc _ hb
    exact (ih h (Nat.le_of_succ_le hb)).trans (D.inc _ hb)

lemma sub (i : Fin D.n) : Icc (D.cut i) (D.cut (i.val+1)) ⊆ Icc (s.lo j) (s.hi j) := by
  rw [← D.start,← D.stop]
  exact Icc_subset_Icc (D.mono.monotoneOn (Nat.zero_le _) i.isLt.le (Nat.zero_le _))
    (D.mono.monotoneOn i.isLt (mem_Iic.mpr le_rfl) i.isLt)
end Division

abbrev Cuts := ∀ j, s.Division j
abbrev Occ (C : s.Cuts) := Σ j : Fin 4, Fin (C j).n

structure Segment where
  side : Fin 4
  a : ℝ
  b : ℝ
  ab : a < b
  sub : Icc a b ⊆ Icc (s.lo side) (s.hi side)

def part (C : s.Cuts) (i : s.Occ C) : s.Segment :=
  ⟨i.1,(C i.1).cut i.2,(C i.1).cut (i.2.val+1),(C i.1).inc _ i.2.isLt,(C i.1).sub i.2⟩

namespace Segment
variable {s : Band} (p : s.Segment)
def line := s.pt p.side
def dom := Icc p.a p.b
lemma on_rim : MapsTo p.line p.dom s.rim := fun _ h => s.along _ (p.sub h)
lemma cont : ContinuousOn p.line p.dom := (s.path _).mono p.sub
lemma read (t : ℝ) : param p.side (p.line t) = t := s.read _ t
lemma regular {t : ℝ} (h : t ∈ Ioo p.a p.b) : t ∈ Ioo (s.lo p.side) (s.hi p.side) :=
  ⟨(p.sub (left_mem_Icc.mpr p.ab.le)).1.trans_lt h.1,
    h.2.trans_le (p.sub (right_mem_Icc.mpr p.ab.le)).2⟩
end Segment

end Band

end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Shared
