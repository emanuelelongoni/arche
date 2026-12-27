import Mathlib
open Filter Topology Set Complex MeasureTheory
open scoped Real ContDiff
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFractalsMeasureTwoCopies1.Decimals

open Metric
def D : Set ℝ := {x | x ∈ Ico (0:ℝ) 1 ∧ ∃ (m : ℕ) (k : ℤ), x * 10^m = k}
def piece (i : Fin 10) : Set ℝ := (fun x : ℝ => x + i.val) '' D

theorem certificate :
    (fun x : ℝ => 10*x) '' D = ⋃ i, piece i ∧
    Pairwise (fun i j => Disjoint (piece i) (piece j)) ∧ D.Countable ∧ dimH D = 0 := by
  have h : D.Countable := by
    apply (countable_range (fun p : ℕ × ℤ => (p.2:ℝ) / 10^p.1)).mono
    rintro x ⟨_,m,k,e⟩
    exact ⟨(m,k),(eq_div_iff (by positivity : (10:ℝ)^m ≠ 0)).mpr e |>.symm⟩
  refine ⟨?_,?_,h,h.dimH_zero⟩
  · ext y
    constructor
    · rintro ⟨x,⟨⟨hx,hx'⟩,m,k,e⟩,rfl⟩
      let i := ⌊10*x⌋₊
      have lo : (i:ℝ) ≤ 10*x := Nat.floor_le (by positivity)
      have hi : 10*x < (i:ℝ)+1 := Nat.lt_floor_add_one _
      have lt : i < 10 := by exact_mod_cast (show (i:ℝ) < 10 by linarith)
      apply mem_iUnion.mpr
      refine ⟨⟨i,lt⟩,10*x-i,⟨⟨sub_nonneg.mpr lo,by linarith⟩,m,10*k-i*10^m,?_⟩,sub_add_cancel _ _⟩
      push_cast
      rw [← e]
      ring
    · intro h
      obtain ⟨i,x,⟨⟨hx,hx'⟩,m,k,e⟩,rfl⟩ := mem_iUnion.mp h
      have lt : (i.val:ℝ) ≤ 9 := by exact_mod_cast (show i.val ≤ 9 by omega)
      refine ⟨(x+i.val)/10,⟨⟨by positivity,by linarith⟩,m+1,k+i.val*10^m,?_⟩,by ring⟩
      push_cast
      rw [← e,pow_succ]
      ring
  · intro i j ne
    apply disjoint_left.mpr
    rintro _ ⟨x,⟨⟨hx,hx'⟩,_⟩,rfl⟩ ⟨y,⟨⟨hy,hy'⟩,_⟩,e⟩
    apply ne
    apply Fin.ext
    by_contra diff
    rcases lt_or_gt_of_ne diff with a|a
    · have : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast a
      linarith
    · have : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast a
      linarith
end Arche.Lessons.Astra.ClaimsDevAnaFractalsMeasureTwoCopies1.Decimals
