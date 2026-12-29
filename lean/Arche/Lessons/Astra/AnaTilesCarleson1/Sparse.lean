import Arche.Lessons.Astra.AnaTilesCarleson1.Basic
import Arche.Lessons.Astra.AnaTilesCarleson1.Partition

namespace Arche.Lessons.Astra.AnaTilesCarleson1.Sparse
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.AnaTilesCarleson1.Shared
open scoped SchwartzMap FourierTransform ComplexConjugate
set_option maxHeartbeats 600000
open Arche.Lessons.Astra.AnaTilesCarleson1
open Arche.Lessons.Astra.AnaTilesCarleson1.Grid
open Arche.Lessons.Astra.AnaTilesCarleson1.Nested
open Arche.Lessons.Astra.AnaTilesCarleson1.Halves
open Arche.Lessons.Astra.AnaTilesCarleson1.Order Arche.Lessons.Astra.AnaTilesCarleson1.Partition
open Arche.Lessons.Astra.AnaTilesCarleson1.Decay Arche.Lessons.Astra.AnaTilesCarleson1.Basic


variable {s u v t : Tile} {T U : Finset Tile} {x y : ℝ} {I J : D}
variable {E : Set ℝ} {ξ : ℝ → ℝ} {a : Tile → ℂ} {m σ : ℝ} {φ : Wave}

theorem supertile (q : Tree T t) (p : J ∈ parts T) (hs : s ∈ T) (long : 2*J.len < s.I.len) :
    ∃ u ∈ T, ∃ v, Under u v ∧ v.I.len = 4*J.len ∧
      (∀ x ∈ J.box, slow v.I x ≤ 4) ∧
      (∀ r ∈ T, 2*J.len < r.I.len → r.ω.box ⊆ v.ω.box) := by
  obtain ⟨u,hu,le,d⟩ := near_parent p (center J)
  let K := J.parent.parent
  let I := D.atLevel K.k u.I.mid
  let ω := D.atLevel (-K.k) t.ω.lo
  have b : I.len = 4*J.len := by
    change J.parent.parent.len = _
    rw [parent_len,parent_len];ring
  have c : I.len * ω.len = 1 := by
    change (2:ℝ)^K.k * (2:ℝ)^(-K.k) = 1
    rw [zpow_neg,mul_inv_cancel₀ (by positivity)]
  let v : Tile := ⟨I,ω,c⟩
  have small : u.I.box ⊆ v.I.box := nest (le.trans_eq b.symm) (center _) (level _ _)
  have f : t.ω.box ⊆ v.ω.box :=
    nest (rev.mpr (b.le.trans ((four long).trans (len_le (q s hs).1)))) (left _) (level _ _)
  have e := (q u hu).2 (left _)
  refine ⟨u,hu,v,⟨small,nest (rev.mpr (len_le small)) (f (left _)) e⟩,b,?_,?_⟩
  · intro x hx
    have m := near (small (center _))
    change v.I.len = _ at b
    rw [slow,b,add_comm]
    have w : |x-v.I.mid| ≤ 12*J.len := by
      linarith [near hx,abs_sub_le x J.mid u.I.mid,abs_sub_le x u.I.mid v.I.mid,pos J]
    have z := (div_le_iff₀ (by linarith [pos J] : 0 < 4*J.len)).mpr
      (show |x-v.I.mid| ≤ 3*(4*J.len) by linarith)
    linarith
  · intro r hr hr'
    exact nest (rev.mpr (b.le.trans (four hr'))) ((q r hr).2 (left _)) (f (left _))

def M : ℝ := 4 * 4^10
theorem Mpos : 0 < M := by unfold M;positivity

theorem cost (b : I.len = 4*J.len) (d : slow I x ≤ 4) :
    1 ≤ M * J.len * weight I x := by
  have c := pos J
  have w := slow_pos I x
  rw [weight,b]
  unfold M
  field_simp
  have := pow_le_pow_left₀ w.le d 10
  nlinarith
end
end Arche.Lessons.Astra.AnaTilesCarleson1.Sparse

