import Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1.TwoByTwo

namespace Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1.Multipliers
noncomputable section

open Set Function Filter Metric Real
open scoped Topology
open Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1 Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1.Shared
open Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1
open Complex (I)

open TwoByTwo

def growing (τ : ℝ) := τ/2 - √((τ/2)^2-1)
def shrinking (τ : ℝ) := τ/2 + √((τ/2)^2-1)

lemma roots {τ : ℝ} (h : τ < -2) :
    growing τ + shrinking τ = τ ∧ growing τ * shrinking τ = 1 ∧
    growing τ < -1 ∧ -1 < shrinking τ ∧ shrinking τ < 0 := by
  let d := (τ/2)^2-1
  have p : 0 < d := by
    unfold d
    nlinarith [mul_pos (show 0 < -2-τ by linarith) (show 0 < 2-τ by linarith)]
  have l := Real.sq_sqrt p.le
  have b := Real.sqrt_pos.mpr p
  have a : growing τ < -1 := by unfold growing; dsimp [d] at b;linarith
  have m : growing τ * shrinking τ = 1 := by
    unfold growing shrinking
    unfold d at l
    nlinarith
  refine ⟨by unfold growing shrinking;ring,m,a,?_,?_⟩
  · by_contra! e
    nlinarith [mul_le_mul_of_nonpos_left e (show growing τ ≤ 0 by linarith)]
  · by_contra! e
    linarith [mul_nonpos_of_nonpos_of_nonneg (show growing τ ≤ 0 by linarith) e]

lemma eigenvector {M : Mat} (d : det M = 1) {r s : ℝ} (sum : r+s = trace M)
    (prod : r*s=1) (ne : r ≠ s) : ∃ v : ℂ, v ≠ 0 ∧ M v = r • v := by
  have e : ∃ w, M w - s • w ≠ (0:ℂ) := by
    by_contra! g
    have h (w) := sub_eq_zero.mp (g w)
    have t : trace M = 2*s := by rw [trace,h,h];simp;ring
    exact ne (by linarith)
  obtain ⟨w,hw⟩ := e
  refine ⟨_,hw,?_⟩
  rw [map_sub,map_smul,characteristic,d,one_smul,← sum,add_smul,smul_sub,smul_smul,prod,one_smul]
  abel

theorem both_negative {M : Mat} (d : det M = 1) (h : trace M < -2) :
    let r := growing (trace M)
    let s := shrinking (trace M)
    r < -1 ∧ -1 < s ∧ s < 0 ∧
    (∃ v : ℂ, v ≠ 0 ∧ M v = r • v) ∧ (∃ w : ℂ, w ≠ 0 ∧ M w = s • w) := by
  obtain ⟨a,b,c,e,g⟩ := roots h
  exact ⟨c,e,g,eigenvector d a b (c.trans e).ne,
    eigenvector d ((add_comm _ _).trans a) ((mul_comm _ _).trans b) (c.trans e).ne'⟩

end
end Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1.Multipliers
