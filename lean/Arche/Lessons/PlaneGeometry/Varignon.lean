import Mathlib

noncomputable section
namespace Arche.Lessons.PlaneGeometry.Varignon

abbrev P := ℝ × ℝ
def mid (x y : P) := (1/2 : ℝ) • (x+y)
def det (x y : P) := x.1*y.2-x.2*y.1
def area (a b c d : P) := det (c-a) (d-b) / 2

/-- geo.plane.varignon.proof -/
theorem varignon (a b c d : P) :
    let i := mid a b
    let j := mid b c
    let k := mid c d
    let l := mid d a
    j-i = (1/2 : ℝ) • (c-a) ∧ k-l = j-i ∧
    k-j = (1/2 : ℝ) • (d-b) ∧ l-i = k-j ∧
    area i j k l = area a b c d / 2 := by
  intro i j k l
  let p := c-a
  let q := d-b
  have e : j-i = (1/2 : ℝ) • p := by unfold j i mid p; module
  have f : k-l = j-i := by unfold k l j i mid; module
  have g : k-j = (1/2 : ℝ) • q := by unfold k j mid q; module
  have h : l-i = k-j := by unfold l i k j mid; module
  refine ⟨e,f,g,h,?_⟩
  have u : k-i = (1/2 : ℝ) • (p+q) := by
    rw [← sub_add_sub_cancel k j i,g,e]; module
  have v : l-j = (1/2 : ℝ) • (q-p) := by
    rw [← sub_sub_sub_cancel_right l j i,h,g,e]; module
  unfold area
  rw [u,v]
  change _ = det p q / 2 / 2
  simp [det]
  ring

end Arche.Lessons.PlaneGeometry.Varignon
