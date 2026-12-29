import Arche.Lessons.Astra.AnaPiecesComputation3.Weak
import Arche.Lessons.Astra.ClaimsDevAnaPiecesMeshPaperLantern1.Discrete
import Arche.Lessons.Astra.AnaPiecesComputation4.Local

namespace Arche.Lessons.Astra.ClaimsDevAnaPiecesMeshPaperLantern1.Conforming

open Arche.Lessons.Astra.AnaPiecesComputation3.Shared
open Arche.Lessons.Astra.AnaPiecesComputation3.Weak
open MeasureTheory Finset
noncomputable section

abbrev Nodes := ℕ → ℕ → ℝ

def Boundary (m : ℕ) (z : Nodes) :=
  ∀ i ≤ m, z i 0 = 0 ∧ z i m = 0 ∧ z 0 i = 0 ∧ z m i = 0

def row (z : Nodes) (i j : ℕ) :=
  4*z i j - z (i-1) j - z (i+1) j - z i (j-1) - z i (j+1)

open Arche.Lessons.Astra.AnaPiecesComputation4

/-- Integrate a test hat on its six incident triangles. The first argument
of each affine triple is at the right angle. For the northeast and southwest
squares the diagonal contains the test vertex, so both faces contribute. -/
def patch (G : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (v : Nodes) (i j : ℕ) :=
  G (v (i+1) j) (v i j) (v (i+1) (j+1)) 0 1 0 +
  G (v i (j+1)) (v i j) (v (i+1) (j+1)) 0 1 0 +
  G (v (i-1) j) (v (i-1) (j-1)) (v i j) 0 0 1 +
  G (v i (j-1)) (v (i-1) (j-1)) (v i j) 0 0 1 +
  G (v i j) (v (i-1) j) (v i (j+1)) 1 0 0 +
  G (v i j) (v i (j-1)) (v (i+1) j) 1 0 0

def source (h : ℝ) := fun (_ _ _ a b c : ℝ) => Local.tri h (Local.aff h a b c)

lemma force {m : ℕ} (hm : 0 < m) (i j : ℕ) :
    patch (source (1/m)) 0 i j = 1/(m:ℝ)^2 := by
  have h : (0:ℝ) < 1/m := by positivity
  simp only [patch, source, fun a b c => Local.load _ a b c h]
  ring

lemma stiffnessRow {m : ℕ} (hm : 0 < m) (w : Nodes) (i j : ℕ) :
    patch (Local.stiff (1/m)) w i j = row w i j := by
  have h : (0:ℝ) < 1/m := by positivity
  simp only [patch, row, fun a b c d e f => Local.pair _ a b c d e f h]
  ring

/-- Conforming realization of the ascending-diagonal elements in nodal coordinates.
The two forms specify the mesh by its local assembly data (ana.pieces.eg-squares):
each interior hat has six incident half-squares, stiffness 4 against itself,
-1 against its four axial neighbours and 0 against the other hats. -/
structure Mesh (m : ℕ) where
  value : Nodes → F
  dx : Nodes → F
  dy : Nodes → F
  conforms : ∀ z, Boundary m z → Hzero (value z) (dx z) (dy z)
  mass : ∀ z, Boundary m z → vol (value z) =
    ∑ i ∈ Ico 1 m, ∑ j ∈ Ico 1 m, z i j * patch (source (1/m)) 0 i j
  stiffness : ∀ z w, Boundary m z → Boundary m w →
    pair (dx z) (dx w) + pair (dy z) (dy w) =
    ∑ i ∈ Ico 1 m, ∑ j ∈ Ico 1 m, z i j * patch (Local.stiff (1/m)) w i j

variable {m : ℕ} (V : Mesh m)

def Galerkin (z : Nodes) :=
  Boundary m z ∧ ∀ w, Boundary m w →
    pair (V.dx w) (V.dx z) + pair (V.dy w) (V.dy z) = vol (V.value w)

lemma sym (x y : F) : pair x y = pair y x := by
  unfold pair
  simp only [mul_comm]

lemma same {z w : Nodes} (hz : Galerkin V z) (hw : Galerkin V w) :
    vol (V.value z) = vol (V.value w) := by
  rw [← hw.2 z hz.1, ← hz.2 w hw.1, sym (V.dx z), sym (V.dy z)]

lemma diff (x y : F) (hx : L x) (hy : L y) :
    pair (x-y) (x-y) = pair x x + pair y y - 2 * pair y x := by
  rw [pair,pair,pair,pair,← integral_add (mulInt hx hx) (mulInt hy hy),
    ← integral_const_mul, ← integral_sub
      (show Integrable (fun p => U x p * U x p + U y p * U y p) μ from (mulInt hx hx).add (mulInt hy hy))
      ((mulInt hy hx).const_mul _)]
  apply integral_congr_ae
  filter_upwards with p
  simp only [U, Function.uncurry,Pi.sub_apply]
  ring

lemma pythagoras {u gx gy : F} (h : Solution u gx gy) {z : Nodes} (hz : Galerkin V z) :
    energy (gx - V.dx z) (gy - V.dy z) = energy gx gy - vol (V.value z) := by
  have hv := V.conforms z hz.1
  rw [energy, diff _ _ h.1.2.1 hv.2.1, diff _ _ h.1.2.2.1 hv.2.2.1, energy]
  linarith only [hz.2 z hz.1, h.2 _ _ _ hv]

lemma solve (hm : 0 < m) {q : ℝ} (hq : Discrete.Exact m q) :
    ∃ w, Galerkin V w ∧ vol (V.value w) = q := by
  obtain ⟨z,D,hd,hb,he,rfl⟩ := hq
  let w : Nodes := fun i j => z i j / ((D:ℝ)*m^2)
  have bw : Boundary m w := by
    intro i hi
    obtain ⟨a,b,c,d⟩ := hb i hi
    simp [w,a,b,c,d]
  refine ⟨w, ⟨bw,?_⟩,?_⟩
  · intro v bv
    rw [V.stiffness v w bv bw,V.mass v bv]
    simp only [force hm, stiffnessRow hm]
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    obtain ⟨il,iu⟩ := mem_Ico.mp hi
    obtain ⟨jl,ju⟩ := mem_Ico.mp hj
    have e := congrArg (Int.cast : ℤ → ℝ) (he i il iu j jl ju)
    push_cast at e
    congr 1
    unfold row w
    field_simp
    exact e
  · rw [V.mass w bw]
    simp only [force hm]
    push_cast
    simp only [sum_div]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold w
    field_simp

/-- The error is the actual L² norm of the difference of the weak gradients.
Include existence in every conforming realization as well as the universal bound. -/
def Entry (gx gy : F) (n : ℕ) (r tol : ℝ) :=
  ∀ W : Mesh n, (∃ z, Galerkin W z) ∧ ∀ z, Galerkin W z →
    |Real.sqrt (energy (gx - W.dx z) (gy - W.dy z)) - r| < tol

lemma entry {u gx gy : F} (h : Solution u gx gy)
    (lo : 0.0351423 < energy gx gy) (hi : energy gx gy < 0.03514432)
    {q r tol : ℝ} (hm : 0 < m) (hq : Discrete.Exact m q)
    (hr : 0 < r - tol) (ht : 0 < r + tol)
    (l : (r-tol)^2 + q ≤ 0.0351423) (b : 0.03514432 ≤ (r+tol)^2 + q) :
    Entry gx gy m r tol := by
  intro W
  obtain ⟨w,hw,e⟩ := solve W hm hq
  refine ⟨⟨w,hw⟩,fun z hz => ?_⟩
  rw [pythagoras W h hz, same W hz hw, e]
  have s := (Real.lt_sqrt hr.le).2 (show (r-tol)^2 < energy gx gy - q by linarith)
  have t := (Real.sqrt_lt' ht).2 (show energy gx gy - q < (r+tol)^2 by linarith)
  exact abs_lt.mpr ⟨by linarith,by linarith⟩
end

end Arche.Lessons.Astra.ClaimsDevAnaPiecesMeshPaperLantern1.Conforming
