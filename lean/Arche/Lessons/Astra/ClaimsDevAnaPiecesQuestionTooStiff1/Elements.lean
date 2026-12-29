import Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Nodes
import Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Sums
import Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Area
namespace Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Elements
open Set
noncomputable section
open MeasureTheory Nodes
open Arche.Lessons.Astra.AnaPiecesComputation1.Shared
  Arche.Lessons.Astra.AnaPiecesComputation1.Geometry
  Arche.Lessons.Astra.AnaPiecesComputation1.Energy
  Arche.Lessons.GeoPlane.Shared
open scoped RealInnerProductSpace

abbrev Index (m : ℕ) := Fin m × Fin m × Bool

/-- A given conforming triangulation of the square, indexed by small
square and side of its ascending diagonal. Only geometric data. -/
structure Paper (m : ℕ) where
  h : ℝ
  σ : ℝ
  mesh : Arche.Lessons.Astra.AnaPiecesComputation1.Geometry.Mesh (Index m) square h σ
  nodes : ∀ i ≤ m, ∀ j ≤ m, ∃ k, node m i j ∈ (mesh.cell k).corners
  shape : ∀ i j b, (mesh.cell (i,j,b)).T =
    Area.region ((i.val:ℝ)/m) ((j.val:ℝ)/m) (1/(m:ℝ)) b

variable {m : ℕ} (B : Paper m) (i j : Fin m) (b : Bool)

def middle (v : Grid.Field) (i j : ℕ) (b : Bool) :=
  if b then v (i+1) j else v i (j+1)

def dx (v : Grid.Field) (i j : ℕ) (b : Bool) :=
  if b then v (i+1) j - v i j else v (i+1) (j+1) - v i (j+1)

def dy (v : Grid.Field) (i j : ℕ) (b : Bool) :=
  if b then v (i+1) (j+1) - v (i+1) j else v i (j+1) - v i j

lemma corners {w : P → ℝ} {c : ℝ} {v : P}
    (hw : EqOn w (line c v) (B.mesh.cell (i,j,b)).T) :
    values m w i j = c + v 0 * (i.val / (m:ℝ)) + v 1 * (j.val / (m:ℝ)) ∧
    dx (values m w) i j b = v 0 * (1/(m:ℝ)) ∧
    dy (values m w) i j b = v 1 * (1/(m:ℝ)) := by
  rw [B.shape] at hw
  have pos : 0 < (m:ℝ) := by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
  have hs : 0 < 1/(m:ℝ) := by positivity
  have get (a d : ℕ) (ha : a ≤ 1) (hd : d ≤ 1) (hab : if b then d ≤ a else a ≤ d) :
      values m w (i.val+a) (j.val+d) =
        c + v 0 * (i.val / (m:ℝ) + a / (m:ℝ)) + v 1 * (j.val / (m:ℝ) + d / (m:ℝ)) := by
    unfold values
    rw [hw]
    · simp [line, dot, node, add_div, add_assoc]
    · cases b <;> interval_cases a <;> interval_cases d <;>
        norm_num at hab <;> norm_num [Area.region,node,add_div] <;> linarith
  have p := get 0 0 (by decide) (by decide) (by simp)
  have r := get 1 1 (by decide) (by decide) (by simp)
  simp only [Nat.cast_zero,zero_div,add_zero] at p
  refine ⟨p,?_⟩
  cases b
  · have q := get 0 1 (by decide) (by decide) (by simp)
    simp only [Nat.add_zero] at q
    simp [dx,dy,p,r,q]
    constructor <;> ring
  · have q := get 1 0 (by decide) (by decide) (by simp)
    simp only [Nat.add_zero] at q
    simp [dx,dy,p,r,q]
    constructor <;> ring

lemma single {w : P → ℝ} (hw : V B.mesh w) :
    (∫ z in (B.mesh.cell (i,j,b)).T, w z) =
      (values m w i j + middle (values m w) i j b + values m w (i.val+1) (j.val+1)) /
        (6*(m:ℝ)^2) := by
  obtain ⟨c,v,hv⟩ := hw.2 (i,j,b)
  obtain ⟨p,q,r⟩ := corners B i j b hv
  have hm : 0 < (m:ℝ) := by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
  rw [setIntegral_congr_fun (B.mesh.cell (i,j,b)).closed.measurableSet hv, B.shape]
  simp only [line, dot, ← add_assoc]
  rw [Area.integrate _ _ _ (by positivity)]
  cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, middle, dx, dy] at q r ⊢
  · rw [sub_eq_iff_eq_add.mp r] at q ⊢
    rw [sub_eq_iff_eq_add.mp q, p]
    field_simp
    ring
  · rw [sub_eq_iff_eq_add.mp q] at r ⊢
    rw [sub_eq_iff_eq_add.mp r, p]
    field_simp
    ring

lemma pair {f w : P → ℝ} (hf : V B.mesh f) (hw : V B.mesh w) :
    (∫ z in (B.mesh.cell (i,j,b)).T, inner ℝ (gradient f z) (gradient w z)) =
      (dx (values m f) i j b * dx (values m w) i j b +
       dy (values m f) i j b * dy (values m w) i j b)/2 := by
  obtain ⟨c,v,hv⟩ := hf.2 (i,j,b)
  obtain ⟨d,u,hu⟩ := hw.2 (i,j,b)
  obtain ⟨_,q,r⟩ := corners B i j b hv
  obtain ⟨_,s,t⟩ := corners B i j b hu
  have hm : 0 < (m:ℝ) := by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
  have eq : (∫ z in (B.mesh.cell (i,j,b)).T, inner ℝ (gradient f z) (gradient w z)) =
      ∫ z in (B.mesh.cell (i,j,b)).T, inner ℝ v u + 0 * z 0 + 0 * z 1 := by
    rw [setIntegral_congr_set (B.mesh.cell (i,j,b)).ae,
      setIntegral_congr_set (f := fun z => inner ℝ v u + 0 * z 0 + 0 * z 1) (B.mesh.cell (i,j,b)).ae]
    apply setIntegral_congr_fun isOpen_interior.measurableSet
    intro z hz
    simp [grad_line B.mesh hv hz, grad_line B.mesh hu hz]
  rw [eq,B.shape,Area.integrate _ _ _ (by positivity),q,r,s,t,dot]
  ring

end
end Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Elements
