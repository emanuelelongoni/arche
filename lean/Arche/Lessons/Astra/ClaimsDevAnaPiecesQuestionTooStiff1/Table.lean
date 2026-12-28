import Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Energy
import Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Mesh
namespace Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Table
open Set
noncomputable section
open Energy Mesh Shared MeasureTheory
/-- Rounding a nonnegative x to the nearest multiple of 1/d, ties up. -/
def rounds (d : ℕ) (x r : ℝ) := r-1/(2*d:ℝ) ≤ x ∧ x < r+1/(2*d:ℝ)

lemma diff (x a : Energy.Field) (h : Integrable (fun z => x z*x z) μ)
    (k : Integrable (fun z => a z*a z) μ) (g : Integrable (fun z => x z*a z) μ) :
    ip (x-a) (x-a) = ip x x - 2*ip x a + ip a a := by
  unfold ip
  rw [← integral_const_mul, ← integral_sub h (g.const_mul _),
    ← integral_add (show Integrable (fun z => x z*x z - 2*(x z*a z)) μ from h.sub (g.const_mul 2)) k]
  apply integral_congr_ae
  filter_upwards with z
  simp only [Pi.sub_apply]
  ring

/-- The two weak equations tested on the finite-element solution,
whose gradient components are a,b. The load functional on the nodal
basis is the same one used on the right of the element equations. -/
structure Galerkin (m : ℕ) (v : Grid.Field) (x y a b : Energy.Field) : Prop where
  system : FEM m v
  aa : Integrable (fun z => a z*a z) μ
  bb : Integrable (fun z => b z*b z) μ
  xa : Integrable (fun z => x z*a z) μ
  yb : Integrable (fun z => y z*b z) μ
  exactTest : ip x a + ip y b = Mesh.volume m v
  discreteTest : ip a a + ip b b = Mesh.volume m v

def slopeError (x y a b : Energy.Field) := Real.sqrt (ip (x-a) (x-a) + ip (y-b) (y-b))

def Row (m : ℕ) (x y : Energy.Field) (r s : ℝ) :=
  ∀ v a b, Galerkin m v x y a b →
    rounds 100000 (Mesh.volume m v) r ∧ rounds 10000 (slopeError x y a b) s

lemma verify {u x y : Energy.Field} (h : Weak u x y) {m : ℕ} {r s c : ℝ}
    (computed : ∀ {v}, Grid.Solves m v → Grid.vol m v = c)
    (round : rounds 100000 c r)
    (low : (s-1/(2*10000:ℝ))^2 ≤ 35142/1000000 - c)
    (high : 35145/1000000 - c ≤ (s+1/(2*10000:ℝ))^2)
    (pos : 0 < s) : Row m x y r s := by
  intro v a b g
  have vol := (Mesh.integral m v).trans (computed ((assemble _ _).mp g.system))
  rw [vol]
  refine ⟨round,?_⟩
  have he : ip (x-a) (x-a) + ip (y-b) (y-b) = load u - c := by
    rw [diff _ _ h.xx g.aa g.xa,diff _ _ h.yy g.bb g.yb]
    linarith only [h.self,g.exactTest,g.discreteTest,vol]
  unfold slopeError rounds
  rw [he]
  obtain ⟨lo,hi⟩ := bounds h
  norm_num at low high ⊢
  constructor
  · apply sub_le_iff_le_add.mp
    apply Real.le_sqrt_of_sq_le
    linarith
  · exact (Real.sqrt_lt' (by positivity)).mpr (by linarith)

theorem certificate {u x y : Energy.Field} (h : Weak u x y) :
    rounds 100000 (load u) 0.03514 ∧
    Row 2 x y 0.01563 0.1397 ∧ Row 4 x y 0.02881 0.0796 ∧
    Row 8 x y 0.03342 0.0415 ∧ Row 16 x y 0.03470 0.0210 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · obtain ⟨l,r⟩ := bounds h
    norm_num [rounds]
    constructor <;> linarith
  · apply verify h Grid.two <;> norm_num [rounds]
  · apply verify h Grid.four <;> norm_num [rounds]
  · apply verify h Grid.eight <;> norm_num [rounds]
  · apply verify h Grid.sixteen <;> norm_num [rounds]
end
end Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Table
