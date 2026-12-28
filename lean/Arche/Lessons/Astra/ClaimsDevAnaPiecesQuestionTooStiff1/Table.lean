import Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Mesh
import Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Polynomial
import Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Parts
import Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Transport
namespace Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Table
open Set
noncomputable section
open MeasureTheory Nodes
open Arche.Lessons.Astra.AnaPiecesComputation1.Shared
  Arche.Lessons.Astra.AnaPiecesComputation1.Geometry
  Arche.Lessons.Astra.AnaPiecesComputation1.Energy
  Arche.Lessons.GeoPlane.Shared
open scoped RealInnerProductSpace

open Elements

/-- Rounding to the nearest multiple of 1/d, ties upwards. -/
def rounds (d : ℕ) (x r : ℝ) := r-1/(2*d:ℝ) ≤ x ∧ x < r+1/(2*d:ℝ)

def Row (m : ℕ) (g : P → P) (r s : ℝ) :=
  ∀ B : Paper m, (∃ v, Gal B.mesh (fun _ => 1) v) ∧
    ∀ v, Gal B.mesh (fun _ => 1) v →
      rounds 100000 (∫ z in square, v z) r ∧
      rounds 10000 (Real.sqrt (∫ z in square, ‖g z - gradient v z‖^2)) s

theorem bounds {u : P → ℝ} {g : P → P} (hu : Rep square u g) (he : Weak square (fun _ => 1) g) :
    35142/1000000 ≤ (∫ z in square, u z) ∧ (∫ z in square, u z) < 35145/1000000 := by
  have o : IsOpen square :=
    (isOpen_Ioo.preimage (show Continuous (fun x : P => x 0) by fun_prop)).inter
      (isOpen_Ioo.preimage (show Continuous (fun x : P => x 1) by fun_prop))
  have b : Bornology.IsBounded square := by
    apply (Metric.isBounded_closedBall (x := (0:P)) (r := 2)).subset
    rintro x ⟨⟨a,b⟩,⟨c,d⟩⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    nlinarith [norm2 x]
  apply Transport.bounds b hu he (fun p => (Polynomial.smooth p).continuous)
  · intro p
    simpa [Polynomial.grad,Transport.evalP,Polynomial.funP] using
      Parts.parts hu o b _ (Polynomial.smooth p) 0
  · intro p
    simpa [Polynomial.grad,Transport.evalP,Polynomial.funP] using
      Parts.parts hu o b _ (Polynomial.smooth p) 1
  · intro p hp
    have eq : gradient (Polynomial.funP p) =
        fun z => !₂[Polynomial.funP (Shared.dx p) z,Polynomial.funP (Shared.dy p) z] :=
      funext (Polynomial.grad p)
    exact eq ▸ Polynomial.rep o b p hp

lemma verify {u : P → ℝ} {g : P → P} (hu : Rep square u g)
    (he : Weak square (fun _ => 1) g) {m : ℕ} {r s c : ℝ}
    (hm : 0 < m) (hex : ∃ v, Grid.Solves m v)
    (computed : ∀ {v}, Grid.Solves m v → Grid.vol m v = c)
    (round : rounds 100000 c r)
    (low : (s-1/(2*10000:ℝ))^2 ≤ 35142/1000000 - c)
    (high : 35145/1000000 - c ≤ (s+1/(2*10000:ℝ))^2)
    (pos : 0 < s) : Row m g r s := by
  intro B
  obtain ⟨ex,eq⟩ := Mesh.row B hm hu he hex computed
  refine ⟨ex,?_⟩
  intro v hv
  rw [(eq v hv).1,(eq v hv).2]
  refine ⟨round,?_⟩
  obtain ⟨lo,hi⟩ := bounds hu he
  norm_num [rounds] at low high ⊢
  constructor
  · apply sub_le_iff_le_add.mp
    apply Real.le_sqrt_of_sq_le
    linarith
  · exact (Real.sqrt_lt' (by positivity)).mpr (by linarith)

theorem certificate {u : P → ℝ} {g : P → P}
    (hu : Rep square u g) (he : Weak square (fun _ => 1) g) :
    rounds 100000 (∫ z in square, u z) 0.03514 ∧
    Row 2 g 0.01563 0.1397 ∧ Row 4 g 0.02881 0.0796 ∧
    Row 8 g 0.03342 0.0415 ∧ Row 16 g 0.03470 0.0210 := by
  obtain ⟨a,b,c,d⟩ := Grid.existence
  refine ⟨?_,?_,?_,?_,?_⟩
  · obtain ⟨l,r⟩ := bounds hu he
    norm_num [rounds]
    constructor <;> linarith
  · apply verify hu he (by decide) a Grid.two <;> norm_num [rounds]
  · apply verify hu he (by decide) b Grid.four <;> norm_num [rounds]
  · apply verify hu he (by decide) c Grid.eight <;> norm_num [rounds]
  · apply verify hu he (by decide) d Grid.sixteen <;> norm_num [rounds]

end
end Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Table
