import Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Elements
import Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Identity
namespace Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Assembly
open Set
noncomputable section
open MeasureTheory Nodes
open Arche.Lessons.Astra.AnaPiecesComputation1.Shared
  Arche.Lessons.Astra.AnaPiecesComputation1.Geometry
  Arche.Lessons.Astra.AnaPiecesComputation1.Energy
  Arche.Lessons.GeoPlane.Shared
open scoped RealInnerProductSpace

open Elements
variable {m : ℕ} (B : Paper m)

lemma split {F : P → ℝ} (hf : IntegrableOn F square) (a : Grid.Field)
    (e : ∀ i j : Fin m,
      (∫ z in (B.mesh.cell (i,j,true)).T, F z) +
      (∫ z in (B.mesh.cell (i,j,false)).T, F z) = a i j) :
    (∫ z in square, F z) = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, a i j := by
  rw [split_integral B.mesh hf]
  simp only [Index, Fintype.sum_prod_type, Fintype.sum_bool, e]
  rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ Finset.range m, a i j)]
  exact Finset.sum_congr rfl fun i _ => Fin.sum_univ_eq_sum_range (a i) m

lemma integral (hm : 0 < m) {w : P → ℝ} (hw : V B.mesh w) :
    (∫ z in square, w z) = Grid.vol m (values m w) := by
  have : IsFiniteMeasure (volume.restrict square) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact B.mesh.b.measure_lt_top⟩
  obtain ⟨U,_,hu,_⟩ := conform B.mesh hw
  have hi : IntegrableOn w square := ((Lp.memLp U.1).integrable (by norm_num)).congr hu
  rw [← Sums.volume hm (w := values m w) (boundary hm B.mesh hw)]
  apply split B hi
  intro i j
  rw [single B i j true hw, single B i j false hw]
  simp only [Sums.load,middle, Bool.false_eq_true,ite_true,ite_false]
  ring

lemma solves (hm : 0 < m) {v : P → ℝ} (hv : V B.mesh v)
    (eq : Grid.Solves m (values m v)) : Gal B.mesh (fun _ => 1) v := by
  refine ⟨hv,?_⟩
  intro w hw
  obtain ⟨U,_,_,hu⟩ := conform B.mesh hv
  obtain ⟨W,_,_,hz⟩ := conform B.mesh hw
  have hi : IntegrableOn (fun z => inner ℝ (gradient v z) (gradient w z)) square := by
    apply (L2.integrable_inner (𝕜 := ℝ) U.2 W.2).congr
    filter_upwards [hu,hz] with z h k
    simp [h,k]
  simp only [one_mul]
  rw [integral B hm hw, ← Sums.weak hm eq (w := values m w) (boundary hm B.mesh hw)]
  apply split B hi
  intro i j
  rw [pair B i j true hv hw,pair B i j false hv hw]
  simp only [Sums.stiffness,Elements.dx,Elements.dy,Bool.false_eq_true,ite_true,ite_false]
  ring

theorem computed (hm : 0 < m) (hex : ∃ v, Grid.Solves m v)
    {r : ℝ} (hr : ∀ {v}, Grid.Solves m v → Grid.vol m v = r) :
    (∃ v, Gal B.mesh (fun _ => 1) v) ∧
      ∀ w, Gal B.mesh (fun _ => 1) w → (∫ z in square, w z) = r := by
  obtain ⟨v,hv⟩ := hex
  obtain ⟨f,hf,eq⟩ := make hm B.mesh B.nodes hv
  have gal := solves B hm hf eq
  exact ⟨⟨f,gal⟩, fun _ hw => (Identity.same B.mesh hw gal).trans
    ((integral B hm hf).trans (hr eq))⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Assembly
