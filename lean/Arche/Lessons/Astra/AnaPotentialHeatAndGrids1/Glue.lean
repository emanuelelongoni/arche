import Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.Compare
import Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.Radii

namespace Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.Glue
noncomputable section

open Set Metric MeasureTheory Filter
open Arche.Lessons.Potential
open Arche.Lessons.Potential.Energy hiding ker
open Arche.Lessons.Potential.Capacity
open scoped Classical Topology ENNReal
open Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.Shared
open Arche.Lessons.Pde.MeanValue
open Arche.Lessons.Potential.Subharmonic
variable {K A U : Set X} {μ ν : Measure ℂ} {M N r R : ℝ} {a x : X}

open Arche.Lessons.Astra.AnaPotentialHeatAndGrids1 Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.Compare
variable {F W : Set X} {u w : X → ℝ} {D : ℝ}

def small (F : Set X) := ∀ K ⊆ F, IsCompact K → K.Nonempty → capacityOf K = 0

lemma dense_part (h : small F) (o : IsOpen W) : W ⊆ closure (W \ F) := by
  intro x hx
  by_contra e
  obtain ⟨r,p,s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (o.mem_nhds hx) (isClosed_closure.isOpen_compl.mem_nhds e))
  have sub : closedBall x r ⊆ F := by
    intro y hy
    by_contra n
    exact (s hy).2 (subset_closure ⟨(s hy).1,n⟩)
  have c := isCompact_closedBall x r
  exact (Thick.contains_disc c p Subset.rfl).ne'
    (h _ sub c ⟨_,mem_closedBall_self p.le⟩)

lemma agree (h : small F) (o : IsOpen W) (hu : Harm W u) (hw : Harm W w)
    (e : EqOn u w (W \ F)) : EqOn u w W :=
  e.of_subset_closure (harm_cont hu) (harm_cont hw) sdiff_subset (dense_part h o)

lemma cap_inter (op : IsOpen (U \ F)) (sub : closedBall a r ⊆ U) :
    IsCompact (closedBall a r ∩ F) := by
  have e : closedBall a r ∩ F = closedBall a r \ (U \ F) := by grind
  rw [e]
  exact (isCompact_closedBall _ _).diff op

lemma local_solution (o : IsOpen U) (op : IsOpen (U \ F)) (h : small F)
    (hu : Harm (U \ F) u) (b : ∀ y ∈ U \ F, |u y| ≤ D) (a : X) (ha : a ∈ U) :
    ∃ (W : Set X) (w : X → ℝ), IsOpen W ∧ a ∈ W ∧ W ⊆ U ∧ Harm W w ∧ EqOn w u (W \ F) := by
  by_cases f : a ∈ F
  · obtain ⟨R,p,s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds ha)
    have ck := cap_inter op s
    have m : a ∈ closedBall a R ∩ F := ⟨mem_closedBall_self p.le,f⟩
    obtain ⟨r,hr,l,miss⟩ := Radii.circle ck m (h _ inter_subset_right ck ⟨a,m⟩) p
    have sub := closedBall_subset_closedBall (x := a) l.le
    let K := closedBall a r ∩ F
    have hk : IsCompact K := cap_inter op (sub.trans s)
    have ne : K.Nonempty := ⟨a,mem_closedBall_self hr.le,f⟩
    have inside : K ⊆ ball a r := by
      intro y hy
      exact mem_ball.mpr (lt_of_le_of_ne (mem_closedBall.mp hy.1) fun e =>
        miss y (mem_sphere.mpr e) ⟨sub hy.1,hy.2⟩)
    have cut : closedBall a r \ K ⊆ U \ F :=
      fun y hy => ⟨s (sub hy.1),fun f => hy.2 ⟨hy.1,f⟩⟩
    have cut' : ball a r \ K ⊆ U \ F :=
      fun y hy => cut ⟨ball_subset_closedBall hy.1,hy.2⟩
    obtain ⟨w,hw,eq⟩ := one_disc hk ne (h K inter_subset_right hk ne) inside hr
      (Ball.harmMono hu cut') ((harm_cont hu).mono cut) (fun y hy => b _ (cut hy))
    exact ⟨ball a r,w,isOpen_ball,mem_ball_self hr,ball_subset_closedBall.trans (sub.trans s),
      hw,fun _ hy => eq ⟨hy.1,fun k => hy.2 k.2⟩⟩
  exact ⟨_,u,op,⟨ha,f⟩,sdiff_subset,hu,fun _ _ => rfl⟩

/-- Step 5. Glue solutions using uniqueness on every open overlap.
Uniqueness for functions on U is equality on U. -/
theorem part_a (o : IsOpen U) (op : IsOpen (U \ F)) (h : small F)
    (hu : Harm (U \ F) u) (b : ∀ y ∈ U \ F, |u y| ≤ D) :
    ∃ w, Harm U w ∧ EqOn w u (U \ F) ∧
      ∀ v, Harm U v → EqOn v u (U \ F) → EqOn v w U := by
  choose W g ow mem sub hw eq using fun a : U => local_solution o op h hu b a.val a.2
  let w := fun x => if e : x ∈ U then g ⟨x,e⟩ x else 0
  have yes (a : U) : EqOn w (g a) (W a) := by
    intro y hy
    have e := sub a hy
    let t : U := ⟨y,e⟩
    have e' : EqOn (g t) (g a) ((W t ∩ W a) \ F) :=
      fun _ hz => (eq t ⟨hz.1.1,hz.2⟩).trans (eq a ⟨hz.1.2,hz.2⟩).symm
    rw [show w y = g t y by simp [w,e,t]]
    exact agree h ((ow t).inter (ow a)) (Ball.harmMono (hw t) inter_subset_left)
      (Ball.harmMono (hw a) inter_subset_right) e' ⟨mem t,hy⟩
  have H : Harm U w := fun x hx =>
    Ball.harmCongr (ow ⟨x,hx⟩) (hw ⟨x,hx⟩) (yes ⟨x,hx⟩) x (mem ⟨x,hx⟩)
  have E : EqOn w u (U \ F) := fun x hx =>
    (yes ⟨x,hx.1⟩ (mem ⟨x,hx.1⟩)).trans (eq ⟨x,hx.1⟩ ⟨mem ⟨x,hx.1⟩,hx.2⟩)
  exact ⟨w,H,E,fun _ hv ev => agree h o hv H (ev.trans E.symm)⟩

end
end Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.Glue
