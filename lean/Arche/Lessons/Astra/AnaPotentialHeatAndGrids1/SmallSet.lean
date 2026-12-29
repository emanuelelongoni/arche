import Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.Glue
import Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.Green
import Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.Means

namespace Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.SmallSet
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

open Arche.Lessons.Astra.AnaPotentialHeatAndGrids1 Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.Glue
variable {F : Set X}

/-- Boundedness only on the indicated domain. -/
def boundedOn (S : Set X) (u : X → ℝ) := ∃ L : ℝ, ∀ x ∈ S, |u x| ≤ L

theorem part_b (o : IsOpen U) (bd : Bornology.IsBounded U) (hK : IsCompact K)
    (s : K ⊆ U) (p : 0 < capacityOf K) :
    ∃ u, boundedOn (U \ K) u ∧ Harm (U \ K) u ∧
      ¬∃ h, Harm U h ∧ EqOn h u (U \ K) := by
  obtain ⟨ν,i,m,n,L,b⟩ := Bounded.exists_bounded hK p s bd
  refine ⟨potential ν,⟨L,fun x hx => ?_⟩,
    Ball.harmMono (Kernel.harm_potential hK n) (fun _ hx => hx.2),?_⟩
  · have q := b x hx.1
    rw [Extended.off hK n hx.2,EReal.coe_le_coe_iff,EReal.coe_le_coe_iff] at q
    exact abs_le.mpr q
  · rintro ⟨h,hh,eq⟩
    exact Green.obstruction hK o s n m hh eq

/-- Countable sets, in particular singletons, satisfy the capacity
hypothesis in part (a). -/
theorem countable (h : F.Countable) : small F := by
  intro K s c ne
  exact (capacity (car_comp c) (car_ne ne)).2.2.2.1 ((h.mono s).image C)

example (a : X) : small {a} := countable (countable_singleton _)
example (a : X) (p : 0 < r) : ¬small (closedBall a r) := by
  intro h
  have c := isCompact_closedBall a r
  exact (Thick.contains_disc c p Subset.rfl).ne'
    (h _ Subset.rfl c ⟨a,mem_closedBall_self p.le⟩)

/-- ana.potential.small-set.proof. For the relatively closed subset
F of U, part (a) asserts existence and uniqueness on U. Part (b) uses
the specified compact subset K itself in the nonextension conclusion.
The complex coordinates used to compute capacity come from a linear
isometry of the Euclidean plane. -/
theorem certificate (U F : Set X) (o : IsOpen U) (s : F ⊆ U) (rel : IsOpen (U \ F)) :
    ((∀ K ⊆ F, IsCompact K → K.Nonempty → capacityOf K = 0) →
      ∀ u, boundedOn (U \ F) u → Harm (U \ F) u →
        ∃ w, Harm U w ∧ EqOn w u (U \ F) ∧
          ∀ v, Harm U v → EqOn v u (U \ F) → EqOn v w U) ∧
    (Bornology.IsBounded U → ∀ K ⊆ F, IsCompact K → 0 < capacityOf K →
      ∃ u, boundedOn (U \ K) u ∧ Harm (U \ K) u ∧
        ¬∃ h, Harm U h ∧ EqOn h u (U \ K)) := by
  constructor
  · rintro z u ⟨D,b⟩ hu
    exact part_a o rel z hu b
  · exact fun bd _ k c p => part_b o bd c (k.trans s) p

end
end Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.SmallSet
