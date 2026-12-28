import Arche.Lessons.Astra.ClaimsHelly1.Shared

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsHelly1.Gallery
noncomputable section

open Shared Set Filter Topology
variable {ι : Type*}

structure Wall where
  a : Plane
  b : Plane
  normal : Plane →ₗ[ℝ] ℝ
  level : ℝ
  onA : normal a = level
  onB : normal b = level

def Wall.side (w : Wall) := {x | w.level ≤ w.normal x}
def Wall.picture (w : Wall) := (1/2 : ℝ) • w.a + (1/2 : ℝ) • w.b

/-- A local description, allowing both convex and reflex corners.
A straight part of the boundary is the case i = j. -/
structure Room (ι : Type*) where
  area : Set Plane
  closed : IsClosed area
  wall : ι → Wall
  middle : ∀ i, ∀ᶠ x in 𝓝 (wall i).picture, x ∈ area ↔ x ∈ (wall i).side
  patch : ∀ x ∈ area, area ∈ 𝓝 x ∨ ∃ i j,
    (∀ᶠ y in 𝓝 x, y ∈ area ↔ y ∈ (wall i).side ∩ (wall j).side) ∨
    (∀ᶠ y in 𝓝 x, y ∈ area ↔ y ∈ (wall i).side ∪ (wall j).side)

def view (R : Room ι) (x z : Plane) := segment ℝ x z ⊆ R.area
def ray (x z : Plane) (t : ℝ) := (1-t) • x + t • z

lemma towards (R : Room ι) (i : ι) (z : Plane) (hz : view R (R.wall i).picture z) :
    z ∈ (R.wall i).side := by
  let w := R.wall i
  have hw : w.normal w.picture = w.level := by
    simp only [Wall.picture,map_add,map_smul,smul_eq_mul,w.onA,w.onB]
    ring
  have tend : Tendsto (ray w.picture z) (𝓝[>] 0) (𝓝 w.picture) := by
    have hc : Continuous (ray w.picture z) := by unfold ray; fun_prop
    simpa [ray] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have a : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have b : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num))
  obtain ⟨t,pos,lt,e⟩ := (a.and (b.and (tend.eventually (R.middle i)))).exists
  have le : w.level ≤ w.normal (ray w.picture z t) := e.mp (hz
    ⟨1-t,t,sub_nonneg.mpr (le_of_lt lt),pos.le,by ring,rfl⟩)
  simp only [ray,map_add,map_smul,smul_eq_mul,hw] at le
  change w.level ≤ w.normal z
  nlinarith


end
end Arche.Lessons.Astra.ClaimsHelly1.Gallery
