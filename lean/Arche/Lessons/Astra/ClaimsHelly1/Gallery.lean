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

lemma along (w : Wall) (x z : Plane) (hz : z ∈ w.side) {t u : ℝ} (ht : t < 1)
    (hu : t < u) (hu' : u < 1) (h : ray x z t ∈ w.side) : ray x z u ∈ w.side := by
  simp only [Wall.side,mem_ofPred_eq,ray,map_add,map_smul,smul_eq_mul] at hz h ⊢
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ht)
  linear_combination (1-u)*h + (u-t)*hz

lemma kernel (R : Room ι) (z : Plane) (hz : ∀ i, z ∈ (R.wall i).side)
    (x : Plane) (hx : x ∈ R.area) : view R x z := by
  have hc : Continuous (ray x z) := by unfold ray; fun_prop
  have cls := (R.closed.preimage hc).inter (isClosed_Icc (a := (0:ℝ)) (b := 1))
  rw [view,segment_eq_image]
  apply image_subset_iff.mpr
  apply cls.Icc_subset_of_forall_mem_nhdsWithin
  · simpa [ray] using hx
  rintro t ⟨h,_,ht⟩
  have cont := (hc.tendsto t).mono_left (nhdsWithin_le_nhds (s := Ioi t))
  have a : ∀ᶠ u in 𝓝[>] t, t < u := self_mem_nhdsWithin
  have b : ∀ᶠ u in 𝓝[>] t, u < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)
  rcases R.patch _ h with hi | ⟨i,j,e|e⟩
  · exact cont hi
  · obtain ⟨hi,hj⟩ := e.self_of_nhds.mp h
    filter_upwards [a,b,cont.eventually e] with u hu hu' he
    exact he.mpr ⟨along _ _ _ (hz i) ht hu hu' hi,along _ _ _ (hz j) ht hu hu' hj⟩
  · have hh := e.self_of_nhds.mp h
    filter_upwards [a,b,cont.eventually e] with u hu hu' he
    exact he.mpr (hh.imp (along _ _ _ (hz i) ht hu hu') (along _ _ _ (hz j) ht hu hu'))

theorem certificate [Fintype ι] (R : Room ι) (size : 3 ≤ Fintype.card ι)
    (h : ∀ t : Finset ι, t.card = 3 → ∃ z ∈ R.area, ∀ i ∈ t, view R (R.wall i).picture z) :
    ∃ z ∈ R.area, ∀ x ∈ R.area, view R x z := by
  obtain ⟨z,hz⟩ := meet (d := 3) Finset.univ (fun i => (R.wall i).side)
    (by simp [Plane]) (by simpa) (fun i _ => convex_halfSpace_ge (R.wall i).normal.isLinear _) (by
      intro t _ card
      obtain ⟨z,_,v⟩ := h t card
      exact ⟨z,fun i hi => towards R i z (v i hi)⟩)
  have see := kernel R z (fun i => hz i (Finset.mem_univ _))
  obtain ⟨t,_,ht⟩ := Finset.exists_subset_card_eq
    (show 3 ≤ (Finset.univ : Finset ι).card by simpa)
  obtain ⟨x,hx,_⟩ := h t ht
  exact ⟨z,see x hx (right_mem_segment ℝ x z),see⟩

end
end Arche.Lessons.Astra.ClaimsHelly1.Gallery
