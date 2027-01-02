import Arche.Lessons.Astra.ClaimsHomology1.Shared

namespace Arche.Lessons.Astra.ClaimsHomology1.FlatCycle

open Arche.Lessons.Singular
open Chains Pairs Subdivision Arche.Lessons.Singular.Small
open Arche.Lessons.Astra.ClaimsHomology1.Shared

noncomputable section
variable {R : Type} [CommRing R]

private lemma fillConvex {V : Set Space3} (hv : Convex ℝ V) (x : V)
    {z : Chain R Space3 2} (hz : z ∈ region R V 2) (hc : bd R Space3 1 z = 0) :
    Fills V z := by
  obtain ⟨c, _, e⟩ := val_onto 2 z hz
  change Chain R V 2 at c
  change psh R (Chains.val V) 2 c = z at e
  have h : bd R V 1 c = 0 := by
    have inj : Function.Injective (psh R (Chains.val V) 1) := val_inj _ _
    apply inj
    rw [← psh_bd, e, hc, map_zero]
  have zero : Subsingleton (HRed R V 2) :=
    Excision.zero_of_convex hv x (Homeomorph.refl _) 2
  have cycle : c ∈ Z (Pairs.all (Sing R V)) (Pairs.none _) 2 :=
    ⟨trivial, mem_none.mpr h⟩
  have eq : cls cycle = 0 := Subsingleton.elim _ _
  obtain ⟨a, _, q, hq, ha⟩ := mem_B.mp ((cls_zero _).mp eq)
  rw [mem_none.mp hq, add_zero] at ha
  change Chain R V 3 at a
  change bd R V 2 a = c at ha
  refine ⟨psh R (Chains.val V) 3 a, val_into _ _ a trivial, ?_⟩
  rw [psh_bd, ha, e]

private lemma atVertex (c : Chain R Space3 1) : straight R 1 c = c := by
  refine hom_ext (f := straight R 1) (g := LinearMap.id) (fun σ => ?_) c
  have eq : plane (coords σ) = σ := by
    apply ContinuousMap.ext
    intro t
    have et : t = corner 0 := by
      apply Subtype.ext
      funext i
      have ei : i = 0 := Subsingleton.elim _ _
      rw [ei]
      simpa [corner] using t.property.2
    rw [et]
    exact congrArg Subtype.val (aff_corner (convex_univ : Convex ℝ whole) (coords σ) 0)
  rw [straight_one, eq, LinearMap.id_apply]

/-- Each singular edge and its chord bound in the convex set containing the edge. -/
private lemma shorten {U : Set Space3} {z : Chain R Space3 2}
    (hz : z ∈ tiny R {V | V ⊆ U ∧ Convex ℝ V} 2) :
    Fills U (z - straight R 2 z) := by
  let L : Chain R Space3 2 →ₗ[R] Chain R Space3 2 := LinearMap.id - straight R 2
  change L z ∈ (region R U 3).map (bd R Space3 2)
  refine supported_into (f := L) (fun σ hσ => ?_) z hz
  rcases hσ with h|⟨V,⟨hs,hv⟩,hw⟩
  · omega
  have a : Finsupp.single σ 1 ∈ region R V 2 := Finsupp.single_mem_supported R _ hw
  have b : straight R 2 (Finsupp.single σ 1) ∈ region R V 2 := by
    rw [straight_one]
    exact Finsupp.single_mem_supported R _ fun t =>
      hv.sum_mem (fun i _ => t.2.1 i) t.2.2 (fun i _ => hw (corner i))
  have cycle : bd R Space3 1 (L (Finsupp.single σ 1)) = 0 := by
    rw [show L (Finsupp.single σ 1) = Finsupp.single σ 1 - straight R 2 (Finsupp.single σ 1)
      from rfl, map_sub, commute, atVertex, sub_self]
  obtain ⟨c,hc,e⟩ := fillConvex hv ⟨_,hw (corner 0)⟩ (Submodule.sub_mem _ a b) cycle
  exact ⟨c, within_mono hs _ hc, e⟩

theorem replace {U : Set Space3} (hu : IsOpen U) {z : Chain R Space3 2}
    (hz : z ∈ region R U 2) (hc : bd R Space3 1 z = 0) :
    ∃ w ∈ region R U 2, Flat w ∧ bd R Space3 1 w = 0 ∧ Fills U (z-w) := by
  let cover := {V : Set Space3 | V ⊆ U ∧ Convex ℝ V}
  have cov : ∀ x ∈ U, ∃ V ∈ cover, x ∈ interior V := by
    intro x hx
    obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp hu x hx
    exact ⟨_,⟨hs,convex_ball x r⟩,by rw [Metric.isOpen_ball.interior_eq]; exact Metric.mem_ball_self hr⟩
  obtain ⟨n,hn⟩ := refineInside cov z hz
  induction n generalizing z with
  | zero =>
    have h := shorten (z := z) (U := U) hn
    refine ⟨straight R 2 z, ?_, ⟨_,rfl⟩, by rw [commute, hc, map_zero], h⟩
    obtain ⟨a,ha,ea⟩ := h
    have mem : bd R Space3 2 a ∈ region R U 2 := (within R U).cl _ _ ha
    rw [ea] at mem
    simpa using (region R U 2).sub_mem hz mem
  | succ n ih =>
    obtain ⟨w, hw, hf, he, a, ha, ea⟩ := ih (z := sS R Space3 2 z)
      (S_within U _ z hz) (by rw [sS_bd, hc, map_zero]) hn
    refine ⟨w, hw, hf, he, sT R Space3 2 z + a,
      (region R U 3).add_mem (T_within U _ z hz) ha, ?_⟩
    have eq := sT_bd 1 z
    rw [hc, map_zero, add_zero] at eq
    rw [map_add, eq, ea, sub_add_sub_cancel]

end
end Arche.Lessons.Astra.ClaimsHomology1.FlatCycle
