import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.OrderComplex

/-! Parameterized closed cones and the extension of a barycentric map across a cell. On a closed disc we use the radius and the actual boundary point. The parameterization is a quotient map, so the construction is continuous even at the centre. -/

noncomputable section
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.RadialCells

open Set Metric Filter Topology
open scoped Classical unitInterval
open Function Arche.Lessons.Singular.Space
open Arche.Lessons.Simplicial.Chains (Complex)
open OrderComplex
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000


variable {X : Type} [TopologicalSpace X] [T2Space X] {D : Set X}

/-- In a net D is the cell itself, without its boundary. -/
def border (D : Set X) := closure D \ D

structure Radial (D : Set X) where
  compact : IsCompact (border D)
  surface : (border D).Nonempty
  ρ : I × border D → X
  cont : Continuous ρ
  onto : range ρ = closure D
  outside : ∀ b, ρ (1,b) = b.val
  inside : ∀ p, ρ p ∈ D ↔ p.1 < 1
  fibre : ∀ p q, ρ p = ρ q ↔ p.1 = q.1 ∧ (p.1 = 0 ∨ p.2 = q.2)

namespace Radial
variable (A : Radial D)
lemma mem (p) : A.ρ p ∈ closure D := A.onto ▸ mem_range_self p
lemma present {x} (hx : x ∈ closure D) : ∃ t b, A.ρ (t,b) = x := by
  obtain ⟨⟨t,b⟩,e⟩ := A.onto.symm.subset hx
  exact ⟨t,b,e⟩

variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : Ranking V) (i : V) (z : X → full V)

include A in
/-- Extend the boundary map by passing to the quotient of the cylinder.
Values outside the closed cell are immaterial. -/
theorem extend (c : ContinuousOn z (border D)) :
    ∃ f : X → full V, ContinuousOn f (closure D) ∧ EqOn f z (border D) ∧
      ∀ t b, f (A.ρ (t,b)) = cone i t (z b) := by
  let π := fun p => (⟨A.ρ p,A.mem p⟩ : closure D)
  have cp : Continuous π := A.cont.subtype_mk _
  have sur : Surjective π := by
    intro x
    obtain ⟨t,b,e⟩ := A.present x.2
    exact ⟨(t,b),Subtype.ext e⟩
  let g := fun p : I × border D => cone i p.1 (z p.2)
  have cg : Continuous g := (continuous_cone i).comp
    (continuous_fst.prodMk ((continuousOn_iff_continuous_domRestrict.mp c).comp continuous_snd))
  have same {p q} (e : π p = π q) : g p = g q := by
    obtain ⟨h,a⟩ := (A.fibre p q).mp (congrArg Subtype.val e)
    unfold g
    rw [h]
    rcases a with a|a
    · rw [← h,a,apex,apex]
    · rw [a]
  obtain ⟨r,inv⟩ := sur.hasRightInverse
  let w := g ∘ r
  have eq (p) : w (π p) = g p := same (inv _)
  have : CompactSpace (border D) := isCompact_iff_compactSpace.mp A.compact
  have q := cp.isClosedMap.isQuotientMap cp sur
  have cw : Continuous w := q.continuous_iff.mpr (by rw [show w ∘ π = g from funext eq]; exact cg)
  let f := fun x => if h : x ∈ closure D then w ⟨x,h⟩ else z x
  have ev (t b) : f (A.ρ (t,b)) = cone i t (z b) := by
    unfold f
    rw [dite_eq_left (A.mem (t,b))]
    exact eq _
  refine ⟨f,continuousOn_iff_continuous_domRestrict.mpr (cw.congr fun x => ?_),?_,ev⟩
  · change w x = f x.val
    unfold f
    rw [dite_eq_left x.2]
  · intro x hx
    have e := ev 1 ⟨x,hx⟩
    rw [A.outside,base] at e
    exact e

include A in
theorem add (c : ContinuousOn z (border D)) (b : BijOn z (border D) (R.rim i)) :
    ∃ f : X → full V, ContinuousOn f (closure D) ∧ EqOn f z (border D) ∧
      BijOn f D (R.core i) := by
  obtain ⟨f,cf,ef,ev⟩ := A.extend i z c
  refine ⟨f,cf,ef,?_,?_,?_⟩
  · intro x hx
    obtain ⟨t,u,rfl⟩ := A.present (subset_closure hx)
    rw [ev]
    exact R.fill (b.mapsTo u.2) ((A.inside _).mp hx)
  · intro x hx y hy h
    obtain ⟨s,u,rfl⟩ := A.present (subset_closure hx)
    obtain ⟨t,v,rfl⟩ := A.present (subset_closure hy)
    rw [ev,ev] at h
    obtain ⟨a,g⟩ := recover (R.absent (b.mapsTo u.2)) (R.absent (b.mapsTo v.2)) h
    exact (A.fibre _ _).mpr ⟨a,g.imp_right (fun k => Subtype.ext (b.injOn u.2 v.2 k))⟩
  · intro x hx
    by_cases h : x = vertex i
    · obtain ⟨p,hp⟩ := A.surface
      exact ⟨_,(A.inside (0,⟨p,hp⟩)).mpr zero_lt_one,
        (ev _ _).trans ((apex _ _).trans h.symm)⟩
    obtain ⟨t,y,ht,hy,ey⟩ := R.obtain_cone hx h
    obtain ⟨p,hp,rfl⟩ := b.surjOn hy
    exact ⟨_,(A.inside (t,⟨p,hp⟩)).mpr ht,(ev _ _).trans ey⟩
end Radial

section Ball
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
abbrev Disc (E : Type) [NormedAddCommGroup E] := closedBall (0:E) 1

/-- A disc or a segment with the specified interior is a cone on its border. -/
theorem of_disc (e : Disc E ≃ₜ closure D) (full : ∀ z, (e z).val ∈ D ↔ ‖z.val‖ < 1)
    (u : E) (hu : ‖u‖ = 1) : Nonempty (Radial D) := by
  let inv := fun b : border D => (e.symm ⟨b.val,b.2.1⟩).val
  have ci : Continuous inv := continuous_subtypeVal.comp
    (e.symm.continuous.comp (continuous_subtypeVal.subtype_mk _))
  have vn (b : border D) : ‖inv b‖ = 1 := by
    refine le_antisymm (mem_closedBall_zero_iff.mp (e.symm ⟨b.val,b.2.1⟩).2)
      (not_lt.mp fun h => b.2.2 ?_)
    simpa using (full _).mpr (show ‖(e.symm ⟨b.val,b.2.1⟩).val‖ < 1 from h)
  have bd {v : E} (hv : ‖v‖ = 1) : ∃ b, inv b = v := by
    let x : Disc E := ⟨v,mem_closedBall_zero_iff.mpr hv.le⟩
    have m : (e x).val ∈ border D :=
      ⟨(e x).2,fun h => hv.not_lt ((full x).mp h)⟩
    exact ⟨⟨_,m⟩,congrArg Subtype.val (e.symm_apply_apply x)⟩
  have comp : IsCompact (border D) := by
    have eq : border D = (fun z => (e z).val) '' {z : Disc E | ‖z.val‖ = 1} := by
      ext x
      constructor
      · intro hx
        exact ⟨_,vn ⟨x,hx⟩,congrArg Subtype.val (e.apply_symm_apply ⟨_,hx.1⟩)⟩
      · rintro ⟨z,hz,rfl⟩
        exact ⟨(e z).2,fun h => (show ‖z.val‖ = 1 from hz).not_lt ((full z).mp h)⟩
    rw [eq]
    exact (isClosed_eq continuous_subtypeVal.norm continuous_const).isCompact.image
      (continuous_subtypeVal.comp e.continuous)
  obtain ⟨b₀,_⟩ := bd hu
  let f := fun p : I × border D => (p.1:ℝ) • inv p.2
  have len (p) : ‖f p‖ = (p.1:ℝ) := by
    rw [norm_smul,vn,Real.norm_of_nonneg p.1.2.1,mul_one]
  let g := fun p => (⟨f p,mem_closedBall_zero_iff.mpr ((len p).le.trans p.1.2.2)⟩ : Disc E)
  let r := fun p => (e (g p)).val
  have er {p x} (h : f p = (x : Disc E).val) : r p = (e x).val :=
    congrArg (fun z => (e z).val) (Subtype.ext h)
  have st (p) : r p ∈ D ↔ p.1 < 1 := by
    change (e (g p)).val ∈ D ↔ _
    rw [full,show (g p).val = f p from rfl,len]
    rfl
  refine ⟨⟨comp,⟨b₀,b₀.2⟩,r,?_,?_,?_,st,?_⟩⟩
  · have cf : Continuous f := (continuous_subtypeVal.comp continuous_fst).smul (ci.comp continuous_snd)
    exact continuous_subtypeVal.comp (e.continuous.comp (cf.subtype_mk _))
  · apply Subset.antisymm
    · rintro _ ⟨p,rfl⟩; exact (e (g p)).2
    intro x hx
    let z := e.symm ⟨x,hx⟩
    suffices ∃ p, f p = z.val by
      obtain ⟨p,hp⟩ := this
      exact ⟨p,(er hp).trans (congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩))⟩
    by_cases hz : z.val = 0
    · exact ⟨(0,b₀),by simp [hz,f]⟩
    have n := norm_ne_zero_iff.mpr hz
    obtain ⟨b,hb⟩ := bd (show ‖‖z.val‖⁻¹ • z.val‖ = 1 by
      rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ n])
    refine ⟨(⟨‖z.val‖,norm_nonneg _,mem_closedBall_zero_iff.mp z.2⟩,b),?_⟩
    change ‖z.val‖ • inv b = z.val
    rw [hb,smul_inv_smul₀ n]
  · intro b
    have eq : f (1,b) = (e.symm ⟨b.val,b.2.1⟩).val := by simp [f,inv]
    exact (er eq).trans (congrArg Subtype.val (e.apply_symm_apply ⟨_,b.2.1⟩))
  · intro p q
    constructor
    · intro h
      have m : f p = f q := congrArg Subtype.val (e.injective (Subtype.ext h))
      have a : p.1 = q.1 := Subtype.ext ((len p).symm.trans ((congrArg norm m).trans (len q)))
      refine ⟨a,or_iff_not_imp_left.mpr fun ne => ?_⟩
      unfold f at m
      rw [← a] at m
      have ii : inv p.2 = inv q.2 :=
        smul_right_injective E (show (p.1:ℝ) ≠ 0 from fun e => ne (Subtype.ext e)) m
      exact Subtype.ext (congrArg (fun z : closure D => z.val) (e.symm.injective (Subtype.ext ii)))
    · rintro ⟨h,a⟩
      apply er
      change f p = f q
      rcases a with a|a
      · simp [f,← h,a]
      · rw [Prod.ext h a]
end Ball

end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.RadialCells
