import Arche.Lessons.Astra.GrpCrystalPatterns4.Frames

noncomputable section

namespace Arche.Lessons.Astra.GrpCrystalPatterns4.Patterns

open scoped BigOperators

open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations
open Arche.Lessons.Astra.GrpCrystalPatterns1 Shared
open Arche.Lessons.Astra.GrpCrystalPatterns4 Matrices Frames Areas Rigid
open Arche.Lessons.Astra.GrpCrystalPatterns4.Splits

def Corresponds (F : V ≃ₗ[ℝ] ℂ) (A : Orth) (g : GLZ) : Prop :=
  ∀ v, A (F v) = F (realAction g v)

structure Pattern (G : Subgroup GLZ) (Γ : Group2) where
  frame : V ≃ₗ[ℝ] ℂ
  centre : ℂ
  lattice_eq : lattice Γ = coords frame
  lift : ∀ A ∈ pointGroup Γ, ∃ g ∈ Γ, lin g = A ∧ g centre = centre
  point : ∀ g, g ∈ G ↔ ∃ A ∈ pointGroup Γ, Corresponds frame A g
  point_onto : ∀ A ∈ pointGroup Γ, ∃ g ∈ G, Corresponds frame A g

theorem stabilizer_lift {G : Subgroup GLZ} {Γ : Group2} (P : Pattern G Γ)
    (A : Orth) (hA : A ∈ pointGroup Γ) :
    ∃! g : Motion, g ∈ Γ ∧ lin g = A ∧ g P.centre = P.centre := by
  obtain ⟨g,hg,hlin,hfix⟩ := P.lift A hA
  refine ⟨g, ⟨hg,hlin,hfix⟩, ?_⟩
  rintro a ⟨_,ha,ha'⟩
  apply motion_ext (ha.trans hlin.symm)
  rw [apply_eq a P.centre, ha] at ha'
  rw [apply_eq g P.centre, hlin] at hfix
  exact add_left_cancel (ha'.trans hfix.symm)

def orthAction (F : V ≃ₗ[ℝ] ℂ) (G : Subgroup GLZ)
    (h : ∀ g : G, ∀ v, ‖F (realAction g v)‖ = ‖F v‖) : G →* Orth where
  toFun g :=
    { (F.symm.trans (realAction g)).trans F with
      norm_map' := by
        intro z
        change ‖F (realAction g (F.symm z))‖ = ‖z‖
        rw [h, F.apply_symm_apply] }
  map_one' := by
    ext1 z
    change F (realAction (1 : GLZ) (F.symm z)) = z
    rw [map_one]; exact F.apply_symm_apply z
  map_mul' g h := by
    ext1 z
    change F (realAction ((g : GLZ) * (h : GLZ)) (F.symm z)) =
      F (realAction g (F.symm (F (realAction h (F.symm z)))))
    rw [map_mul, F.symm_apply_apply]
    rfl

def splitGroup (P : Subgroup Orth) (L : AddSubgroup ℂ)
    (stable : ∀ A ∈ P, ∀ z ∈ L, A z ∈ L) : Group2 where
  carrier := {g | lin g ∈ P ∧ g 0 ∈ L}
  one_mem' := ⟨by rw [map_one]; exact one_mem _, zero_mem _⟩
  mul_mem' {g h} hg hh := by
    refine ⟨by rw [map_mul]; exact mul_mem hg.1 hh.1, ?_⟩
    rw [mul_zero']
    exact add_mem hg.2 (stable _ hg.1 _ hh.2)
  inv_mem' {g} hg := by
    refine ⟨by rw [map_inv]; exact inv_mem hg.1, ?_⟩
    rw [inv_zero']
    exact neg_mem (stable _ (inv_mem hg.1) _ hg.2)

variable {P : Subgroup Orth} {L : AddSubgroup ℂ}
  (stable : ∀ A ∈ P, ∀ z ∈ L, A z ∈ L)

theorem split_lattice : lattice (splitGroup P L stable) = L := by
  ext v
  change (lin (tr v) ∈ P ∧ tr v 0 ∈ L) ↔ _
  simp

theorem split_points : pointGroup (splitGroup P L stable) = P := by
  ext A
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact hg.1
  · intro hm
    exact ⟨mirrorLift A 0, ⟨by simpa using hm, by simp⟩, lin_mirror _ _⟩

theorem split_lift : ∀ A ∈ pointGroup (splitGroup P L stable),
    ∃ g ∈ splitGroup P L stable, lin g = A ∧ g 0 = 0 := by
  rw [split_points]
  intro A h
  exact ⟨mirrorLift A 0, ⟨by simpa using h, by simp⟩, lin_mirror _ _, mirror_zero _ _⟩

theorem split_crystal [Finite P] (F : V ≃ₗ[ℝ] ℂ)
    (hL : L = coords F) : IsCrystallographic (splitGroup P L stable) := by
  let p := firstVector F
  let q := secondVector F
  have hm : L = GridLattice p q := hL.trans (coords_pair F)
  have hn : D p q ≠ 0 := frame_det F
  constructor
  · intro r
    have find := ((Set.toFinite (P : Set Orth)).prod (lc_finite hn r)).image
      (fun z => mirrorLift z.1 (lc p q z.2))
    refine find.subset ?_
    rintro g ⟨hg, hr⟩
    obtain ⟨v,hv⟩ := hm ▸ hg.2
    exact ⟨(lin g,v), ⟨hg.1, by change ‖lc p q v‖ ≤ r; rwa [hv]⟩,
      by change mirrorLift (lin g) (lc p q v) = g; rw [hv, ← eq_mirror]⟩
  · refine ⟨‖p‖ + ‖q‖, fun z => ?_⟩
    obtain ⟨v,hv⟩ := lc_cover hn z
    refine ⟨tr (lc p q v), ?_, by simpa using hv⟩
    change lin (tr (lc p q v)) ∈ P ∧ tr (lc p q v) 0 ∈ L
    rw [lin_tr, tr_apply, add_zero, hm]
    exact ⟨one_mem _, ⟨v,rfl⟩⟩

theorem from_matrices_at_zero (G : Subgroup GLZ) [Finite G] :
    ∃ Γ : Group2, IsCrystallographic Γ ∧ ∃ P : Pattern G Γ, P.centre = 0 ∧
      (∀ g : Motion, g ∈ Γ ↔ lin g ∈ pointGroup Γ ∧ g 0 ∈ coords P.frame) := by
  let : Fintype G := Fintype.ofFinite G
  obtain ⟨F, _, hF⟩ := orthogonal_coordinates G
  let ρ := orthAction F G hF
  let P := ρ.range
  have : Finite P := (Set.finite_range ρ).to_subtype
  have hs : ∀ A ∈ P, ∀ z ∈ coords F, A z ∈ coords F := by
    rintro A ⟨g,rfl⟩ z ⟨v,rfl⟩
    refine ⟨intAction g v, ?_⟩
    change F (integral (intAction g v)) = F (realAction g (F.symm (F (integral v))))
    rw [F.symm_apply_apply, action_integral]
  let Γ := splitGroup P (coords F) hs
  have hc : ∀ g : G, Corresponds F (ρ g) g := by
    intro g v
    change F (realAction g (F.symm (F v))) = F (realAction g v)
    rw [F.symm_apply_apply]
  let Q : Pattern G Γ := by
    refine ⟨F, 0, split_lattice hs, split_lift hs, ?_, ?_⟩
    · intro g
      change g ∈ G ↔ ∃ A ∈ pointGroup (splitGroup P (coords F) hs), Corresponds F A g
      rw [split_points]
      constructor
      · intro hg
        exact ⟨ρ ⟨g,hg⟩, ⟨⟨g,hg⟩,rfl⟩, hc ⟨g,hg⟩⟩
      · rintro ⟨_, ⟨u,rfl⟩, hu⟩
        have he : realAction g = realAction (u : GLZ) := by
          ext1 v
          exact F.injective ((hu v).symm.trans (hc u v))
        rw [realAction_injective he]
        exact u.property
    · intro A hA
      obtain ⟨g,rfl⟩ := split_points hs ▸ hA
      exact ⟨g,g.property,hc g⟩
  exact ⟨Γ, split_crystal hs F rfl, Q, rfl, fun g => by
    change g ∈ splitGroup P (coords F) hs ↔
      lin g ∈ pointGroup (splitGroup P (coords F) hs) ∧ g 0 ∈ coords F
    rw [split_points]
    rfl⟩

theorem from_matrices (G : Subgroup GLZ) [Finite G] :
    ∃ Γ : Group2, IsCrystallographic Γ ∧ Nonempty (Pattern G Γ) := by
  obtain ⟨Γ,hΓ,P,_,_⟩ := from_matrices_at_zero G
  exact ⟨Γ,hΓ,⟨P⟩⟩

private theorem span_coords (b : Module.Basis (Fin 2) ℝ ℂ) (z : ℂ) :
    z ∈ Submodule.span ℤ (Set.range b) ↔ z ∈ coords b.equivFun.symm := by
  have he (v : ZV) : b.equivFun.symm (integral v) = ∑ i, v i • b i := by
    rw [Module.Basis.equivFun_symm_apply]
    apply Finset.sum_congr rfl
    intro i _
    exact (Int.cast_smul_eq_zsmul ℝ (v i) (b i))
  rw [Submodule.mem_span_range_iff_exists_fun]
  change (∃ v : ZV, (∑ i, v i • b i) = z) ↔ ∃ v : ZV, b.equivFun.symm (integral v) = z
  simp only [he]

private def readMatrix (F : V ≃ₗ[ℝ] ℂ) (A : Orth) : V ≃ₗ[ℝ] V :=
  (F.trans A.toLinearEquiv).trans F.symm

private theorem read_spec (F : V ≃ₗ[ℝ] ℂ) (A : Orth) (g : GLZ) :
    realAction g = readMatrix F A ↔ Corresponds F A g := by
  constructor
  · intro h v
    rw [h]
    exact (F.apply_symm_apply _).symm
  · intro h
    ext1 v
    exact F.injective ((h v).symm.trans (F.apply_symm_apply _).symm)

theorem from_pattern {Γ : Group2} (hΓ : IsCrystallographic Γ) (hs : HasFullLift Γ) :
    ∃ G : Subgroup GLZ, Finite G ∧ Nonempty (Pattern G Γ) := by
  obtain ⟨z,hz⟩ := hs
  obtain ⟨b,hb⟩ := lattice_basis hΓ
  let F := b.equivFun.symm
  have hf : lattice Γ = coords F := AddSubgroup.ext fun v => (hb v).trans (span_coords b v)
  have pick (A : pointGroup Γ) : ∃ g : GLZ, realAction g = readMatrix F A := by
    apply integer_matrix
    intro x
    simp only [← coords_iff F, ← hf]
    change F (F.symm ((A : Orth) (F x))) ∈ lattice Γ ↔ F x ∈ lattice Γ
    rw [F.apply_symm_apply]
    refine ⟨fun h => ?_, pointGroup_maps A.property⟩
    have h' := pointGroup_maps (inv_mem A.property) h
    rwa [inv_apply_self'] at h'
  choose r hr using pick
  let a : pointGroup Γ →* GLZ :=
    { toFun := r
      map_one' := by
        apply realAction_injective
        rw [hr, map_one]
        ext1 v
        exact F.symm_apply_apply v
      map_mul' := fun u v => by
        apply realAction_injective
        rw [map_mul, hr, hr, hr]
        ext1 x
        change F.symm ((u : Orth) ((v : Orth) (F x))) =
          F.symm ((u : Orth) (F (F.symm ((v : Orth) (F x)))))
        rw [F.apply_symm_apply] }
  have hc (A : pointGroup Γ) : Corresponds F A (a A) := (read_spec _ _ _).mp (hr A)
  have : Finite (pointGroup Γ) := pointGroup_finite hΓ
  refine ⟨a.range, (Set.finite_range a).to_subtype, ⟨F,z,hf,hz,?_,?_⟩⟩
  · intro g
    constructor
    · rintro ⟨A,rfl⟩
      exact ⟨A,A.property,hc A⟩
    · rintro ⟨A,hA,hAg⟩
      refine ⟨⟨A,hA⟩, realAction_injective ?_⟩
      exact (hr ⟨A,hA⟩).trans ((read_spec _ _ _).mpr hAg).symm
  · intro A hA
    exact ⟨a ⟨A,hA⟩, ⟨⟨A,hA⟩,rfl⟩, hc ⟨A,hA⟩⟩

end Arche.Lessons.Astra.GrpCrystalPatterns4.Patterns
