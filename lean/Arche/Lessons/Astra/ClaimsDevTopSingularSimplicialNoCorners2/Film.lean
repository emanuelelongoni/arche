import Arche.Lessons.Singular.Excision

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevTopSingularSimplicialNoCorners2.Film

open Arche.Lessons.Singular Pairs Chains Homotopy Excision
open scoped ContinuousMap

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- In the augmented chain complex the first differential is augmentation.
Ordinary cycles in degree zero have no condition. -/
def Cycle (k : ℕ) (z : C(Δ (k+1),X) →₀ ℤ) := k = 0 ∨ bd ℤ X k z = 0

lemma difference {f g : C(X,Y)} (F : f.Homotopy g) {k : ℕ}
    (z : C(Δ (k+1),X) →₀ ℤ) (hz : Cycle k z) :
    bd ℤ Y (k+1) (P ℤ F.toContinuousMap (k+1) z) =
      psh ℤ g (k+1) z - psh ℤ f (k+1) z := by
  have h := P_bd F z
  have wall : P ℤ F.toContinuousMap k (bd ℤ X k z) = 0 := by
    rcases hz with rfl | hz
    · exact hom_ext (f := P ℤ F.toContinuousMap 0) (g := 0)
        (fun σ => by simp [prism]) _
    · rw [hz,map_zero]
  rwa [wall,add_zero] at h

lemma notBorder {z : C(Δ 1,X) →₀ ℤ} (h : bd ℤ X 0 z ≠ 0) :
    z ∉ LinearMap.range (bd ℤ X 1) := by
  rintro ⟨w,rfl⟩
  exact h (bdd 0 w)

theorem what_a_film_says :
    (∀ (f g : C(X,Y)) (F : f.Homotopy g) (k : ℕ) (z : C(Δ (k+1),X) →₀ ℤ),
      Cycle k z → bd ℤ Y (k+1) (P ℤ F.toContinuousMap (k+1) z) =
        psh ℤ g (k+1) z - psh ℤ f (k+1) z) ∧
    (∃ (f g : C(ℝ,ℝ)) (z : C(Δ 1,ℝ) →₀ ℤ), f.Homotopic g ∧ Cycle 0 z ∧
      psh ℤ f 1 z ≠ psh ℤ g 1 z ∧
      psh ℤ f 1 z ∉ LinearMap.range (bd ℤ ℝ 1) ∧
      psh ℤ g 1 z ∉ LinearMap.range (bd ℤ ℝ 1) ∧
      psh ℤ f 1 z + psh ℤ g 1 z ∉ LinearMap.range (bd ℤ ℝ 1)) := by
  let f := ContinuousMap.const ℝ (0 : ℝ)
  let g := ContinuousMap.const ℝ (1 : ℝ)
  let σ := ContinuousMap.const (Δ 1) (0 : ℝ)
  let τ := ContinuousMap.const (Δ 0) (0 : ℝ)
  let z := Finsupp.single σ (1 : ℤ)
  have aug (u : C(ℝ,ℝ)) : bd ℤ ℝ 0 (psh ℤ u 1 z) τ = 1 := by
    have e (i : Fin 1) : (u.comp σ).comp (face i) = τ :=
      ContinuousMap.ext fun x => isEmptyElim x
    simp [z,e]
  refine ⟨fun _ _ F _ => difference F, f,g,z,⟨{
    toFun := fun p => p.1.val
    continuous_toFun := by fun_prop
    map_zero_left := fun _ => rfl
    map_one_left := fun _ => rfl }⟩, Or.inl rfl, ?_, notBorder ?_, notBorder ?_, notBorder ?_⟩
  · have ne : f.comp σ ≠ g.comp σ := fun e => zero_ne_one
      (congrArg (fun u : C(Δ 1,ℝ) => u (corner 0)) e)
    intro h
    have e := DFunLike.congr_fun h (f.comp σ)
    simp [z,ne] at e
  all_goals
    intro h
    have e := DFunLike.congr_fun h τ
    norm_num [map_add,aug] at e

lemma first (e : X ≃ₕ Sph 2) :
    Nonempty (HRed ℤ X 2 ≃ₗ[ℤ] ℤ) ∧
      ∃ z : C(Δ 2,X) →₀ ℤ, bd ℤ X 1 z = 0 ∧ z ∉ LinearMap.range (bd ℤ X 2) := by
  obtain ⟨s⟩ := (sphere (R := ℤ) 2).1
  let a := (LinearEquiv.ofBijective _ (partB_red (R := ℤ) e 2)).trans s
  have h : a.symm 1 ≠ 0 := by simp
  obtain ⟨z,hz,hz'⟩ := rep (a.symm 1)
  refine ⟨⟨a⟩, z,hz.2,?_⟩
  rintro ⟨w,hw⟩
  apply h
  rw [hz']
  exact (cls_zero hz).mpr (mem_B.mpr ⟨w,trivial,0,Submodule.zero_mem _,by rw [add_zero]; exact hw⟩)

theorem band_and_ring (e : X ≃ₕ Sph 2) (d : Y ≃ₕ Sph 2) :
    (∀ n, Nonempty (HAbs ℤ X n ≃ₗ[ℤ] HAbs ℤ Y n)) ∧
    (∃ z : C(Δ 2,X) →₀ ℤ, bd ℤ X 1 z = 0 ∧ z ∉ LinearMap.range (bd ℤ X 2)) ∧
    (∃ z : C(Δ 2,Y) →₀ ℤ, bd ℤ Y 1 z = 0 ∧ z ∉ LinearMap.range (bd ℤ Y 2)) :=
  ⟨fun n => ⟨(LinearEquiv.ofBijective _ (partB (R := ℤ) e n)).trans
    (LinearEquiv.ofBijective _ (partB (R := ℤ) d n)).symm⟩,(first e).2,(first d).2⟩

/-- Common circle homotopy type alone cannot imply homeomorphism. -/
theorem sameTypeOnly :
    Nonempty (↥({0}ᶜ : Set (Eu 2)) ≃ₕ Sph 2) ∧
    ¬ Nonempty (↥({0}ᶜ : Set (Eu 2)) ≃ₜ Sph 2) := by
  refine ⟨⟨radial 2⟩,?_⟩
  rintro ⟨e⟩
  let : CompactSpace (Sph 2) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have h : IsCompact ({0}ᶜ : Set (Eu 2)) := isCompact_iff_compactSpace.mpr e.symm.compactSpace
  obtain ⟨C,b⟩ := isBounded_iff_forall_norm_le.mp h.isBounded
  have hpos : 0 < |C| + 1 := by positivity
  have hn : ‖(|C|+1) • north 1‖ = |C| + 1 := by
    rw [norm_smul,norm_north,mul_one,Real.norm_eq_abs,abs_of_pos hpos]
  have t := b ((|C|+1) • north 1) (norm_ne_zero_iff.mp (by rw [hn]; exact hpos.ne'))
  linarith [le_abs_self C]

/-- Component counts in the two boundary models, with a sheet label for
the untwisted case and a single circle in the twisted case. -/
theorem boundaryModels :
    Nat.card (ConnectedComponents (Sph 2 × Bool)) = 2 ∧
    Nat.card (ConnectedComponents (Sph 2)) = 1 := by
  let : ConnectedSpace (Sph 2) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [Eu])) _ zero_le_one)
  let e : ConnectedComponents (Sph 2 × Bool) ≃ Bool := {
    toFun := continuous_snd.connectedComponentsLift
    invFun := fun b => ConnectedComponents.mk (pole 1,b)
    left_inv := by
      intro p
      obtain ⟨⟨x,b⟩,rfl⟩ := ConnectedComponents.surjective_coe p
      have h : Continuous fun u : Sph 2 => (u,b) := by fun_prop
      exact congrArg h.connectedComponentsMap
        (Subsingleton.elim (ConnectedComponents.mk (pole 1)) (ConnectedComponents.mk x))
    right_inv := fun b => rfl }
  exact ⟨(Nat.card_congr e).trans (by simp), Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,⟨ConnectedComponents.mk (pole 1)⟩⟩⟩

end Arche.Lessons.Astra.ClaimsDevTopSingularSimplicialNoCorners2.Film
