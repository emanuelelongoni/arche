import Arche.Lessons.First.G1Infinity.Dimension
import Mathlib.LinearAlgebra.Dual.Lemmas

set_option autoImplicit false

/-!
Duality of projective spaces (`geo.infinity.duality.proof`).

The dual space `W*` is Mathlib's `Dual K W`, the space of the linear maps `W → K`, and `U⁰` is
`U.dualAnnihilator`. Flats, dimensions, hyperplanes and joins are those of the file `Dimension`.
-/

namespace Arche.Lessons.First.G1Infinity.Duality

open Module LinearAlgebra.Projectivization Dimension

section
variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- `F^⊥`: the set of the points `Kf` of `ℙ(W*)` such that `f` is 0 on every vector `w ≠ 0` with
`Kw ∈ F`. By `perp_projFlat` it is `ℙ(U⁰)` for `F = ℙ(U)`, as in the prose. -/
def perp (F : Set (ℙ K W)) : Set (ℙ K (Dual K W)) :=
  {p | ∃ (f : Dual K W) (hf : f ≠ 0),
    (∀ (w : W) (hw : w ≠ 0), Projectivization.mk K w hw ∈ F → f w = 0) ∧
      p = Projectivization.mk K f hf}

/-- `ℙ(U)^⊥ = ℙ(U⁰)`. -/
theorem perp_projFlat (U : Submodule K W) : perp (projFlat U) = projFlat U.dualAnnihilator := by
  have vanish : ∀ f : Dual K W,
      (∀ (w : W) (hw : w ≠ 0), Projectivization.mk K w hw ∈ projFlat U → f w = 0) ↔
        f ∈ U.dualAnnihilator := by
    intro f
    rw [Submodule.mem_dualAnnihilator]
    constructor
    · intro h w hU
      by_cases hw : w = 0
      · rw [hw, map_zero]
      · exact h w hw ((mk_mem hw).2 hU)
    · exact fun h w hw hU => h w ((mk_mem hw).1 hU)
  ext p
  constructor
  · rintro ⟨f, hf, h, rfl⟩
    exact ⟨f, hf, (vanish f).1 h, rfl⟩
  · rintro ⟨f, hf, h, rfl⟩
    exact ⟨f, hf, (vanish f).2 h, rfl⟩

/-- Step 1, inclusions: `U ⊆ U'` exactly if `U'⁰ ⊆ U⁰` (`lin.further.annihilators`). -/
theorem perp_subset_iff {F G : Set (ℙ K W)} (hF : IsProjFlat F) (hG : IsProjFlat G) :
    F ⊆ G ↔ perp G ⊆ perp F := by
  obtain ⟨U, rfl⟩ := hF
  obtain ⟨U', rfl⟩ := hG
  rw [perp_projFlat, perp_projFlat, projFlat_subset, projFlat_subset,
    Subspace.dualAnnihilator_le_dualAnnihilator_iff]

variable [FiniteDimensional K W]

/-- Step 1, bijection: every subspace `T` of `W*` is the annihilator of a subspace of `W`, namely
of the set of the common zeros of the functions in `T` (`lin.further.annihilators`). -/
theorem perp_bijOn :
    Set.BijOn perp {F : Set (ℙ K W) | IsProjFlat F} {G : Set (ℙ K (Dual K W)) | IsProjFlat G} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨U, rfl⟩
    exact ⟨_, perp_projFlat U⟩
  · intro F hF G hG h
    exact Set.Subset.antisymm ((perp_subset_iff hF hG).2 h.superset)
      ((perp_subset_iff hG hF).2 h.subset)
  · rintro _ ⟨T, rfl⟩
    refine ⟨projFlat T.dualCoannihilator, ⟨_, rfl⟩, ?_⟩
    rw [perp_projFlat, Subspace.dualCoannihilator_dualAnnihilator_eq]

/-- Step 2: `dim U⁰ = (n + 1) - (d + 1) = n - d`, so `F^⊥` has the dimension `n - 1 - d`. -/
theorem perp_hasDim {n : ℤ} (hn : (finrank K W : ℤ) = n + 1) {F : Set (ℙ K W)} {d : ℤ}
    (hF : HasDim F d) : HasDim (perp F) (n - 1 - d) := by
  obtain ⟨U, rfl, _, hU⟩ := hF
  have h : (finrank K U : ℤ) + finrank K U.dualAnnihilator = finrank K W := by
    exact_mod_cast Subspace.finrank_add_finrank_dualAnnihilator_eq U
  rw [perp_projFlat, hasDim_projFlat]
  exact ⟨inferInstance, by linarith⟩

/-- Step 2, `d = n - 1`: a hyperplane becomes a point. -/
theorem perp_hyperplane {n : ℤ} (hn : (finrank K W : ℤ) = n + 1) {H : Set (ℙ K W)}
    (hH : IsHyperplane H) : ∃ p, perp H = {p} := by
  have h := perp_hasDim hn ((isHyperplane_iff hn).1 hH)
  rw [sub_self] at h
  exact hasDim_zero_iff.1 h

/-- Step 2, `d = 0`: a point becomes a hyperplane. -/
theorem perp_point {n : ℤ} (hn : (finrank K W : ℤ) = n + 1) (p : ℙ K W) :
    IsHyperplane (perp {p}) := by
  have h := perp_hasDim hn (hasDim_zero_iff.2 ⟨p, rfl⟩)
  rw [sub_zero] at h
  exact (isHyperplane_iff (by rw [Subspace.dual_finrank_eq, hn])).2 h

omit [FiniteDimensional K W] in
/-- Step 3, join: `(U + U')⁰ = U⁰ ∩ U'⁰`. -/
theorem perp_join {F G J : Set (ℙ K W)} (hF : IsProjFlat F) (hG : IsProjFlat G)
    (hJ : IsJoin F G J) : perp J = perp F ∩ perp G := by
  obtain ⟨U, rfl⟩ := hF
  obtain ⟨U', rfl⟩ := hG
  obtain rfl : J = projFlat (U ⊔ U') := hJ.unique (join_eq U U')
  rw [perp_projFlat, perp_projFlat, perp_projFlat, inter_eq, Submodule.dualAnnihilator_sup_eq]

omit [FiniteDimensional K W] in
/-- Step 3, intersection: `(U ∩ U')⁰ = U⁰ + U'⁰`. -/
theorem perp_inter {F G : Set (ℙ K W)} (hF : IsProjFlat F) (hG : IsProjFlat G) :
    IsJoin (perp F) (perp G) (perp (F ∩ G)) := by
  obtain ⟨U, rfl⟩ := hF
  obtain ⟨U', rfl⟩ := hG
  rw [inter_eq, perp_projFlat, perp_projFlat, perp_projFlat, Subspace.dualAnnihilator_inf_eq]
  exact join_eq _ _

/-- Step 4 for one theorem. In every projective plane two lines have a common point. This holds in
`ℙ(W*)`, and there it says that in the plane `ℙ(W)` two points lie on a common line. -/
theorem two_points_on_line (hn : finrank K W = 3) (p q : ℙ K W) :
    ∃ L : Set (ℙ K W), HasDim L 1 ∧ p ∈ L ∧ q ∈ L := by
  have hW : (finrank K W : ℤ) = 2 + 1 := by rw [hn]; norm_num
  have hW' : (finrank K (Dual K W) : ℤ) = 2 + 1 := by rw [Subspace.dual_finrank_eq, hW]
  have point : ∀ x : ℙ K W, HasDim {x} 0 := fun x => hasDim_zero_iff.2 ⟨x, rfl⟩
  have flat : ∀ {F : Set (ℙ K W)} {d : ℤ}, HasDim F d → IsProjFlat F := fun ⟨U, h, _⟩ => ⟨U, h⟩
  -- the theorem on lines, in the plane `ℙ(W*)`
  obtain ⟨r, hrp, hrq⟩ := ((dimension K (Dual K W)).2.2 2 inferInstance hW').2.1 rfl _ _
    (by simpa using perp_hasDim hW (point p)) (by simpa using perp_hasDim hW (point q))
  -- the common point is `L^⊥` for a flat `L`
  have hr : HasDim ({r} : Set (ℙ K (Dual K W))) 0 := hasDim_zero_iff.2 ⟨r, rfl⟩
  obtain ⟨L, hL, hLr⟩ := (perp_bijOn (K := K) (W := W)).surjOn
    (show IsProjFlat {r} from let ⟨U, h, _⟩ := hr; ⟨U, h⟩)
  refine ⟨L, ?_, ?_, ?_⟩
  · obtain ⟨U, rfl⟩ := hL
    have hU : HasDim (projFlat U) (finrank K U - 1) := hasDim_projFlat.2 ⟨inferInstance, by ring⟩
    have h := perp_hasDim hW hU
    rw [hLr] at h
    have e := h.unique hr
    rwa [show (finrank K U : ℤ) - 1 = 1 by linarith] at hU
  · exact Set.singleton_subset_iff.1 ((perp_subset_iff (flat (point p)) hL).2
      (hLr ▸ Set.singleton_subset_iff.2 hrp))
  · exact Set.singleton_subset_iff.1 ((perp_subset_iff (flat (point q)) hL).2
      (hLr ▸ Set.singleton_subset_iff.2 hrq))

end

/-- **geo.infinity.duality.proof**. Let `W` have the finite dimension `n + 1`, and let
`F^⊥ = ℙ(U⁰)` for the flat `F = ℙ(U)` of `ℙ(W)`.

(a) `F ↦ F^⊥` is a bijection from the flats of `ℙ(W)` to the flats of `ℙ(W*)`, and `F ⊆ G` exactly
if `G^⊥ ⊆ F^⊥`.
(b) If `F` has the dimension `d`, then `F^⊥` has the dimension `n - 1 - d`. Hyperplanes become points
and points become hyperplanes.
(c) If `J` is the join of `F` and `G`, then `J^⊥` is the intersection of `F^⊥` and `G^⊥`; and
`(F ∩ G)^⊥` is the join of `F^⊥` and `G^⊥`. -/
theorem duality (K W : Type*) [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (n : ℤ) (hn : (finrank K W : ℤ) = n + 1) :
    (∀ U : Submodule K W, perp (projFlat U) = projFlat U.dualAnnihilator) ∧
    (Set.BijOn perp {F : Set (ℙ K W) | IsProjFlat F} {G : Set (ℙ K (Dual K W)) | IsProjFlat G} ∧
      ∀ F G : Set (ℙ K W), IsProjFlat F → IsProjFlat G → (F ⊆ G ↔ perp G ⊆ perp F)) ∧
    ((∀ (F : Set (ℙ K W)) (d : ℤ), HasDim F d → HasDim (perp F) (n - 1 - d)) ∧
      (∀ H : Set (ℙ K W), IsHyperplane H → ∃ p, perp H = {p}) ∧
      (∀ p : ℙ K W, IsHyperplane (perp {p}))) ∧
    (∀ F G : Set (ℙ K W), IsProjFlat F → IsProjFlat G →
      (∀ J, IsJoin F G J → perp J = perp F ∩ perp G) ∧
      IsJoin (perp F) (perp G) (perp (F ∩ G))) :=
  ⟨perp_projFlat, ⟨perp_bijOn, fun _ _ => perp_subset_iff⟩,
    ⟨fun _ _ => perp_hasDim hn, fun _ => perp_hyperplane hn, perp_point hn⟩,
    fun _ _ hF hG => ⟨fun _ => perp_join hF hG, perp_inter hF hG⟩⟩

end Arche.Lessons.First.G1Infinity.Duality
