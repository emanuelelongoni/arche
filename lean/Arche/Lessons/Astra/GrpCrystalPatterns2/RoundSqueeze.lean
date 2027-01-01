import Arche.Lessons.Astra.GrpCrystalPatterns2.RoundBase

/-! Orthogonally shrink the directions perpendicular to a subspace. -/

namespace Arche.Lessons.Astra.GrpCrystalPatterns2.RoundSqueeze

open Shared RoundBase Module
open scoped Classical Topology InnerProductSpace

noncomputable section

variable {n : ℕ}

abbrev Plane (n : ℕ) := Submodule ℝ (MetricVec n)

def squeeze (E : Plane n) (t : ℝ) : Module.End ℝ (MetricVec n) :=
  E.starProjection.toLinearMap + t • Eᗮ.starProjection.toLinearMap

theorem squeeze_apply (E : Plane n) (t : ℝ) (x : MetricVec n) :
    squeeze E t x = E.starProjection x + t • Eᗮ.starProjection x := rfl

theorem squeeze_one (E : Plane n) (x : MetricVec n) : squeeze E 1 x = x := by
  rw [squeeze_apply, one_smul, Submodule.starProjection_add_starProjection_orthogonal]

theorem squeeze_mem {E : Plane n} (t : ℝ) {x : MetricVec n} (hx : x ∈ E) :
    squeeze E t x = x := by
  have hp := Submodule.starProjection_eq_self_iff.mpr hx
  rw [squeeze_apply, Submodule.starProjection_orthogonal]
  simp [hp]

theorem squeeze_perp {E : Plane n} (t : ℝ) {x : MetricVec n} (hx : x ∈ Eᗮ) :
    squeeze E t x = t • x := by
  have hp := Submodule.starProjection_eq_self_iff.mpr hx
  have hz : E.starProjection x = 0 := by
    have := Submodule.starProjection_add_starProjection_orthogonal (K := E) x
    rwa [hp, add_eq_right] at this
  rw [squeeze_apply, hp, hz, zero_add]

/-- The determinant records exactly the dimension of the directions being shrunk. -/
theorem squeeze_det (E : Plane n) (t : ℝ) :
    LinearMap.det (squeeze E t) = t ^ finrank ℝ Eᗮ := by
  have hp : E ∈ Module.End.invtSubmodule (squeeze E t) := by
    intro x hx
    change squeeze E t x ∈ E
    rwa [squeeze_mem t hx]
  have hq : Eᗮ ∈ Module.End.invtSubmodule (squeeze E t) := by
    intro x hx
    change squeeze E t x ∈ Eᗮ
    rw [squeeze_perp t hx]
    exact Eᗮ.smul_mem t hx
  have he : (squeeze E t).restrict hp = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (squeeze_mem t x.property)
  have he' : (squeeze E t).restrict (p := Eᗮ) (q := Eᗮ) hq = t • LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (squeeze_perp t x.property)
  rw [LinearMap.det_eq_det_restrict_mul_of_isCompl E.isCompl_orthogonal hp hq,
    he, he', LinearMap.det_id, one_mul, LinearMap.det_smul, LinearMap.det_id, mul_one]

def newCoords (T : OrthCoords n) (E : Plane n) {t : ℝ} (ht : 0 < t) : OrthCoords n :=
  T.trans ((squeeze E t).equivOfDetNeZero (by rw [squeeze_det]; exact pow_ne_zero _ ht.ne'))

theorem newCoords_apply (T : OrthCoords n) (E : Plane n) {t : ℝ} (ht : 0 < t)
    (x : Vec n) : newCoords T E ht x = squeeze E t (T x) := rfl

def lengthAt (T : OrthCoords n) (E : Plane n) (t : ℝ) (x : Vec n) : ℝ :=
  ‖squeeze E t (T x)‖ ^ 2

theorem lengthAt_one (T : OrthCoords n) (E : Plane n) (x : Vec n) :
    lengthAt T E 1 x = sqLen T x := by rw [lengthAt, squeeze_one, sqLen]

theorem lengthAt_formula (T : OrthCoords n) (E : Plane n) (t : ℝ) (x : Vec n) :
    lengthAt T E t x = ‖E.starProjection (T x)‖ ^ 2 + t ^ 2 * ‖Eᗮ.starProjection (T x)‖ ^ 2 := by
  have hp : E.starProjection (T x) ∈ E := (E.orthogonalProjectionOnto (T x)).property
  have hq : t • Eᗮ.starProjection (T x) ∈ Eᗮ :=
    Eᗮ.smul_mem t (Eᗮ.orthogonalProjectionOnto (T x)).property
  have hi := Submodule.inner_right_of_mem_orthogonal hp hq
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hi
  simp only [← sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h
  rw [lengthAt, squeeze_apply, h]

theorem lengthAt_mono (T : OrthCoords n) (E : Plane n) (x : Vec n)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : lengthAt T E s x ≤ lengthAt T E t x := by
  rw [lengthAt_formula, lengthAt_formula]
  gcongr

theorem lengthAt_continuous (T : OrthCoords n) (E : Plane n) (x : Vec n) :
    Continuous (fun t => lengthAt T E t x) := by
  simp_rw [lengthAt_formula]
  fun_prop

def unitSpan (T : OrthCoords n) := Submodule.span ℝ (unitPoints T)

def plane (T : OrthCoords n) : Plane n := (unitSpan T).map T.toLinearMap

theorem mem_plane (T : OrthCoords n) (x : Vec n) :
    T x ∈ plane T ↔ x ∈ unitSpan T := by
  constructor
  · rintro ⟨y, hy, he⟩
    exact (T.injective he) ▸ hy
  · exact fun h => ⟨x, h, rfl⟩

theorem plane_ne_top {T : OrthCoords n} (h : unitSpan T ≠ ⊤) : plane T ≠ ⊤ := by
  intro he
  exact h (eq_top_iff.mpr fun x _ => (mem_plane T x).mp (by rw [he]; trivial))

theorem lengthAt_unitSpan {T : OrthCoords n} {x : Vec n} (hx : x ∈ unitSpan T) (t : ℝ) :
    lengthAt T (plane T) t x = sqLen T x := by
  rw [lengthAt, squeeze_mem t ((mem_plane T x).mpr hx), sqLen]

variable {G : Subgroup (IntGL n)} {T : OrthCoords n}

private theorem map_unitSpan (hT : Invariant G T) {g : IntGL n} (hg : g ∈ G)
    {x : Vec n} (hx : x ∈ unitSpan T) : linAct g x ∈ unitSpan T := by
  let L := (realMat g).mulVecLin
  have he : unitSpan T ≤ (unitSpan T).comap L := by
    refine Submodule.span_le.mpr ?_
    rintro y ⟨⟨z, rfl⟩, hy⟩
    apply Submodule.subset_span
    exact ⟨⟨_, (linAct_int g z).symm⟩, (hT g hg _).trans hy⟩
  exact he hx

private def action (hT : Invariant G T) {g : IntGL n} (hg : g ∈ G) :
    MetricVec n →ₗᵢ[ℝ] MetricVec n where
  toLinearMap := T.toLinearMap.comp ((realMat g).mulVecLin.comp T.symm.toLinearMap)
  norm_map' y := by
    change ‖T (linAct g (T.symm y))‖ = ‖y‖
    have h := hT g hg (T.symm y)
    rw [sqLen, sqLen, T.apply_symm_apply] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

private theorem action_apply (hT : Invariant G T) {g : IntGL n} (hg : g ∈ G)
    (x : Vec n) : action hT hg (T x) = T (linAct g x) := by
  change T (linAct g (T.symm (T x))) = _
  rw [T.symm_apply_apply]

private theorem action_plane (hT : Invariant G T) {g : IntGL n} (hg : g ∈ G) :
    (plane T).map (action hT hg).toLinearMap = plane T := by
  apply le_antisymm
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    change action hT hg (T x) ∈ plane T
    rw [action_apply, mem_plane]
    exact map_unitSpan hT hg hx
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨T (linAct g⁻¹ x), (mem_plane T _).mpr (map_unitSpan hT (G.inv_mem hg) hx), ?_⟩
    change action hT hg (T (linAct g⁻¹ x)) = T x
    rw [action_apply, ← linAct_mul, mul_inv_cancel, linAct_one]

theorem invariant_newCoords (hT : Invariant G T) {t : ℝ} (ht : 0 < t) :
    Invariant G (newCoords T (plane T) ht) := by
  intro g hg x
  let U := action hT hg
  have hc : U ((plane T).starProjection (T x)) =
      (plane T).starProjection (U (T x)) := by
    rw [U.map_starProjection]
    exact congrArg (fun P : Plane n => P.starProjection (U (T x))) (action_plane hT hg)
  have hs : U (squeeze (plane T) t (T x)) = squeeze (plane T) t (T (linAct g x)) := by
    have hperp (y : MetricVec n) :
        (plane T)ᗮ.starProjection y = y - (plane T).starProjection y := by
      rw [Submodule.starProjection_orthogonal]
      rfl
    simp only [squeeze_apply, hperp, map_add, map_smul, map_sub, hc]
    rw [show U (T x) = _ from action_apply hT hg x]
  rw [sqLen, sqLen, newCoords_apply, newCoords_apply, ← hs, U.norm_map]

end

end Arche.Lessons.Astra.GrpCrystalPatterns2.RoundSqueeze
