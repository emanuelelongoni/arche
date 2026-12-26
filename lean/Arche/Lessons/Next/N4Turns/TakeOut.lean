import Arche.Lessons.Next.N4Turns.SharedGroups
import Arche.Lessons.Loops.Sphere
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

set_option autoImplicit false

/-! `top.turns.take-out`: what has to be taken out of space to stop a loop. -/

noncomputable section

namespace Arche.Lessons.Next.N4Turns.TakeOut

open scoped unitInterval RealInnerProductSpace
open Set Module
open Arche.Lessons.First.W4Topology.Retracts Arche.Lessons.Loops HomotopyInvariance SharedGroups

/-- `ℝⁿ` with its usual length. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ} (V : Submodule ℝ (E n))

/-- The space without the subspace. -/
abbrev U : Set (E n) := (V : Set (E n))ᶜ

/-- The part of `x` in `V`. -/
def along (x : E n) : E n := V.starProjection x
/-- The part of `x` in the space `W` of all vectors that are orthogonal to `V`. -/
def across (x : E n) : E n := x - along V x

theorem along_mem (x : E n) : along V x ∈ V := V.starProjection_apply_mem x
theorem across_mem (x : E n) : across V x ∈ Vᗮ := V.sub_starProjection_mem_orthogonal x
theorem continuous_along : Continuous (along V) := V.starProjection.continuous
theorem continuous_across : Continuous (across V) := continuous_id.sub (continuous_along V)

/-- `U` consists of the points with `w ≠ 0`. -/
theorem mem_U (x : E n) : x ∈ U V ↔ across V x ≠ 0 := by
  refine not_congr ⟨fun h => ?_, fun h => ?_⟩
  · exact Submodule.disjoint_def.1 V.orthogonal_disjoint _ (V.sub_mem h (along_mem V x))
      (across_mem V x)
  · rw [sub_eq_zero.1 h]; exact along_mem V x

/-- If `w ∈ W` is not zero, then `v + w` is not in `V`. -/
theorem add_mem_U {v w : E n} (hv : v ∈ V) (hw : w ∈ Vᗮ) (h : w ≠ 0) : v + w ∈ U V := fun h' =>
  h (Submodule.disjoint_def.1 V.orthogonal_disjoint _ ((V.add_mem_iff_right hv).1 h') hw)

/-- The unit sphere of `W`, as a subset of `U`. -/
def S : Set (U V) := {x | (x : E n) ∈ Vᗮ ∧ ‖(x : E n)‖ = 1}

theorem across_of_mem {x : E n} (h : x ∈ Vᗮ) : along V x = 0 ∧ across V x = x := by
  have : along V x = 0 := V.starProjection_apply_eq_zero_iff.2 h
  exact ⟨this, by rw [across, this, sub_zero]⟩

/-- Step 1: `S` is a deformation retract of `U`. -/
theorem step1 : IsDeformationRetract (S V) := by
  have pos (x : U V) : 0 < ‖across V x‖ := norm_pos_iff.2 ((mem_U V x).1 x.2)
  have stay (x : U V) (t : I) : (1 - (t : ℝ)) • along V x +
      (1 - (t : ℝ) + t / ‖across V x‖) • across V x ∈ U V :=
    add_mem_U V (V.smul_mem _ (along_mem V x)) (Vᗮ.smul_mem _ (across_mem V x))
      (smul_ne_zero (factor_pos (pos x) t.2.1 t.2.2).ne' ((mem_U V x).1 x.2))
  refine ⟨fun z => ⟨_, stay z.1 z.2⟩, ?_, fun x => ?_, fun x => ?_, fun a ha t => ?_⟩
  · refine Continuous.subtype_mk ?_ _
    have c1 : Continuous fun z : U V × I => along V z.1 :=
      (continuous_along V).comp (continuous_subtypeVal.comp continuous_fst)
    have c2 : Continuous fun z : U V × I => across V z.1 :=
      (continuous_across V).comp (continuous_subtypeVal.comp continuous_fst)
    have ct : Continuous fun z : U V × I => (z.2 : ℝ) := continuous_subtypeVal.comp continuous_snd
    exact ((continuous_const.sub ct).smul c1).add
      (((continuous_const.sub ct).add (ct.div c2.norm fun z => (pos z.1).ne')).smul c2)
  · exact Subtype.ext (by simp [across])
  · constructor
    · simpa using Vᗮ.smul_mem _ (across_mem V x)
    · simp [norm_smul, (pos x).ne']
  · obtain ⟨h0, h1⟩ := across_of_mem V ha.1
    refine Subtype.ext ?_
    dsimp only
    rw [h0, h1, ha.2, smul_zero, zero_add, div_one, sub_add_cancel, one_smul]

theorem unit_mem {w : Vᗮ} (h : ‖(w : E n)‖ = 1) : (w : E n) ∈ U V := by
  simpa using add_mem_U V V.zero_mem w.2 (norm_pos_iff.1 (h ▸ one_pos))

theorem norm_symm {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (ψ : Vᗮ ≃ₗᵢ[ℝ] G)
    (z : Metric.sphere (0 : G) 1) : ‖(ψ.symm z : E n)‖ = 1 :=
  (ψ.symm.norm_map z).trans (mem_sphere_zero_iff_norm.1 z.2)

def toS {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (ψ : Vᗮ ≃ₗᵢ[ℝ] G)
    (z : Metric.sphere (0 : G) 1) : S V :=
  ⟨⟨ψ.symm z, unit_mem V (norm_symm V ψ z)⟩, (ψ.symm z).2, norm_symm V ψ z⟩

theorem norm_of_S {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (ψ : Vᗮ ≃ₗᵢ[ℝ] G)
    (x : S V) : ψ ⟨x.1.1, x.2.1⟩ ∈ Metric.sphere (0 : G) 1 :=
  mem_sphere_zero_iff_norm.2 ((ψ.norm_map _).trans x.2.2)

/-- `S` is homeomorphic to the unit sphere of each space that is isometric to `W`. -/
def sphereHomeo {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (ψ : Vᗮ ≃ₗᵢ[ℝ] G) :
    Metric.sphere (0 : G) 1 ≃ₜ S V where
  toFun := toS V ψ
  invFun x := ⟨ψ ⟨x.1.1, x.2.1⟩, norm_of_S V ψ x⟩
  left_inv z := Subtype.ext (ψ.apply_symm_apply z)
  right_inv x := Subtype.ext (Subtype.ext
    (congrArg (fun w : Vᗮ => (w : E n)) (ψ.symm_apply_apply ⟨x.1.1, x.2.1⟩)))
  continuous_toFun := by
    have h : Continuous fun z : Metric.sphere (0 : G) 1 => (ψ.symm z : E n) :=
      continuous_subtypeVal.comp (ψ.symm.continuous.comp continuous_subtypeVal)
    exact (h.subtype_mk fun z => unit_mem V (norm_symm V ψ z)).subtype_mk _
  continuous_invFun := by
    have h : Continuous fun x : S V => (⟨x.1.1, x.2.1⟩ : Vᗮ) :=
      (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
    exact (ψ.continuous.comp h).subtype_mk _

/-- An isometry of `W` with `ℝᵐ`, where `m` is the dimension of `W`. -/
def coordinates {m : ℕ} (h : finrank ℝ Vᗮ = m) : Vᗮ ≃ₗᵢ[ℝ] E m :=
  ((stdOrthonormalBasis ℝ Vᗮ).reindex (finCongr h)).repr

theorem dimension {k : ℕ} (hk : finrank ℝ V = k) : k + finrank ℝ Vᗮ = n := by
  rw [← hk, V.finrank_add_finrank_orthogonal, finrank_euclideanSpace_fin]

/-- Step 2: `m = 1`. -/
theorem step2 (h : finrank ℝ Vᗮ = 1) : ¬ PreconnectedSpace (U V) := by
  intro hc
  -- a vector `u` of length `1` in `W`
  let u : Vᗮ := (coordinates V h).symm (EuclideanSpace.single 0 1)
  have hu : ‖(u : E n)‖ = 1 := by
    change ‖(coordinates V h).symm _‖ = 1
    rw [LinearIsometryEquiv.norm_map]; simp
  have hu0 : (u : E n) ≠ 0 := norm_pos_iff.1 (hu ▸ one_pos)
  have huu : ⟪(u : E n), (u : E n)⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  -- the function `x ↦ x · u` is never `0` on `U`
  have never (x : U V) : ⟪(x : E n), (u : E n)⟫ ≠ 0 := by
    intro h0
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' u (fun e => hu0 (congrArg Subtype.val e))).1 h
      ⟨across V x, across_mem V x⟩
    have hc : c • (u : E n) = across V x := congrArg Subtype.val hc
    have e : (x : E n) = along V x + across V x := by simp [across]
    rw [e, inner_add_left, (Submodule.mem_orthogonal V _).1 u.2 _ (along_mem V x), zero_add, ← hc,
      inner_smul_left, huu] at h0
    have : c = 0 := by simpa using h0
    rw [this, zero_smul] at hc
    exact (mem_U V x).1 x.2 hc.symm
  let p : U V := ⟨u, by simpa using add_mem_U V V.zero_mem u.2 hu0⟩
  let q : U V := ⟨-u, by simpa using add_mem_U V V.zero_mem (Vᗮ.neg_mem u.2) (neg_ne_zero.2 hu0)⟩
  have cont : Continuous fun x : U V => ⟪(x : E n), (u : E n)⟫ := by fun_prop
  -- the image contains `-1` and `1`, but not `0`
  have image := (isPreconnected_univ (α := U V)).image _ cont.continuousOn
  obtain ⟨x, -, hx⟩ := image.ordConnected.out (mem_image_of_mem _ (mem_univ q))
    (mem_image_of_mem _ (mem_univ p)) (show (0 : ℝ) ∈ Icc _ _ by
      simp only [p, q, inner_neg_left, huu]; norm_num)
  exact never x hx

/-- Step 3: for `m ≥ 2` the sphere `S` is path connected, and so is `U`. -/
theorem connected {m : ℕ} (h : finrank ℝ Vᗮ = m) (hm : 2 ≤ m) (x y : U V) : Joined x y := by
  have rank : 1 < Module.rank ℝ (E m) := by
    rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; exact_mod_cast hm
  have := isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_sphere rank (0 : E m) zero_le_one)
  let φ := sphereHomeo V (coordinates V h)
  refine spread (step1 V) (fun x y => ?_) x y
  have := (PathConnectedSpace.joined (φ.symm x) (φ.symm y)).map φ.continuous
  rwa [φ.apply_symm_apply, φ.apply_symm_apply] at this

/-- The circle is the unit sphere of `ℂ`. -/
def circleHomeo : Circle ≃ₜ Metric.sphere (0 : ℂ) 1 where
  toFun z := ⟨z, mem_sphere_zero_iff_norm.2 (Circle.norm_coe z)⟩
  invFun z := ⟨z, z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  continuous_invFun := Continuous.subtype_mk continuous_subtypeVal _

/-- Step 3 for `m = 2`. -/
theorem step3 (h : finrank ℝ Vᗮ = 2) (a : U V) :
    Nonempty (FundamentalGroup (U V) a ≃* Multiplicative ℤ) :=
  integers (step1 V) (circleHomeo.trans (sphereHomeo V
    ((coordinates V h).trans Complex.orthonormalBasisOneI.repr.symm))) a

/-- Step 3 for `m ≥ 3`. -/
theorem step3' {m : ℕ} (h : finrank ℝ Vᗮ = m) (hm : 3 ≤ m) : Simply (U V) := by
  have conn := connected V h (by omega)
  refine ⟨conn, fun a => ?_⟩
  have := Sphere.sphereSimply hm
  let φ := sphereHomeo V (coordinates V h)
  let s : Metric.sphere (0 : E m) 1 := Classical.arbitrary _
  -- the group of `S`, the group of `U` at a point of `S`, and the group of `U` at `a`
  obtain ⟨e₁⟩ := homeo_group φ s
  obtain ⟨e₂⟩ := retract_group (step1 V) (φ s)
  obtain ⟨p⟩ := conn (φ s) a
  exact ((e₁.trans e₂).trans (BasePoint.transport p)).surjective.subsingleton

/-- Certifies `top.turns.take-out.proof`, parts (a), (b) and (c). -/
theorem takeOut (n k : ℕ) (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hV : finrank ℝ V = k)
    (_ : k < n) :
    (k = n - 1 → ¬ PreconnectedSpace ((V : Set (EuclideanSpace ℝ (Fin n)))ᶜ : Set _)) ∧
    (k + 2 = n → PathConnectedSpace ((V : Set (EuclideanSpace ℝ (Fin n)))ᶜ : Set _) ∧
      ∀ a : ((V : Set (EuclideanSpace ℝ (Fin n)))ᶜ : Set _),
        Nonempty (FundamentalGroup _ a ≃* Multiplicative ℤ)) ∧
    (k + 3 ≤ n → Nonempty ((V : Set (EuclideanSpace ℝ (Fin n)))ᶜ : Set _) ∧
      Simply ((V : Set (EuclideanSpace ℝ (Fin n)))ᶜ : Set _)) := by
  have d := dimension V hV
  have ne : Nonempty (U V) := by
    have : V < ⊤ := lt_top_iff_ne_top.2 fun e => by
      rw [e, finrank_top, finrank_euclideanSpace_fin] at hV; omega
    obtain ⟨x, -, hx⟩ := _root_.exists_mem_notMem_of_lt this
    exact ⟨x, hx⟩
  refine ⟨fun h => step2 V (by omega), fun h => ⟨⟨ne, connected V (m := 2) (by omega) le_rfl⟩,
    step3 V (by omega)⟩, fun h => ⟨ne, step3' V rfl (by omega)⟩⟩

end Arche.Lessons.Next.N4Turns.TakeOut

