import Arche.Lessons.First.W4Topology.Patching
import Arche.Lessons.Loops.Winding
import Arche.Lessons.Topology.Cylinder
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic

set_option autoImplicit false

/-!
Retracts and deformation retracts. The two notions of `top.homotopy.deformation-retract` are written
out here, with a map `H` that is continuous on `X × [0,1]`. Homotopies and homotopy equivalences are
those of `top.homotopy.equivalence`, from `Cylinder`. Mathlib's and TauCeti's own deformation
retracts and contractible spaces are not used. The winding number of `top.gear.winding`, from
`Loops.Winding`, is used only for the circle at the end.
-/

namespace Arche.Lessons.First.W4Topology.Retracts

open Set unitInterval
open Arche.Lessons.Topology

universe u

section Definitions

variable {X : Type u} [TopologicalSpace X]

/-- `r` is a retraction of `X` onto `A`. -/
def IsRetraction (A : Set X) (r : X → X) : Prop :=
  Continuous r ∧ (∀ x, r x ∈ A) ∧ ∀ a ∈ A, r a = a

/-- `A` is a retract of `X`. -/
def IsRetract (A : Set X) : Prop := ∃ r : X → X, IsRetraction A r

/-- `H` deforms `X` into `A`; the points of `A` stay where they are at all times. -/
def IsDeformation (A : Set X) (H : X × I → X) : Prop :=
  Continuous H ∧ (∀ x, H (x, 0) = x) ∧ (∀ x, H (x, 1) ∈ A) ∧ ∀ a ∈ A, ∀ t, H (a, t) = a

/-- `A` is a deformation retract of `X`. -/
def IsDeformationRetract (A : Set X) : Prop := ∃ H : X × I → X, IsDeformation A H

variable {A : Set X} {H : X × I → X}

/-- The last moment of a deformation is a retraction. -/
theorem IsDeformation.retraction (hH : IsDeformation A H) : IsRetraction A fun x => H (x, 1) :=
  ⟨hH.1.comp (continuous_id.prodMk continuous_const), hH.2.2.1, fun a ha => hH.2.2.2 a ha 1⟩

/-- Step 1: the last moment as a map into `A`, continuous by `top.built.subspace-map`, part (b). -/
def last (hH : IsDeformation A H) : C(X, A) :=
  ⟨fun x => ⟨H (x, 1), hH.2.2.1 x⟩, (Subspaces.continuous_iff A _).2 hH.retraction.1⟩

/-- The inclusion of `A` in `X`. -/
def inclusion (A : Set X) : C(A, X) := ⟨(↑), Subspaces.continuous_inclusion A⟩

/-- Step 1: `r` is a homotopy inverse of the inclusion. -/
theorem last_isHomotopyInverse (hH : IsDeformation A H) :
    Cylinder.IsHomotopyInverse (inclusion A) (last hH) := by
  constructor
  · -- `r ∘ i` is the identity of `A`, and equal maps are homotopic
    have h : (last hH).comp (inclusion A) = ContinuousMap.id A :=
      ContinuousMap.ext fun a => Subtype.ext (hH.2.2.2 a a.2 1)
    rw [h]
    exact ⟨Cylinder.stay⟩
  · -- `H` run backwards leads from `i ∘ r` to the identity of `X`
    refine ⟨⟨⟨fun z => H (z.1, σ z.2),
      hH.1.comp (continuous_fst.prodMk (continuous_symm.comp continuous_snd))⟩, fun x => ?_,
      fun x => ?_⟩⟩
    · change H (x, σ 0) = H (x, 1)
      rw [symm_zero]
    · change H (x, σ 1) = x
      rw [symm_one, hH.2.1]

end Definitions

section Twice

variable {X : Type u} [TopologicalSpace X] {B : Set X} {A : Set B}

/-- A real number brought into `[0,1]`; numbers of `[0,1]` are not changed. -/
noncomputable def clamp (s : ℝ) : I := projIcc 0 1 zero_le_one s

theorem continuous_clamp : Continuous clamp := continuous_projIcc (h := zero_le_one)

theorem clamp_of_le {s : ℝ} (h : s ≤ 0) : clamp s = 0 := projIcc_of_le_left _ h

theorem clamp_of_ge {s : ℝ} (h : 1 ≤ s) : clamp s = 1 := projIcc_of_right_le _ h

/-- On `[0,1]` nothing is changed, so `twice` below is the map of the prose. -/
theorem clamp_of_mem {s : ℝ} (h : s ∈ Icc (0 : ℝ) 1) : clamp s = ⟨s, h⟩ := projIcc_of_mem _ h

open Classical in
/-- Step 2: first `H` at double speed, then `K` at double speed. -/
noncomputable def twice (H : X × I → X) (hB : ∀ x, H (x, 1) ∈ B) (K : B × I → B) (z : X × I) : X :=
  if (z.2 : ℝ) ≤ 1 / 2 then H (z.1, clamp (2 * z.2))
  else K (⟨H (z.1, 1), hB z.1⟩, clamp (2 * z.2 - 1))

variable {H : X × I → X} {K : B × I → B}

omit [TopologicalSpace X] in
theorem twice_early (hB : ∀ x, H (x, 1) ∈ B) {z : X × I} (h : (z.2 : ℝ) ≤ 1 / 2) :
    twice H hB K z = H (z.1, clamp (2 * z.2)) := ite_eq_left h

omit [TopologicalSpace X] in
/-- At the time `1/2` both formulas give `r(x)`, so the second one holds from `1/2` on. -/
theorem twice_late (hB : ∀ x, H (x, 1) ∈ B) (hK : ∀ b, K (b, 0) = b) {z : X × I}
    (h : 1 / 2 ≤ (z.2 : ℝ)) :
    twice H hB K z = K (⟨H (z.1, 1), hB z.1⟩, clamp (2 * z.2 - 1)) := by
  rcases h.eq_or_lt with h | h
  · rw [twice_early hB h.symm.le, clamp_of_ge (by linarith), clamp_of_le (by linarith), hK]
  · exact ite_eq_right h.not_ge

/-- Step 2: `L` is continuous, by patching along two closed pieces. -/
theorem continuous_twice (hH : IsDeformation B H) (hK : IsDeformation A K) :
    Continuous (twice H hH.2.2.1 K) := by
  let P : Bool → Set (X × I) := fun j =>
    bif j then {z | (z.2 : ℝ) ≤ 1 / 2} else {z | 1 / 2 ≤ (z.2 : ℝ)}
  have time : Continuous fun z : X × I => (z.2 : ℝ) := continuous_subtypeVal.comp continuous_snd
  have cover : ⋃ j, P j = univ := by
    refine eq_univ_of_forall fun z => mem_iUnion.2 ?_
    rcases le_total (z.2 : ℝ) (1 / 2) with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  have closed (j : Bool) : IsClosed (P j) := by
    cases j
    · exact isClosed_le continuous_const time
    · exact isClosed_le time continuous_const
  refine ((Patching.patching _ _ Bool P cover (.inr ⟨finite_range P, closed⟩)).1 _).2 fun j => ?_
  cases j
  · have h : (P false).domRestrict (twice H hH.2.2.1 K) = (P false).domRestrict fun z =>
        (K (last hH z.1, clamp (2 * z.2 - 1)) : X) :=
      funext fun z => twice_late hH.2.2.1 hK.2.1 z.2
    rw [h]
    exact Patching.continuous_restrict ((Subspaces.continuous_inclusion B).comp (hK.1.comp
      (((last hH).continuous.comp continuous_fst).prodMk
        (continuous_clamp.comp ((continuous_const.mul time).sub continuous_const))))) _
  · have h : (P true).domRestrict (twice H hH.2.2.1 K) = (P true).domRestrict fun z =>
        H (z.1, clamp (2 * z.2)) := funext fun z => twice_early hH.2.2.1 z.2
    rw [h]
    exact Patching.continuous_restrict (hH.1.comp
      (continuous_fst.prodMk (continuous_clamp.comp (continuous_const.mul time)))) _

/-- Step 2: `L` deforms `X` into `A`. -/
theorem isDeformation_twice (hH : IsDeformation B H) (hK : IsDeformation A K) :
    IsDeformation ((↑) '' A : Set X) (twice H hH.2.2.1 K) := by
  refine ⟨continuous_twice hH hK, fun x => ?_, fun x => ?_, ?_⟩
  · rw [twice_early _ (by norm_num), clamp_of_le (by norm_num), hH.2.1]
  · rw [twice_late _ hK.2.1 (by norm_num), clamp_of_ge (by norm_num)]
    exact mem_image_of_mem _ (hK.2.2.1 _)
  · rintro _ ⟨a, ha, rfl⟩ t
    rcases le_total (t : ℝ) (1 / 2) with h | h
    · rw [twice_early _ h]
      exact hH.2.2.2 a a.2 _
    · have hr : (⟨H (a, 1), hH.2.2.1 a⟩ : B) = a := Subtype.ext (hH.2.2.2 a a.2 1)
      rw [twice_late _ hK.2.1 h]
      change ((K (⟨H (a, 1), hH.2.2.1 a⟩, clamp (2 * t - 1)) : B) : X) = a
      rw [hr, hK.2.2.2 a ha]

end Twice

section Segments

variable {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}

/-- If the segments from `x` to `r(x)` lie in `X`, the points of `X` can move along them. This is
used for step 3, with `r` constant, and for convex sets. -/
theorem isDeformation_segments {A : Set X} {r : X → X} (hr : IsRetraction A r)
    (hX : ∀ (x : X) (t : I),
      (1 - (t : ℝ)) • (x : EuclideanSpace ℝ (Fin n)) + (t : ℝ) • (r x : _) ∈ X) :
    IsDeformation A fun z : X × I => ⟨_, hX z.1 z.2⟩ := by
  have time : Continuous fun z : X × I => (z.2 : ℝ) := continuous_subtypeVal.comp continuous_snd
  refine ⟨(Subspaces.continuous_iff X _).2 ?_, fun x => ?_, fun x => ?_, fun a ha t => ?_⟩
  · exact ((continuous_const.sub time).smul (continuous_subtypeVal.comp continuous_fst)).add
      (time.smul (continuous_subtypeVal.comp (hr.1.comp continuous_fst)))
  · exact Subtype.ext (by simp)
  · convert hr.2.1 x using 1
    exact Subtype.ext (by simp)
  · refine Subtype.ext ?_
    change (1 - (t : ℝ)) • (a : EuclideanSpace ℝ (Fin n)) + (t : ℝ) • (r a : _) = a
    rw [hr.2.2 a ha, ← add_smul, sub_add_cancel, one_smul]

/-- A constant map is a retraction onto its value. -/
theorem isRetraction_const {Y : Type u} [TopologicalSpace Y] (c : Y) :
    IsRetraction {c} fun _ => c :=
  ⟨continuous_const, fun _ => rfl, fun _ ha => ha.symm⟩

/-- Step 3: `H(x,t) = (1-t)x + tc`, a point of the segment from `c` to `x`. -/
theorem star (c : X) (h : ∀ x ∈ X, segment ℝ (c : EuclideanSpace ℝ (Fin n)) x ⊆ X) :
    IsDeformationRetract ({c} : Set X) :=
  ⟨_, isDeformation_segments (isRetraction_const c) fun x t =>
    h x x.2 ⟨t, 1 - t, t.2.1, sub_nonneg.2 t.2.2, by ring, add_comm _ _⟩⟩

/-- Step 4: the factor in brackets is positive. -/
theorem factor_pos {s t : ℝ} (hs : 0 < s) (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 < 1 - t + t / s := by
  rcases h0.eq_or_lt with rfl | h
  · norm_num
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 h1) (div_pos h hs)

/-- Step 4: the two forms of the formula. -/
theorem radial_eq (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    (1 - t) • x + t • (‖x‖⁻¹ • x) = (1 - t + t / ‖x‖) • x := by
  rw [smul_smul, ← add_smul, div_eq_mul_inv]

/-- Step 4: every point moves on its ray to the sphere, and does not meet `0`. -/
theorem sphere (n : ℕ) : IsDeformationRetract
    ({x | ‖(x : EuclideanSpace ℝ (Fin n))‖ = 1} : Set ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n)))) := by
  have norm_pos (x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n)))) :
      0 < ‖(x : EuclideanSpace ℝ (Fin n))‖ := norm_pos_iff.2 x.2
  have avoid (x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n)))) (t : I) :
      (1 - (t : ℝ)) • (x : EuclideanSpace ℝ (Fin n)) +
        (t : ℝ) • (‖(x : EuclideanSpace ℝ (Fin n))‖⁻¹ • (x : EuclideanSpace ℝ (Fin n))) ∈
          ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [radial_eq]
    exact smul_ne_zero (factor_pos (norm_pos x) t.2.1 t.2.2).ne' x.2
  refine ⟨fun z => ⟨_, avoid z.1 z.2⟩, (Subspaces.continuous_iff _ _).2 ?_, fun x => ?_,
    fun x => ?_, fun a ha t => ?_⟩
  · have time : Continuous fun z : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) × I => (z.2 : ℝ) :=
      continuous_subtypeVal.comp continuous_snd
    have point : Continuous fun z : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) × I =>
        (z.1 : EuclideanSpace ℝ (Fin n)) := continuous_subtypeVal.comp continuous_fst
    exact ((continuous_const.sub time).smul point).add
      (time.smul ((point.norm.inv₀ fun z => (norm_pos z.1).ne').smul point))
  · exact Subtype.ext (by simp)
  · change ‖(1 - ((1 : I) : ℝ)) • (x : EuclideanSpace ℝ (Fin n)) + ((1 : I) : ℝ) •
      (‖(x : EuclideanSpace ℝ (Fin n))‖⁻¹ • (x : EuclideanSpace ℝ (Fin n)))‖ = 1
    rw [Icc.coe_one, sub_self, zero_smul, zero_add, one_smul, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_pos x).ne']
  · refine Subtype.ext ?_
    have ha : ‖(a : EuclideanSpace ℝ (Fin n))‖ = 1 := ha
    change (1 - (t : ℝ)) • (a : EuclideanSpace ℝ (Fin n)) +
      (t : ℝ) • (‖(a : EuclideanSpace ℝ (Fin n))‖⁻¹ • (a : EuclideanSpace ℝ (Fin n))) = a
    rw [radial_eq, ha, div_one, sub_add_cancel, one_smul]

end Segments

/-- Certifies `top.homotopy.deformation.proof`, parts (a) to (d). -/
theorem deformation :
    -- (a) the inclusion is a homotopy equivalence, and the last moment is an inverse
    (∀ (X : Type u) [TopologicalSpace X] (A : Set X), IsDeformationRetract A →
      Cylinder.IsHomotopyEquivalence (inclusion A)) ∧
    -- (b) `A ⊆ B ⊆ X`, where `A` is seen in `B` as `{b | b ∈ A}`
    (∀ (X : Type u) [TopologicalSpace X] (A B : Set X), A ⊆ B → IsDeformationRetract B →
      IsDeformationRetract ({b | (b : X) ∈ A} : Set B) → IsDeformationRetract A) ∧
    -- (c)
    (∀ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))) (c : X),
      (∀ x ∈ X, segment ℝ (c : EuclideanSpace ℝ (Fin n)) x ⊆ X) →
        IsDeformationRetract ({c} : Set X)) ∧
    -- (d)
    ∀ n : ℕ, IsDeformationRetract
      ({x | ‖(x : EuclideanSpace ℝ (Fin n))‖ = 1} :
        Set ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n)))) := by
  refine ⟨fun X _ A ⟨H, hH⟩ => ⟨last hH, last_isHomotopyInverse hH⟩, ?_,
    fun n X c h => star c h, sphere⟩
  rintro X _ A B hAB ⟨H, hH⟩ ⟨K, hK⟩
  have hA : ((↑) '' ({b | (b : X) ∈ A} : Set B) : Set X) = A := by
    ext x
    exact ⟨fun ⟨b, hb, h⟩ => h ▸ hb, fun hx => ⟨⟨x, hAB hx⟩, hx, rfl⟩⟩
  exact ⟨_, hA ▸ isDeformation_twice hH hK⟩

/-- In a deformation the point `x` moves along the path `t ↦ H(x,t)`, which ends in `A`. -/
theorem joined {X : Type u} [TopologicalSpace X] {A : Set X} {H : X × I → X}
    (hH : IsDeformation A H) (x : X) : Joined x (H (x, 1)) :=
  ⟨⟨⟨fun t => H (x, t), hH.1.comp (continuous_const.prodMk continuous_id)⟩, hH.2.1 x, rfl⟩⟩

/-- No path in the two-point space leads from `1` to `0`: as a real function it would take the value
`1/2`. -/
theorem no_path (p : I → Fin 2) (hp : Continuous p) (h0 : p 0 = 1) : p 1 ≠ 0 := by
  intro h1
  have real : Continuous fun t => ((p t : ℕ) : ℝ) :=
    (continuous_of_discreteTopology (f := fun i : Fin 2 => ((i : ℕ) : ℝ))).comp hp
  obtain ⟨t, ht⟩ := intermediate_value_univ (1 : I) 0 real
    (show (1 / 2 : ℝ) ∈ Icc (((p 1 : Fin 2) : ℕ) : ℝ) (((p 0 : Fin 2) : ℕ) : ℝ) by
      rw [h0, h1]; norm_num)
  -- `1/2` is not a point of the space
  have half (i : Fin 2) : ((i : ℕ) : ℝ) ≠ 1 / 2 := by fin_cases i <;> norm_num
  exact half _ ht

/-- On the circle there are paths from every point to `1`, but they cannot be chosen continuously:
after division by the path of `1`, they would deform the loop that runs around once into the constant
loop, and the winding numbers `1` and `0` would be equal. -/
theorem circle_no_choice :
    ¬ ∃ H : Circle × I → Circle, Continuous H ∧ (∀ x, H (x, 0) = x) ∧ ∀ x, H (x, 1) = 1 := by
  rintro ⟨H, hc, h0, h1⟩
  let p := Loops.Winding.film 1
  have hom : p.Homotopic (Loops.Winding.film 0) := by
    refine ⟨{ toFun := fun z => H (p z.2, z.1) / H (1, z.1)
              continuous_toFun := (hc.comp ((p.continuous.comp continuous_snd).prodMk
                continuous_fst)).div' (hc.comp (continuous_const.prodMk continuous_fst))
              map_zero_left := fun s => ?_
              map_one_left := fun s => ?_
              prop' := fun t s hs => ?_ }⟩
    · change H (p s, 0) / H (1, 0) = p s
      rw [h0, h0, div_one]
    · change H (p s, 1) / H (1, 1) = Loops.Winding.film 0 s
      rw [h1, h1, div_one]
      simp [Loops.Winding.film]
    · change H (p s, t) / H (1, t) = p s
      have hs : p s = 1 := by
        rcases hs with rfl | rfl
        · exact p.source
        · exact p.target
      rw [hs, div_self']
  have h := Loops.Winding.invariant _ _ hom
  rw [Loops.Winding.winds, Loops.Winding.winds] at h
  exact one_ne_zero h

/-- Certifies `top.homotopy.false-retract.witness`: the space with two points, the refutation of the
claim, the case of convex sets, the circle, and the path components. -/
theorem false_retract :
    -- the constant map is a retraction onto `{0}`, and there is no deformation into `{0}`
    (DiscreteTopology (Fin 2) ∧ IsRetraction ({0} : Set (Fin 2)) (fun _ => 0) ∧
      ¬ ∃ H : Fin 2 × I → Fin 2, IsDeformation {0} H) ∧
    (¬ ∀ (X : Type) [TopologicalSpace X] (A : Set X), IsRetract A → IsDeformationRetract A) ∧
    -- here no path leads from `1` to `r(1) = 0`
    ¬ Joined (1 : Fin 2) 0 ∧
    -- in a convex set `H(x,t) = (1-t)x + t r(x)` fills in the moments between
    (∀ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))), Convex ℝ X → ∀ (A : Set X) (r : X → X),
      IsRetraction A r → ∃ H : X × I → X, IsDeformation A H ∧ (∀ x, H (x, 1) = r x) ∧
        ∀ x t, (H (x, t) : EuclideanSpace ℝ (Fin n)) =
          (1 - (t : ℝ)) • (x : EuclideanSpace ℝ (Fin n)) + (t : ℝ) • (r x : _)) ∧
    -- on the circle there are paths from `x` to `r(x) = 1`, but no continuous choice of them
    (IsRetraction ({1} : Set Circle) (fun _ => 1) ∧ (∀ x : Circle, Joined x 1) ∧
      ¬ ∃ H : Circle × I → Circle, Continuous H ∧ (∀ x, H (x, 0) = x) ∧ ∀ x, H (x, 1) = 1) ∧
    -- each point moves along a path into `A`, so `A` meets every path component
    ∀ (X : Type u) [TopologicalSpace X] (A : Set X),
      (∀ H, IsDeformation A H → ∀ x, Continuous (fun t => H (x, t)) ∧ Joined x (H (x, 1))) ∧
      (IsDeformationRetract A → ∀ x : X, (A ∩ pathComponent x).Nonempty) := by
  have none : ¬ ∃ H : Fin 2 × I → Fin 2, IsDeformation {0} H := fun ⟨H, hH⟩ =>
    no_path (fun t => H (1, t)) (hH.1.comp (continuous_const.prodMk continuous_id)) (hH.2.1 1)
      (hH.2.2.1 1)
  refine ⟨⟨inferInstance, isRetraction_const 0, none⟩,
    fun h => none (h (Fin 2) {0} ⟨_, isRetraction_const 0⟩),
    fun ⟨p⟩ => no_path p p.continuous p.source p.target, fun n X hX A r hr => ?_,
    ⟨isRetraction_const 1, fun x => ?_, circle_no_choice⟩,
    fun X _ A => ⟨fun H hH x => ⟨hH.1.comp (continuous_const.prodMk continuous_id), joined hH x⟩,
      fun ⟨H, hH⟩ x => ⟨H (x, 1), hH.2.2.1 x, joined hH x⟩⟩⟩
  · exact ⟨_, isDeformation_segments hr fun x t =>
      hX x.2 (r x).2 (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _),
      fun x => Subtype.ext (by simp), fun _ _ => rfl⟩
  · -- the path `s ↦ exp(i(1-s)a)`, where `x = exp(i a)`
    obtain ⟨a, rfl⟩ := Circle.exp_surjective x
    exact ⟨⟨⟨fun s => Circle.exp ((1 - (s : ℝ)) * a), Circle.exp.continuous.comp
      ((continuous_const.sub continuous_subtypeVal).mul continuous_const)⟩, by simp, by simp⟩⟩

end Arche.Lessons.First.W4Topology.Retracts
