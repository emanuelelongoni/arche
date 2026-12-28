import Arche.Lessons.First.G1Infinity.TwoEnds
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false

namespace Arche.Developments.TwoRails.Claim3

/-!
Certificate for the claim `m3` of `dev.geo.infinity.height.two-rails`, stated in the section "One end
or two?" and in its pause.

From the certificate of `geo.infinity.false-two-ends.witness`: `IsLine K F` says that `F = P + Kv`
with `v ≠ 0`. For the plane `ℝ²` the set `extend F` is the line `F` with its new points, the
half-directions in which one can run along `F`; a half-direction is a vector `v ≠ 0` up to a positive
factor, Mathlib's `Module.Ray`. The same with one new point for each direction `Kv`, a point of
`ℙ(V)`, is defined here for every field.
-/

open Module LinearAlgebra.Projectivization
open Arche.Lessons.First.G1Affine.Meet (flat mem_flat self_mem_flat flat_eq_of_mem vsub_mem)
open Arche.Lessons.First.G1Infinity.TwoEnds (IsLine Plane extend parallel_twice_others_once
  ray_ne_neg)

section OnePoint
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The directions `Kw` of the line `F`: with a point `P` the line contains `P + u` for all `u` in
`Kw`. -/
def directions (F : Set V) : Set (ℙ K V) := {p | ∀ P ∈ F, ∀ u ∈ p.submodule, u +ᵥ P ∈ F}

/-- The line `F` with one new point for its direction. -/
def extendOne (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V] (F : Set V) :
    Set (V ⊕ ℙ K V) := Sum.inl '' F ∪ Sum.inr '' directions F

/-- The line `P + Kv` has exactly the direction `Kv`. -/
theorem directions_line (P : V) {v : V} (hv : v ≠ 0) :
    directions (flat P (K ∙ v)) = {Projectivization.mk K v hv} := by
  ext p
  induction p using Projectivization.ind with
  | h w hw =>
    rw [Set.mem_singleton_iff, Projectivization.mk_eq_mk_iff', ← Submodule.mem_span_singleton]
    constructor
    · intro h
      have := h P (self_mem_flat P _) w (by
        rw [Projectivization.submodule_mk]; exact Submodule.mem_span_singleton_self w)
      simpa using mem_flat.1 this
    · intro h Q hQ u hu
      rw [Projectivization.submodule_mk] at hu
      rw [flat_eq_of_mem hQ]
      exact ⟨u, (Submodule.span_singleton_le_iff_mem _ _).2 h hu, rfl⟩

theorem extendOne_inter (F G : Set V) :
    extendOne K F ∩ extendOne K G =
      Sum.inl '' (F ∩ G) ∪ Sum.inr '' (directions F ∩ directions G) := by
  ext p
  rcases p with p | r <;> simp [extendOne]

/-- In a plane, any two different lines with one new point each have exactly one common point. -/
theorem one_common_point (hV : finrank K V = 2) {F G : Set V} (hF : IsLine K F) (hG : IsLine K G)
    (hne : F ≠ G) : ∃! p, p ∈ extendOne K F ∩ extendOne K G := by
  obtain ⟨P, v, hv, rfl⟩ := hF
  obtain ⟨Q, w, hw, rfl⟩ := hG
  rw [extendOne_inter, directions_line P hv, directions_line Q hw]
  by_cases h : Projectivization.mk K v hv = Projectivization.mk K w hw
  · -- the same direction: no old common point
    have hs : K ∙ v = K ∙ w := by
      rw [← Projectivization.submodule_mk v hv, h, Projectivization.submodule_mk]
    have h0 : flat P (K ∙ v) ∩ flat Q (K ∙ w) = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun R hR => hne ?_
      rw [flat_eq_of_mem hR.1, flat_eq_of_mem hR.2, hs]
    rw [h0, h]
    exact ⟨Sum.inr (Projectivization.mk K w hw), by simp, by simp⟩
  · -- different directions: one old common point and no new one
    have zero : (K ∙ v) ⊓ (K ∙ w) = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun u hu => by_contra fun h0 => h ?_
      have key : ∀ {x : V} (hx : x ≠ 0), u ∈ K ∙ x →
          Projectivization.mk K u h0 = Projectivization.mk K x hx := fun hx hu =>
        (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 (Submodule.mem_span_singleton.1 hu)
      exact (key hv hu.1).symm.trans (key hw hu.2)
    have hs : K ∙ v ≠ K ∙ w := by
      intro e
      rw [← e, inf_idem] at zero
      exact hv (Submodule.span_singleton_eq_bot.1 zero)
    obtain ⟨R, hR⟩ : (flat P (K ∙ v) ∩ flat Q (K ∙ w)).Nonempty :=
      Set.ne_empty_iff_nonempty.1 fun h0 => hs
        ((Arche.Lessons.First.G1Affine.Meet.what_is_true P Q _ _).2.1 hV
          (finrank_span_singleton hv) (finrank_span_singleton hw) h0)
    have one : flat P (K ∙ v) ∩ flat Q (K ∙ w) = {R} := by
      refine Set.eq_singleton_iff_unique_mem.2 ⟨hR, fun S hS => vsub_eq_zero_iff_eq.1 ?_⟩
      exact (Submodule.eq_bot_iff _).1 zero _ ⟨vsub_mem hR.1 hS.1, vsub_mem hR.2 hS.2⟩
    have none : ({Projectivization.mk K v hv} : Set (ℙ K V)) ∩ {Projectivization.mk K w hw} = ∅ :=
      Set.singleton_inter_eq_empty.2 h
    rw [one, none]
    exact ⟨Sum.inl R, by simp, by simp⟩

end OnePoint

/-- Two lines of `ℝ²` cross: they are different and have a common point. -/
def Cross (F G : Set Plane) : Prop := F ≠ G ∧ (F ∩ G).Nonempty

/-- Two different lines of `ℝ²` are parallel: they have no common point. -/
def Apart (F G : Set Plane) : Prop := F ∩ G = ∅

/-- Lines with two new points each: one common point if they cross, two if they are parallel. -/
theorem two_ends {F G : Set Plane} (hF : IsLine ℝ F) (hG : IsLine ℝ G) :
    (Cross F G → (extend F ∩ extend G).ncard = 1) ∧
    (Apart F G → (extend F ∩ extend G).ncard = 2) := by
  obtain ⟨P, v, hv, rfl⟩ := hF
  obtain ⟨Q, w, hw, rfl⟩ := hG
  obtain ⟨par, cross⟩ := parallel_twice_others_once P Q hv hw
  constructor
  · rintro ⟨hne, R, hR⟩
    obtain ⟨S, hS⟩ := cross fun h => hne (by rw [flat_eq_of_mem hR.1, flat_eq_of_mem hR.2, h])
    rw [hS, Set.ncard_singleton]
  · intro h
    have hdim : finrank ℝ Plane = 2 := by rw [finrank_prod, finrank_self]
    have hs := (Arche.Lessons.First.G1Affine.Meet.what_is_true P Q _ _).2.1 hdim
      (finrank_span_singleton hv) (finrank_span_singleton hw) h
    have hne : flat P (ℝ ∙ v) ≠ flat Q (ℝ ∙ w) := by
      intro e
      rw [Apart, ← e, Set.inter_self] at h
      exact (h ▸ self_mem_flat P (ℝ ∙ v) : P ∈ (∅ : Set Plane))
    rw [par hs hne, Set.ncard_pair fun e => ray_ne_neg hv (Sum.inr_injective e)]

/-- The space `ℝ³` with the usual length. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The half-line from `0` through `v`, without its end `0`: the positive multiples of `v`. -/
def halfLine (v : Space) : Set Space := {w | ∃ t : ℝ, 0 < t ∧ w = t • v}

/-- The half-line through `v ≠ 0` contains exactly one point of the unit sphere. -/
theorem halfLine_sphere {v : Space} (hv : v ≠ 0) :
    halfLine v ∩ Metric.sphere 0 1 = {‖v‖⁻¹ • v} := by
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  ext w
  rw [Set.mem_inter_iff, mem_sphere_zero_iff_norm, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, h⟩
    rw [norm_smul, Real.norm_of_nonneg ht.le] at h
    rw [eq_inv_of_mul_eq_one_left h]
  · rintro rfl
    refine ⟨⟨_, inv_pos.2 hn, rfl⟩, ?_⟩
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']

/-- Sending a point of the unit sphere to its half-line is a bijection onto the half-lines. -/
theorem sphere_bijOn :
    Set.BijOn halfLine (Metric.sphere 0 1) {H | ∃ v : Space, v ≠ 0 ∧ H = halfLine v} := by
  have ne : ∀ u ∈ Metric.sphere (0 : Space) 1, u ≠ 0 := by
    rintro _ hu rfl
    simp at hu
  have self : ∀ u : Space, u ∈ halfLine u := fun u => ⟨1, one_pos, (one_smul ℝ u).symm⟩
  refine ⟨fun u hu => ⟨u, ne u hu, rfl⟩, fun u hu w hw e => ?_, ?_⟩
  · have h1 : u ∈ halfLine w ∩ Metric.sphere 0 1 := ⟨e ▸ self u, hu⟩
    have h2 : w ∈ halfLine w ∩ Metric.sphere 0 1 := ⟨self w, hw⟩
    rw [halfLine_sphere (ne w hw)] at h1 h2
    exact h1.trans h2.symm
  · rintro _ ⟨v, hv, rfl⟩
    have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hu : ‖v‖⁻¹ • v ∈ halfLine v ∩ Metric.sphere 0 1 := by
      rw [halfLine_sphere hv]; rfl
    refine ⟨_, hu.2, ?_⟩
    ext w
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t * ‖v‖⁻¹, mul_pos ht (inv_pos.2 hn), smul_smul _ _ _⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t * ‖v‖, mul_pos ht hn, by rw [smul_smul, mul_assoc, mul_inv_cancel₀ hn.ne', mul_one]⟩

/-! ### The ground as the lower half of the sphere

The space has the coordinates `(h, x, y)` with the numbers `0, 1, 2`, and the height `h` is counted
downwards. -/

/-- The shift `(0, v)` of the ground, as a vector of height `0`. -/
def shift : Plane →ₗ[ℝ] Space where
  toFun v := !₂[0, v.1, v.2]
  map_add' v w := by ext i; fin_cases i <;> simp
  map_smul' c v := by ext i; fin_cases i <;> simp

/-- The point `(1, x, y)` of the ground. -/
def onGround (p : Plane) : Space := !₂[1, p.1, p.2]

/-- The point of the unit sphere in which a turning head sees the point `(x, y)` of the ground. -/
noncomputable def seen (p : Plane) : Space := ‖onGround p‖⁻¹ • onGround p

/-- The vector `v` of the ground divided by its length, as a point of height `0`. -/
noncomputable def unit (v : Plane) : Space := ‖shift v‖⁻¹ • shift v

/-- The points of the sphere that the points of the line `F` come near to if one runs along `F` for
ever, in one of the two ways. -/
def endsOnSphere (F : Set Plane) : Set Space :=
  {e | ∃ (P v : Plane), v ≠ 0 ∧ F = flat P (ℝ ∙ v) ∧
    Filter.Tendsto (fun t : ℝ => seen (P + t • v)) Filter.atTop (nhds e)}

theorem onGround_ne (p : Plane) : onGround p ≠ 0 := fun h => by
  have := congrArg (fun w : Space => w 0) h
  simp [onGround] at this

theorem shift_injective : Function.Injective shift := fun v w h => by
  have h1 := congrArg (fun w : Space => w 1) h
  have h2 := congrArg (fun w : Space => w 2) h
  exact Prod.ext h1 h2

theorem shift_ne {v : Plane} (hv : v ≠ 0) : shift v ≠ 0 :=
  fun h => hv (shift_injective (h.trans (map_zero shift).symm))

theorem norm_unit {v : Plane} (hv : v ≠ 0) : ‖unit v‖ = 1 := by
  rw [unit, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (shift_ne hv))]

theorem unit_height (v : Plane) : unit v 0 = 0 := by simp [unit, shift]

theorem norm_shift (v : Plane) : ‖shift v‖ = √(v.1 ^ 2 + v.2 ^ 2) := by
  simp [EuclideanSpace.norm_eq, shift, Fin.sum_univ_three]

theorem unit_neg (v : Plane) : unit (-v) = -unit v := by
  rw [unit, unit, map_neg, norm_neg, smul_neg]

theorem unit_ne_neg {v : Plane} (hv : v ≠ 0) : unit v ≠ -unit v := fun h => by
  have h0 := norm_unit hv
  have h2 : (2 : ℝ) • unit v = 0 := by
    rw [two_smul]
    nth_rw 1 [h]
    exact neg_add_cancel _
  rw [(smul_eq_zero.1 h2).resolve_left two_ne_zero, norm_zero] at h0
  exact zero_ne_one h0

/-- A positive factor does not change the point on the sphere. -/
theorem normalize_smul {t : ℝ} (ht : 0 < t) (w : Space) : ‖t • w‖⁻¹ • t • w = ‖w‖⁻¹ • w := by
  rw [norm_smul, Real.norm_of_nonneg ht.le, smul_smul]
  congr 1
  field_simp

/-- The points of the ground are seen in exactly the points of the sphere with `h > 0`. -/
theorem seen_bijOn : Set.BijOn seen Set.univ {u | u ∈ Metric.sphere (0 : Space) 1 ∧ 0 < u 0} := by
  have hn : ∀ p, 0 < ‖onGround p‖ := fun p => norm_pos_iff.2 (onGround_ne p)
  refine ⟨fun p _ => ⟨?_, ?_⟩, fun p _ q _ e => ?_, ?_⟩
  · rw [mem_sphere_zero_iff_norm, seen, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hn p).ne']
  · simp [seen, onGround]
  · have e0 := congrArg (fun w : Space => w 0) e
    have e1 := congrArg (fun w : Space => w 1) e
    have e2 := congrArg (fun w : Space => w 2) e
    simp only [seen, onGround, PiLp.smul_apply, smul_eq_mul] at e0 e1 e2
    simp only [Matrix.cons_val, mul_one] at e0 e1 e2
    have h := (inv_pos.2 (hn q)).ne'
    unfold onGround at h
    rw [e0] at e1 e2
    exact Prod.ext (mul_left_cancel₀ h e1) (mul_left_cancel₀ h e2)
  · rintro u ⟨hu, h0⟩
    refine ⟨(u 1 / u 0, u 2 / u 0), trivial, ?_⟩
    have e : onGround (u 1 / u 0, u 2 / u 0) = (u 0)⁻¹ • u := by
      ext i
      fin_cases i <;> simp [onGround, h0.ne', div_eq_inv_mul]
    rw [seen, e, normalize_smul (inv_pos.2 h0), mem_sphere_zero_iff_norm.1 hu, inv_one, one_smul]

/-- If one runs along `P + tv`, the point on the sphere comes as near as one likes to `v/|v|`. -/
theorem seen_tendsto (P : Plane) {v : Plane} (hv : v ≠ 0) :
    Filter.Tendsto (fun t : ℝ => seen (P + t • v)) Filter.atTop (nhds (unit v)) := by
  have h1 : Filter.Tendsto (fun t : ℝ => t⁻¹ • onGround P + shift v) Filter.atTop
      (nhds (shift v)) := by
    simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const (onGround P)).add_const (shift v)
  refine ((h1.norm.inv₀ (norm_ne_zero_iff.2 (shift_ne hv))).smul h1).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with t ht
  have e : onGround (P + t • v) = t • (t⁻¹ • onGround P + shift v) := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    ext i
    fin_cases i <;> simp [onGround, shift]
  rw [seen, e, normalize_smul ht]

/-- Two vectors give the same point `v/|v|` exactly if each is a positive multiple of the other. -/
theorem unit_eq_iff {v w : Plane} (hv : v ≠ 0) (hw : w ≠ 0) :
    unit v = unit w ↔ rayOfNeZero ℝ v hv = rayOfNeZero ℝ w hw := by
  rw [ray_eq_iff, ← shift_injective.sameRay_map_iff,
    sameRay_iff_inv_norm_smul_eq_of_ne (shift_ne hv) (shift_ne hw)]
  rfl

/-- The two ends of the line `P + ℝv`. -/
theorem ends_eq (P : Plane) {v : Plane} (hv : v ≠ 0) :
    endsOnSphere (flat P (ℝ ∙ v)) = {unit v, -unit v} := by
  ext e
  constructor
  · rintro ⟨Q, w, hw, h, ht⟩
    obtain rfl := tendsto_nhds_unique ht (seen_tendsto Q hw)
    -- `w` is a multiple of `v`
    have hQ : Q ∈ flat P (ℝ ∙ v) := h ▸ self_mem_flat Q _
    have hQw : w +ᵥ Q ∈ flat P (ℝ ∙ v) := h ▸ ⟨w, Submodule.mem_span_singleton_self w, rfl⟩
    have hwv : w ∈ ℝ ∙ v := by simpa using vsub_mem hQ hQw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hwv
    have pos : ∀ {c : ℝ}, 0 < c → unit (c • v) = unit v := fun hc => by
      rw [unit, map_smul, normalize_smul hc, unit]
    rcases lt_trichotomy c 0 with hc | rfl | hc
    · right
      rw [Set.mem_singleton_iff, ← pos (neg_pos.2 hc), neg_smul, unit_neg, neg_neg]
    · exact absurd (zero_smul ℝ v) hw
    · left
      exact pos hc
  · rintro (rfl | rfl)
    · exact ⟨P, v, hv, rfl, seen_tendsto P hv⟩
    · refine ⟨P, -v, neg_ne_zero.2 hv, ?_, unit_neg v ▸ seen_tendsto P (neg_ne_zero.2 hv)⟩
      rw [← neg_one_smul ℝ v, Submodule.span_singleton_smul_eq (neg_ne_zero.2 one_ne_zero).isUnit]

/-- The claim `m3`. -/
theorem certificate :
    -- two new points for each line of `ℝ²`: two different lines that cross have exactly one common
    -- point, two different parallel lines exactly two
    (∀ F G : Set Plane, IsLine ℝ F → IsLine ℝ G →
      (Cross F G → (extend F ∩ extend G).ncard = 1) ∧
      (Apart F G → (extend F ∩ extend G).ncard = 2)) ∧
    -- one new point for each direction `Kv`, over any field: any two different lines of `K²` have
    -- exactly one common point
    (∀ (K : Type*) [Field K] (F G : Set (K × K)), IsLine K F → IsLine K G → F ≠ G →
      ∃! p, p ∈ extendOne K F ∩ extendOne K G) ∧
    -- each half-line from `0` in `ℝ³` contains exactly one point of the unit sphere, and in this way
    -- the half-lines correspond to the points of the sphere
    ((∀ v : Space, v ≠ 0 → ∃! u, u ∈ halfLine v ∩ Metric.sphere 0 1) ∧
      Set.BijOn halfLine (Metric.sphere 0 1) {H | ∃ v : Space, v ≠ 0 ∧ H = halfLine v}) ∧
    -- the ground is the lower half of the sphere: `h` is counted downwards, the half-line through the
    -- point `(1, x, y)` of the ground meets the sphere exactly in the point `seen (x, y)`, and these
    -- points are exactly the points of the sphere with `h > 0`, each for one point of the ground
    ((∀ p : Plane, halfLine (onGround p) ∩ Metric.sphere 0 1 = {seen p}) ∧
      Set.BijOn seen Set.univ {u | u ∈ Metric.sphere (0 : Space) 1 ∧ 0 < u 0}) ∧
    -- the ends of the lines: `unit v` is `(0, v)` divided by the length of `v`
    ((∀ v : Plane, ‖shift v‖ = √(v.1 ^ 2 + v.2 ^ 2) ∧
        unit v = (√(v.1 ^ 2 + v.2 ^ 2))⁻¹ • !₂[0, v.1, v.2]) ∧
      -- if one runs along the line `P + tv` in one way or in the other, the point on the sphere comes
      -- as near as one likes to `v/|v|` or to `-v/|v|`
      (∀ P v : Plane, v ≠ 0 →
        Filter.Tendsto (fun t : ℝ => seen (P + t • v)) Filter.atTop (nhds (unit v)) ∧
        Filter.Tendsto (fun t : ℝ => seen (P + t • v)) Filter.atBot (nhds (-unit v)) ∧
        -- these are the two ends of the line, and they are different
        endsOnSphere (flat P (ℝ ∙ v)) = {unit v, -unit v} ∧ unit v ≠ -unit v) ∧
      -- so each line has two ends, and all ends of all lines are the rim `h = 0` of the half sphere
      (∀ F : Set Plane, IsLine ℝ F → (endsOnSphere F).ncard = 2) ∧
      (⋃ F ∈ {F : Set Plane | IsLine ℝ F}, endsOnSphere F) =
        {u | u ∈ Metric.sphere (0 : Space) 1 ∧ u 0 = 0} ∧
      -- they are the new points from above: two vectors have the same `v/|v|` exactly if they are the
      -- same half-direction
      ∀ (v w : Plane) (hv : v ≠ 0) (hw : w ≠ 0),
        unit v = unit w ↔ rayOfNeZero ℝ v hv = rayOfNeZero ℝ w hw) := by
  refine ⟨fun F G hF hG => two_ends hF hG, fun K _ F G hF hG hne => ?_, ⟨fun v hv => ?_,
    sphere_bijOn⟩, ⟨fun p => halfLine_sphere (onGround_ne p), seen_bijOn⟩,
    ⟨fun v => ⟨norm_shift v, by rw [← norm_shift]; rfl⟩, fun P v hv => ⟨seen_tendsto P hv, ?_,
      ends_eq P hv, unit_ne_neg hv⟩, ?_, ?_, fun v w => unit_eq_iff⟩⟩
  · exact one_common_point (by rw [finrank_prod, finrank_self]) hF hG hne
  · rw [halfLine_sphere hv]
    exact ⟨_, rfl, fun _ h => h⟩
  · have h := (seen_tendsto P (neg_ne_zero.2 hv)).comp Filter.tendsto_neg_atBot_atTop
    rw [unit_neg] at h
    simpa [Function.comp_def] using h
  · rintro F ⟨P, v, hv, rfl⟩
    rw [ends_eq P hv, Set.ncard_pair (unit_ne_neg hv)]
  · ext u
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨_, ⟨P, v, hv, rfl⟩, hu⟩
      rw [ends_eq P hv] at hu
      rcases hu with rfl | rfl
      · exact ⟨norm_unit hv, unit_height v⟩
      · exact ⟨by rw [norm_neg, norm_unit hv], by simp [unit_height v]⟩
    · rintro ⟨h1, h0⟩
      have e : shift (u 1, u 2) = u := by
        ext i
        fin_cases i <;> simp [shift, h0]
      have hv : ((u 1, u 2) : Plane) ≠ 0 := by
        intro h
        rw [h, map_zero] at e
        rw [← e, norm_zero] at h1
        exact zero_ne_one h1
      refine ⟨_, ⟨0, _, hv, rfl⟩, ?_⟩
      rw [ends_eq 0 hv]
      left
      rw [unit, e, h1, inv_one, one_smul]

end Arche.Developments.TwoRails.Claim3
