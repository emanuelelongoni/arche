import Arche.Lessons.Fibrations.Shared

/-! Step 1 of top.fibrations.bundles.proof: the projection of the cube `I^N × I` from the point
`(1/2, …, 1/2, 2)` onto its bottom and its sides, and the lifting over one chart. -/

namespace Arche.Lessons.Fibrations.CubeRetraction
open Set Topology Shared
open scoped unitInterval
noncomputable section

variable {N : Type*} [Fintype N]

/-- The position of a point relative to the middle of the cube, in the scale `[-1,1]`. -/
def centred (x : N → I) : N → ℝ := fun i => 2 * (x i : ℝ) - 1

/-- The point `z` lies on the ray from `(1/2, …, 1/2, 2)` to the box, and `1 / scale z` is the
factor by which one has to follow this ray. The first number belongs to the bottom and the
second one to the sides. -/
def scale (z : (N → I) × I) : ℝ := max ((2 - (z.2 : ℝ)) / 2) ‖centred z.1‖

omit [Fintype N] in
lemma centred_le (x : N → I) (i : N) : |centred x i| ≤ 1 := by
  have h := (x i).2
  rw [abs_le]
  constructor <;> simp only [centred] <;> linarith [h.1, h.2]

lemma norm_centred (x : N → I) : ‖centred x‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 (centred_le x)

lemma scale_pos (z : (N → I) × I) : 0 < scale z :=
  lt_max_of_lt_left (by linarith [z.2.2.2])

lemma scale_le (z : (N → I) × I) : scale z ≤ 1 :=
  max_le (by linarith [z.2.2.1]) (norm_centred _)

lemma scale_continuous : Continuous (scale : (N → I) × I → ℝ) := by
  unfold scale centred
  fun_prop

/-- The projection from the point `(1/2, …, 1/2, 2)`. -/
def ray (z : (N → I) × I) : (N → I) × I :=
  (fun i => ⟨(1 + centred z.1 i / scale z) / 2, by
    have h := (abs_le.1 (((abs_div _ _).le.trans (by
      rw [abs_of_pos (scale_pos z)]
      exact (div_le_one (scale_pos z)).2
        ((norm_le_pi_norm (centred z.1) i).trans (le_max_right _ _)))) :
          |centred z.1 i / scale z| ≤ 1))
    constructor <;> linarith [h.1, h.2]⟩,
   ⟨2 - (2 - (z.2 : ℝ)) / scale z, by
    have a : (2 - (z.2 : ℝ)) / scale z ≤ 2 := by
      rw [div_le_iff₀ (scale_pos z)]
      have := le_max_left ((2 - (z.2 : ℝ)) / 2) ‖centred z.1‖
      change _ ≤ scale z at this
      linarith
    have b : 1 ≤ (2 - (z.2 : ℝ)) / scale z := by
      rw [le_div_iff₀ (scale_pos z)]
      linarith [scale_le z, z.2.2.2]
    constructor <;> linarith⟩)

/-- The point `ray z` is on the line through `z` and `(1/2, …, 1/2, 2)`. -/
lemma ray_line (z : (N → I) × I) :
    (∀ i, ((ray z).1 i : ℝ) = 1 / 2 + (scale z)⁻¹ * ((z.1 i : ℝ) - 1 / 2)) ∧
      ((ray z).2 : ℝ) = 2 + (scale z)⁻¹ * ((z.2 : ℝ) - 2) := by
  constructor
  · intro i
    simp only [ray, centred]
    ring
  · simp only [ray]
    ring

lemma ray_continuous : Continuous (ray : (N → I) × I → (N → I) × I) := by
  have hs := scale_continuous (N := N)
  have hn : ∀ z : (N → I) × I, scale z ≠ 0 := fun z => (scale_pos z).ne'
  refine Continuous.prodMk (continuous_pi fun i => Continuous.subtype_mk ?_ _)
    (Continuous.subtype_mk ?_ _)
  · have : Continuous fun z : (N → I) × I => centred z.1 i := by unfold centred; fun_prop
    exact (continuous_const.add (this.div hs hn)).div_const 2
  · exact continuous_const.sub
      ((continuous_const.sub (continuous_subtypeVal.comp continuous_snd)).div hs hn)

/-- The projection ends on the bottom or on a side. -/
lemma ray_mem (z : (N → I) × I) : ray z ∈ box N := by
  have hs := scale_pos z
  rcases le_total ‖centred z.1‖ ((2 - (z.2 : ℝ)) / 2) with h | h
  · left
    have e : scale z = (2 - (z.2 : ℝ)) / 2 := max_eq_left h
    apply Subtype.ext
    change 2 - (2 - (z.2 : ℝ)) / scale z = 0
    have : (2 - (z.2 : ℝ)) ≠ 0 := by linarith [z.2.2.2]
    rw [e]
    field_simp
    ring
  · right
    have e : scale z = ‖centred z.1‖ := max_eq_right h
    have hne : Nonempty N := by
      by_contra hN
      rw [not_nonempty_iff] at hN
      rw [e, Subsingleton.elim (centred z.1) 0, norm_zero] at hs
      exact lt_irrefl _ hs
    obtain ⟨i, hm⟩ := Finite.exists_max fun i => ‖centred z.1 i‖
    have hi : ‖centred z.1 i‖ = ‖centred z.1‖ := le_antisymm (norm_le_pi_norm _ _)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hm)
    refine ⟨i, ?_⟩
    rw [← e, Real.norm_eq_abs] at hi
    rcases abs_choice (centred z.1 i) with c | c
    · right
      apply Subtype.ext
      change (1 + centred z.1 i / scale z) / 2 = 1
      rw [← c, hi, div_self hs.ne']
      norm_num
    · left
      apply Subtype.ext
      change (1 + centred z.1 i / scale z) / 2 = 0
      rw [show centred z.1 i = -scale z by linarith, neg_div, div_self hs.ne']
      norm_num

/-- The projection fixes the points of the bottom and of the sides. -/
lemma ray_fix {z : (N → I) × I} (hz : z ∈ box N) : ray z = z := by
  have e : scale z = 1 := by
    apply le_antisymm (scale_le z)
    rcases hz with h | ⟨i, h⟩
    · apply le_max_of_le_left
      rw [h]
      norm_num
    · apply le_max_of_le_right
      refine le_trans ?_ (norm_le_pi_norm (centred z.1) i)
      rcases h with h | h <;> norm_num [centred, h]
  refine Prod.ext (funext fun i => Subtype.ext ?_) (Subtype.ext ?_)
  · rw [(ray_line z).1, e]; ring
  · rw [(ray_line z).2, e]; ring

/-- Step 1. If the cube is mapped into an open set over which `p` is a product, a lift on the box
is given by `H` and by a map `u` of the box to the fibre, and `(H, u ∘ ray)` is the lift. -/
theorem oneCube {E B F : Type*} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace F]
    {p : E → B} {U : Set B} (h : ↥(p ⁻¹' U) ≃ₜ ↥U × F) (hh : ∀ x, ((h x).1 : B) = p x)
    (H : C((N → I) × I, B)) (hU : ∀ z, H z ∈ U) (g : C(box N, E)) (hg : ∀ z, p (g z) = H z) :
    ∃ G : C((N → I) × I, E), (∀ z, p (G z) = H z) ∧ ∀ z : box N, G z = g z := by
  have mem (z : box N) : g z ∈ p ⁻¹' U := by
    change p (g z) ∈ U
    rw [hg]
    exact hU _
  let u : box N → F := fun z => (h ⟨g z, mem z⟩).2
  have cu : Continuous u := by fun_prop
  let r : (N → I) × I → box N := fun z => ⟨ray z, ray_mem z⟩
  have cr : Continuous r := ray_continuous.subtype_mk _
  refine ⟨⟨fun z => (h.symm (⟨H z, hU z⟩, u (r z)) : E), ?_⟩, fun z => ?_, fun z => ?_⟩
  · exact continuous_subtypeVal.comp (h.symm.continuous.comp
      ((H.continuous.subtype_mk _).prodMk (cu.comp cr)))
  · change p (h.symm (⟨H z, hU z⟩, u (r z)) : E) = H z
    rw [← hh, h.apply_symm_apply]
  · change (h.symm (⟨H z, hU z⟩, u (r z)) : E) = g z
    have e : r z = z := Subtype.ext (ray_fix z.2)
    have k : h ⟨g z, mem z⟩ = (⟨H z, hU z⟩, u (r z)) := by
      refine Prod.ext (Subtype.ext ?_) (by rw [e])
      rw [hh]
      exact hg z
    rw [← k, h.symm_apply_apply]

end
end Arche.Lessons.Fibrations.CubeRetraction
