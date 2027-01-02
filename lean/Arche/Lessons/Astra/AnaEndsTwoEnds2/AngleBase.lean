import Mathlib

noncomputable section
namespace Arche.Lessons.Astra.AnaEndsTwoEnds2.Angle
open Set Filter Real Topology

structure Family (a b A : ℝ) (p q w : ℝ → ℝ) (θ : ℝ → ℝ → ℝ) : Prop where
  ab : a < b
  cp : ContinuousOn p (Icc a b)
  cq : ContinuousOn q (Icc a b)
  cw : ContinuousOn w (Icc a b)
  pp : ∀ x ∈ Icc a b, 0 < p x
  pw : ∀ x ∈ Icc a b, 0 < w x
  ha : A ∈ Ico 0 π
  start : ∀ l, θ l a = A
  ode : ∀ l x, x ∈ Icc a b → HasDerivWithinAt (θ l)
    (cos (θ l x) ^ 2 / p x + (l * w x - q x) * sin (θ l x) ^ 2) (Icc a b) x

variable {a b A : ℝ} {p q w : ℝ → ℝ} {θ : ℝ → ℝ → ℝ} (h : Family a b A p q w θ)
include h

theorem cont (l : ℝ) : ContinuousOn (θ l) (Icc a b) :=
  fun x hx => (h.ode l x hx).continuousWithinAt

/-- Step 2. The constant barrier cannot be crossed downwards. At a later
contact the positive slope would force values strictly below it on the left. -/
theorem above (l : ℝ) {z x y : ℝ} (hz : sin z = 0) (ax : a ≤ x)
    (xy : x < y) (yb : y ≤ b) (xz : z ≤ θ l x) : z < θ l y := by
  have sub : Icc x y ⊆ Icc a b := Icc_subset_Icc ax yb
  let F (t : ℝ) := cos (θ l t) ^ 2 / p t + (l * w t - q t) * sin (θ l t) ^ 2
  have pos (t : ℝ) (ht : t ∈ Icc x y) (e : θ l t = z) : 0 < F t := by
    have c : cos z ^ 2 = 1 := by simpa [hz] using sin_sq_add_cos_sq z
    simpa [F,e,c,hz] using h.pp t (sub ht)
  have lo : ∀ ⦃t⦄, t ∈ Icc x y → z ≤ θ l t :=
    image_le_of_deriv_right_lt_deriv_boundary' (f := fun _ => z) (f' := fun _ => 0)
      (B := θ l) (B' := F) continuousOn_const
      (fun _ _ => (hasDerivAt_const _ _).hasDerivWithinAt) xz ((cont h l).mono sub)
      (fun t ht => ((h.ode l t (sub (Ico_subset_Icc_self ht))).mono sub).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht))
      (fun t ht e => pos t (Ico_subset_Icc_self ht) e.symm)
  have hy := right_mem_Icc.mpr xy.le
  refine (lo hy).lt_of_ne fun e => ?_
  have d := ((h.ode l y (sub hy)).mono sub).mono_of_mem_nhdsWithin (Icc_mem_nhdsLT xy)
  have ev := ((hasDerivWithinAt_iff_tendsto_slope' (by simp : y ∉ Iio y)).mp d).eventually
    (lt_mem_nhds (pos y hy e.symm))
  obtain ⟨t, ht, ht', hs⟩ := ((eventually_mem_set.mpr (Icc_mem_nhdsLT xy)).and
    ((eventually_mem_set.mpr self_mem_nhdsWithin).and ev)).exists
  change t < y at ht'
  rw [slope_comm] at hs
  exact (slope_pos_iff_of_le ht'.le).mp hs |>.not_ge (e ▸ lo ht)

theorem positive (l : ℝ) {t : ℝ} (ht : t ∈ Ioc a b) : 0 < θ l t :=
  above h l sin_zero le_rfl ht.1 ht.2 (by rw [h.start]; exact h.ha.1)

theorem witness (l : ℝ) : ∃ t ∈ Ioo a b, 0 < sin (θ l t) := by
  have ha := left_mem_Icc.mpr h.ab.le
  have ev := ((cont h l a ha).tendsto.eventually (gt_mem_nhds
    (show θ l a < π by rw [h.start]; exact h.ha.2)))
  have incl : 𝓝[>] a ≤ 𝓝[Icc a b] a := nhdsWithin_le_of_mem (Icc_mem_nhdsGT h.ab)
  obtain ⟨t, ht, hl⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT h.ab)).and
    (ev.filter_mono incl)).exists
  exact ⟨t, ht, sin_pos_of_pos_of_lt_pi (positive h l ⟨ht.1,ht.2.le⟩) hl⟩

theorem zeros (l : ℝ) {B : ℝ} (hb : B ∈ Ioc 0 π) (n : ℕ) (hit : θ l b = B + n * π) :
    {x | x ∈ Ioo a b ∧ sin (θ l x) = 0}.ncard = n := by
  let Z := {x | x ∈ Ioo a b ∧ sin (θ l x) = 0}
  have inj : InjOn (θ l) Z := by
    intro x hx y hy e
    rcases lt_trichotomy x y with H|H|H
    · exact False.elim ((above h l hx.2 hx.1.1.le H hy.1.2.le le_rfl).ne e)
    · exact H
    · exact False.elim ((above h l hy.2 hy.1.1.le H hx.1.2.le le_rfl).ne e.symm)
  let mulπ (k : ℤ) := k * π
  have mono : StrictMono mulπ :=
    fun _ _ hlt => mul_lt_mul_of_pos_right (Int.cast_lt.mpr hlt) pi_pos
  have eq : θ l '' Z = mulπ '' Ioc 0 (n : ℤ) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨k,hk⟩ := sin_eq_zero_iff.mp hx.2
      refine ⟨k, ⟨?_, ?_⟩, hk⟩
      · apply mono.lt_iff_lt.mp
        simp only [mulπ, Int.cast_zero, zero_mul, hk]
        exact positive h l ⟨hx.1.1, hx.1.2.le⟩
      · by_contra! kn
        have low := mono.monotone (show (n : ℤ) + 1 ≤ k by omega)
        have up := above h l hx.2 hx.1.1.le hx.1.2 le_rfl le_rfl
        simp only [mulπ, Int.cast_add, Int.cast_natCast, Int.cast_one] at low
        linarith [hb.2]
    · rintro ⟨k, hk, rfl⟩
      have low := mono.monotone (show 1 ≤ k from hk.1)
      have up := mono.monotone hk.2
      simp only [mulπ, Int.cast_one, one_mul, Int.cast_natCast] at low up
      obtain ⟨x, hx, he⟩ := intermediate_value_Ioo h.ab.le (cont h l)
        (show mulπ k ∈ Ioo (θ l a) (θ l b) by
          rw [h.start, hit]; exact ⟨h.ha.2.trans_le low, up.trans_lt (lt_add_of_pos_left _ hb.1)⟩)
      exact ⟨x, ⟨hx, sin_eq_zero_iff.mpr ⟨k, he.symm⟩⟩, he⟩
  change Z.ncard = n
  rw [← inj.ncard_image, eq, mono.injective.injOn.ncard_image]
  rw [← Finset.coe_Ioc, Set.ncard_coe_finset, Int.card_Ioc]; simp

end Arche.Lessons.Astra.AnaEndsTwoEnds2.Angle
