import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust3.Flat

namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust3.Raised

open Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust3.Shared
open Set Real Filter Topology

theorem slope (x : ℝ) (hx : x ≠ 0) :
    deriv wave x = exp (-1/x^2) * (1/x)^2 * (2*(1/x)*sin (1/x) - cos (1/x)) := by
  have a := ((hasDerivAt_const x (-1:ℝ)).div ((hasDerivAt_id' x).pow 2) (pow_ne_zero 2 hx)).exp
  have b := ((hasDerivAt_const x (1:ℝ)).div (hasDerivAt_id' x) hx).sin
  unfold wave
  refine (a.mul b).deriv.trans ?_
  simp only [Pi.pow_apply, Pi.div_apply]
  field_simp
  ring

private noncomputable def residual (u : ℝ) : ℝ := 2*u*sin u - cos u

private lemma stationary (x : ℝ) (hx : x ≠ 0) (h : deriv wave x = 0) :
    residual (1/x) = 0 := by
  rw [slope x hx] at h
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (exp_ne_zero _)
    (pow_ne_zero _ (one_div_ne_zero hx)))

theorem critical (x : ℝ) (hx : x ≠ 0) (h : deriv wave x = 0) :
    cos (1/x) ≠ 0 ∧ tan (1/x) = 1/(2*(1/x)) := by
  have eq := sub_eq_zero.mp (stationary x hx h)
  have hu : 2*(1/x) ≠ 0 := mul_ne_zero two_ne_zero (one_div_ne_zero hx)
  have hc : cos (1/x) ≠ 0 := by
    intro hz
    have hs := (mul_eq_zero.mp (eq.trans hz)).resolve_left hu
    have hid := sin_sq_add_cos_sq (1/x)
    rw [hs,hz] at hid
    norm_num at hid
  exact ⟨hc,by rw [tan_eq_sin_div_cos,div_eq_div_iff hc hu,mul_comm,one_mul,eq]⟩

private noncomputable def branch (u : ℝ) : ℤ := ⌊(u + π/2) / π⌋

private lemma inside (u : ℝ) (hc : cos u ≠ 0) :
    u - branch u * π ∈ Ioo (-(π/2)) (π/2) := by
  have left : branch u * π ≤ u + π/2 := (le_div_iff₀ pi_pos).mp (Int.floor_le _)
  have right : u + π/2 < (↑(branch u) + 1) * π :=
    (div_lt_iff₀ pi_pos).mp (Int.lt_floor_add_one _)
  constructor
  · apply lt_of_le_of_ne (by linarith)
    intro pole
    have hz := congrArg cos pole
    rw [cos_neg,cos_pi_div_two,cos_sub_int_mul_pi] at hz
    exact (mul_ne_zero (zpow_ne_zero _ (by norm_num : (-1:ℝ) ≠ 0)) hc) hz.symm
  · linarith

/-- Two distinct critical points on the same side of zero cannot
correspond to the same interval between consecutive tangent poles. -/
theorem separated {x y : ℝ} (h : x < y) (side : y < 0 ∨ 0 < x)
    (dx : deriv wave x = 0) (dy : deriv wave y = 0) :
    branch (1/x) ≠ branch (1/y) := by
  have nx : x ≠ 0 := by rcases side with a | a <;> linarith
  have ny : y ≠ 0 := by rcases side with a | a <;> linarith
  have inv : 1/y < 1/x := side.elim (fun a => one_div_lt_one_div_of_neg_of_lt a h)
    (fun a => one_div_lt_one_div_of_lt a h)
  obtain ⟨cx,tx⟩ := critical _ nx dx
  obtain ⟨cy,ty⟩ := critical _ ny dy
  intro eq
  have lt := strictMonoOn_tan (inside _ cy) (inside _ cx) (by rw [eq]; linarith)
  rw [tan_sub_int_mul_pi,tan_sub_int_mul_pi,ty,tx,
    show 1/(2*(1/y)) = y/2 by field_simp,
    show 1/(2*(1/x)) = x/2 by field_simp] at lt
  linarith

theorem critical_finite (δ : ℝ) (hδ : 0 < δ) :
    {x : ℝ | δ ≤ |x| ∧ deriv wave x = 0}.Finite := by
  let r := 1/δ
  let key (x : ℝ) := (branch (1/x),x < 0)
  let S := {x : ℝ | δ ≤ |x| ∧ deriv wave x = 0}
  have sub : MapsTo key S (Icc (branch (-r)) (branch r) ×ˢ (univ : Set Prop)) := by
    rintro x ⟨hx,_⟩
    have le : |1/x| ≤ r := by
      rw [abs_div,abs_one]
      exact one_div_le_one_div_of_le hδ hx
    have mono : Monotone branch := fun a b hab =>
      Int.floor_mono (div_le_div_of_nonneg_right (add_le_add_left hab _) pi_pos.le)
    exact ⟨⟨mono (abs_le.mp le).1,mono (abs_le.mp le).2⟩,mem_univ _⟩
  have sep (x y : ℝ) (hx : x ∈ S) (hy : y ∈ S) (lt : x < y) : key x ≠ key y := by
    intro eq
    have same : x < 0 ↔ y < 0 := Iff.of_eq (congrArg Prod.snd eq)
    have side : y < 0 ∨ 0 < x := by
      rcases (abs_pos.mp (hδ.trans_le hx.1)).lt_or_gt with a | a
      · exact Or.inl (same.mp a)
      · exact Or.inr a
    exact separated lt side hx.2 hy.2 (congrArg Prod.fst eq)
  refine Set.Finite.of_injOn sub ?_ ((finite_Icc _ _).prod finite_univ)
  intro x hx y hy eq
  exact le_antisymm (not_lt.mp fun lt => sep y x hy hx lt eq.symm)
    (not_lt.mp fun lt => sep x y hx hy lt eq)

theorem cutoff (c : ℝ) (hc : c ≠ 0) :
    ∃ δ ∈ Ioo (0:ℝ) 1, exp (-1/δ^2) < |c| ∧ ∀ x : ℝ, |x| ≤ δ → |wave x| < |c| := by
  have cont : Continuous (fun x : ℝ => expNegInvGlue (x^2)) :=
    (expNegInvGlue.contDiff (n := 1)).continuous.comp (continuous_id.pow 2)
  have h : ∀ᶠ t in 𝓝 (0:ℝ), expNegInvGlue (t^2) < |c| :=
    cont.continuousAt.eventually (gt_mem_nhds (by simpa using abs_pos.mpr hc))
  obtain ⟨δ,hd,hδ⟩ := ((h.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
    (Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1))).exists
  have eq (x : ℝ) (hx : x ≠ 0) : exp (-1/x^2) = expNegInvGlue (x^2) := by
    simp [expNegInvGlue,not_le.mpr (sq_pos_of_ne_zero hx),neg_div,one_div]
  refine ⟨δ,hδ,by rw [eq _ hδ.1.ne']; exact hd,?_⟩
  intro x hx
  by_cases z : x = 0
  · simpa [z,wave] using abs_pos.mpr hc
  rw [wave,abs_mul,abs_of_pos (exp_pos _)]
  refine lt_of_le_of_lt (mul_le_of_le_one_right (exp_pos _).le (abs_sin_le_one _)) ?_
  rw [eq x z]
  exact (expNegInvGlue.monotone (by simpa using pow_le_pow_left₀ (abs_nonneg x) hx 2)).trans_lt hd

/-- Consecutive critical points may themselves be included as endpoints. -/
theorem between {a b : ℝ} (hab : a ≤ b) (h : ∀ t ∈ Ioo a b, deriv wave t ≠ 0) :
    StrictMonoOn wave (Icc a b) ∨ StrictAntiOn wave (Icc a b) := by
  apply ContinuousOn.strictMonoOn_of_injOn_Icc' hab Flat.smooth.continuous.continuousOn
  have diff (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (lt : x < y) : wave x ≠ wave y := by
    intro he
    obtain ⟨t,ht,ht'⟩ := exists_deriv_eq_zero lt Flat.smooth.continuous.continuousOn he
    exact h t ⟨hx.1.trans_lt ht.1,ht.2.trans_le hy.2⟩ ht'
  intro x hx y hy he
  exact le_antisymm (not_lt.mp fun lt => diff y x hy hx lt he.symm)
    (not_lt.mp fun lt => diff x y hx hy lt he)

/-- Record the critical points strictly to the left of each solution,
marking zero as well to separate the two sides. There are finitely many
such records, and two solutions cannot have the same record. -/
theorem level_finite (c : ℝ) (hc : c ≠ 0) : {x : ℝ | wave x = c}.Finite := by
  obtain ⟨δ,hδ,_,small⟩ := cutoff _ hc
  let S := insert (0:ℝ) {x : ℝ | δ ≤ |x| ∧ deriv wave x = 0}
  let key (x : ℝ) := S ∩ Iio x
  have fin : S.Finite := (critical_finite _ hδ.1).insert _
  have sub : MapsTo key {x : ℝ | wave x = c} (𝒫 S) := fun _ _ => inter_subset_left
  have outer (x : ℝ) (hx : wave x = c) : δ < |x| := by
    by_contra! h
    exact (small x h).ne (congrArg (fun z : ℝ => |z|) hx)
  have diff (x y : ℝ) (hx : wave x = c) (hy : wave y = c) (lt : x < y) : key x ≠ key y := by
    intro eq
    have gap (t : ℝ) (ht : t ∈ Ioo x y) : t ∉ S := by
      intro hs
      have h : t ∈ key x := eq.symm ▸ (show t ∈ key y from ⟨hs,ht.2⟩)
      exact ht.1.not_ge (le_of_lt (show t < x from h.2))
    have no : ∀ t ∈ Ioo x y, deriv wave t ≠ 0 := by
      intro t ht hd
      apply gap t ht
      refine .inr ⟨?_,hd⟩
      have hx' := lt_abs.mp (outer _ hx)
      have hy' := lt_abs.mp (outer _ hy)
      have side : ¬ (x < 0 ∧ 0 < y) := fun h => gap 0 h (.inl rfl)
      rcases hx' with a | a <;> rcases hy' with b | b <;>
        rcases not_and_or.mp side with d | d <;>
        linarith [ht.1,ht.2,hδ.1,le_abs_self t,neg_le_abs t]
    have inj := (between lt.le no).elim StrictMonoOn.injOn StrictAntiOn.injOn
    exact lt.ne (inj (left_mem_Icc.mpr lt.le) (right_mem_Icc.mpr lt.le) (hx.trans hy.symm))
  refine Set.Finite.of_injOn sub ?_ fin.powerset
  intro x hx y hy eq
  exact le_antisymm (not_lt.mp fun lt => diff y x hy hx lt eq.symm)
    (not_lt.mp fun lt => diff x y hx hy lt eq)

theorem finite (c : ℝ) (hc : c ≠ 0) : (line c ∩ arc wave).Finite := by
  refine ((level_finite c hc).image (graph wave)).subset ?_
  rintro p ⟨⟨x,_,rfl⟩,⟨y,_,e⟩⟩
  exact ⟨y,congrArg Prod.snd e,e⟩

end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust3.Raised
