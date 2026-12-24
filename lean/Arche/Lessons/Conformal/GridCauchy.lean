import Mathlib
import Arche.Lessons.Conformal.SquareCauchy

open Filter Set Metric Topology Complex
noncomputable section
namespace Arche.Lessons.Conformal.GridCauchy
open ComplexAnalysis.Primitive SquareCauchy

variable {K U : Set ℂ} {f g : ℂ → ℂ} {z : ℂ} {δ : ℝ}

/-- The points of the grid. -/
def pt (δ : ℝ) (p : ℤ × ℤ) : ℂ := ⟨δ*p.1, δ*p.2⟩

def right : ℤ × ℤ := (1, 0)
def up : ℤ × ℤ := (0, 1)

lemma ptRight (δ : ℝ) (p : ℤ × ℤ) : pt δ (p+right) = pt δ p + δ := by
  apply Complex.ext <;> simp [pt, right]; ring

lemma ptUp (δ : ℝ) (p : ℤ × ℤ) : pt δ (p+up) = pt δ p + δ*I := by
  apply Complex.ext <;> simp [pt, up]; ring

/-- The horizontal and the vertical side that start at a point of the grid. -/
def hor (g : ℂ → ℂ) (δ : ℝ) (p : ℤ × ℤ) : ℂ := seg g (pt δ p) (pt δ (p+right))
def ver (g : ℂ → ℂ) (δ : ℝ) (p : ℤ × ℤ) : ℂ := seg g (pt δ p) (pt δ (p+up))

lemma aroundGrid (g : ℂ → ℂ) (δ : ℝ) (p : ℤ × ℤ) : around g (pt δ p) δ =
    (hor g δ p - hor g δ (p+up)) - (ver g δ p - ver g δ (p+right)) := by
  have e1 : pt δ (p+right+up) = pt δ p + δ + δ*I := by rw [ptUp, ptRight]
  have e2 : pt δ (p+up+right) = pt δ p + δ + δ*I := by rw [ptRight, ptUp]; ring
  unfold around hor ver
  rw [e1, e2, ptRight, ptUp, reverseSeg g (pt δ p + δ*I) (pt δ p + δ + δ*I),
    reverseSeg g (pt δ p) (pt δ p + δ*I)]
  ring

/-- A side that belongs to two squares of `S` appears twice, in opposite directions. -/
lemma cancel (S : Finset (ℤ × ℤ)) (t : ℤ × ℤ) (h : ℤ × ℤ → ℂ) :
    ∑ p ∈ S, (h p - h (p+t)) = ∑ p ∈ S with p-t ∉ S, h p - ∑ p ∈ S with p+t ∉ S, h (p+t) := by
  have twice : ∑ p ∈ S with p-t ∈ S, h p = ∑ p ∈ S with p+t ∈ S, h (p+t) := by
    refine Finset.sum_nbij' (fun p => p-t) (fun p => p+t) ?_ ?_ ?_ ?_ ?_ <;>
      simp +contextual
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter_add_sum_filter_not S (fun p => p-t ∈ S) h,
    ← Finset.sum_filter_add_sum_filter_not S (fun p => p+t ∈ S) (fun p => h (p+t)), twice]
  ring

/-- The sides that are left, each with its direction. -/
def left (S : Finset (ℤ × ℤ)) (δ : ℝ) : List (ℂ × ℂ) :=
  ({p ∈ S | p-up ∉ S}.toList.map fun p => (pt δ p, pt δ (p+right))) ++
  ({p ∈ S | p+right ∉ S}.toList.map fun p => (pt δ (p+right), pt δ (p+right+up))) ++
  ({p ∈ S | p+up ∉ S}.toList.map fun p => (pt δ (p+up+right), pt δ (p+up))) ++
  ({p ∈ S | p-right ∉ S}.toList.map fun p => (pt δ (p+up), pt δ p))

/-- The sum of the integrals over the sides in a list. -/
def total (g : ℂ → ℂ) (Γ : List (ℂ × ℂ)) : ℂ := (Γ.map fun s => seg g s.1 s.2).sum

lemma remaining (S : Finset (ℤ × ℤ)) (g : ℂ → ℂ) (δ : ℝ) :
    ∑ p ∈ S, around g (pt δ p) δ = total g (left S δ) := by
  simp only [aroundGrid]
  rw [Finset.sum_sub_distrib, cancel S up (hor g δ), cancel S right (ver g δ)]
  simp only [total, left, List.map_append, List.sum_append, List.map_map, Function.comp_def,
    Finset.sum_map_toList]
  have r1 (p : ℤ × ℤ) : seg g (pt δ (p+up+right)) (pt δ (p+up)) = -hor g δ (p+up) :=
    reverseSeg g _ _
  have r2 (p : ℤ × ℤ) : seg g (pt δ (p+up)) (pt δ p) = -ver g δ p := reverseSeg g _ _
  simp only [r1, r2, Finset.sum_neg_distrib]
  unfold hor ver
  ring

/-- The four sides of a square lie in it. -/
lemma sides (hδ : 0 < δ) (p : ℤ × ℤ) :
    segment ℝ (pt δ p) (pt δ (p+right)) ⊆ Q (pt δ p) δ ∧
    segment ℝ (pt δ (p+right)) (pt δ (p+right+up)) ⊆ Q (pt δ p) δ ∧
    segment ℝ (pt δ (p+up+right)) (pt δ (p+up)) ⊆ Q (pt δ p) δ ∧
    segment ℝ (pt δ (p+up)) (pt δ p) ⊆ Q (pt δ p) δ := by
  obtain ⟨h1, h2, h3, h4⟩ := corners hδ (pt δ p)
  have e1 : pt δ (p+right+up) = pt δ p + δ + δ*I := by rw [ptUp, ptRight]
  have e2 : pt δ (p+up+right) = pt δ p + δ + δ*I := by rw [ptRight, ptUp]; ring
  rw [e1, e2, ptRight, ptUp]
  have c := cvx (pt δ p) δ
  exact ⟨c.segment_subset h1 h2, c.segment_subset h2 h3, c.segment_subset h3 h4,
    c.segment_subset h4 h1⟩

/-- A side that is left lies in a square of `S` and in a square that is not in `S`. -/
lemma leftSides (hδ : 0 < δ) (S : Finset (ℤ × ℤ)) {s : ℂ × ℂ} (hs : s ∈ left S δ) :
    ∃ p ∈ S, ∃ q ∉ S, segment ℝ s.1 s.2 ⊆ Q (pt δ p) δ ∧ segment ℝ s.1 s.2 ⊆ Q (pt δ q) δ := by
  simp only [left, List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_filter] at hs
  rcases hs with ((⟨p, ⟨hp, hq⟩, rfl⟩ | ⟨p, ⟨hp, hq⟩, rfl⟩) | ⟨p, ⟨hp, hq⟩, rfl⟩) | ⟨p, ⟨hp, hq⟩, rfl⟩
  · refine ⟨p, hp, p-up, hq, (sides hδ p).1, ?_⟩
    have := (sides hδ (p-up)).2.2.1
    rwa [segment_symm, sub_add_cancel] at this
  · refine ⟨p, hp, p+right, hq, (sides hδ p).2.1, ?_⟩
    have := (sides hδ (p+right)).2.2.2
    rwa [segment_symm] at this
  · refine ⟨p, hp, p+up, hq, (sides hδ p).2.2.1, ?_⟩
    have := (sides hδ (p+up)).1
    rwa [segment_symm] at this
  · refine ⟨p, hp, p-right, hq, (sides hδ p).2.2.2, ?_⟩
    have := (sides hδ (p-right)).2.1
    rwa [segment_symm, sub_add_cancel] at this

/-- The squares cover the plane. -/
lemma cover (hδ : 0 < δ) (z : ℂ) : ∃ p, z ∈ Q (pt δ p) δ := by
  have one (x : ℝ) : δ*⌊x/δ⌋ ≤ x ∧ x ≤ δ*⌊x/δ⌋+δ := by
    have a := Int.floor_le (x/δ)
    have b := (Int.lt_floor_add_one (x/δ)).le
    rw [le_div_iff₀ hδ] at a
    rw [div_le_iff₀ hδ] at b
    constructor <;> linarith
  exact ⟨(⌊z.re/δ⌋, ⌊z.im/δ⌋), one z.re, one z.im⟩

/-- A point inside one square lies in no other square. -/
lemma alone (hδ : 0 < δ) {p q : ℤ × ℤ} (hp : z ∈ O (pt δ p) δ) (hq : z ∈ Q (pt δ q) δ) :
    q = p := by
  have one {x : ℝ} {m n : ℤ} (h : x ∈ Ioo (δ*m) (δ*m+δ)) (k : x ∈ Icc (δ*n) (δ*n+δ)) : n = m := by
    have a : (m:ℝ) < n+1 := lt_of_mul_lt_mul_left (by linarith [h.1, k.2]) hδ.le
    have b : (n:ℝ) < m+1 := lt_of_mul_lt_mul_left (by linarith [h.2, k.1]) hδ.le
    have a' : m < n+1 := by exact_mod_cast a
    have b' : n < m+1 := by exact_mod_cast b
    omega
  exact Prod.ext (one hp.1 hq.1) (one hp.2 hq.2)

/-- Only finitely many squares meet a compact set. -/
lemma finite (hδ : 0 < δ) (hK : IsCompact K) :
    {p : ℤ × ℤ | (Q (pt δ p) δ ∩ K).Nonempty}.Finite := by
  obtain ⟨B, hB⟩ := hK.isBounded.exists_norm_le
  obtain ⟨N, hN⟩ := exists_nat_gt (B/δ+1)
  have hN' : B + δ < δ*N := by
    have := mul_lt_mul_of_pos_left hN hδ
    rwa [mul_add, mul_div_cancel₀ _ hδ.ne', mul_one] at this
  refine ((finite_Icc (-(N:ℤ)) N).prod (finite_Icc (-(N:ℤ)) N)).subset ?_
  rintro p ⟨z, ⟨hr, hi⟩, hz⟩
  have one {x : ℝ} {m : ℤ} (hx : |x| ≤ B) (h : x ∈ Icc (δ*m) (δ*m+δ)) :
      m ∈ Icc (-(N:ℤ)) N := by
    obtain ⟨l, u⟩ := abs_le.mp hx
    have a : (m:ℝ) < N := lt_of_mul_lt_mul_left (by linarith [h.1]) hδ.le
    have b : (-(N:ℝ)) < m := lt_of_mul_lt_mul_left (by linarith [h.2]) hδ.le
    exact ⟨by exact_mod_cast b.le, by exact_mod_cast a.le⟩
  exact ⟨one ((abs_re_le_norm z).trans (hB z hz)) hr, one ((abs_im_le_norm z).trans (hB z hz)) hi⟩

/-- The integral along a segment depends continuously on `z` off the segment. -/
lemma continuousOff {x y z₀ : ℂ} (c : ContinuousOn f (segment ℝ x y)) (hz : z₀ ∉ segment ℝ x y) :
    ContinuousAt (fun z => seg (fun w => f w/(w-z)) x y) z₀ := by
  have cl : IsClosed (segment ℝ x y) := by
    rw [segment_eq_image_lineMap]
    exact (isCompact_Icc.image (lineCont x y)).isClosed
  let γ := fun t : ℝ => (AffineMap.lineMap x y (projIcc (0:ℝ) 1 zero_le_one t : ℝ) : ℂ)
  have cγ : Continuous γ := (lineCont x y).comp (continuous_subtypeVal.comp continuous_projIcc)
  have mγ (t : ℝ) : γ t ∈ segment ℝ x y := onSegment x y (projIcc (0:ℝ) 1 zero_le_one t).2
  have cf : Continuous fun t => f (γ t) := c.comp_continuous cγ mγ
  have par : Continuous fun v : ((segment ℝ x y)ᶜ : Set ℂ) =>
      ∫ t in (0:ℝ)..1, f (γ t)/(γ t - v) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
    refine (cf.comp continuous_snd).div (by fun_prop) fun ⟨v, t⟩ => sub_ne_zero.mpr fun e => ?_
    exact v.2 (e ▸ mγ t)
  have on : ContinuousOn (fun z => seg (fun w => f w/(w-z)) x y) (segment ℝ x y)ᶜ := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (par.mul (continuous_const (y := y-x))).congr fun v => ?_
    simp only [domRestrict_apply, seg]
    refine congrArg (· * (y-x)) (intervalIntegral.integral_congr fun t ht => ?_)
    rw [uIcc_of_le zero_le_one] at ht
    simp only [γ, projIcc_of_mem zero_le_one ht]
  exact on.continuousAt (cl.isOpen_compl.mem_nhds hz)

lemma totalContinuous {z₀ : ℂ} (Γ : List (ℂ × ℂ))
    (h : ∀ s ∈ Γ, ContinuousOn f (segment ℝ s.1 s.2) ∧ z₀ ∉ segment ℝ s.1 s.2) :
    ContinuousAt (fun z => total (fun w => f w/(w-z)) Γ) z₀ := by
  induction Γ with
  | nil => simpa [total] using continuousAt_const
  | cons s Γ ih =>
    simp only [total, List.map_cons, List.sum_cons]
    exact (continuousOff (h s (by simp)).1 (h s (by simp)).2).add
      (ih fun r hr => h r (List.mem_cons_of_mem s hr))

/-- ana.conformal.runge.proof, Step 1, the formula: on `K` the function `f` is an integral
over finitely many segments `Γ` in `U ∖ K`. -/
theorem gridFormula (hK : IsCompact K) (o : IsOpen U) (sub : K ⊆ U)
    (d : DifferentiableOn ℂ f U) :
    ∃ Γ : List (ℂ × ℂ), (∀ s ∈ Γ, segment ℝ s.1 s.2 ⊆ U \ K) ∧
      ∀ z ∈ K, f z = 1/(2*Real.pi*I) * total (fun w => f w/(w-z)) Γ := by
  obtain ⟨ε, hε, th⟩ := hK.exists_thickening_subset_open o sub
  have hδ : 0 < ε/3 := by positivity
  generalize e3 : ε/3 = δ at hδ
  -- each square that meets `K` lies in `U`
  have inU (p : ℤ × ℤ) (hp : (Q (pt δ p) δ ∩ K).Nonempty) : Q (pt δ p) δ ⊆ U := by
    obtain ⟨z, hz, zK⟩ := hp
    intro w hw
    refine th (mem_thickening_iff.mpr ⟨z, zK, ?_⟩)
    rw [dist_eq_norm]
    refine (norm_le_abs_re_add_abs_im _).trans_lt ?_
    have a : |(w-z).re| ≤ δ := by
      rw [sub_re, abs_le]; constructor <;> linarith [hw.1.1, hw.1.2, hz.1.1, hz.1.2]
    have b : |(w-z).im| ≤ δ := by
      rw [sub_im, abs_le]; constructor <;> linarith [hw.2.1, hw.2.2, hz.2.1, hz.2.2]
    linarith
  have fin := finite hδ hK
  let S := fin.toFinset
  have mS (p : ℤ × ℤ) : p ∈ S ↔ (Q (pt δ p) δ ∩ K).Nonempty := fin.mem_toFinset
  have hΓ : ∀ s ∈ left S δ, segment ℝ s.1 s.2 ⊆ U \ K := by
    intro s hs w hw
    obtain ⟨p, hp, q, hq, sp, sq⟩ := leftSides hδ S hs
    exact ⟨inU p ((mS p).mp hp) (sp hw), fun wK => hq ((mS q).mpr ⟨w, sq hw, wK⟩)⟩
  refine ⟨left S δ, hΓ, fun z zK => ?_⟩
  obtain ⟨j, hj⟩ := cover hδ z
  have jS : j ∈ S := (mS j).mpr ⟨z, hj, zK⟩
  -- the formula inside the square with the number `j`
  have inside (v : ℂ) (hv : v ∈ O (pt δ j) δ) :
      f v = 1/(2*Real.pi*I) * total (fun w => f w/(w-v)) (left S δ) := by
    rw [← remaining, Finset.sum_eq_single_of_mem j jS fun p hp ne =>
      other hδ o d (inU p ((mS p).mp hp)) fun h => ne (alone hδ hv h),
      own hδ o d (inU j ((mS j).mp jS)) hv, ← mul_assoc, one_div_mul_cancel two_pi_I_ne_zero,
      one_mul]
  -- both sides are continuous at `z`, which is a limit of points inside
  have cl : z ∈ closure (O (pt δ j) δ) := by
    rw [O, closure_reProdIm, closure_Ioo (by linarith), closure_Ioo (by linarith)]
    exact hj
  have cR := (totalContinuous (f := f) (z₀ := z) (left S δ) fun s hs =>
    ⟨d.continuousOn.mono fun w hw => (hΓ s hs hw).1, fun h => (hΓ s hs h).2 zK⟩).const_mul
      (1/(2*Real.pi*I))
  exact tendsto_nhds_unique_of_frequently_eq
    (d.continuousOn.continuousAt (o.mem_nhds (sub zK))) cR
    ((mem_closure_iff_frequently.mp cl).mono inside)

end Arche.Lessons.Conformal.GridCauchy
