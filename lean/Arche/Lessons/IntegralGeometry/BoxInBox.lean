import Arche.Lessons.IntegralGeometry.SharedC

/-!
# A box in a box (`x.geo.integral.box-in-box`)
-/

namespace Arche.Lessons.IntegralGeometry.BoxInBox
open Set Real MeasureTheory Metric Measure Filter CauchyMean CauchySurface SharedC
open scoped ENNReal RealInnerProductSpace Pointwise Topology
noncomputable section

variable {a : Space} {r l s : ℝ} {F : ℝ → ℝ≥0∞}

/-! ### Part (b): the points near a box, divided by the position of the nearest point -/

/-- The distance of the number `x` from the interval `[0,l]`. -/
def gap (l x : ℝ) : ℝ := max 0 (max (-x) (x-l))

lemma gap_in {x : ℝ} (h : x ∈ Icc 0 l) : gap l x = 0 :=
  max_eq_left (max_le (by linarith [h.1]) (by linarith [h.2]))

lemma gap_low (hl : 0 ≤ l) {x : ℝ} (h : x < 0) : gap l x = -x := by
  rw [gap,max_eq_left (by linarith : x-l ≤ -x),max_eq_right (by linarith)]

lemma gap_high (hl : 0 ≤ l) {x : ℝ} (h : l < x) : gap l x = x-l := by
  rw [gap,max_eq_right (by linarith : -x ≤ x-l),max_eq_right (by linarith)]

lemma measurable_gap : Measurable (gap l) := by unfold gap; fun_prop

/-- The nearest point of a box is found in each coordinate separately: a point has a distance of at
most `r` from the box if and only if the squares of its three gaps have at most the sum `r²`. -/
lemma thick_iff (ha : ∀ i, 0 ≤ a i) (hr : 0 < r) (x : Space) :
    x ∈ box 0 a + r • closedBall (0 : Space) 1 ↔
      gap (a 0) (x 0)^2+gap (a 1) (x 1)^2+gap (a 2) (x 2)^2 ≤ r^2 := by
  have hs (z : Space) : ‖z‖ ≤ r ↔ z 0^2+z 1^2+z 2^2 ≤ r^2 := by
    rw [← sq_le_sq₀ (norm_nonneg z) hr.le,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  rw [smul_unitClosedBall,norm_of_nonneg hr.le]
  constructor
  · rintro ⟨p,hp,z,hz,rfl⟩
    have h (i) : gap (a i) ((p+z) i)^2 ≤ z i^2 := by
      have h1 := (hp i).1; have h2 := (hp i).2
      simp only [PiLp.zero_apply,zero_add] at h1 h2
      refine sq_le_sq' ?_ ?_ |>.trans (sq_abs _).le
      · linarith [abs_nonneg (z i),le_max_left 0 (max (-(p+z) i) ((p+z) i-a i)),
          show gap (a i) ((p+z) i) = max 0 (max (-(p+z) i) ((p+z) i-a i)) from rfl]
      · refine max_le (abs_nonneg _) (max_le ?_ ?_) <;> rw [PiLp.add_apply]
        · linarith [neg_abs_le (z i)]
        · linarith [le_abs_self (z i)]
    have := (hs z).mp (by simpa using hz)
    linarith [h 0,h 1,h 2]
  · intro h
    let p : Space := WithLp.toLp 2 fun i => max 0 (min (x i) (a i))
    refine mem_add.mpr ⟨p,fun i => ⟨le_max_left _ _,?_⟩,x-p,?_,add_sub_cancel p x⟩
    · simpa [p] using ha i
    · have e (i) : (x-p) i^2 = gap (a i) (x i)^2 := by
        simp only [PiLp.sub_apply,p]
        rcases lt_or_ge (x i) 0 with h0|h0
        · rw [gap_low (ha i) h0,min_eq_left (by linarith [ha i]),max_eq_left h0.le]; ring
        rcases le_or_gt (x i) (a i) with h1|h1
        · rw [gap_in ⟨h0,h1⟩,min_eq_left h1,max_eq_right h0]; ring
        · rw [gap_high (ha i) h1,min_eq_right h1.le,max_eq_right (ha i)]
      rw [mem_closedBall_zero_iff,hs,e,e,e]
      exact h

/-- One coordinate: the numbers inside the interval, and the numbers on both sides of it, which
together form a whole line. -/
lemma split (hl : 0 ≤ l) (hF : Measurable F) (s : ℝ) :
    ∫⁻ x, F (s+gap l x^2) = ENNReal.ofReal l * F s + ∫⁻ y, F (s+y^2) := by
  have h0 : Measurable fun y : ℝ => F (s+y^2) := by fun_prop
  have e1 : ∫⁻ x in Iio 0, F (s+gap l x^2) = ∫⁻ y in Iio 0, F (s+y^2) :=
    setLIntegral_congr_fun measurableSet_Iio fun x hx => by
      simp only [gap_low hl hx,neg_sq]
  have e2 : ∫⁻ x in Icc 0 l, F (s+gap l x^2) = ENNReal.ofReal l * F s := by
    rw [setLIntegral_congr_fun (g := fun _ => F s) measurableSet_Icc fun x hx => by
      simp [gap_in hx]]
    rw [setLIntegral_const,Real.volume_Icc,sub_zero,mul_comm]
  have e3 : ∫⁻ x in Ioi l, F (s+gap l x^2) = ∫⁻ y in Ioi 0, F (s+y^2) := by
    rw [setLIntegral_congr_fun (g := fun x => F (s+(x-l)^2)) measurableSet_Ioi fun x hx => by
      simp only [gap_high hl hx]]
    have := (measurePreserving_sub_right volume l).setLIntegral_comp_preimage
      (measurableSet_Ioi (a := (0:ℝ))) h0
    simpa using this
  have hd1 : Disjoint (Iio (0:ℝ)) (Icc 0 l) :=
    Set.disjoint_left.mpr fun x h1 h2 => absurd h2.1 (not_le.mpr h1)
  have hd2 : Disjoint (Iio (0:ℝ) ∪ Icc 0 l) (Ioi l) :=
    Set.disjoint_left.mpr fun x h1 h2 => by
      rcases h1 with h1|h1
      · exact absurd (hl.trans_lt h2) (not_lt.mpr (le_of_lt h1))
      · exact absurd h2 (not_lt.mpr h1.2)
  have hu : Iio (0:ℝ) ∪ Icc 0 l ∪ Ioi l = univ := by
    rw [eq_univ_iff_forall]; intro x
    rcases lt_or_ge x 0 with h|h
    · exact .inl (.inl h)
    · exact (le_or_gt x l).elim (fun h1 => .inl (.inr ⟨h,h1⟩)) .inr
  have e4 := lintegral_add_compl (μ := volume) (fun y => F (s+y^2)) (measurableSet_Iio (a := (0:ℝ)))
  rw [compl_Iio,setLIntegral_congr Ioi_ae_eq_Ici.symm] at e4
  rw [← setLIntegral_univ (fun x => F (s+gap l x^2)),← hu,lintegral_union measurableSet_Ioi hd2,
    lintegral_union measurableSet_Icc hd1,e1,e2,e3,add_right_comm,add_comm,e4]

/-- The integral over one more coordinate `y` of a function of a sum of squares. -/
def next (F : ℝ → ℝ≥0∞) (s : ℝ) : ℝ≥0∞ := ∫⁻ y, F (s+y^2)

lemma measurable_next (hF : Measurable F) : Measurable (next F) :=
  Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ => F (p.1+p.2^2)) (by fun_prop)

/-- Fubini in space. -/
lemma fubini {f : Space → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x = ∫⁻ x, ∫⁻ y, ∫⁻ z, f !₂[x,y,z] := by
  have mp : MeasurePreserving (fun q : ℝ × ℝ × ℝ => (!₂[q.1,q.2.1,q.2.2] : Space)) volume volume := by
    have h1 := (volume_preserving_finTwoArrow ℝ).symm
    have h2 := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
    have h3 := PiLp.volume_preserving_toLp (Fin 3)
    convert h3.comp (h2.comp ((MeasurePreserving.id volume).prod h1)) using 1
    ext q i
    fin_cases i <;> rfl
  have m : Measurable fun q : ℝ × ℝ × ℝ => f !₂[q.1,q.2.1,q.2.2] := hf.comp mp.measurable
  rw [← mp.lintegral_comp hf,volume_eq_prod,lintegral_prod _ m.aemeasurable]
  refine lintegral_congr fun x => ?_
  have m2 : Measurable fun q : ℝ × ℝ => f !₂[x,q.1,q.2] := m.comp measurable_prodMk_left
  rw [volume_eq_prod,lintegral_prod _ m2.aemeasurable]

/-- Fubini in the plane. -/
lemma fubini₂ {f : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x = ∫⁻ x, ∫⁻ y, f !₂[x,y] := by
  have mp : MeasurePreserving (fun q : ℝ × ℝ => (!₂[q.1,q.2] : EuclideanSpace ℝ (Fin 2))) volume volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  have m : Measurable fun q : ℝ × ℝ => f !₂[q.1,q.2] := hf.comp mp.measurable
  rw [← mp.lintegral_comp hf,volume_eq_prod,lintegral_prod _ m.aemeasurable]

/-- The function which is `1` on `(-∞,r²]` and `0` elsewhere. -/
def cap (r : ℝ) : ℝ → ℝ≥0∞ := (Iic (r^2)).indicator 1

lemma measurable_cap : Measurable (cap r) := measurable_one.indicator measurableSet_Iic

lemma cap_zero : cap r 0 = 1 := indicator_of_mem (show (0:ℝ) ∈ Iic (r^2) from sq_nonneg r) _

/-- An interval of length `2r`, for the points over a face. -/
lemma next_one (hr : 0 < r) : next (cap r) 0 = ENNReal.ofReal (2*r) := by
  have e (y : ℝ) : cap r (0+y^2) = (Icc (-r) r).indicator 1 y := by
    rw [zero_add]
    exact indicator_eq_indicator (by rw [mem_Iic,mem_Icc,← abs_le,← sq_le_sq₀ (abs_nonneg y) hr.le,sq_abs]) rfl
  simp_rw [next,e]
  rw [lintegral_indicator_one measurableSet_Icc,Real.volume_Icc]
  congr 1; ring

/-- A disc of radius `r`, for the points at the edges. -/
lemma next_two (hr : 0 < r) : next (next (cap r)) 0 = ENNReal.ofReal (π*r^2) := by
  have h := fubini₂ (f := (closedBall 0 r).indicator 1) (measurable_one.indicator measurableSet_closedBall)
  rw [lintegral_indicator_one measurableSet_closedBall,EuclideanSpace.volume_closedBall_fin_two] at h
  have e (x y : ℝ) : (closedBall (0 : EuclideanSpace ℝ (Fin 2)) r).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) !₂[x,y] =
      cap r (0+x^2+y^2) := by
    refine indicator_eq_indicator ?_ rfl
    rw [mem_closedBall_zero_iff,← sq_le_sq₀ (norm_nonneg _) hr.le,EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two,mem_Iic,zero_add]
    rfl
  simp_rw [e] at h
  rw [next]; simp_rw [next]
  rw [← h,mul_comm π,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow hr.le]

/-- A ball of radius `r`, for the points at the corners. -/
lemma next_three (hr : 0 < r) : next (next (next (cap r))) 0 = ENNReal.ofReal (4*π/3*r^3) := by
  have h := fubini (f := (closedBall 0 r).indicator 1) (measurable_one.indicator measurableSet_closedBall)
  rw [lintegral_indicator_one measurableSet_closedBall,EuclideanSpace.volume_closedBall_fin_three] at h
  have e (x y z : ℝ) : (closedBall (0 : Space) r).indicator (1 : Space → ℝ≥0∞) !₂[x,y,z] =
      cap r (0+x^2+y^2+z^2) := by
    refine indicator_eq_indicator ?_ rfl
    rw [mem_closedBall_zero_iff,← sq_le_sq₀ (norm_nonneg _) hr.le,EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three,mem_Iic,zero_add]
    rfl
  simp_rw [e] at h
  rw [next]; simp_rw [next]
  rw [← h,mul_comm (4*π/3),ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow hr.le]
  congr 2; ring

/-- The volume of the set of all points with a distance of at most `r` from a box. The terms
belong to the points with no, one, two and three coordinates outside the intervals. -/
theorem volume_thick (ha : ∀ i, 0 ≤ a i) (hr : 0 < r) :
    volume.real (box 0 a + r • closedBall (0 : Space) 1) =
      a 0*a 1*a 2 + 2*(a 0*a 1+a 1*a 2+a 2*a 0)*r + π*(a 0+a 1+a 2)*r^2 + 4*π/3*r^3 := by
  have m0 := measurable_cap (r := r)
  have m1 := measurable_next m0
  have m2 := measurable_next m1
  have e : box 0 a + r • closedBall (0 : Space) 1 =
      {x | gap (a 0) (x 0)^2+gap (a 1) (x 1)^2+gap (a 2) (x 2)^2 ≤ r^2} := by
    ext x; exact thick_iff ha hr x
  have mg (i) := measurable_gap (l := a i)
  have ms : MeasurableSet {x : Space | gap (a 0) (x 0)^2+gap (a 1) (x 1)^2+gap (a 2) (x 2)^2 ≤ r^2} :=
    measurableSet_le (by fun_prop) measurable_const
  have h := fubini (measurable_one.indicator ms)
  rw [lintegral_indicator_one ms] at h
  have e2 (x y z : ℝ) : {x : Space | gap (a 0) (x 0)^2+gap (a 1) (x 1)^2+gap (a 2) (x 2)^2 ≤ r^2}.indicator
      (1 : Space → ℝ≥0∞) !₂[x,y,z] = cap r (0+gap (a 0) x^2+gap (a 1) y^2+gap (a 2) z^2) :=
    indicator_eq_indicator (by rw [zero_add]; rfl) rfl
  simp_rw [e2,split (ha 2) m0] at h
  change _ = ∫⁻ x, ∫⁻ y, (ENNReal.ofReal (a 2)*cap r _+next (cap r) (0+gap (a 0) x^2+gap (a 1) y^2)) at h
  have s1 (s : ℝ) : ∫⁻ y, (ENNReal.ofReal (a 2)*cap r (s+gap (a 1) y^2)+next (cap r) (s+gap (a 1) y^2)) =
      ENNReal.ofReal (a 2)*(ENNReal.ofReal (a 1)*cap r s+next (cap r) s) +
        (ENNReal.ofReal (a 1)*next (cap r) s+next (next (cap r)) s) := by
    rw [lintegral_add_left (by fun_prop),lintegral_const_mul _ (by fun_prop),split (ha 1) m0,
      split (ha 1) m1]
    rfl
  simp_rw [s1] at h
  rw [lintegral_add_left (by fun_prop),lintegral_const_mul _ (by fun_prop),
    lintegral_add_left (by fun_prop),lintegral_const_mul _ (by fun_prop),
    lintegral_add_left (by fun_prop),lintegral_const_mul _ (by fun_prop),
    split (ha 0) m0,split (ha 0) m1,split (ha 0) m2] at h
  change _ = ENNReal.ofReal (a 2)*(ENNReal.ofReal (a 1)*(ENNReal.ofReal (a 0)*cap r 0+next (cap r) 0)+
    (ENNReal.ofReal (a 0)*next (cap r) 0+next (next (cap r)) 0))+
    (ENNReal.ofReal (a 1)*(ENNReal.ofReal (a 0)*next (cap r) 0+next (next (cap r)) 0)+
    (ENNReal.ofReal (a 0)*next (next (cap r)) 0+next (next (next (cap r))) 0)) at h
  rw [cap_zero,next_one hr,next_two hr,next_three hr,mul_one] at h
  have h0 := ha 0; have h1 := ha 1; have h2 := ha 2
  have hp := pi_pos
  rw [e,measureReal_def,h]
  repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul]
  repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul]
  repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  repeat rw [ENNReal.toReal_ofReal (by positivity)]
  ring

/-- If one set lies in another one, this holds for the points near them, in any position. -/
lemma thick_mono {K L : Set Space} (cK : IsCompact K) (cL : IsCompact L) (f g : Space ≃ᵢ Space)
    (h : f '' K ⊆ g '' L) (hr : 0 < r) :
    volume.real (K + r • closedBall (0 : Space) 1) ≤ volume.real (L + r • closedBall (0 : Space) 1) := by
  have im (f : Space ≃ᵢ Space) (K : Set Space) : f '' cthickening r K = cthickening r (f '' K) := by
    ext y
    obtain ⟨x,rfl⟩ := f.surjective y
    rw [f.injective.mem_set_image,mem_cthickening_iff,mem_cthickening_iff,infEDist_image f.isometry]
  have e {K : Set Space} (cK : IsCompact K) (f : Space ≃ᵢ Space) :
      volume.real (K + r • closedBall (0 : Space) 1) = volume.real (cthickening r (f '' K)) := by
    rw [smul_unitClosedBall,norm_of_nonneg hr.le,cK.add_closedBall_zero hr.le,← im,volume_isometry]
  rw [e cK f,e cL g]
  exact measureReal_mono (cthickening_subset_of_subset r h)
    ((cL.image g.continuous).cthickening).measure_lt_top.ne

/-- Certifies `x.geo.integral.box-in-box.solution`. Two boxes with the edges `a₀,a₁,a₂` and
`b₀,b₁,b₂` are placed in space by arbitrary distance-preserving maps `f` and `g`. If the first lies
in the second, then (a) `ab+bc+ca` and (b) the sum `a+b+c` of the edges are at most those of the
second box. -/
theorem box_in_box {a b : Space} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (f g : Space ≃ᵢ Space)
    (h : f '' box 0 a ⊆ g '' box 0 b) :
    a 0*a 1+a 1*a 2+a 2*a 0 ≤ b 0*b 1+b 1*b 2+b 2*b 0 ∧ a 0+a 1+a 2 ≤ b 0+b 1+b 2 := by
  obtain ⟨vA,cA,iA⟩ := isBody_box 0 ha
  obtain ⟨vB,cB,-⟩ := isBody_box 0 hb
  constructor
  · -- the first box, moved into the second one, has the smaller surface
    let q := f.trans g.symm
    have h1 : q '' box 0 a ⊆ box 0 b := by
      rintro _ ⟨x,hx,rfl⟩
      obtain ⟨y,hy,e⟩ := h ⟨x,hx,rfl⟩
      simpa [q,← e] using hy
    have hq : IsCompact (q '' box 0 a) := cA.image q.continuous
    have vq : Convex ℝ (q '' box 0 a) := by
      have : q '' box 0 a = q.toRealAffineIsometryEquiv '' box 0 a := by simp
      rw [this]; exact vA.affine_image q.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
    have iq : (interior (q '' box 0 a)).Nonempty := by
      have : q '' interior (box 0 a) = interior (q '' box 0 a) := q.toHomeomorph.image_interior _
      rw [← this]; exact iA.image q
    have h2 := S_mono vq hq iq vB cB h1
    rw [S_isometry,surface_box 0 ha,surface_box 0 hb] at h2
    linarith
  · have hp := pi_pos
    -- divide the inequality of the volumes by `πr²`
    have key (r : ℝ) (hr : 0 < r) :
        a 0*a 1*a 2/π*r⁻¹^2+2*(a 0*a 1+a 1*a 2+a 2*a 0)/π*r⁻¹+(a 0+a 1+a 2) ≤
        b 0*b 1*b 2/π*r⁻¹^2+2*(b 0*b 1+b 1*b 2+b 2*b 0)/π*r⁻¹+(b 0+b 1+b 2) := by
      have h1 := thick_mono cA cB f g h hr
      rw [volume_thick (fun i => (ha i).le) hr,volume_thick (fun i => (hb i).le) hr] at h1
      have e (p q s : ℝ) : p/π*r⁻¹^2+2*q/π*r⁻¹+s = (p+2*q*r+π*s*r^2)/(π*r^2) := by
        field_simp
      rw [e,e]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have lim (p q s : ℝ) : Tendsto (fun r : ℝ => p/π*r⁻¹^2+2*q/π*r⁻¹+s) atTop (𝓝 s) := by
      simpa using (((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).const_mul (p/π)).add
        ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (2*q/π)) |>.add_const s
    exact le_of_tendsto_of_tendsto (lim _ _ _) (lim _ _ _)
      ((eventually_gt_atTop 0).mono fun r hr => key r hr)

end
end Arche.Lessons.IntegralGeometry.BoxInBox
