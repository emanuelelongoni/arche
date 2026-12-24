import Arche.Lessons.IntegralGeometry.SharedC

/-!
# The surface area is continuous (`geo.integral.surface-continuous`)
-/

namespace Arche.Lessons.IntegralGeometry.SurfaceContinuous
open Set Real MeasureTheory Metric Measure Filter CauchyMean CauchySurface SharedC
open scoped ENNReal RealInnerProductSpace Pointwise Topology
noncomputable section

variable {K L X Y C : Set Space} {r ϱ η : ℝ}

/-- The closed unit ball `B`. -/
abbrev B : Set Space := closedBall 0 1

/-- Step 1, part (a): a bounded summand can be cancelled. -/
theorem cancel (cY : IsClosed Y) (hY : Convex ℝ Y) (hC : Bornology.IsBounded C) (nC : C.Nonempty)
    (h : X + C ⊆ Y + C) : X ⊆ Y := by
  intro x hx
  obtain ⟨z₀,hz₀⟩ := nC
  have nY : Y.Nonempty := by
    obtain ⟨y,hy,-⟩ := mem_add.mp (h (add_mem_add hx hz₀))
    exact ⟨y,hy⟩
  by_contra hxY
  obtain ⟨u,-,c,hu⟩ := (Convex.Separation.separation cY nY hY x).1 hxY
  have hcx : c < ⟪u,x⟫ := let ⟨y,hy⟩ := nY; (hu y hy).2
  -- `m` is the least upper bound of `⟨u,z⟩` on `C`
  let S := (fun z => ⟪u,z⟫) '' C
  have bS : BddAbove S := by
    obtain ⟨R,hR⟩ := hC.exists_norm_le
    refine ⟨‖u‖*R,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact (real_inner_le_norm u z).trans (mul_le_mul_of_nonneg_left (hR z hz) (norm_nonneg u))
  obtain ⟨_,⟨z,hz,rfl⟩,hzm⟩ := exists_lt_of_lt_csSup (s := S) ⟨_,z₀,hz₀,rfl⟩
    (show sSup S-(⟪u,x⟫-c) < sSup S by linarith)
  obtain ⟨y,hy,w,hw,e⟩ := mem_add.mp (h (add_mem_add hx hz))
  have h1 : ⟪u,w⟫ ≤ sSup S := le_csSup bS ⟨w,hw,rfl⟩
  have h2 := congrArg (fun v => ⟪u,v⟫) e
  simp only [inner_add_right] at h2 hzm
  linarith [(hu y hy).1]

/-- Step 2, part (b): `L` lies between two scaled copies of `K`. -/
theorem scaled (hK : Convex ℝ K) (cK : IsCompact K) (hϱ : 0 < ϱ) (hB : ϱ • B ⊆ K)
    (hL : Convex ℝ L) (cL : IsCompact L) (h0 : 0 ≤ η) (h1 : η < 1)
    (hKL : K ⊆ L + (η*ϱ) • B) (hLK : L ⊆ K + (η*ϱ) • B) :
    (1-η) • K ⊆ L ∧ L ⊆ (1+η) • K ∧ (interior L).Nonempty ∧
    (1-η)^2 * ar (frontier K) ≤ ar (frontier L) ∧ ar (frontier L) ≤ (1+η)^2 * ar (frontier K) ∧
    (1-η)^3 * volume.real K ≤ volume.real L ∧ volume.real L ≤ (1+η)^3 * volume.real K := by
  have hsub : (η*ϱ) • B ⊆ η • K := by rw [mul_smul]; exact smul_set_mono hB
  have a1 : L ⊆ (1+η) • K := by
    rw [hK.add_smul zero_le_one h0,one_smul]
    exact hLK.trans (add_subset_add_left hsub)
  have a2 : (1-η) • K ⊆ L := by
    refine cancel cL.isClosed hL ((isCompact_closedBall (0:Space) 1).smul (η*ϱ)).isBounded
      ⟨(η*ϱ) • 0,smul_mem_smul_set (by simp)⟩ (Subset.trans ?_ hKL)
    refine (add_subset_add_left hsub).trans ?_
    rw [← hK.add_smul (by linarith) h0,sub_add_cancel,one_smul]
  have iK : (interior K).Nonempty := by
    refine ⟨0,mem_interior_iff_mem_nhds.mpr (mem_of_superset (closedBall_mem_nhds 0 hϱ) ?_)⟩
    simpa [smul_unitClosedBall,abs_of_pos hϱ] using hB
  have p1 : 0 < 1-η := by linarith
  have p2 : 0 < 1+η := by linarith
  obtain ⟨c1,c2,c3⟩ := isBody_smul hK cK iK p1
  obtain ⟨d1,d2,d3⟩ := isBody_smul hK cK iK p2
  have iL := c3.mono (interior_mono a2)
  refine ⟨a2,a1,iL,?_,?_,?_,?_⟩
  · rw [← S_smul p1]; exact S_mono c1 c2 c3 hL cL a2
  · rw [← S_smul p2]; exact S_mono hL cL iL d1 d2 a1
  · rw [← volume_smul p1.le]; exact measureReal_mono a2 cL.measure_lt_top.ne
  · rw [← volume_smul p2.le]; exact measureReal_mono a1 d2.measure_lt_top.ne

/-- Step 3, part (c), for a body with the interior point `0`. The numbers `rₙ` may be negative,
because `rB = |r|B`. -/
lemma limit_centred {K' : ℕ → Set Space} {r : ℕ → ℝ} (hK : Convex ℝ K) (cK : IsCompact K)
    (h0 : (0 : Space) ∈ interior K) (hK' : ∀ n, Convex ℝ (K' n)) (cK' : ∀ n, IsCompact (K' n))
    (hr : Tendsto r atTop (𝓝 0)) (h1 : ∀ n, K' n ⊆ K + r n • B) (h2 : ∀ n, K ⊆ K' n + r n • B) :
    Tendsto (fun n => ar (frontier (K' n))) atTop (𝓝 (ar (frontier K))) ∧
    Tendsto (fun n => volume.real (K' n)) atTop (𝓝 (volume.real K)) := by
  obtain ⟨ϱ,hϱ,hB⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have hB' : ϱ • B ⊆ K := by simpa [smul_unitClosedBall,abs_of_pos hϱ] using hB
  let η : ℕ → ℝ := fun n => |r n|/ϱ
  have hη : Tendsto η atTop (𝓝 0) := by simpa using hr.abs.div_const ϱ
  have hball (n) : r n • B = (η n*ϱ) • B := by
    rw [smul_unitClosedBall,smul_unitClosedBall]
    simp only [η,div_mul_cancel₀ _ hϱ.ne',norm_eq_abs,abs_abs]
  have key : ∀ᶠ n in atTop, _ := (hη.eventually_lt_const one_pos).mono fun n hn =>
    scaled hK cK hϱ hB' (hK' n) (cK' n) (by positivity) hn (hball n ▸ h2 n) (hball n ▸ h1 n)
  have lim (s : ℝ) (k : ℕ) (a : ℝ) : Tendsto (fun n => (1+s*η n)^k*a) atTop (𝓝 a) := by
    simpa using (((hη.const_mul s).const_add 1).pow k).mul_const a
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (lim (-1) 2 _) (lim 1 2 _) ?_ ?_
    · filter_upwards [key] with n h; simpa [← sub_eq_add_neg] using h.2.2.2.1
    · filter_upwards [key] with n h; simpa using h.2.2.2.2.1
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (lim (-1) 3 _) (lim 1 3 _) ?_ ?_
    · filter_upwards [key] with n h; simpa [← sub_eq_add_neg] using h.2.2.2.2.2.1
    · filter_upwards [key] with n h; simpa using h.2.2.2.2.2.2

/-- Certifies `geo.integral.surface-continuous.proof`. Here `B` is the closed unit ball, `S(K)` is
the area `ar (frontier K)` of the border, and `V` is Lebesgue measure.
(a) A bounded nonempty summand can be cancelled in an inclusion of `X+C` in `Y+C` with `Y` closed
and convex. (b) If `ϱB ⊆ K` and `K`, `L` lie in each other up to `ηϱB`, then
`(1-η)K ⊆ L ⊆ (1+η)K`, `L` has interior points, and the surface areas and volumes satisfy the
corresponding inequalities. (c) Surface area and volume are continuous at a convex body. The last
two parts are the example: the boxes `[0,1]²×[0,1/n]` have the surface area `2+4/n` and approach a
square of area `1`. -/
theorem surface_continuous :
    (∀ X Y C : Set Space, IsClosed Y → Convex ℝ Y → Bornology.IsBounded C → C.Nonempty →
      X + C ⊆ Y + C → X ⊆ Y) ∧
    (∀ (K L : Set Space) (ϱ η : ℝ), Convex ℝ K → IsCompact K → (interior K).Nonempty →
      0 < ϱ → ϱ • B ⊆ K → Convex ℝ L → IsCompact L → 0 ≤ η → η < 1 →
      K ⊆ L + (η*ϱ) • B → L ⊆ K + (η*ϱ) • B →
      (1-η) • K ⊆ L ∧ L ⊆ (1+η) • K ∧ (interior L).Nonempty ∧
      (1-η)^2 * ar (frontier K) ≤ ar (frontier L) ∧ ar (frontier L) ≤ (1+η)^2 * ar (frontier K) ∧
      (1-η)^3 * volume.real K ≤ volume.real L ∧ volume.real L ≤ (1+η)^3 * volume.real K) ∧
    (∀ (K : Set Space) (K' : ℕ → Set Space) (r : ℕ → ℝ),
      Convex ℝ K → IsCompact K → (interior K).Nonempty →
      (∀ n, Convex ℝ (K' n) ∧ IsCompact (K' n) ∧ (interior (K' n)).Nonempty) →
      Tendsto r atTop (𝓝 0) → (∀ n, K' n ⊆ K + r n • B) → (∀ n, K ⊆ K' n + r n • B) →
      Tendsto (fun n => ar (frontier (K' n))) atTop (𝓝 (ar (frontier K))) ∧
      Tendsto (fun n => volume.real (K' n)) atTop (𝓝 (volume.real K))) ∧
    (∀ n : ℕ, 0 < n → ar (frontier (box 0 !₂[1,1,1/(n:ℝ)])) = 2+4/(n:ℝ) ∧
      box 0 !₂[1,1,1/(n:ℝ)] ⊆ box 0 !₂[1,1,0] + (1/(n:ℝ)) • B ∧
      box 0 !₂[1,1,0] ⊆ box 0 !₂[1,1,1/(n:ℝ)] + (1/(n:ℝ)) • B) ∧
    ar (box 0 !₂[1,1,0]) = 1 := by
  refine ⟨fun X Y C => cancel,
    fun K L ϱ η hK cK _ hϱ hB hL cL => scaled hK cK hϱ hB hL cL,?_,?_,?_⟩
  · intro K K' r hK cK iK hK' hr h1 h2
    -- move an interior point of `K` to `0`
    obtain ⟨a,ha⟩ := iK
    have h := limit_centred (K := -a +ᵥ K) (K' := fun n => -a +ᵥ K' n) (hK.vadd _) (cK.vadd _)
      (by rw [interior_vadd]; exact mem_vadd_set.mpr ⟨a,ha,by simp⟩)
      (fun n => (hK' n).1.vadd _) (fun n => (hK' n).2.1.vadd _) hr
      (fun n => by rw [vadd_add_assoc]; exact vadd_set_mono (h1 n))
      (fun n => by rw [vadd_add_assoc]; exact vadd_set_mono (h2 n))
    simpa only [S_vadd,volume_vadd] using h
  · intro n hn
    have hp : 0 < 1/(n:ℝ) := by positivity
    refine ⟨?_,?_,?_⟩
    · rw [surface_box 0 fun i => by fin_cases i <;> simp [hn]]
      simp; ring
    · intro x hx
      refine mem_add.mpr ⟨!₂[x 0,x 1,0],fun i => ?_,!₂[0,0,x 2],?_,?_⟩
      · fin_cases i <;> [simpa using hx 0; simpa using hx 1; simp]
      · rw [smul_unitClosedBall,mem_closedBall_zero_iff,norm_of_nonneg hp.le,
          show ‖(!₂[0,0,x 2] : Space)‖ = |x 2| by
            simp [EuclideanSpace.norm_eq,Fin.sum_univ_three,sqrt_sq_eq_abs]]
        have h2 := hx 2
        rw [abs_of_nonneg h2.1]
        simpa using h2.2
      · ext i; fin_cases i <;> simp
    · intro x hx
      refine mem_add.mpr ⟨x,fun i => ⟨(hx i).1,(hx i).2.trans ?_⟩,0,?_,add_zero x⟩
      · fin_cases i <;> simp
      · exact mem_smul_set.mpr ⟨0,by simp,smul_zero _⟩
  · have e : box 0 !₂[1,1,0] = rect 2 0 0 !₂[1,1,0] := by
      ext x
      constructor
      · intro h
        exact ⟨le_antisymm (by simpa using (h 2).2) (h 2).1,fun j _ => h j⟩
      · rintro ⟨h1,h2⟩ j
        by_cases hj : j = 2
        · subst hj; rw [h1]; simp
        · exact h2 j hj
    rw [e,ar,measure_rect]
    simp [Fin.prod_univ_two,Fin.succAbove]

end
end Arche.Lessons.IntegralGeometry.SurfaceContinuous
