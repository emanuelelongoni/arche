import Mathlib

/-! The inequality of Poincaré on a square, for the first step of `geo.riemann-roch.poisson.proof`. -/

open MeasureTheory Set
namespace Arche.Lessons.GeoRiemannRoch.Squares

/-- Along a segment: the square of a difference is at most the length times the energy. -/
lemma segment {h h' : ℝ → ℝ} {a d : ℝ} (hd : 0 < d)
    (hh : ∀ s ∈ Icc a (a+d), HasDerivAt h (h' s) s) (hc : ContinuousOn h' (Icc a (a+d)))
    {x x' : ℝ} (hx : x ∈ Icc a (a+d)) (hx' : x' ∈ Icc a (a+d)) :
    (h x - h x')^2 ≤ d * ∫ s in Icc a (a+d), h' s ^ 2 := by
  have key : ∀ u v, u ∈ Icc a (a+d) → v ∈ Icc a (a+d) → u ≤ v →
      (h v - h u)^2 ≤ d * ∫ s in Icc a (a+d), h' s ^ 2 := by
    intro u v hu hv huv
    have sub : Icc u v ⊆ Icc a (a+d) := Icc_subset_Icc hu.1 hv.2
    have ii : IntervalIntegrable h' volume u v :=
      (hc.mono (by rwa [uIcc_of_le huv])).intervalIntegrable
    have ftc : ∫ s in u..v, h' s = h v - h u :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs => hh s (sub (by rwa [uIcc_of_le huv] at hs))) ii
    have i1 : IntegrableOn h' (Icc u v) := (hc.mono sub).integrableOn_Icc
    have i2 : IntegrableOn (fun s => h' s ^ 2) (Icc u v) := ((hc.mono sub).pow 2).integrableOn_Icc
    set c := h v - h u
    have e1 : ∫ s in Icc u v, h' s = c := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le huv, ftc]
    -- expand the square of `(v-u) h' - c`
    have pos : 0 ≤ ∫ s in Icc u v, ((v-u) * h' s - c)^2 := integral_nonneg fun s => sq_nonneg _
    have ex : ∫ s in Icc u v, ((v-u) * h' s - c)^2
        = (v-u)^2 * (∫ s in Icc u v, h' s ^2) - (v-u) * c^2 := by
      have : ∀ s, ((v-u) * h' s - c)^2 = (v-u)^2 * h' s ^2 - 2*(v-u)*c * h' s + c^2 := by
        intro s; ring
      simp_rw [this]
      rw [integral_add (by exact (i2.const_mul _).sub (i1.const_mul _)) (by simp),
        integral_sub (i2.const_mul _) (i1.const_mul _), integral_const_mul, integral_const_mul, e1]
      simp [huv]; ring
    have mono : ∫ s in Icc u v, h' s ^2 ≤ ∫ s in Icc a (a+d), h' s ^ 2 :=
      setIntegral_mono_set ((hc.pow 2).integrableOn_Icc) (ae_of_all _ fun s => sq_nonneg _)
        (ae_of_all _ sub)
    have nn : 0 ≤ ∫ s in Icc u v, h' s ^2 := integral_nonneg fun s => sq_nonneg _
    rcases eq_or_lt_of_le huv with rfl | lt
    · simp only [c, sub_self]
      have := nn.trans mono
      simpa using mul_nonneg hd.le this
    · have : (v-u) * c^2 ≤ (v-u) * ((v-u) * ∫ s in Icc u v, h' s ^2) := by nlinarith
      have := le_of_mul_le_mul_left this (sub_pos.2 lt)
      have h3 : v - u ≤ d := by linarith [hu.1, hv.2]
      exact this.trans (mul_le_mul h3 mono nn hd.le)
  rcases le_total x x' with l | l
  · rw [← neg_sub, neg_sq]; exact key _ _ hx hx' l
  · exact key _ _ hx' hx l

/-- `ana.sobolev.poincare` (b) for `n = p = 2`, as it is cited in Step 1. -/
theorem square {g gx gy : ℝ → ℝ → ℝ} {a b d : ℝ} (hd : 0 < d)
    (hx : ∀ s ∈ Icc a (a+d), ∀ t ∈ Icc b (b+d), HasDerivAt (fun s => g s t) (gx s t) s)
    (hy : ∀ s ∈ Icc a (a+d), ∀ t ∈ Icc b (b+d), HasDerivAt (fun t => g s t) (gy s t) t)
    (cg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (Icc a (a+d) ×ˢ Icc b (b+d)))
    (cx : ContinuousOn (fun p : ℝ × ℝ => gx p.1 p.2) (Icc a (a+d) ×ˢ Icc b (b+d)))
    (cy : ContinuousOn (fun p : ℝ × ℝ => gy p.1 p.2) (Icc a (a+d) ×ˢ Icc b (b+d))) :
    ∃ m : ℝ, ∫ p in Icc a (a+d) ×ˢ Icc b (b+d), (g p.1 p.2 - m)^2
      ≤ 2 * d^2 * ∫ p in Icc a (a+d) ×ˢ Icc b (b+d), (gx p.1 p.2 ^2 + gy p.1 p.2 ^2) := by
  set I := Icc a (a+d)
  set J := Icc b (b+d)
  have cQ : IsCompact (I ×ˢ J) := isCompact_Icc.prod isCompact_Icc
  have mQ : MeasurableSet (I ×ˢ J) := measurableSet_Icc.prod measurableSet_Icc
  have vI : volume.real I = d := by simp [I, measureReal_def, hd.le]
  have vJ : volume.real J = d := by simp [J, measureReal_def, hd.le]
  have vQ : volume.real (I ×ˢ J) = d^2 := by
    rw [Measure.volume_eq_prod, measureReal_prod_prod, vI, vJ, sq]
  have ig := cg.integrableOn_compact cQ (μ := volume)
  have ig2 : IntegrableOn (fun p : ℝ × ℝ => g p.1 p.2 ^2) (I ×ˢ J) := (cg.pow 2).integrableOn_compact cQ (μ := volume)
  have ix : IntegrableOn (fun p : ℝ × ℝ => gx p.1 p.2 ^2) (I ×ˢ J) := (cx.pow 2).integrableOn_compact cQ (μ := volume)
  have iy : IntegrableOn (fun p : ℝ × ℝ => gy p.1 p.2 ^2) (I ×ˢ J) := (cy.pow 2).integrableOn_compact cQ (μ := volume)
  have fin : IsFiniteMeasure (volume.restrict (I ×ˢ J)) :=
    ⟨by simpa using cQ.measure_lt_top⟩
  let G : ℝ := ∫ p in I ×ˢ J, g p.1 p.2
  let m := G / d^2
  let H1 : ℝ → ℝ := fun t => ∫ s in I, gx s t ^2
  let H2 : ℝ → ℝ := fun s => ∫ t in J, gy s t ^2
  have prodr : volume.restrict (I ×ˢ J) = (volume.restrict I).prod (volume.restrict J) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have fx : ∫ p in I ×ˢ J, gx p.1 p.2 ^2 = ∫ t in J, H1 t := by
    rw [prodr]; rw [IntegrableOn, prodr] at ix
    exact integral_prod_symm _ ix
  have fy : ∫ p in I ×ˢ J, gy p.1 p.2 ^2 = ∫ s in I, H2 s := by
    rw [prodr]; rw [IntegrableOn, prodr] at iy
    exact integral_prod _ iy
  have iH1 : IntegrableOn H1 J := by
    rw [IntegrableOn, prodr] at ix; exact ix.integral_prod_right
  have iH2 : IntegrableOn H2 I := by
    rw [IntegrableOn, prodr] at iy; exact iy.integral_prod_left
  have iH1' : IntegrableOn (fun p : ℝ × ℝ => H1 p.2) (I ×ˢ J) := by
    rw [IntegrableOn, prodr]
    exact Integrable.comp_snd iH1 _
  have iH2' : IntegrableOn (fun p : ℝ × ℝ => H2 p.1) (I ×ˢ J) := by
    rw [IntegrableOn, prodr]
    exact Integrable.comp_fst iH2 _
  have eH1 : ∫ p in I ×ˢ J, H1 p.2 = d * ∫ t in J, H1 t := by
    rw [prodr, integral_fun_snd (μ := volume.restrict I) (ν := volume.restrict J) H1]; simp [vI]
  have eH2 : ∫ p in I ×ˢ J, H2 p.1 = d * ∫ s in I, H2 s := by
    rw [prodr, integral_fun_fst (μ := volume.restrict I) (ν := volume.restrict J) H2]; simp [vJ]
  -- two points of the square, joined by a horizontal and a vertical segment
  have two : ∀ p ∈ I ×ˢ J, ∀ q ∈ I ×ˢ J,
      (g p.1 p.2 - g q.1 q.2)^2 ≤ 2*d*H1 p.2 + 2*d*H2 q.1 := by
    rintro ⟨x,y⟩ ⟨h1,h2⟩ ⟨x',y'⟩ ⟨h3,h4⟩
    have A := segment hd (h := fun s => g s y) (h' := fun s => gx s y) (a := a)
      (fun s hs => hx s hs y h2)
      (cx.comp (f := fun s => (s,y)) (by fun_prop) (fun s hs => ⟨hs,h2⟩)) h1 h3
    have B := segment hd (h := fun t => g x' t) (h' := fun t => gy x' t) (a := b)
      (fun t ht => hy x' h3 t ht)
      (cy.comp (f := fun t => (x',t)) (by fun_prop) (fun t ht => ⟨h3,ht⟩)) h2 h4
    simp only at A B h1 h2 h3 h4 ⊢
    change _ ≤ d * H1 y at A
    change _ ≤ d * H2 x' at B
    nlinarith [sq_nonneg ((g x y - g x' y) - (g x' y - g x' y'))]
  have one : ∀ p ∈ I ×ˢ J, d^2 * (g p.1 p.2 - m)^2 ≤ 2*d^3*H1 p.2 + 2*d^2*∫ s in I, H2 s := by
    intro p hp
    set c := g p.1 p.2
    have e : ∫ q in I ×ˢ J, (c - g q.1 q.2)^2
        = d^2*c^2 - 2*c*G + ∫ q in I ×ˢ J, g q.1 q.2 ^2 := by
      have : ∀ q : ℝ × ℝ, (c - g q.1 q.2)^2 = c^2 - 2*c*g q.1 q.2 + g q.1 q.2 ^2 := by
        intro q; ring
      simp_rw [this]
      rw [integral_add (by exact (integrable_const _).sub (ig.const_mul _)) ig2,
        integral_sub (integrable_const _) (ig.const_mul _), integral_const_mul]
      simp [vQ, G]
    have v : 0 ≤ ∫ q in I ×ˢ J, (m - g q.1 q.2)^2 := integral_nonneg fun q => sq_nonneg _
    have e' : ∫ q in I ×ˢ J, (m - g q.1 q.2)^2
        = d^2*m^2 - 2*m*G + ∫ q in I ×ˢ J, g q.1 q.2 ^2 := by
      have : ∀ q : ℝ × ℝ, (m - g q.1 q.2)^2 = m^2 - 2*m*g q.1 q.2 + g q.1 q.2 ^2 := by
        intro q; ring
      simp_rw [this]
      rw [integral_add (by exact (integrable_const _).sub (ig.const_mul _)) ig2,
        integral_sub (integrable_const _) (ig.const_mul _), integral_const_mul]
      simp [vQ, G]
    have Gm : G = d^2 * m := by simp only [m]; field_simp
    have up : ∫ q in I ×ˢ J, (c - g q.1 q.2)^2 ≤ ∫ q in I ×ˢ J, (2*d*H1 p.2 + 2*d*H2 q.1) := by
      refine setIntegral_mono_on ?_ ((integrable_const _).add (iH2'.const_mul _)) mQ
        fun q hq => two p hp q hq
      exact ((continuousOn_const.sub cg).pow 2).integrableOn_compact cQ
    rw [integral_add (integrable_const _) (iH2'.const_mul _), integral_const_mul (2*d) (fun q : ℝ × ℝ => H2 q.1), eH2] at up
    simp only [integral_const, measureReal_restrict_apply_univ, vQ, smul_eq_mul] at up
    rw [e] at up; rw [e'] at v
    rw [Gm] at up v
    nlinarith
  refine ⟨m, ?_⟩
  have im : IntegrableOn (fun p : ℝ × ℝ => (g p.1 p.2 - m)^2) (I ×ˢ J) :=
    ((cg.sub continuousOn_const).pow 2).integrableOn_compact cQ
  have fin2 := setIntegral_mono_on (im.const_mul (d^2))
    ((iH1'.const_mul (2*d^3)).add (integrable_const (2*d^2*∫ s in I, H2 s))) mQ one
  simp only [Pi.add_apply] at fin2
  rw [integral_add (iH1'.const_mul _) (integrable_const _), integral_const_mul, integral_const_mul,
    eH1] at fin2
  simp only [integral_const, measureReal_restrict_apply_univ, vQ, smul_eq_mul] at fin2
  rw [integral_add ix iy, fx, fy]
  have d2 : 0 < d^2 := by positivity
  refine le_of_mul_le_mul_left ?_ d2
  nlinarith

end Arche.Lessons.GeoRiemannRoch.Squares
