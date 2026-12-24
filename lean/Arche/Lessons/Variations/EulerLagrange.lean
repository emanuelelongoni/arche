import Mathlib
import Arche.Lessons.Variations.Lemma
open Set Filter MeasureTheory intervalIntegral
open scoped Topology
noncomputable section
namespace Arche.Lessons.Variations.EulerLagrange

open Arche.Lessons.Variations

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ}

/-- Position and velocity perturbations about the given curve. Outside the
interval take continuous extensions, for instance by freezing the endpoints. -/
structure Variation (a b : ℝ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  z : ℝ → E × E
  cont : Continuous z
  der : ∀ t ∈ Icc a b, HasDerivWithinAt (fun r => (z r).1) (z t).2 (Icc a b) t
  left : (z a).1 = 0
  right : (z b).1 = 0

/-- F(t,z) is L at (x,x') + z. Time may be clamped to [a,b]. -/
structure Density (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  F : ℝ → E × E → ℝ
  D : ℝ → (E × E) → E × E →L[ℝ] ℝ
  cf : Continuous (Function.uncurry F)
  cd : Continuous (Function.uncurry D)
  diff : ∀ t z, HasFDerivAt (F t) (D t z) z

def J (a b : ℝ) (L : Density E) (z : ℝ → E × E) := ∫ t in a..b, L.F t (z t)
def delta (a b : ℝ) (L : Density E) (z : ℝ → E × E) := ∫ t in a..b, L.D t 0 (z t)
def P (L : Density E) (t : ℝ) := (L.D t 0).comp (ContinuousLinearMap.inr ℝ E E)
def Q (L : Density E) (t : ℝ) := (L.D t 0).comp (ContinuousLinearMap.inl ℝ E E)
def Stationary (a b : ℝ) (L : Density E) :=
  Continuous (Q L) ∧ ∀ t ∈ Icc a b, HasDerivWithinAt (P L) (Q L t) (Icc a b) t

lemma underIntegral (F D : ℝ → ℝ → ℝ)
    (cf : Continuous (Function.uncurry F)) (cd : Continuous (Function.uncurry D))
    (d : ∀ s t, HasDerivAt (fun r => F r t) (D s t) s) (a b s : ℝ) :
    HasDerivAt (fun r => ∫ t in a..b, F r t) (∫ t in a..b, D s t) s := by
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a := s-1) (b := s+1)).prod
    (isCompact_uIcc (a := a) (b := b))).exists_bound_of_continuousOn cd.continuousOn
  have c (r : ℝ) : Continuous (F r) := cf.comp (continuous_const.prodMk continuous_id)
  have e : Continuous (D s) := cd.comp (continuous_const.prodMk continuous_id)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (bound := fun _ => C) (Icc_mem_nhds (by linarith : s-1 < s)
    (by linarith : s < s+1)) (.of_forall fun r => (c r).aestronglyMeasurable)
    ((c s).intervalIntegrable _ _) e.aestronglyMeasurable
    (.of_forall fun t ht r hr => hC (r,t) ⟨hr,uIoc_subset_uIcc ht⟩)
    intervalIntegrable_const (.of_forall fun t _ r _ => d r t)).2

lemma along (L : Density E) (z w : ℝ → E × E) (cz : Continuous z) (cw : Continuous w)
    (a b s : ℝ) :
    HasDerivAt (fun r => J a b L (fun t => z t + r • w t))
      (∫ t in a..b, L.D t (z t + s • w t) (w t)) s := by
  have c : Continuous (fun p : ℝ × ℝ => (p.2,z p.2 + p.1 • w p.2)) := by fun_prop
  apply underIntegral (fun r t => L.F t (z t + r • w t))
    (fun r t => L.D t (z t + r • w t) (w t)) (L.cf.comp c)
    ((L.cd.comp c).clm_apply (cw.comp continuous_snd))
  intro r t
  have der : HasDerivAt (fun u : ℝ => z t + u • w t) (w t) r := by
    simpa using! ((hasDerivAt_id' r).smul_const (w t)).const_add (z t)
  exact (L.diff t _).comp_hasDerivAt r der

lemma small (z : ℝ → E × E) (cz : Continuous z) (a b : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Icc a b, ‖s • z t‖ < ε := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn cz.continuousOn
  have c : Continuous (fun s : ℝ => ‖s‖ * C) := by fun_prop
  filter_upwards [c.continuousAt.eventually (gt_mem_nhds (by simpa using he :
    ‖(0 : ℝ)‖ * C < ε))] with s hs t ht
  rw [norm_smul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hC t ht) (norm_nonneg s)) hs

lemma first (L : Density E) {ε : ℝ} (he : 0 < ε)
    (minim : ∀ u : Variation a b E, (∀ t ∈ Icc a b, ‖u.z t‖ < ε) →
      J a b L 0 ≤ J a b L u.z) (u : Variation a b E) : delta a b L u.z = 0 := by
  have der : HasDerivAt (fun s : ℝ => J a b L (fun t => s • u.z t)) (delta a b L u.z) 0 := by
    simpa [delta] using! along L 0 u.z continuous_zero u.cont a b 0
  apply IsLocalMin.hasDerivAt_eq_zero _ der
  change ∀ᶠ s in 𝓝 (0 : ℝ), J a b L (fun t => (0 : ℝ) • u.z t) ≤ _
  simp only [zero_smul]
  filter_upwards [small _ u.cont a b he] with s hs
  exact minim ⟨fun t => s • u.z t, (continuous_const (y := s)).smul u.cont,
    fun t ht => (u.der t ht).const_smul s, by simp [u.left], by simp [u.right]⟩ hs

lemma continuousQ (L : Density E) : Continuous (Q L) := by
  have c : Continuous (fun t => L.D t 0) := L.cd.comp (continuous_id.prodMk continuous_const)
  exact c.clm_comp continuous_const

set_option maxHeartbeats 800000 in
lemma fromFirst (ab : a < b) (L : Density E)
    (h : ∀ u : Variation a b E, delta a b L u.z = 0) : Stationary a b L := by
  have cq := continuousQ L
  have cp : Continuous (P L) := by
    have c : Continuous (fun t => L.D t 0) := L.cd.comp (continuous_id.prodMk continuous_const)
    exact c.clm_comp continuous_const
  let R := fun t => ∫ s in a..t, Q L s
  have dr (t) : HasDerivAt R (Q L t) t := integral_hasDerivAt_right
    (cq.intervalIntegrable _ _) (cq.stronglyMeasurableAtFilter _ _) cq.continuousAt
  have cr := continuous_iff_continuousAt.mpr fun t => (dr t).continuousAt
  have coord (e : E) : ∃ c, ∀ t ∈ Icc a b, (P L t - R t) e = c := by
    apply Lemma.duBois ab ((cp.sub cr).clm_apply (continuous_const (y := e))).continuousOn
    intro u v test
    obtain ⟨cv,du,left,right⟩ := test
    have cu : ContinuousOn u (Icc a b) := fun t ht => (du t ht).continuousWithinAt
    let k := fun t => max a (min t b)
    have ck : Continuous k := by unfold k; fun_prop
    have mk : ∀ t, k t ∈ Icc a b := fun t => ⟨le_max_left _ _,max_le ab.le (min_le_right _ _)⟩
    have ek (t) (ht : t ∈ Icc a b) : k t = t := by simp [k,min_eq_left ht.2,max_eq_right ht.1]
    let z := fun t => (u (k t) • e,v (k t) • e)
    have cz : Continuous z := ((cu.comp_continuous ck mk).smul continuous_const).prodMk
      ((cv.comp_continuous ck mk).smul continuous_const)
    have dz (t) (ht : t ∈ Icc a b) :
        HasDerivWithinAt (fun r => (z r).1) (z t).2 (Icc a b) t := by
      simp only [z,ek t ht]
      exact ((du t ht).smul_const e).congr (fun r hr => by rw [ek r hr]) (by rw [ek t ht])
    have zero := h ⟨z,cz,dz,by simp [z,ek a (left_mem_Icc.mpr ab.le),left],
      by simp [z,ek b (right_mem_Icc.mpr ab.le),right]⟩
    let B := fun t => R t e * u t
    let A := fun t => Q L t e * u t + R t e * v t
    have db (t) (ht : t ∈ Ioo a b) : HasDerivAt B (A t) t := by
      have de := (dr t).clm_apply (hasDerivAt_const t e)
      simp only [map_zero,add_zero] at de
      exact de.mul ((du t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    have cb : ContinuousOn B (Icc a b) := (cr.clm_apply continuous_const).continuousOn.mul cu
    have ca : ContinuousOn A (Icc a b) := ((cq.clm_apply continuous_const).continuousOn.mul cu).add
      ((cr.clm_apply continuous_const).continuousOn.mul cv)
    have ai : IntervalIntegrable A volume a b := ca.intervalIntegrable_of_Icc ab.le
    have parts := integral_eq_sub_of_hasDerivAt_of_le ab.le cb db ai
    simp [B,left,right] at parts
    have ci : Continuous (fun t => L.D t 0 (z t)) :=
      (show Continuous (fun t => L.D t 0) from
        L.cd.comp (continuous_id.prodMk continuous_const)).clm_apply cz
    have diff := intervalIntegral.integral_sub (ci.intervalIntegrable a b) ai
    change (∫ t in a..b, L.D t 0 (z t)) = 0 at zero
    rw [zero,parts,sub_zero] at diff
    refine Eq.trans (intervalIntegral.integral_congr ?_) diff
    rw [uIcc_of_le ab.le]
    intro t ht
    have split : z t = u t • (e,(0 : E)) + v t • ((0 : E),e) := by
      simp [z,ek t ht,Prod.smul_mk,Prod.mk_add_mk]
    dsimp only
    rw [split,map_add,map_smul,map_smul]
    simp [A,Q,P,smul_eq_mul]
    ring
  have eq : EqOn (P L) (fun t => R t + (P L a - R a)) (Icc a b) := by
    intro t ht
    have aux : P L t - R t = P L a - R a := by
      ext e
      obtain ⟨c,hc⟩ := coord e
      exact (hc t ht).trans (hc a (left_mem_Icc.mpr ab.le)).symm
    exact (sub_eq_iff_eq_add'.mp aux)
  exact ⟨cq,fun t ht => ((dr t).add_const (P L a - R a)).hasDerivWithinAt.congr eq (eq ht)⟩

/-- ana.variations.euler-lagrange.proof. The perturbation coordinates have
origin at the given C¹ curve. The momentum has continuous derivative Q = Lₓ. -/
theorem euler (ab : a < b) (L : Density E) {ε : ℝ} (he : 0 < ε)
    (minim : ∀ u : Variation a b E, (∀ t ∈ Icc a b, ‖u.z t‖ < ε) →
      J a b L 0 ≤ J a b L u.z) : Stationary a b L :=
  fromFirst ab L (first L he minim)

end Arche.Lessons.Variations.EulerLagrange
