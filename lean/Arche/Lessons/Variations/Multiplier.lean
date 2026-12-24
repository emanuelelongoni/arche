import Mathlib
import Arche.Lessons.Variations.EulerLagrange
open Set Filter MeasureTheory intervalIntegral
open scoped Topology
noncomputable section
namespace Arche.Lessons.Variations.Multiplier

open Arche.Lessons.Variations.EulerLagrange
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ}

def combine (L M : Density E) (c : ℝ) : Density E where
  F t z := L.F t z - c * M.F t z
  D t z := L.D t z - c • M.D t z
  cf := L.cf.sub (continuous_const.mul M.cf)
  cd := L.cd.sub ((continuous_const (y := c)).smul M.cd)
  diff t z := (L.diff t z).sub ((M.diff t z).const_smul c)

def pair (u w : Variation a b E) (s r : ℝ) : Variation a b E where
  z t := s • u.z t + r • w.z t
  cont := ((continuous_const (y := s)).smul u.cont).add ((continuous_const (y := r)).smul w.cont)
  der t ht := ((u.der t ht).const_smul s).add ((w.der t ht).const_smul r)
  left := by simp [u.left,w.left]
  right := by simp [u.right,w.right]

lemma normalize (ab : a < b) (M : Density E) (reg : ¬ Stationary a b M) :
    ∃ w : Variation a b E, delta a b M w.z = 1 := by
  obtain ⟨u,hu⟩ := not_forall.mp (mt (fromFirst ab M) reg)
  let c := (delta a b M u.z)⁻¹
  refine ⟨pair u u c 0,?_⟩
  simp only [delta,pair,zero_smul,add_zero,map_smul,smul_eq_mul,intervalIntegral.integral_const_mul]
  exact inv_mul_cancel₀ hu

def plane (L : Density E) (u w : Variation a b E) (p : ℝ × ℝ) :=
  J a b L (pair u w p.1 p.2).z

def dir (L : Density E) (u w v : Variation a b E) (s r : ℝ) :=
  ∫ t in a..b, L.D t ((pair u w s r).z t) (v.z t)

def lin (s : ℝ) := ContinuousLinearMap.toSpanSingleton ℝ s

lemma cdir (L : Density E) (u w v : Variation a b E) :
    Continuous (Function.uncurry (fun s r => lin (dir L u w v s r))) := by
  have cz : Continuous (fun p : (ℝ × ℝ) × ℝ =>
      (p.2,(pair u w p.1.1 p.1.2).z p.2)) := by
    have := u.cont
    have := w.cont
    simp only [pair]
    fun_prop
  have c : Continuous (Function.uncurry (dir L u w v)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun p : ℝ × ℝ => fun t => L.D t ((pair u w p.1 p.2).z t) (v.z t))
      ((L.cd.comp cz).clm_apply (v.cont.comp continuous_snd)) a b
  have eq : ∀ s, lin s = s • ContinuousLinearMap.id ℝ ℝ := by
    intro s
    ext
    simp [lin,mul_comm]
  simp_rw [eq]
  exact c.smul continuous_const

def grad (L : Density E) (u w : Variation a b E) :=
  (lin (delta a b L u.z)).coprod (lin (delta a b L w.z))

set_option maxHeartbeats 600000 in
lemma partials (L : Density E) (u w : Variation a b E) :
    HasStrictFDerivAt (plane L u w) (grad L u w) (0,0) := by
  let f := fun s r => plane L u w (s,r)
  let g := fun s r => lin (dir L u w u s r)
  let h := fun s r => lin (dir L u w w s r)
  have ds (p : ℝ × ℝ) : HasFDerivAt (fun s => f s p.2) (g p.1 p.2) p.1 := by
    have d := along L (fun t => p.2 • w.z t) u.z
      ((continuous_const (y := p.2)).smul w.cont) u.cont a b p.1
    simp only [add_comm (p.2 • _)] at d
    exact d.hasFDerivAt
  have dr (p : ℝ × ℝ) : HasFDerivAt (fun r => f p.1 r) (h p.1 p.2) p.2 := by
    exact (along L (fun t => p.1 • u.z t) w.z
      ((continuous_const (y := p.1)).smul u.cont) w.cont a b p.2).hasFDerivAt
  have d := hasStrictFDerivAt_uncurry_coprod (u := ((0,0) : ℝ × ℝ))
    (f := f) (f₁ := g) (f₂ := h) (.of_forall ds) (.of_forall dr)
    (cdir L u w u).continuousAt (cdir L u w w).continuousAt
  have eq (v : Variation a b E) : dir L u w v 0 0 = delta a b L v.z := by
    simp [dir,pair,delta]
  change HasStrictFDerivAt (plane L u w) ((lin (dir L u w u 0 0)).coprod
    (lin (dir L u w w 0 0))) (0,0) at d
  rwa [eq,eq] at d

lemma path (L : Density E) (u w : Variation a b E) {r : ℝ → ℝ} {d : ℝ}
    (hr : r 0 = 0) (hd : HasDerivAt r d 0) :
    HasDerivAt (fun s => plane L u w (s,r s))
      (delta a b L u.z + d * delta a b L w.z) 0 := by
  have dp : HasFDerivAt (plane L u w) (grad L u w) (0,r 0) := by
    rw [hr]; exact (partials L u w).hasFDerivAt
  simpa [grad,lin,Function.comp_def] using!
    dp.comp_hasDerivAt 0 ((hasDerivAt_id' (0 : ℝ)).prodMk hd)

lemma implicitPath (M : Density E) (u w : Variation a b E) (hw : delta a b M w.z = 1) :
    ∃ r : ℝ → ℝ, r 0 = 0 ∧ HasDerivAt r (-delta a b M u.z) 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℝ), plane M u w (s,r s) = plane M u w (0,0) := by
  have d := partials M u w
  have inv : ((grad M u w).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.refl ℝ ℝ,?_⟩
    ext
    simp [grad,lin,hw]
  let r := d.implicitFunctionOfProdDomain inv
  have h0 : r 0 = 0 := (d.eventually_apply_eq_iff_implicitFunctionOfProdDomain inv).self_of_nhds.mp rfl
  have fix : ∀ᶠ s in 𝓝 (0 : ℝ), plane M u w (s,r s) = plane M u w (0,0) :=
    d.eventually_apply_implicitFunctionOfProdDomain inv
  have hd : DifferentiableAt ℝ r 0 :=
    (d.hasStrictFDerivAt_implicitFunctionOfProdDomain inv).hasFDerivAt.differentiableAt
  have eq := (path M u w h0 hd.hasDerivAt).unique
    ((hasDerivAt_const (0 : ℝ) (plane M u w (0,0))).congr_of_eventuallyEq fix)
  rw [hw,mul_one] at eq
  exact ⟨r,h0,by rw [show -delta a b M u.z = deriv r 0 by linarith]; exact hd.hasDerivAt,fix⟩

lemma base (L : Density E) (u w : Variation a b E) : plane L u w (0,0) = J a b L 0 := by
  simp [plane,pair,J]

lemma combineDelta (L M : Density E) (c : ℝ) (u : Variation a b E) :
    delta a b (combine L M c) u.z = delta a b L u.z - c * delta a b M u.z := by
  have ci (N : Density E) : Continuous (fun t => N.D t 0 (u.z t)) :=
    (show Continuous (fun t => N.D t 0) from
      N.cd.comp (continuous_id.prodMk continuous_const)).clm_apply u.cont
  simp only [delta,combine,sub_apply,smul_apply,smul_eq_mul]
  rw [intervalIntegral.integral_sub ((ci L).intervalIntegrable a b)
    (((ci M).intervalIntegrable a b).const_mul c),intervalIntegral.integral_const_mul]

/-- ana.variations.multiplier.proof. Normalize a transverse variation and solve
the constraint on each two-dimensional plane through the base curve. -/
theorem multiplier (ab : a < b) (L M : Density E) {ε : ℝ} (he : 0 < ε)
    (minim : ∀ u : Variation a b E, (∀ t ∈ Icc a b, ‖u.z t‖ < ε) →
      J a b M u.z = J a b M 0 → J a b L 0 ≤ J a b L u.z)
    (reg : ¬ Stationary a b M) : ∃ c, Stationary a b (combine L M c) := by
  obtain ⟨w,hw⟩ := normalize ab M reg
  refine ⟨delta a b L w.z,fromFirst ab _ ?_⟩
  intro u
  obtain ⟨r,h0,hd,fix⟩ := implicitPath M u w hw
  have near : Tendsto r (𝓝 0) (𝓝 0) := by simpa only [h0] using hd.continuousAt.tendsto
  have localMin : IsLocalMin (fun s => plane L u w (s,r s)) 0 := by
    filter_upwards [small _ u.cont a b (half_pos he),
      near.eventually (small _ w.cont a b (half_pos he)),fix] with s hu hv hk
    simp only [h0,base] at *
    refine minim (pair u w s (r s)) ?_ hk
    intro t ht
    exact lt_of_le_of_lt (norm_add_le _ _) ((add_lt_add (hu t ht) (hv t ht)).trans_eq (add_halves ε))
  have eq := localMin.hasDerivAt_eq_zero (path L u w h0 hd)
  rw [combineDelta]
  linarith

end Arche.Lessons.Variations.Multiplier
