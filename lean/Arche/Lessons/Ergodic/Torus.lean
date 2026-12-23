import Mathlib

open MeasureTheory UnitAddTorus Filter Topology
noncomputable section
namespace Arche.Lessons.Ergodic.Torus

abbrev X := UnitAddTorus (Fin 2)
abbrev Freq := Fin 2 → ℤ

variable (a b c d : ℤ)
def tor : X →+ X where
  toFun x := ![a • x 0 + b • x 1, c • x 0 + d • x 1]
  map_zero' := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp [smul_add] <;> abel

def dual (v : Freq) : Freq := ![a*v 0 + c*v 1, b*v 0 + d*v 1]

lemma inverse (det : a*d-b*c = 1) (x : X) :
    tor a b c d (tor d (-b) (-c) a x) = x := by
  ext i
  fin_cases i <;> simp [tor, smul_add, smul_smul]
  · calc
      _ = (a*d-b*c) • x 0 := by module
      _ = _ := by rw [det, one_smul]
  · calc
      _ = (a*d-b*c) • x 1 := by module
      _ = _ := by rw [det, one_smul]

private def coord (r : ℝ) (v : Freq) : ℝ := b*v 0 + (r-a)*v 1

private lemma scale (det : a*d-b*c = 1) (r : ℝ)
    (hr : r^2 - (a+d : ℝ)*r + 1 = 0) (m : Freq) (n : ℕ) :
    coord a b r ((dual a b c d)^[n] m) = r^n * coord a b r m := by
  have eq (v : Freq) : coord a b r (dual a b c d v) = r * coord a b r v := by
    have e : (a:ℝ)*d-b*c = 1 := by exact_mod_cast det
    simp [coord,dual]
    linear_combination -(v 1 : ℝ) * hr - (v 1 : ℝ) * e
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', eq, ih, pow_succ]; ring

/-- ana.ergodic.torus.proof, step 1. In the two eigen-coordinates
multiplication by a positive power cannot fix a nonzero coordinate. -/
theorem distinct (det : a*d-b*c = 1) (tr : 2 < a+d) (m : Freq) (hm : m ≠ 0) :
    Function.Injective (fun n : ℕ => (dual a b c d)^[n] m) := by
  let t : ℝ := a+d
  have ht : 2 < t := by unfold t; exact_mod_cast tr
  let s := Real.sqrt (t^2-4)
  have hs : s^2 = t^2-4 := Real.sq_sqrt (by nlinarith)
  have sp : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  let r := (t+s)/2
  let l := (t-s)/2
  have hr : r^2 - t*r + 1 = 0 := by unfold r; nlinarith
  have hl : l^2 - t*l + 1 = 0 := by unfold l; nlinarith
  have rp : 1 < r := by unfold r; linarith
  have lp : 0 < l := by unfold l; nlinarith
  have ls : l < 1 := by unfold l; nlinarith
  intro i j h
  by_contra ne
  have zero (u : ℝ) (hu : u^2-t*u+1 = 0) (inj : Function.Injective (fun n : ℕ => u^n)) :
      coord a b u m = 0 := by
    have e := congrArg (coord a b u) h
    rw [scale a b c d det u hu, scale a b c d det u hu] at e
    exact (mul_eq_mul_right_iff.mp e).resolve_left (fun h => ne (inj h))
  have p := zero r hr (pow_right_strictMono₀ rp).injective
  have q := zero l hl (pow_right_strictAnti₀ lp ls).injective
  unfold coord at p q
  have m1 : (m 1 : ℝ) = 0 := by
    apply (mul_eq_zero.mp (show (r-l)*(m 1 : ℝ) = 0 by linarith)).resolve_left
    linarith
  have bn : b ≠ 0 := by
    rintro rfl
    simp at det
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp det with h|h <;> omega
  rw [m1, mul_zero, add_zero] at p
  have m0 := (mul_eq_zero.mp p).resolve_left (Int.cast_ne_zero.mpr bn)
  apply hm
  ext k
  fin_cases k
  · exact_mod_cast m0
  · exact_mod_cast m1

lemma waves (m : Freq) (x : X) :
    mFourier m (tor a b c d x) = mFourier (dual a b c d m) x := by
  simp [mFourier, Fin.prod_univ_two, tor, dual, AddCircle.fourier_apply, smul_add,
    add_smul, smul_smul, AddCircle.toCircle_add, mul_comm, mul_left_comm, mul_assoc]

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

lemma preserves (det : a*d-b*c = 1) : MeasurePreserving (tor a b c d) volume volume := by
  apply AddMonoidHom.measurePreserving _ (fun x => ⟨_,inverse a b c d det x⟩) rfl
  apply continuous_pi
  intro i
  fin_cases i <;> simp [tor] <;> fun_prop

abbrev H := Lp ℂ 2 (volume : Measure X)
abbrev wave (m : Freq) : H := mFourierLp 2 m

variable (det : a*d-b*c = 1) (tr : 2 < a+d)

def U (det : a*d-b*c = 1) (n : ℕ) : H →ₗᵢ[ℂ] H :=
  Lp.compMeasurePreservingₗᵢ ℂ _ ((preserves a b c d det).iterate n)

lemma waveIter (m : Freq) (n : ℕ) :
    U a b c d det n (wave m) = wave ((dual a b c d)^[n] m) := by
  have e (k : ℕ) (x : X) : mFourier m ((tor a b c d)^[k] x) =
      mFourier ((dual a b c d)^[k] m) x := by
    induction k generalizing x with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply, ih, waves, Function.iterate_succ_apply']
  apply Lp.ext
  have h := (preserves a b c d det).iterate n
  exact (Lp.coeFn_compMeasurePreserving (wave m) h).trans
    ((h.quasiMeasurePreserving.ae_eq_comp (coeFn_mFourierLp 2 m)).trans
      (EventuallyEq.trans (Eventually.of_forall (e n)) (coeFn_mFourierLp 2 _).symm))

def Corr (det : a*d-b*c = 1) (f g : H) :=
  Tendsto (fun n => inner ℂ g (U a b c d det n f)) atTop
    (𝓝 (inner ℂ (wave 0) f * inner ℂ g (wave 0)))

include tr in
lemma waveCorr (m l : Freq) : Corr a b c d det (wave m) (wave l) := by
  have ort (i j : Freq) : inner ℂ (wave i) (wave j) = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp orthonormal_mFourier i j
  unfold Corr
  simp_rw [waveIter, ort]
  by_cases hm : m = 0
  · subst m
    have e : dual a b c d 0 = 0 := by ext i; fin_cases i <;> simp [dual]
    simp [Function.iterate_fixed e]
  have h : ∀ᶠ n : ℕ in atTop, l ≠ (dual a b c d)^[n] m := by
    by_cases h : ∃ k : ℕ, l = (dual a b c d)^[k] m
    · obtain ⟨k,rfl⟩ := h
      filter_upwards [eventually_gt_atTop k] with n hn
      exact fun he => hn.ne (distinct a b c d det tr m hm he)
    exact Eventually.of_forall (not_exists.mp h)
  apply tendsto_const_nhds.congr'
  filter_upwards [h] with n hn
  simp [hn, Ne.symm hm]

private lemma extend (p : H → Prop) (cl : IsClosed {f | p f}) (base : ∀ m, p (wave m))
    (zero : p 0) (add : ∀ f g, p f → p g → p (f+g))
    (smul : ∀ (z : ℂ) f, p f → p (z • f)) (f : H) : p f := by
  have mem : f ∈ (Submodule.span ℂ (Set.range wave)).topologicalClosure := by
    rw [show (Submodule.span ℂ (Set.range wave)).topologicalClosure = ⊤ from
      span_mFourierLp_closure_eq_top (d := Fin 2) (p := 2) (by simp)]
    trivial
  apply closure_minimal _ cl mem
  intro x hx
  change x ∈ Submodule.span ℂ (Set.range wave) at hx
  induction hx using Submodule.span_induction with
  | mem _ h => obtain ⟨m,rfl⟩ := h; exact base m
  | zero => exact zero
  | add f g _ _ hf hg => exact add f g hf hg
  | smul z f _ hf => exact smul z f hf

set_option maxHeartbeats 600000 in
include tr in
lemma correlation (f g : H) : Corr a b c d det f g := by
  let V := U a b c d det
  apply extend (fun x => Corr a b c d det x g) _ _ _ _ _ f
  · have lip (n : ℕ) : LipschitzWith ‖g‖₊ (fun x => inner ℂ g (V n x)) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [dist_eq_norm, ← inner_sub_right, ← map_sub, dist_eq_norm]
      exact (norm_inner_le_norm _ _).trans_eq (by rw [LinearIsometry.norm_map]; rfl)
    exact (LipschitzWith.uniformEquicontinuous _ _ lip).equicontinuous.isClosed_setOfPred_tendsto
      (f := fun x => inner ℂ (wave 0) x * inner ℂ g (wave 0)) (by fun_prop)
  · intro m
    apply extend (fun y => Corr a b c d det (wave m) y) _ _ _ _ _ g
    · have lip (n : ℕ) : LipschitzWith ‖wave m‖₊ (fun y => inner ℂ y (V n (wave m))) := by
        apply LipschitzWith.of_dist_le_mul
        intro x y
        rw [dist_eq_norm, ← inner_sub_left, dist_eq_norm]
        exact (norm_inner_le_norm _ _).trans_eq (by rw [LinearIsometry.norm_map,mul_comm]; rfl)
      exact (LipschitzWith.uniformEquicontinuous _ _ lip).equicontinuous.isClosed_setOfPred_tendsto
        (f := fun y => inner ℂ (wave 0) (wave m) * inner ℂ y (wave 0)) (by fun_prop)
    · exact waveCorr a b c d det tr m
    · simp [Corr]
    · intro x y hx hy
      unfold Corr at *
      simpa only [inner_add_left, mul_add] using hx.add hy
    · intro z x hx
      unfold Corr at *
      simp only [inner_smul_left]
      rw [mul_left_comm (inner ℂ (wave 0) (wave m))]
      exact hx.const_mul _
  · simp [Corr]
  · intro x y hx hy
    unfold Corr at *
    simpa only [map_add, inner_add_right, add_mul] using hx.add hy
  · intro z x hx
    unfold Corr at *
    simpa only [map_smul, inner_smul_right, mul_assoc] using hx.const_mul z

def ind (s : Set X) (h : MeasurableSet s) : H :=
  indicatorConstLp 2 h (measure_ne_top volume s) (1 : ℂ)

lemma constant : wave 0 = ind Set.univ MeasurableSet.univ := by
  apply Lp.ext
  apply (coeFn_mFourierLp 2 (0 : Freq)).trans
  apply EventuallyEq.trans _ indicatorConstLp_coeFn.symm
  simp [mFourier_zero]
  exact EventuallyEq.rfl

lemma pair {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    inner ℂ (ind s hs) (ind t ht) = (volume.real (s ∩ t) : ℂ) :=
  L2.inner_indicatorConstLp_one_indicatorConstLp_one hs ht

include tr det in
/-- ana.ergodic.torus.proof. Haar preservation, mixing on measurable
sets and hence ergodicity for the matrix with rows (a,b), (c,d). -/
theorem torus : MeasurePreserving (tor a b c d) volume volume ∧
    (∀ A B : Set X, MeasurableSet A → MeasurableSet B →
      Tendsto (fun n => volume.real ((tor a b c d)^[n] ⁻¹' A ∩ B)) atTop
        (𝓝 (volume.real A * volume.real B))) ∧ Ergodic (tor a b c d) volume := by
  have ht := preserves a b c d det
  have mix (A B : Set X) (ha : MeasurableSet A) (hb : MeasurableSet B) :
      Tendsto (fun n => volume.real ((tor a b c d)^[n] ⁻¹' A ∩ B)) atTop
        (𝓝 (volume.real A * volume.real B)) := by
    have h := correlation a b c d det tr (ind A ha) (ind B hb)
    have it (n : ℕ) : U a b c d det n (ind A ha) =
        ind ((tor a b c d)^[n] ⁻¹' A) (ha.preimage (ht.iterate n).measurable) := rfl
    unfold Corr at h
    simp_rw [it,constant,pair,Set.univ_inter,Set.inter_univ] at h
    simpa [Function.comp_def, Set.inter_comm B] using (Complex.continuous_re.tendsto _).comp h
  refine ⟨ht,mix,Ergodic.of_preimage_eq ht ?_⟩
  intro A ha hi
  have h := mix A A ha ha
  have it (n : ℕ) : (tor a b c d)^[n] ⁻¹' A = A := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ, Set.preimage_comp, ih, hi]
  simp only [it,Set.inter_self] at h
  have e : volume.real A = volume.real A * volume.real A :=
    tendsto_nhds_unique tendsto_const_nhds h
  rw [eventuallyEmptyOrUniv_iff']
  rw [ae_eq_empty, ae_eq_univ_iff_measure_eq ha.nullMeasurableSet, measure_univ]
  rcases mul_eq_zero.mp (show volume.real A * (volume.real A - 1) = 0 by linarith) with z|z
  · exact Or.inl (((ENNReal.toReal_eq_zero_iff _).mp z).resolve_right (measure_ne_top _ _))
  exact Or.inr ((ENNReal.toReal_eq_one_iff _).mp (sub_eq_zero.mp z))

end Arche.Lessons.Ergodic.Torus
