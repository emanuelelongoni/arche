import Mathlib
import Arche.Lessons.Ergodic.Birkhoff

open Filter Topology MeasureTheory Finset
noncomputable section
namespace Arche.Lessons.Ergodic.TorusDirections
open Birkhoff

abbrev X := UnitAddTorus (Fin 2)
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local notation "μ" => (volume : Measure X)
abbrev H := Lp ℝ 2 μ

variable {T R : X →+ X}
def op (ht : MeasurePreserving T μ μ) : H →L[ℝ] H :=
  (Lp.compMeasurePreservingₗᵢ ℝ T ht).toContinuousLinearMap

abbrev fixed (ht : MeasurePreserving T μ μ) := (op ht).eqLocus (1 : H →L[ℝ] H)

lemma same (ht : MeasurePreserving T μ μ) (hr : MeasurePreserving R μ μ)
    (inv : ∀ x, T (R x) = x) (rev : ∀ x, R (T x) = x) : fixed ht = fixed hr := by
  have aux {F G : X →+ X} (hf : MeasurePreserving F μ μ) (hg : MeasurePreserving G μ μ)
      (e : ∀ x, F (G x) = x) : fixed hf ≤ fixed hg := by
    intro f h
    change op hf f = f at h
    change op hg f = f
    have a := (Lp.coeFn_compMeasurePreserving f hf)
    change ⇑(op hf f) =ᵐ[μ] _ at a
    rw [h] at a
    apply Lp.ext
    apply (Lp.coeFn_compMeasurePreserving f hg).trans
    filter_upwards [hg.quasiMeasurePreserving.ae_eq_comp a] with x hx
    simpa [Function.comp_def,e] using hx
  exact le_antisymm (aux ht hr inv) (aux hr ht rev)

lemma projected (ht : MeasurePreserving T μ μ) (f : C(X,ℝ)) :
    ∀ᵐ x ∂μ, Tendsto (mean T f x) atTop
      (𝓝 ((fixed ht).starProjection (ContinuousMap.toLp 2 μ ℝ f) x)) := by
  let v : H := ContinuousMap.toLp 2 μ ℝ f
  let V := op ht
  have b : ‖V‖ ≤ 1 := V.opNorm_le_bound zero_le_one fun z => by simp [V,op]
  have h := V.tendsto_birkhoffAverage_orthogonalProjection b v
  obtain ⟨φ,hφ,hp⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  have iter (n : ℕ) : ⇑(V^[n] v) =ᵐ[μ] (f ∘ T^[n]) := by
    induction n with
    | zero => exact ContinuousMap.coeFn_toLp μ f
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ T]
      exact (Lp.coeFn_compMeasurePreserving _ ht).trans (ht.quasiMeasurePreserving.ae_eq_comp ih)
  have link (n : ℕ) : ∀ᵐ x ∂μ, birkhoffAverage ℝ V id n v x = mean T f x n := by
    filter_upwards [Lp.coeFn_smul (n:ℝ)⁻¹ (birkhoffSum V id n v),
      Lp.coeFn_fun_finsetSum (range n) (fun i => V^[i] v), ae_all_iff.mpr iter] with x hx hy hz
    unfold birkhoffAverage
    rw [hx, Pi.smul_apply]
    change (n:ℝ)⁻¹ * (∑ i ∈ range n, V^[i] v) x = _
    rw [hy,mean,div_eq_inv_mul]
    exact congrArg ((n:ℝ)⁻¹ * ·) (sum_congr rfl fun i _ => hz i)
  obtain ⟨g,hg,_⟩ := birkhoff ht (f.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))
  filter_upwards [hp,ae_all_iff.mpr link,hg] with x hx he hy
  simp_rw [he] at hx
  exact (tendsto_nhds_unique (hy.comp hφ.tendsto_atTop) hx) ▸ hy

lemma along (T : X →+ X) (f : C(X,ℝ)) {v : X}
    (hv : Tendsto (fun n => T^[n] v) atTop (𝓝 0)) {x : X} {l : ℝ}
    (hx : Tendsto (mean T f x) atTop (𝓝 l)) :
    Tendsto (mean T f (x+v)) atTop (𝓝 l) := by
  have e (n : ℕ) : T^[n] (x+v) = T^[n] x + T^[n] v := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih,map_add]
  have h : Tendsto (fun n => f (T^[n] (x+v)) - f (T^[n] x)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous f.continuous) ε he
    filter_upwards [Metric.tendsto_nhds.mp hv δ hd] with n hn
    rw [dist_zero_right, ← dist_eq_norm]
    apply hδ
    rwa [e, add_comm, dist_add_self_left, ← dist_zero_right]
  have a := h.cesaro
  simp only [sum_sub_distrib,mul_sub] at a
  unfold mean birkhoffSum at *
  simp_rw [div_eq_inv_mul] at hx ⊢
  simpa using a.add hx

def splitDirs (T R : X →+ X) := ∀ y : X, ∃ v w : X, y = w+v ∧
  Tendsto (fun n => T^[n] v) atTop (𝓝 0) ∧ Tendsto (fun n => R^[n] w) atTop (𝓝 0)

lemma constancy (ht : MeasurePreserving T μ μ) (hr : MeasurePreserving R μ μ)
    (inv : ∀ x, T (R x) = x) (rev : ∀ x, R (T x) = x) (dirs : splitDirs T R)
    (f : C(X,ℝ)) :
    ⇑((fixed ht).starProjection (ContinuousMap.toLp 2 μ ℝ f)) =ᵐ[μ]
      Function.const X (∫ y, f y ∂μ) := by
  let g := (fixed ht).starProjection (ContinuousMap.toLp 2 μ ℝ f)
  have plus := projected ht f
  have minus := projected hr f
  have cong (K L : Submodule ℝ H) [K.HasOrthogonalProjection] [L.HasOrthogonalProjection]
      (e : K = L) : K.starProjection = L.starProjection := by subst L; rfl
  rw [← cong _ _ (same ht hr inv rev)] at minus
  have line (y : X) : ∀ᵐ x ∂μ, g (x+y) = g x := by
    obtain ⟨v,w,rfl,hv,hw⟩ := dirs y
    filter_upwards [minus, (measurePreserving_add_right μ w).quasiMeasurePreserving.ae minus,
      (measurePreserving_add_right μ w).quasiMeasurePreserving.ae plus,
      (measurePreserving_add_right μ (w+v)).quasiMeasurePreserving.ae plus] with x a b c d
    have e : g (x+w) = g x := tendsto_nhds_unique b (along R f hw a)
    rw [← e]
    apply tendsto_nhds_unique d
    rw [← add_assoc]
    exact along T f hv c
  have mg := (Lp.stronglyMeasurable g).measurable
  have both : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, g (x+y) = g x := by
    apply (Measure.ae_ae_comm (p := fun x y => g (x+y) = g x)
      (measurableSet_eq_fun (mg.comp (measurable_fst.add measurable_snd))
        (mg.comp measurable_fst))).mpr
    exact Eventually.of_forall line
  obtain ⟨x,hx⟩ := both.exists
  have a : ∀ᵐ y ∂Measure.map (fun y => x+y) μ, g y = g x :=
    (ae_map_iff (measurable_const.add measurable_id).aemeasurable
      (measurableSet_eq_fun mg measurable_const)).mpr hx
  rw [(measurePreserving_add_left μ x).map_eq] at a
  obtain ⟨l,hl,_,_,he,_⟩ := birkhoff ht (f.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))
  have c : l =ᵐ[μ] Function.const X (g x) := by
    filter_upwards [hl,plus,a] with y hy hp ha
    exact (tendsto_nhds_unique hy hp).trans ha
  have gc : g x = ∫ y, f y ∂μ := by rw [← he,integral_congr_ae c]; simp [Function.const]
  rw [← gc]
  exact a

lemma hopf (ht : MeasurePreserving T μ μ) (hr : MeasurePreserving R μ μ)
    (inv : ∀ x, T (R x) = x) (rev : ∀ x, R (T x) = x) (dirs : splitDirs T R) :
    _root_.Ergodic T μ := by
  let o : H := Lp.const 2 μ (1:ℝ)
  let K := Submodule.span ℝ ({o} : Set H)
  have mem (g : H) : (fixed ht).starProjection g ∈ K := by
    apply (ContinuousMap.toLp_denseRange ℝ μ ℝ (p := 2) (by simp)).induction_on g
      (p := fun z => (fixed ht).starProjection z ∈ K)
    · exact K.isClosed_of_finiteDimensional.preimage (fixed ht).starProjection.continuous
    intro f
    let c := ∫ y, f y ∂μ
    have hc := constancy ht hr inv rev dirs f
    apply Submodule.mem_span_singleton.mpr
    refine ⟨c,Lp.ext ?_⟩
    filter_upwards [Lp.coeFn_smul c o,Lp.coeFn_const 2 μ (1:ℝ),hc] with x hx ho hg
    rw [hx,hg,Pi.smul_apply]
    change c * (Lp.const 2 μ (1:ℝ)) x = c
    rw [ho]; exact mul_one _
  apply _root_.Ergodic.of_preimage_eq ht
  intro A ha hi
  let g : H := indicatorConstLp 2 ha (measure_ne_top μ A) (1:ℝ)
  have hg : g ∈ fixed ht := by
    change op ht g = g
    change indicatorConstLp 2 (ha.preimage ht.measurable) (measure_ne_top μ _) (1:ℝ) = _
    simp [hi,g]
  have h := mem g
  rw [Submodule.starProjection_eq_self_iff.mpr hg] at h
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
  have a : ∀ᵐ x ∂μ, A.indicator (fun _ => (1:ℝ)) x = c := by
    have e : ⇑g =ᵐ[μ] A.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
    rw [← hc] at e
    filter_upwards [e,Lp.coeFn_smul c o,Lp.coeFn_const 2 μ (1:ℝ)] with x he hx ho
    rw [← he,hx,Pi.smul_apply]
    change c * (Lp.const 2 μ (1:ℝ)) x = c
    rw [ho]; exact mul_one _
  rw [eventuallyEmptyOrUniv_iff]
  by_cases h : c = 1
  · left
    filter_upwards [a] with x hx
    by_contra hn
    simp [hn,h] at hx
  right
  filter_upwards [a] with x hx
  intro hn
  exact h (by simpa [hn] using hx.symm)

variable (a b c d : ℤ)
def tor : X →+ X where
  toFun x := ![a • x 0 + b • x 1, c • x 0 + d • x 1]
  map_zero' := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp [smul_add] <;> abel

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

lemma preserves (det : a*d-b*c = 1) : MeasurePreserving (tor a b c d) volume volume := by
  apply AddMonoidHom.measurePreserving _ (fun x => ⟨_,inverse a b c d det x⟩) rfl
  apply continuous_pi
  intro i
  fin_cases i <;> simp [tor] <;> fun_prop

def line (r u : ℝ) : X := ![↑(u*b), ↑(u*(r-a))]

lemma eigen (det : a*d-b*c = 1) (r : ℝ) (hr : r^2-(a+d:ℝ)*r+1 = 0) (u : ℝ) :
    tor a b c d (line a b r u) = line a b r (r*u) := by
  have e : (a:ℝ)*d-b*c = 1 := by exact_mod_cast det
  ext i
  fin_cases i <;> simp only [tor,AddMonoidHom.coe_mk,ZeroHom.coe_mk,line,
    Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    ← AddCircle.coe_zsmul, ← AddCircle.coe_add,zsmul_eq_mul]
  · congr 1
    ring
  · congr 1
    linear_combination -u * hr - u * e

lemma shrink (r l : ℝ) (hp : 0 < l) (hl : l < 1) (F : X →+ X)
    (h : ∀ u, F (line a b r u) = line a b r (l*u)) (u : ℝ) :
    Tendsto (fun n => F^[n] (line a b r u)) atTop (𝓝 0) := by
  have e (n : ℕ) : F^[n] (line a b r u) = line a b r (l^n*u) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, h, pow_succ']; ring_nf
  have cont : Continuous (line a b r) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [line] <;> fun_prop
  simp_rw [e]
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hl).mul_const u
  simpa [Function.comp_def,show line a b r 0 = 0 by ext i; fin_cases i <;> simp [line]]
    using (cont.tendsto _).comp t

/-- ana.ergodic.torus.proof-by-directions. Hopf's argument proves the
ergodicity conclusion alone. Fubini uses Haar translations of the base point. -/
theorem directions (det : a*d-b*c = 1) (tr : 2 < a+d) :
    _root_.Ergodic (tor a b c d) μ := by
  have det' : d*a-(-b)*(-c) = 1 := by linarith
  have rev := inverse d (-b) (-c) a det'
  simp only [neg_neg] at rev
  apply hopf (preserves a b c d det) (preserves d (-b) (-c) a det')
    (inverse a b c d det) rev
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
  have bn : b ≠ 0 := by
    rintro rfl
    simp at det
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp det with h|h <;> omega
  have lr : r*l = 1 := by unfold r l; nlinarith
  have back (u : ℝ) : tor d (-b) (-c) a (line a b r u) = line a b r (l*u) := by
    have e := eigen a b c d det r hr (l*u)
    rw [← mul_assoc,lr,one_mul] at e
    rw [← e,rev]
  intro y
  have lift (z : UnitAddCircle) : ∃ t : ℝ, (t : UnitAddCircle) = z :=
    QuotientAddGroup.mk_surjective z
  obtain ⟨x,hx⟩ := lift (y 0)
  obtain ⟨z,hz⟩ := lift (y 1)
  let u := (z-(l-a)*(x/b))/(r-l)
  let v := x/b-u
  have b0 : (b:ℝ) ≠ 0 := by exact_mod_cast bn
  have rl : r-l ≠ 0 := by linarith
  refine ⟨line a b l v,line a b r u,?_,shrink a b l l lp ls _ (eigen a b c d det l hl) v,
    shrink a b r l lp ls _ back u⟩
  ext i
  fin_cases i <;> simp only [line,Pi.add_apply, Fin.zero_eta, Fin.mk_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, ← AddCircle.coe_add]
  · rw [← hx]
    congr 1
    unfold v
    field_simp
    ring
  · rw [← hz]
    congr 1
    unfold v u
    field_simp
    ring

end Arche.Lessons.Ergodic.TorusDirections

