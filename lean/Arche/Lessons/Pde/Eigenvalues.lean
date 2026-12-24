import Mathlib
noncomputable section
set_option maxHeartbeats 800000

namespace Arche.Lessons.Pde.Eigenvalues
open Finset Real
variable {n : ℕ} (L : Fin n → ℝ) (k : Fin n → ℕ)
abbrev Point (n : ℕ) := Fin n → ℝ

def freq (i : Fin n) := (k i : ℝ) * π / L i
def mode (x : Point n) := ∏ i, sin (freq L k i * x i)
def value := ∑ i, freq L k i ^ 2
def lap (u : Point n → ℝ) (x : Point n) :=
  ∑ i, deriv (deriv (fun s => u (Function.update x i s))) (x i)

lemma second (x : Point n) (i : Fin n) :
    deriv (deriv (fun s => mode L k (Function.update x i s))) (x i) =
      -(freq L k i ^ 2) * mode L k x := by
  let a := freq L k i
  let b := ∏ j ∈ univ.erase i, sin (freq L k j * x j)
  have e : (fun s => mode L k (Function.update x i s)) = fun s => sin (a*s)*b := by
    funext s
    unfold mode
    rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self]
    apply congrArg (fun r : ℝ => sin (a*s)*r)
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  have d : deriv (fun s => sin (a*s)*b) = fun s => cos (a*s)*a*b := by
    funext s
    simpa using (((hasDerivAt_id' s).const_mul a).sin.mul_const b).deriv
  rw [e,d]
  have e0 := congrFun e (x i)
  simp only [Function.update_eq_self] at e0
  rw [e0]
  have dd := ((((hasDerivAt_id' (x i)).const_mul a).cos.mul_const a).mul_const b).deriv
  simp only [mul_one] at dd
  rw [dd]
  unfold a
  ring

/-- ana.pde.eigenvalues.proof, step 2. Each product is a nonzero Dirichlet mode. -/
theorem eigenmode (hl : ∀ i, 0 < L i) (hk : ∀ i, 1 ≤ k i) :
    ContDiff ℝ 2 (mode L k) ∧
    (∀ x, -lap (mode L k) x = value L k * mode L k x) ∧
    (∀ x i, x i = 0 ∨ x i = L i → mode L k x = 0) ∧
    ∃ x, (∀ i, 0 < x i ∧ x i < L i) ∧ mode L k x = 1 := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold mode
    fun_prop
  · intro x
    unfold lap value
    simp_rw [second,neg_mul]
    rw [sum_neg_distrib,neg_neg,sum_mul]
  · intro x i hi
    apply prod_eq_zero (mem_univ i)
    rcases hi with h|h
    · simp [h]
    · rw [h,freq,div_mul_cancel₀ _ (hl i).ne',sin_nat_mul_pi]
  · refine ⟨fun i => L i / (2 * k i), ?_, ?_⟩
    · intro i
      have hh : (1 : ℝ) ≤ k i := by exact_mod_cast hk i
      have hp := hl i
      constructor
      · positivity
      · rw [div_lt_iff₀ (by positivity)]
        nlinarith
    · apply prod_eq_one
      intro i _
      have hp := hl i
      have hh : (0 : ℝ) < k i := by exact_mod_cast hk i
      rw [freq, show (k i : ℝ)*π/L i * (L i/(2*k i)) = π/2 by field_simp, sin_pi_div_two]

def radius (y : Point n) := √(∑ i, (π * y i / L i)^2)
def cube (y : Point n) := ∀ i, (k i : ℝ) - 1 ≤ y i ∧ y i ≤ k i

/-- ana.pde.eigenvalues.proof, step 3 upper inclusion. -/
theorem inside (hl : ∀ i, 0 < L i) (hk : ∀ i, 1 ≤ k i) {s : ℝ}
    (hs : value L k ≤ s) (y : Point n) (hy : cube k y) :
    (∀ i, 0 ≤ y i) ∧ radius L y ≤ √s := by
  have hn (i : Fin n) : 0 ≤ y i := sub_nonneg.mpr
    (show (1 : ℝ) ≤ k i by exact_mod_cast hk i) |>.trans (hy i).1
  refine ⟨hn, sqrt_le_sqrt (le_trans (sum_le_sum fun i _ => ?_) hs)⟩
  unfold freq
  rw [mul_comm (k i : ℝ)]
  have := hl i
  have := hn i
  exact pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hy i).2 pi_pos.le) (hl i).le) 2

/-- ana.pde.eigenvalues.proof, step 3 lower inclusion by coordinatewise ceilings. -/
theorem cover (hl : ∀ i, 0 < L i) {s : ℝ} (y : Point n) (hy : ∀ i, 0 < y i)
    (hr : radius L y ≤ √s - radius L (fun _ => 1)) (hs : 0 ≤ s) :
    ∃ m : Fin n → ℕ, (∀ i, 1 ≤ m i) ∧ (∀ i, (m i : ℝ)-1 < y i ∧ y i ≤ m i) ∧ value L m ≤ s := by
  let m := fun i => ⌈y i⌉₊
  have hc : cube m y := fun i =>
    ⟨sub_le_iff_le_add.mpr (Nat.ceil_lt_add_one (hy i).le).le, Nat.le_ceil _⟩
  refine ⟨m,fun i => Nat.ceil_pos.mpr (hy i),
    fun i => ⟨sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one (hy i).le),(hc i).2⟩,?_⟩
  let a := fun i => π * y i / L i
  let b := fun i => π * 1 / L i
  have bound : value L m ≤ ∑ i, (a i + b i)^2 := by
    apply sum_le_sum
    intro i _
    have hp := hl i
    unfold freq a b
    apply pow_le_pow_left₀ (by positivity)
    rw [← add_div,← mul_add,mul_comm (m i : ℝ)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp (hc i).1) pi_pos.le) hp.le
  let A := √(∑ i, a i ^ 2)
  let B := √(∑ i, b i ^ 2)
  have hab : A + B ≤ √s := le_sub_iff_add_le.mp hr
  have cs : ∑ i, a i * b i ≤ A * B := Real.sum_mul_le_sqrt_mul_sqrt univ a b
  have ea : A^2 = ∑ i, a i ^ 2 := sq_sqrt (by positivity)
  have eb : B^2 = ∑ i, b i ^ 2 := sq_sqrt (by positivity)
  have upper := pow_le_pow_left₀ (show 0 ≤ A+B by unfold A B; positivity) hab 2
  rw [sq_sqrt hs] at upper
  apply bound.trans
  simp_rw [add_sq, mul_assoc (2 : ℝ), sum_add_distrib, ← mul_sum]
  nlinarith

open MeasureTheory

def indices (s : ℝ) := {m : Fin n → ℕ | (∀ i, 1 ≤ m i) ∧ value L m ≤ s}

lemma finiteIndices (hl : ∀ i, 0 < L i) (s : ℝ) : (indices L s).Finite := by
  let bound := fun i => ⌈√s * L i / π⌉₊
  apply (Set.finite_Icc (0 : Fin n → ℕ) bound).subset
  intro m hm
  refine ⟨fun i => Nat.zero_le _,fun i => ?_⟩
  have le : freq L m i ^ 2 ≤ s :=
    (single_le_sum (f := fun j => freq L m j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans hm.2
  have le' := Real.le_sqrt_of_sq_le le
  have b : (m i : ℝ) ≤ √s * L i / π :=
    (le_div_iff₀ pi_pos).mpr ((div_le_iff₀ (hl i)).mp le')
  exact_mod_cast b.trans (Nat.le_ceil (√s * L i / π))

def cell (m : Fin n → ℕ) : Set (Point n) :=
  Set.pi Set.univ fun i => Set.Ioc ((m i : ℝ)-1) (m i : ℝ)

/-- ana.pde.eigenvalues.proof, step 3. Count by the volume of half-open unit cells. -/
theorem cellVolume (hl : ∀ i, 0 < L i) (s : ℝ) :
    volume (⋃ m ∈ indices L s, cell m) = (indices L s).ncard := by
  classical
  have fin := finiteIndices L hl s
  have dis : Set.PairwiseDisjoint (↑fin.toFinset : Set (Fin n → ℕ)) cell := by
    intro m _ p _ ne
    apply Set.disjoint_left.mpr
    intro y hm hp
    apply ne
    funext i
    have em := hm i (Set.mem_univ _)
    have ep := hp i (Set.mem_univ _)
    have h1 : (m i : ℝ) < p i + 1 := by linarith [em.1,ep.2]
    have h2 : (p i : ℝ) < m i + 1 := by linarith [ep.1,em.2]
    exact Nat.le_antisymm (Nat.le_of_lt_succ (by exact_mod_cast h1))
      (Nat.le_of_lt_succ (by exact_mod_cast h2))
  have meas (m : Fin n → ℕ) : MeasurableSet (cell m) :=
    MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ioc
  have one (m : Fin n → ℕ) : volume (cell m) = 1 := by
    unfold cell
    rw [Real.volume_pi_Ioc]
    simp
  have eq := measure_biUnion_finset (μ := volume) dis (fun m _ => meas m)
  simpa [one, Set.ncard_eq_toFinset_card _ fin] using eq

open Filter Topology
def ball (n : ℕ) := {x : Point n | (∑ i, x i ^ 2) ≤ 1}
def region (r : ℝ) := {x : Point n | (∀ i, 0 < x i) ∧ radius L x ≤ r}
def coeff := volume.real (ball n) * (∏ i, L i) / (2*π)^n

lemma finiteRegion (hl : ∀ i, 0 < L i) (r : ℝ) : volume (region L r) ≠ ⊤ := by
  apply ne_top_of_le_ne_top (isCompact_Icc.measure_lt_top (μ := volume)
    (K := Set.Icc (0 : Point n) (fun i => r*L i/π))).ne
  apply measure_mono
  intro x hx
  refine ⟨fun i => (hx.1 i).le,fun i => ?_⟩
  have b : π*x i/L i ≤ radius L x := le_sqrt_of_sq_le
    (single_le_sum (f := fun j => (π*x j/L j)^2) (fun _ _ => sq_nonneg _) (mem_univ i))
  rw [le_div_iff₀ pi_pos,mul_comm (x i)]
  exact (div_le_iff₀ (hl i)).mp (b.trans hx.2)

lemma vol (hl : ∀ i, 0 < L i) {r : ℝ} (hr : 0 < r) :
    volume.real (region L r) = coeff L * r^n := by
  let d := fun (s : Fin n → Bool) i => (if s i then 1 else -1 : ℝ) * (L i*r/π)
  let M := fun s => Matrix.diagonal (d s)
  let S := fun s => (M s).mulVecLin ⁻¹' region L r
  have meas : MeasurableSet (region L r) := by
    have eq : region L r = (⋂ i, {x : Point n | 0 < x i}) ∩ {x | radius L x ≤ r} := by
      ext; simp [region]
    rw [eq]
    exact (MeasurableSet.iInter fun i => measurableSet_lt measurable_const
      (measurable_pi_apply i)).inter (measurableSet_le (by unfold radius; fun_prop) measurable_const)
  have det (s) : |(M s).det| = ((∏ i, L i)*r^n/π^n) := by
    unfold M
    rw [Matrix.det_diagonal,Finset.abs_prod]
    have h (i) : |d s i| = L i*r/π := by
      have := hl i
      unfold d
      rw [abs_mul,abs_of_pos (show 0 < L i*r/π by positivity)]
      split <;> simp
    simp_rw [h]
    simp [prod_div_distrib,prod_mul_distrib]
  let K := ((∏ i, L i)*r^n/π^n)
  have kp : 0 < K := by
    have : 0 < ∏ i, L i := prod_pos fun i _ => hl i
    unfold K
    positivity
  have sm (s) : volume (S s) = ENNReal.ofReal K⁻¹ * volume (region L r) := by
    have hn : (M s).det ≠ 0 := abs_pos.mp ((det s).symm ▸ kp : 0 < |(M s).det|)
    rw [show S s = (M s).mulVecLin ⁻¹' region L r from rfl,
        ← Measure.map_apply (M s).mulVecLin.continuous_of_finiteDimensional.measurable meas,
        Real.map_matrix_volume_pi_eq_smul_volume_pi hn,smul_apply,abs_inv,det]
    rfl
  have mem (s x) : x ∈ S s ↔ (∀ i, if s i then 0 < x i else x i < 0) ∧ x ∈ ball n := by
    change ((∀ i, 0 < (M s).mulVecLin x i) ∧ radius L ((M s).mulVecLin x) ≤ r) ↔ _
    simp only [M,Matrix.mulVecLin_apply,Matrix.mulVec_diagonal]
    apply and_congr
    · apply forall_congr'
      intro i
      have hp := div_pos (mul_pos (hl i) hr) pi_pos
      unfold d
      split <;> simp [hp]
      constructor
      · intro h
        exact lt_of_not_ge fun hn => h.not_ge (mul_nonneg hp.le hn)
      · exact mul_neg_of_pos_of_neg hp
    · have he (i) : (π*(d s i*x i)/L i)^2 = x i^2*r^2 := by
        have := hl i
        unfold d
        split <;> field_simp
      unfold radius
      simp only [Matrix.mulVec_diagonal,he,← sum_mul]
      rw [sqrt_le_iff]
      simp [hr.le,ball, mul_le_iff_le_one_left (sq_pos_of_pos hr)]
  have dis : Pairwise (Function.onFun Disjoint S) := by
    intro s t h
    apply Set.disjoint_left.mpr
    intro x hx hy
    apply h
    funext i
    have a := ((mem s x).mp hx).1 i
    have b := ((mem t x).mp hy).1 i
    cases hs : s i <;> cases ht : t i <;> simp [hs,ht] at a b ⊢ <;> linarith
  have ae : (⋃ s, S s) =ᵐ[volume] ball n := by
    have nz : ∀ᵐ x : Point n ∂volume, ∀ i, x i ≠ 0 :=
      ae_all_iff.mpr fun i => Measure.ae_eval_ne (fun _ : Fin n => (volume : Measure ℝ)) i 0
    filter_upwards [nz] with x hx
    rw [Set.mem_iUnion]
    refine ⟨fun ⟨s,h⟩ => ((mem s x).mp h).2,fun h => ⟨fun i => decide (0 < x i), ?_⟩⟩
    refine (mem _ x).mpr ⟨fun i => ?_,h⟩
    simp only [decide_eq_true_eq]
    split
    · assumption
    · exact lt_of_le_of_ne (by linarith) (hx i)
  have V := measureReal_iUnion_fintype (μ := volume) dis
    (fun s => meas.preimage (M s).mulVecLin.continuous_of_finiteDimensional.measurable)
    (fun s => by rw [sm]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (finiteRegion L hl r))
  simp only [measureReal_def, measure_congr ae, sm, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr kp.le), sum_const,card_univ,
    Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at V
  unfold coeff
  rw [measureReal_def,measureReal_def,V]
  have hp := pi_pos
  have hn : 0 < ∏ i, L i := prod_pos fun i _ => hl i
  unfold K
  field_simp
  ring

/-- ana.pde.eigenvalues.proof (b). Squeeze the normalized count between
the volumes at radii √s − D and √s divided by the same power. -/
theorem weyl (hl : ∀ i, 0 < L i) :
    Tendsto (fun s : ℝ => ((indices L s).ncard : ℝ) / s ^ ((n : ℝ)/2)) atTop (𝓝 (coeff L)) := by
  let D := radius L (fun _ => 1)
  have lim : Tendsto (fun s : ℝ => coeff L * (1-D/√s)^n) atTop (𝓝 (coeff L)) := by
    simpa using (tendsto_const_nhds (x := coeff L)).mul
      (((tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := D)).div_atTop tendsto_sqrt_atTop)).pow n)
  have bounds : ∀ᶠ s : ℝ in atTop,
      coeff L * (1-D/√s)^n ≤ ((indices L s).ncard : ℝ) / s ^ ((n : ℝ)/2) ∧
      ((indices L s).ncard : ℝ) / s ^ ((n : ℝ)/2) ≤ coeff L := by
    filter_upwards [eventually_gt_atTop 0,tendsto_sqrt_atTop.eventually
      (eventually_gt_atTop D)] with s hs hD
    have hr := sqrt_pos.mpr hs
    let U := ⋃ m ∈ indices L s, cell m
    have vu : volume U = (indices L s).ncard := cellVolume L hl s
    have e : volume.real U = ((indices L s).ncard : ℝ) := by simp [measureReal_def,vu]
    have top : U ⊆ region L (√s) := by
      intro x hx
      obtain ⟨m,hm,hx⟩ := Set.mem_iUnion₂.mp hx
      have h (i) := hx i (Set.mem_univ _)
      refine ⟨fun i => ?_,(inside L m hl hm.1 hm.2 x
        (fun i => ⟨(h i).1.le,(h i).2⟩)).2⟩
      have : (1 : ℝ) ≤ m i := by exact_mod_cast hm.1 i
      linarith [(h i).1]
    have bot : region L (√s-D) ⊆ U := by
      intro x hx
      obtain ⟨m,hm,hc,hv⟩ := cover L hl x hx.1 hx.2 hs.le
      exact Set.mem_iUnion₂.mpr ⟨m,⟨hm,hv⟩,fun i _ => hc i⟩
    have lo := measureReal_mono (μ := volume) bot (by rw [vu]; finiteness)
    have hi := measureReal_mono (μ := volume) top (finiteRegion L hl _)
    rw [vol L hl (sub_pos.mpr hD),e] at lo
    rw [vol L hl hr,e] at hi
    rw [show (n : ℝ)/2 = (1/2 : ℝ)*n by ring,rpow_mul_natCast hs.le,← sqrt_eq_rpow]
    refine ⟨(le_div_iff₀ (pow_pos hr n)).mpr ?_, (div_le_iff₀ (pow_pos hr n)).mpr hi⟩
    rwa [mul_assoc, ← mul_pow, sub_mul,div_mul_cancel₀ _ hr.ne',one_mul]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lim tendsto_const_nhds
    (bounds.mono fun _ h => h.1) (bounds.mono fun _ h => h.2)

/-- ana.pde.eigenvalues.proof, explicit eigenfunctions from (a) and all of (b).
The converse classification of arbitrary solutions, and the whole theorem, are in Spectrum.lean. -/
theorem modesAndCount (hl : ∀ i, 0 < L i) :
    (∀ m : Fin n → ℕ, (∀ i, 1 ≤ m i) →
      ContDiff ℝ 2 (mode L m) ∧
      (∀ x, -lap (mode L m) x = value L m * mode L m x) ∧
      (∀ x i, x i = 0 ∨ x i = L i → mode L m x = 0) ∧
      ∃ x, (∀ i, 0 < x i ∧ x i < L i) ∧ mode L m x = 1) ∧
    Tendsto (fun s : ℝ => ((indices L s).ncard : ℝ) / s ^ ((n : ℝ)/2)) atTop (𝓝 (coeff L)) :=
  ⟨fun m => eigenmode L m hl,weyl L hl⟩

end Arche.Lessons.Pde.Eigenvalues
