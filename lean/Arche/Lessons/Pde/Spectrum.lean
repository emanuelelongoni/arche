import Arche.Lessons.Pde.Sines

/-! Step 2 of ana.pde.eigenvalues.proof and the whole theorem. -/

noncomputable section
namespace Arche.Lessons.Pde.Spectrum
open Arche.Lessons.Pde.Eigenvalues Arche.Lessons.Pde.Sines MeasureTheory Real Set Filter Topology
variable {n : ℕ}

/-- The open box `Q`; its closure is `Icc 0 L`. -/
def inner (L : Fin n → ℝ) : Set (Point n) := univ.pi fun i => Ioo 0 (L i)

/-- `u` has on the open box the partial derivatives `d i` and the second partial derivatives
`dd i j`, and all of these functions are continuous on the closed box. -/
structure Reg (L : Fin n → ℝ) (u : Point n → ℝ) (d : Fin n → Point n → ℝ)
    (dd : Fin n → Fin n → Point n → ℝ) : Prop where
  cu : ContinuousOn u (Icc 0 L)
  cd : ∀ i, ContinuousOn (d i) (Icc 0 L)
  cdd : ∀ i j, ContinuousOn (dd i j) (Icc 0 L)
  hd : ∀ x ∈ inner L, ∀ i, HasDerivAt (fun s => u (Function.update x i s)) (d i x) (x i)
  hdd : ∀ x ∈ inner L, ∀ i j,
    HasDerivAt (fun s => d i (Function.update x j s)) (dd i j x) (x j)

/-- The solutions for `μ`: two times continuously differentiable up to the border,
`-Δu = μu` in the open box, and zero on the border. -/
structure Solution (L : Fin n → ℝ) (μ : ℝ) (u : Point n → ℝ) : Prop where
  reg : ∃ d dd, Reg L u d dd
  eq : ∀ x ∈ inner L, -lap u x = μ * u x
  border : ∀ x ∈ Icc 0 L, (∃ i, x i = 0 ∨ x i = L i) → u x = 0

lemma inner_sub (L : Fin n → ℝ) : inner L ⊆ Icc 0 L := fun _ hx =>
  ⟨fun i => (hx i (mem_univ i)).1.le, fun i => (hx i (mem_univ i)).2.le⟩

lemma inner_ae (L : Fin n → ℝ) : inner L =ᵐ[volume] Icc 0 L :=
  Measure.univ_pi_Ioo_ae_eq_Icc (f := 0)

lemma inner_meas (L : Fin n → ℝ) : MeasurableSet (inner L) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioo

lemma inner_update {L : Fin n → ℝ} {x : Point n} (hx : x ∈ inner L) (i : Fin n) :
    ∀ᶠ s in 𝓝 (x i), Function.update x i s ∈ inner L := by
  filter_upwards [isOpen_Ioo.mem_nhds (hx i (mem_univ i))] with s hs j _
  by_cases h : j = i
  · subst h; simpa using hs
  · rw [Function.update_of_ne h]; exact hx j (mem_univ j)

lemma lapReg {L : Fin n → ℝ} {u d dd} (R : Reg L u d dd) {x : Point n} (hx : x ∈ inner L) :
    lap u x = ∑ i, dd i i x := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : deriv (fun s => u (Function.update x i s)) =ᶠ[𝓝 (x i)]
      fun s => d i (Function.update x i s) := by
    filter_upwards [inner_update hx i] with s hs
    have h := R.hd _ hs i
    simp only [Function.update_idem, Function.update_self] at h
    exact h.deriv
  rw [e.deriv_eq]
  exact (R.hdd x hx i i).deriv

/-- Two integrations by parts in one variable. -/
lemma parts {l a : ℝ} (hl : 0 ≤ l) {u d dd : ℝ → ℝ} (cu : ContinuousOn u (Icc 0 l))
    (cd : ContinuousOn d (Icc 0 l)) (cdd : ContinuousOn dd (Icc 0 l))
    (hu : ∀ s ∈ Ioo 0 l, HasDerivAt u (d s) s) (hd : ∀ s ∈ Ioo 0 l, HasDerivAt d (dd s) s)
    (u0 : u 0 = 0) (ul : u l = 0) (sl : sin (a*l) = 0) :
    ∫ s in Icc 0 l, dd s * sin (a*s) = -(a^2) * ∫ s in Icc 0 l, u s * sin (a*s) := by
  have ds (s : ℝ) : HasDerivAt (fun s => sin (a*s)) (a * cos (a*s)) s := by
    simpa [mul_comm] using ((hasDerivAt_id' s).const_mul a).sin
  have dc (s : ℝ) : HasDerivAt (fun s => a * cos (a*s)) (-(a^2) * sin (a*s)) s := by
    have := (((hasDerivAt_id' s).const_mul a).cos).const_mul a
    exact this.congr_deriv (by ring)
  rw [← uIcc_of_le hl] at cu cd cdd
  have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun s => sin (a*s)) (v := d) (a := 0) (b := l) (by fun_prop) cd (fun s _ => ds s)
    (by simpa [hl] using hd) (Continuous.intervalIntegrable (by fun_prop) _ _)
    cdd.intervalIntegrable
  have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun s => a * cos (a*s)) (v := u) (a := 0) (b := l) (by fun_prop) cu (fun s _ => dc s)
    (by simpa [hl] using hu) (Continuous.intervalIntegrable (by fun_prop) _ _)
    cd.intervalIntegrable
  rw [sl, mul_zero, sin_zero, zero_mul, zero_mul, sub_zero, zero_sub] at h1
  rw [u0, ul, mul_zero, mul_zero, sub_zero, zero_sub] at h2
  rw [h2, neg_neg] at h1
  simp only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hl]
  simp only [mul_comm _ (sin _), h1, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun s _ => by ring

lemma freq_sin {L : Fin n → ℝ} (hl : ∀ i, 0 < L i) (k : Fin n → ℕ) (i : Fin n) :
    sin (freq L k i * L i) = 0 := by
  rw [freq, div_mul_cancel₀ _ (hl i).ne', sin_nat_mul_pi]

/-- `∫ (∂ᵢ²u) e_k = ∫ u ∂ᵢ²e_k`: integrate by parts twice in `x i`, then over the others. -/
theorem green {L : Fin n → ℝ} (hl : ∀ i, 0 < L i) {u d dd} (R : Reg L u d dd)
    (hb : ∀ x ∈ Icc 0 L, (∃ i, x i = 0 ∨ x i = L i) → u x = 0) (k : Fin n → ℕ) (i : Fin n) :
    ∫ x in Icc 0 L, dd i i x * mode L k x =
      -(freq L k i^2) * ∫ x in Icc 0 L, u x * mode L k x := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    rw [(fubini L i (F := fun x => dd i i x * mode L k x)
        ((R.cdd i i).mul (mode_cont L k).continuousOn)).2,
      (fubini L i (F := fun x => u x * mode L k x) (R.cu.mul (mode_cont L k).continuousOn)).2,
      ← integral_const_mul, ← setIntegral_congr_set (inner_ae _),
      ← setIntegral_congr_set (inner_ae _)]
    refine setIntegral_congr_fun (inner_meas _) fun y hy => ?_
    have hy' := inner_sub _ hy
    have box {s : ℝ} (hs : s ∈ Icc 0 (L i)) : (i.insertNth s y : Point (m+1)) ∈ Icc 0 L :=
      Fin.insertNth_mem_Icc.mpr ⟨hs, hy'⟩
    have box' {s : ℝ} (hs : s ∈ Ioo 0 (L i)) : (i.insertNth s y : Point (m+1)) ∈ inner L := by
      intro j _
      refine Fin.succAboveCases i ?_ (fun j => ?_) j
      · simpa using hs
      · simpa using hy j (mem_univ j)
    have ins : Continuous fun s : ℝ => (i.insertNth s y : Point (m+1)) := by fun_prop
    have P := parts (hl i).le (a := freq L k i)
      (R.cu.comp ins.continuousOn fun s hs => box hs)
      ((R.cd i).comp ins.continuousOn fun s hs => box hs)
      ((R.cdd i i).comp ins.continuousOn fun s hs => box hs)
      (fun s hs => by simpa [Function.comp_def] using R.hd _ (box' hs) i)
      (fun s hs => by simpa [Function.comp_def] using R.hdd _ (box' hs) i i)
      (hb _ (box (left_mem_Icc.mpr (hl i).le)) ⟨i, by simp⟩)
      (hb _ (box (right_mem_Icc.mpr (hl i).le)) ⟨i, by simp⟩) (freq_sin hl k i)
    simp only [modeInsert, ← mul_assoc, integral_mul_const]
    simp only [Function.comp_apply] at P
    rw [P]

lemma box_int {L : Fin n → ℝ} {v : Point n → ℝ} (hv : ContinuousOn v (Icc 0 L)) :
    IntegrableOn v (Icc 0 L) := hv.integrableOn_compact isCompact_Icc

/-- A solution for `μ` is orthogonal to `e_k` if `λ_k ≠ μ`. -/
theorem orthogonal {L : Fin n → ℝ} (hl : ∀ i, 0 < L i) {μ : ℝ} {u : Point n → ℝ}
    (S : Solution L μ u) {k : Fin n → ℕ} (hk : value L k ≠ μ) :
    ∫ x in Icc 0 L, u x * mode L k x = 0 := by
  obtain ⟨d, dd, R⟩ := S.reg
  have h1 : μ * ∫ x in Icc 0 L, u x * mode L k x =
      -∫ x in Icc 0 L, ∑ i, dd i i x * mode L k x := by
    rw [← integral_const_mul, ← integral_neg, ← setIntegral_congr_set (inner_ae L),
      ← setIntegral_congr_set (inner_ae L)]
    refine setIntegral_congr_fun (inner_meas L) fun x hx => ?_
    rw [← mul_assoc, ← S.eq x hx, lapReg R hx, ← Finset.sum_mul, neg_mul]
  rw [integral_finsetSum _ fun i _ => box_int (v := fun x => dd i i x * mode L k x)
    ((R.cdd i i).mul (mode_cont L k).continuousOn)] at h1
  simp_rw [green hl R S.border k] at h1
  rw [← Finset.sum_mul, Finset.sum_neg_distrib, neg_mul, neg_neg] at h1
  have h2 : (value L k - μ) * ∫ x in Icc 0 L, u x * mode L k x = 0 := by
    rw [sub_mul, h1]; exact sub_self _
  exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hk)

lemma product (L : Fin n → ℝ) (k m : Fin n → ℕ) :
    ∫ x in Icc 0 L, mode L k x * mode L m x =
      ∏ i, ∫ s in Icc 0 (L i), sin (freq L k i * s) * sin (freq L m i * s) := by
  have e : Icc (0 : Point n) L = univ.pi fun i => Icc 0 (L i) := (pi_univ_Icc 0 L).symm
  rw [e, volume_pi, Measure.restrict_pi_pi]
  simp only [mode, ← Finset.prod_mul_distrib]
  exact integral_fintype_prod_eq_prod
    (fun i s => sin (freq L k i * s) * sin (freq L m i * s))

/-- The functions `e_k` are orthogonal to each other. -/
lemma modesOrth {L : Fin n → ℝ} (hl : ∀ i, 0 < L i) {k m : Fin n → ℕ} (h : k ≠ m) :
    ∫ x in Icc 0 L, mode L k x * mode L m x = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  rw [product]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  set a := freq L k i
  set b := freq L m i
  have P := parts (hl i).le (a := b) (u := fun s => sin (a*s)) (d := fun s => a * cos (a*s))
    (dd := fun s => -(a^2) * sin (a*s)) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun s _ => by simpa [mul_comm] using ((hasDerivAt_id' s).const_mul a).sin)
    (fun s _ => (((hasDerivAt_id' s).const_mul a).cos.const_mul a).congr_deriv (by ring))
    (by simp) (freq_sin hl k i) (freq_sin hl m i)
  simp only [mul_assoc, integral_const_mul] at P
  have ne : a^2 ≠ b^2 := by
    have hp := hl i
    have pi := pi_pos
    have ha : 0 ≤ a := by unfold a freq; positivity
    have hb : 0 ≤ b := by unfold b freq; positivity
    intro h
    have h := (pow_left_inj₀ ha hb two_ne_zero).mp h
    apply hi
    unfold a b freq at h
    rw [div_left_inj₀ hp.ne', mul_left_inj' pi.ne'] at h
    exact_mod_cast h
  have : (a^2 - b^2) * ∫ s in Icc 0 (L i), sin (a*s) * sin (b*s) = 0 := by linarith
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr ne)

/-- `∫ e_k² = ∏ Lᵢ/2`. -/
lemma modeSquare {L : Fin n → ℝ} (hl : ∀ i, 0 < L i) {k : Fin n → ℕ} (hk : ∀ i, 1 ≤ k i) :
    ∫ x in Icc 0 L, mode L k x * mode L k x = ∏ i, L i / 2 := by
  rw [product]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hp := hl i
  have ha : freq L k i ≠ 0 := by
    have : (0:ℝ) < k i := by exact_mod_cast hk i
    unfold freq; positivity
  have sl := freq_sin hl k i
  set a := freq L k i
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hp.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => s/2 - sin (a*s) * cos (a*s) / (2*a)) (fun s _ => ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  · simp [sl]
  · have h := (hasDerivAt_id' s).const_mul a
    refine (((hasDerivAt_id' s).div_const 2).sub ((h.sin.mul h.cos).div_const (2*a))).congr_deriv ?_
    field_simp
    nlinarith [sin_sq_add_cos_sq (a*s)]

/-! The solutions for `μ` are closed under linear combinations, and depend only on the
values on the closed box. -/

lemma Solution.zero (L : Fin n → ℝ) (μ : ℝ) : Solution L μ (fun _ => 0) where
  reg := ⟨fun _ _ => 0, fun _ _ _ => 0, continuousOn_const, fun _ => continuousOn_const,
    fun _ _ => continuousOn_const, fun _ _ _ => hasDerivAt_const _ _,
    fun _ _ _ _ => hasDerivAt_const _ _⟩
  eq x _ := by simp [lap]
  border _ _ _ := rfl

lemma Solution.add {L : Fin n → ℝ} {μ : ℝ} {u v : Point n → ℝ} (S : Solution L μ u)
    (S' : Solution L μ v) : Solution L μ (fun x => u x + v x) := by
  obtain ⟨d, dd, R⟩ := S.reg
  obtain ⟨d', dd', R'⟩ := S'.reg
  have Q : Reg L (fun x => u x + v x) (fun i x => d i x + d' i x)
      (fun i j x => dd i j x + dd' i j x) :=
    ⟨R.cu.add R'.cu, fun i => (R.cd i).add (R'.cd i), fun i j => (R.cdd i j).add (R'.cdd i j),
      fun x hx i => (R.hd x hx i).add (R'.hd x hx i),
      fun x hx i j => (R.hdd x hx i j).add (R'.hdd x hx i j)⟩
  refine ⟨⟨_, _, Q⟩, fun x hx => ?_, fun x hx h => by rw [S.border x hx h, S'.border x hx h, add_zero]⟩
  have a := S.eq x hx
  have b := S'.eq x hx
  rw [lapReg R hx] at a
  rw [lapReg R' hx] at b
  rw [lapReg Q hx, Finset.sum_add_distrib]
  linarith

lemma Solution.smul {L : Fin n → ℝ} {μ : ℝ} {u : Point n → ℝ} (c : ℝ) (S : Solution L μ u) :
    Solution L μ (fun x => c * u x) := by
  obtain ⟨d, dd, R⟩ := S.reg
  have Q : Reg L (fun x => c * u x) (fun i x => c * d i x) (fun i j x => c * dd i j x) :=
    ⟨continuousOn_const.mul R.cu, fun i => continuousOn_const.mul (R.cd i),
      fun i j => continuousOn_const.mul (R.cdd i j),
      fun x hx i => (R.hd x hx i).const_mul c, fun x hx i j => (R.hdd x hx i j).const_mul c⟩
  refine ⟨⟨_, _, Q⟩, fun x hx => ?_, fun x hx h => by rw [S.border x hx h, mul_zero]⟩
  have a := S.eq x hx
  rw [lapReg R hx] at a
  rw [lapReg Q hx, ← Finset.mul_sum]
  linear_combination c * a

lemma Solution.congr {L : Fin n → ℝ} {μ : ℝ} {u v : Point n → ℝ} (S : Solution L μ u)
    (h : ∀ x ∈ Icc 0 L, v x = u x) : Solution L μ v := by
  obtain ⟨d, dd, R⟩ := S.reg
  have Q : Reg L v d dd := ⟨R.cu.congr h, R.cd, R.cdd, fun x hx i =>
    (R.hd x hx i).congr_of_eventuallyEq
      ((inner_update hx i).mono fun s hs => h _ (inner_sub L hs)), R.hdd⟩
  refine ⟨⟨_, _, Q⟩, fun x hx => ?_, fun x hx b => by rw [h x hx, S.border x hx b]⟩
  rw [lapReg Q hx, h x (inner_sub L hx), ← S.eq x hx, lapReg R hx]

/-- Each `e_k` is a solution for `λ_k`. -/
theorem modeSolution {L : Fin n → ℝ} (hl : ∀ i, 0 < L i) {k : Fin n → ℕ} (hk : ∀ i, 1 ≤ k i) :
    Solution L (value L k) (mode L k) := by
  obtain ⟨_, he, hb, _⟩ := eigenmode L k hl hk
  have sm : ContDiff ℝ 2 (mode L k) := by unfold mode; fun_prop
  have line {g : Point n → ℝ} (hg : Differentiable ℝ g) (x : Point n) (i : Fin n) :
      HasDerivAt (fun s => g (Function.update x i s)) (fderiv ℝ g x (Pi.single i 1)) (x i) := by
    have h := HasFDerivAt.comp_hasDerivAt (f := Function.update x i) (x i) (l := g)
      (l' := fderiv ℝ g x) (by simpa using (hg x).hasFDerivAt) (hasDerivAt_update x i (x i))
    exact h
  have s1 (i : Fin n) : ContDiff ℝ 1 fun x => fderiv ℝ (mode L k) x (Pi.single i 1) :=
    (sm.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  refine ⟨⟨fun i x => fderiv ℝ (mode L k) x (Pi.single i 1),
    fun i j x => fderiv ℝ (fun x => fderiv ℝ (mode L k) x (Pi.single i 1)) x (Pi.single j 1),
    (mode_cont L k).continuousOn, fun i => (s1 i).continuous.continuousOn,
    fun i j => (((s1 i).continuous_fderiv (by norm_num)).clm_apply
      continuous_const).continuousOn,
    fun x _ i => line (sm.differentiable (by norm_num)) x i,
    fun x _ i j => line ((s1 i).differentiable (by norm_num)) x j⟩, fun x _ => he x,
    fun x _ ⟨i, hi⟩ => hb x i hi⟩

/-- A linear combination of the `e_k` with `k i ≥ 1` and `λ_k = μ`. -/
def Combination (L : Fin n → ℝ) (μ : ℝ) (u : Point n → ℝ) : Prop :=
  ∃ c : (Fin n → ℕ) →₀ ℝ, (∀ k ∈ c.support, (∀ i, 1 ≤ k i) ∧ value L k = μ) ∧
    ∀ x ∈ Icc 0 L, u x = ∑ k ∈ c.support, c k * mode L k x

lemma ofCombination {L : Fin n → ℝ} (hl : ∀ i, 0 < L i) {μ : ℝ} {u : Point n → ℝ}
    (h : Combination L μ u) : Solution L μ u := by
  obtain ⟨c, hc, e⟩ := h
  refine Solution.congr ?_ e
  have gen (s : Finset (Fin n → ℕ)) (hs : ∀ k ∈ s, (∀ i, 1 ≤ k i) ∧ value L k = μ) :
      Solution L μ fun x => ∑ k ∈ s, c k * mode L k x := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using Solution.zero L μ
    | @insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      obtain ⟨h1, h2⟩ := hs k (Finset.mem_insert_self k s)
      exact (Solution.smul (c k) (h2 ▸ modeSolution hl h1)).add
        (ih fun k hk => hs k (Finset.mem_insert_of_mem hk))
  exact gen _ hc

/-- Pressing a point into the closed box. -/
def clip (L : Fin n → ℝ) (x : Point n) : Point n := fun i => max 0 (min (x i) (L i))

/-- Step 2 of ana.pde.eigenvalues.proof: every solution is a combination of the `e_k`. -/
theorem toCombination {L : Fin n → ℝ} (hl : ∀ i, 0 < L i) {μ : ℝ} {u : Point n → ℝ}
    (S : Solution L μ u) : Combination L μ u := by
  classical
  have fin : {k : Fin n → ℕ | (∀ i, 1 ≤ k i) ∧ value L k = μ}.Finite :=
    (finiteIndices L hl μ).subset fun k hk => ⟨hk.1, hk.2.le⟩
  let s := fin.toFinset
  have ms (k) : k ∈ s ↔ (∀ i, 1 ≤ k i) ∧ value L k = μ := by simp [s]
  let c : (Fin n → ℕ) → ℝ := fun k =>
    (∫ x in Icc 0 L, u x * mode L k x) / ∫ x in Icc 0 L, mode L k x * mode L k x
  let w : Point n → ℝ := fun x => u x - ∑ k ∈ s, c k * mode L k x
  have cu : ContinuousOn u (Icc 0 L) := by obtain ⟨_, _, R⟩ := S.reg; exact R.cu
  have cw : ContinuousOn w (Icc 0 L) := cu.sub
    (continuous_finsetSum _ fun k _ => continuous_const.mul (mode_cont L k)).continuousOn
  have orth (m : Fin n → ℕ) (hm : ∀ i, 1 ≤ m i) : ∫ x in Icc 0 L, w x * mode L m x = 0 := by
    have i1 := box_int (v := fun x => u x * mode L m x) (cu.mul (mode_cont L m).continuousOn)
    have i2 (k) : IntegrableOn (fun x => c k * (mode L k x * mode L m x)) (Icc 0 L) :=
      box_int (continuous_const.mul ((mode_cont L k).mul (mode_cont L m))).continuousOn
    have e : ∀ x, w x * mode L m x =
        u x * mode L m x - ∑ k ∈ s, c k * (mode L k x * mode L m x) := fun x => by
      simp only [w, sub_mul, Finset.sum_mul, mul_assoc]
    simp_rw [e]
    rw [integral_sub i1 (integrable_finsetSum _ fun k _ => i2 k),
      integral_finsetSum _ fun k _ => i2 k]
    simp_rw [integral_const_mul]
    by_cases h : value L m = μ
    · rw [Finset.sum_eq_single_of_mem m ((ms m).mpr ⟨hm, h⟩) fun k _ hk => by
        rw [modesOrth hl hk, mul_zero]]
      have pos : (∫ x in Icc 0 L, mode L m x * mode L m x) ≠ 0 := by
        rw [modeSquare hl hm]
        exact (Finset.prod_pos fun i _ => half_pos (hl i)).ne'
      simp only [c]
      rw [div_mul_cancel₀ _ pos, sub_self]
    · rw [orthogonal hl S h, Finset.sum_eq_zero, sub_zero]
      intro k hk
      rw [modesOrth hl (fun e : k = m => h (e ▸ ((ms k).mp hk).2)), mul_zero]
  have bw : ∀ x ∈ Icc 0 L, (∃ i, x i = 0 ∨ x i = L i) → w x = 0 := by
    intro x hx b
    simp only [w]
    rw [S.border x hx b, Finset.sum_eq_zero, sub_zero]
    intro k hk
    obtain ⟨h1, h2⟩ := (ms k).mp hk
    rw [(modeSolution hl h1).border x hx b, mul_zero]
  have cl (x) : clip L x ∈ Icc 0 L :=
    ⟨fun i => le_max_left _ _, fun i => max_le (hl i).le (min_le_right _ _)⟩
  have ci (x) (hx : x ∈ Icc 0 L) : clip L x = x := by
    funext i
    simp only [clip]
    rw [min_eq_left (hx.2 i), max_eq_right (show 0 ≤ x i from hx.1 i)]
  have zero := complete hl (w := fun x => w (clip L x))
    (cw.comp_continuous (by unfold clip; fun_prop) cl)
    (fun x hx b => by rw [ci x hx]; exact bw x hx b)
    (fun m hm => by
      rw [← orth m hm]
      exact setIntegral_congr_fun measurableSet_Icc fun x hx => by simp only [ci x hx])
  refine ⟨Finsupp.onFinset s (fun k => if k ∈ s then c k else 0) (fun k hk => by
    by_contra h; simp [h] at hk), fun k hk => (ms k).mp (Finsupp.support_onFinset_subset hk),
    fun x hx => ?_⟩
  have h := zero x hx
  rw [ci x hx, sub_eq_zero] at h
  rw [h]
  symm
  refine (Finset.sum_subset Finsupp.support_onFinset_subset fun k _ hk => ?_).trans
    (Finset.sum_congr rfl fun k hk => ?_)
  · rw [Finsupp.notMem_support_iff.mp hk, zero_mul]
  · rw [Finsupp.onFinset_apply, ite_eq_left hk]

/-- ana.pde.eigenvalues.proof. (a) `μ` is an eigenvalue of the box if and only if `μ = λ_k`
for some `k` with all `k i ≥ 1`, and the solutions for `μ` are exactly the linear combinations
of the `e_k` with `λ_k = μ`. (b) Weyl's limit for the number of the `k` with `λ_k ≤ s`. -/
theorem eigenvalues (L : Fin n → ℝ) (hl : ∀ i, 0 < L i) :
    (∀ μ : ℝ, (∃ u, Solution L μ u ∧ ∃ x ∈ Icc 0 L, u x ≠ 0) ↔
      ∃ k : Fin n → ℕ, (∀ i, 1 ≤ k i) ∧ μ = value L k) ∧
    (∀ (μ : ℝ) (u : Point n → ℝ), Solution L μ u ↔ Combination L μ u) ∧
    (∀ s, (indices L s).Finite) ∧
    Tendsto (fun s : ℝ => ((indices L s).ncard : ℝ) / s ^ ((n : ℝ)/2)) atTop
      (𝓝 (volume.real (ball n) / (2*π)^n * ∏ i, L i)) := by
  refine ⟨fun μ => ⟨fun ⟨u, S, x, hx, ne⟩ => ?_, fun ⟨k, hk, e⟩ => ?_⟩,
    fun μ u => ⟨toCombination hl, ofCombination hl⟩, finiteIndices L hl, ?_⟩
  · obtain ⟨c, hc, e⟩ := toCombination hl S
    rw [e x hx] at ne
    obtain ⟨k, hk, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
    exact ⟨k, (hc k hk).1, (hc k hk).2.symm⟩
  · obtain ⟨_, _, _, x, hx, one⟩ := eigenmode L k hl hk
    exact ⟨mode L k, e ▸ modeSolution hl hk, x, inner_sub L fun i _ => hx i, by
      rw [one]; exact one_ne_zero⟩
  · convert weyl L hl using 2
    unfold coeff
    ring

end Arche.Lessons.Pde.Spectrum
