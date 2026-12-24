import Mathlib
import Arche.Lessons.ComplexAnalysis.Schwarz
import Arche.Lessons.Conformal.Montel
import Arche.Lessons.SmallDivisors.Newton
import Arche.Lessons.SmallDivisors.Shared

open Set Metric Filter Topology Function
noncomputable section
namespace Arche.Lessons.SmallDivisors.Siegel
open Newton

variable {τ : ℕ} {l : ℂ} {C : ℝ}

/-- The radii: `r₀ = 1` and `r_{j+1} = r_j - 5η_j`. -/
def r (j : ℕ) : ℝ := 1 / 2 + (1 / 2) ^ (j + 1)
def η (j : ℕ) : ℝ := (1 / 2) ^ j / 20
def K (C : ℝ) (τ : ℕ) : ℝ := 2 * C * 40 ^ (τ + 2)
/-- The errors `ε_j = b_j 2^{-σj}` with `b_j = 8^{-2^j} / K`. -/
def b (C : ℝ) (τ j : ℕ) : ℝ := (1 / 8) ^ 2 ^ j / K C τ
def e (C : ℝ) (τ j : ℕ) : ℝ := b C τ j * ((1 / 2) ^ j) ^ (τ + 2)

lemma Kpos (hC : 1 ≤ C) : 0 < K C τ := by unfold K; positivity

lemma radius (j : ℕ) : r (j + 1) = r j - 5 * η j := by unfold r η; ring

lemma radiusLow (j : ℕ) : 1 / 2 < r j := by
  have : (0 : ℝ) < (1 / 2) ^ (j + 1) := by positivity
  unfold r; linarith

lemma radiusHigh (j : ℕ) : r j ≤ 1 := by
  have : (1 / 2 : ℝ) ^ (j + 1) ≤ (1 / 2) ^ 1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  unfold r; linarith

/-- `b_{j+1} = K b_j²`. -/
lemma square (hC : 1 ≤ C) (j : ℕ) : b C τ (j + 1) = K C τ * b C τ j ^ 2 := by
  have := (Kpos (τ := τ) hC).ne'
  unfold b; rw [pow_succ 2 j, pow_mul]; field_simp

/-- The condition of the third step holds for each `j`. -/
lemma condition (hC : 1 ≤ C) (j : ℕ) : C * e C τ j / η j ^ (τ + 2) ≤ 1 / 4 := by
  have k := Kpos (τ := τ) hC
  have a : C * e C τ j / η j ^ (τ + 2) = C * 20 ^ (τ + 2) * b C τ j := by
    have X : (0 : ℝ) < (1 / 2) ^ j := by positivity
    unfold e η
    generalize ((1 : ℝ) / 2) ^ j = x at X
    rw [div_pow]; field_simp
  have b0 : 0 ≤ b C τ j := by unfold b; positivity
  have c : C * 20 ^ (τ + 2) ≤ K C τ := by
    unfold K
    have : (20 : ℝ) ^ (τ + 2) ≤ 40 ^ (τ + 2) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    nlinarith [mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ C),
      (by positivity : (0 : ℝ) ≤ C * 40 ^ (τ + 2))]
  have d : K C τ * b C τ j ≤ 1 / 8 := by
    have : K C τ * b C τ j = (1 / 8) ^ 2 ^ j := by unfold b; field_simp
    rw [this]
    calc _ ≤ (1 / 8 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) Nat.one_le_two_pow
      _ = _ := by norm_num
  rw [a]
  linarith [mul_le_mul_of_nonneg_right c b0]

/-- The new error is `ε_{j+1}`. -/
lemma nextError (hC : 1 ≤ C) (j : ℕ) :
    2 * C * e C τ j ^ 2 / η j ^ (τ + 2) = e C τ (j + 1) := by
  have h : (40 : ℝ) ^ (τ + 2) = 20 ^ (τ + 2) * 2 ^ (τ + 2) := by rw [← mul_pow]; norm_num
  have h2 : (1 / 2 : ℝ) ^ (j + 1) = (1 / 2) ^ j * (1 / 2) := pow_succ _ _
  unfold e
  rw [square hC, h2, mul_pow _ (1 / 2 : ℝ) (τ + 2), one_div 2, inv_pow 2 (τ + 2)]
  unfold K η
  rw [h, div_pow _ (20 : ℝ), one_div]
  have : (((2 : ℝ)⁻¹ ^ j) ^ (τ + 2)) ≠ 0 := by positivity
  field_simp

lemma errorSmall (hC : 1 ≤ C) (j : ℕ) : e C τ j ≤ (1 / 8) ^ 2 ^ j := by
  have k := Kpos (τ := τ) hC
  have k1 : 1 ≤ K C τ := by
    unfold K; nlinarith [one_le_pow₀ (M₀ := ℝ) (a := 40) (n := τ + 2) (by norm_num)]
  have a : b C τ j ≤ (1 / 8) ^ 2 ^ j := div_le_self (by positivity) k1
  have b0 : 0 ≤ b C τ j := by unfold b; positivity
  have c : ((1 / 2 : ℝ) ^ j) ^ (τ + 2) ≤ 1 :=
    pow_le_one₀ (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  calc _ ≤ b C τ j * 1 := mul_le_mul_of_nonneg_left c b0
    _ ≤ _ := by simpa using a

/-- What one correction gives. -/
structure Link (f h g : ℂ → ℂ) (j : ℕ) : Prop where
  hol : DifferentiableOn ℂ h (ball 0 (r j))
  maps : MapsTo h (ball 0 (r (j + 1))) (ball 0 (r j))
  zero : h 0 = 0
  one : deriv h 0 = 1
  stay : MapsTo g (ball 0 (r (j + 1))) (ball 0 (r j))
  eq : ∀ z ∈ ball (0 : ℂ) (r (j + 1)), f (h z) = h (g z)

/-- Step 4. The third step can be applied again and again. -/
lemma sequence (hl : ‖l‖ = 1) (hC : 1 ≤ C) (S : Solves l τ C) {f₀ : ℂ → ℂ}
    (N : Near l f₀ 1 (1 / (8 * K C τ))) :
    ∃ f h : ℕ → ℂ → ℂ, f 0 = f₀ ∧ (∀ j, Near l (f j) (r j) (e C τ j)) ∧
      ∀ j, Link (f j) (h j) (f (j + 1)) j := by
  have start : Near l f₀ (r 0) (e C τ 0) := by
    have a : r 0 = 1 := by unfold r; norm_num
    have b : e C τ 0 = 1 / (8 * K C τ) := by
      have := (Kpos (τ := τ) hC).ne'
      unfold e b; simp; ring
    rw [a, b]; exact N
  have step (j : ℕ) (f : {f // Near l f (r j) (e C τ j)}) :
      ∃ (h : ℂ → ℂ) (g : {g // Near l g (r (j + 1)) (e C τ (j + 1))}), Link f.1 h g.1 j := by
    have low := radiusLow (j + 1)
    rw [radius] at low
    have η0 : 0 < η j := by unfold η; positivity
    have η1 : η j ≤ 1 / 20 := by
      unfold η
      have : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    obtain ⟨h, g, dh, m, h0, h1, n, mg, eq⟩ :=
      correct hl hC S f.2 (radiusHigh j) η0 η1 low.le (condition hC j)
    rw [← radius, nextError hC] at n
    rw [← radius] at m mg eq
    exact ⟨h, ⟨g, n⟩, dh, m, h0, h1, mg, eq⟩
  choose H G HG using step
  let s : ∀ j, {f // Near l f (r j) (e C τ j)} := fun j =>
    Nat.rec ⟨f₀, start⟩ (fun j f => G j f) j
  exact ⟨fun j => (s j).1, fun j => H j (s j), rfl, fun j => (s j).2, fun j => HG j (s j)⟩

/-- The composition `h₀ ∘ h₁ ∘ ⋯ ∘ h_j`. -/
def compose (h : ℕ → ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => h 0
  | j + 1 => compose h j ∘ h (j + 1)

lemma r0 : r 0 = 1 := by unfold r; norm_num

lemma composed {f h : ℕ → ℂ → ℂ} (L : ∀ j, Link (f j) (h j) (f (j + 1)) j) (j : ℕ) :
    DifferentiableOn ℂ (compose h j) (ball 0 (r (j + 1))) ∧
    MapsTo (compose h j) (ball 0 (r (j + 1))) (ball 0 1) ∧
    compose h j 0 = 0 ∧ deriv (compose h j) 0 = 1 ∧
    ∀ᶠ z in 𝓝 0, f 0 (compose h j z) = compose h j (f (j + 1) z) := by
  have pos (j) : 0 < r j := by linarith [radiusLow j]
  have less (j) : r (j + 1) ≤ r j := by
    rw [radius]; have : 0 < η j := by unfold η; positivity
    linarith
  induction j with
  | zero =>
    refine ⟨(L 0).hol.mono (ball_subset_ball (less 0)), ?_, (L 0).zero, (L 0).one, ?_⟩
    · have := (L 0).maps; rw [r0] at this; exact this
    · filter_upwards [ball_mem_nhds (0 : ℂ) (pos 1)] with z hz using (L 0).eq z hz
  | succ j ih =>
    obtain ⟨d, m, z0, o, eq⟩ := ih
    have dh := (L (j + 1)).hol.mono (ball_subset_ball (less (j + 1)))
    have at0 := (L (j + 1)).hol.differentiableAt (ball_mem_nhds (0 : ℂ) (pos _))
    refine ⟨d.comp dh (L (j + 1)).maps, m.comp (L (j + 1)).maps, ?_, ?_, ?_⟩
    · simp [compose, (L (j + 1)).zero, z0]
    · have a : HasDerivAt (compose h j) 1 (h (j + 1) 0) := by
        rw [(L (j + 1)).zero, ← o]
        exact (d.differentiableAt (ball_mem_nhds (0 : ℂ) (pos _))).hasDerivAt
      have b := at0.hasDerivAt
      rw [(L (j + 1)).one] at b
      simpa [compose] using (a.comp 0 b).deriv
    · have t : Tendsto (h (j + 1)) (𝓝 0) (𝓝 0) := by
        have := at0.continuousAt.tendsto; rwa [(L (j + 1)).zero] at this
      filter_upwards [t.eventually eq, ball_mem_nhds (0 : ℂ) (pos (j + 2))] with z hz hb
      simp only [compose, Function.comp_apply]
      rw [hz, (L (j + 1)).eq z hb]

/-- Step 5 for a function that is near the rotation on the disc of radius `1`. -/
lemma limit (hl : ‖l‖ = 1) (hC : 1 ≤ C) (S : Solves l τ C) {f₀ : ℂ → ℂ}
    (N : Near l f₀ 1 (1 / (8 * K C τ))) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h 0 ∧ h 0 = 0 ∧ deriv h 0 = 1 ∧
      ∀ᶠ z in 𝓝 0, f₀ (h z) = h (l * z) := by
  obtain ⟨f, h, rfl, near, L⟩ := sequence hl hC S N
  let H := compose h
  have half (j) : ball (0 : ℂ) (1 / 2) ⊆ ball 0 (r (j + 1)) := ball_subset_ball (radiusLow _).le
  have dH (j) : DifferentiableOn ℂ (H j) (ball 0 (1 / 2)) := (composed L j).1.mono (half j)
  have mH (j) : MapsTo (H j) (ball 0 (1 / 2)) (ball 0 1) := (composed L j).2.1.mono_left (half j)
  -- Schwarz's lemma
  have twice (j) (z : ℂ) (hz : z ∈ ball (0 : ℂ) (1 / 2)) : ‖H j z‖ ≤ 2 * ‖z‖ := by
    have m : MapsTo (fun z : ℂ => z / 2) (ball 0 1) (ball 0 (1 / 2)) := by
      intro z hz
      simp only [mem_ball, dist_zero_right, norm_div, Complex.norm_ofNat] at hz ⊢
      linarith
    have := (ComplexAnalysis.Schwarz.schwarz (f := fun z => H j (z / 2))
      ((dH j).comp (by fun_prop) m) ((mH j).comp m)
      (by simpa using (composed L j).2.2.1)).1 (2 * z) (by
        simp only [ComplexAnalysis.Schwarz.D, mem_ball, dist_zero_right, norm_mul,
          Complex.norm_ofNat] at hz ⊢
        linarith)
    simpa using this
  have en (j) (z : ℂ) (hz : z ∈ ball (0 : ℂ) (1 / 2)) :
      ‖f (j + 1) z - l * z‖ ≤ (1 / 8) ^ 2 ^ (j + 1) :=
    ((near (j + 1)).err z (half j hz)).trans (errorSmall hC _)
  have stay (j) (z : ℂ) (hz : z ∈ ball (0 : ℂ) (1 / 4)) : f (j + 1) z ∈ ball (0 : ℂ) (3 / 8) := by
    have a := en j z (ball_subset_ball (by norm_num) hz)
    have b : (1 / 8 : ℝ) ^ 2 ^ (j + 1) ≤ (1 / 8) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) Nat.one_le_two_pow
    have c := norm_add_le (f (j + 1) z - l * z) (l * z)
    rw [norm_mul, hl, one_mul, sub_add_cancel] at c
    simp only [mem_ball, dist_zero_right] at hz ⊢
    linarith
  -- the equation holds on a fixed disc
  have eq (j) (z : ℂ) (hz : z ∈ ball (0 : ℂ) (1 / 4)) : f 0 (H j z) = H j (f (j + 1) z) := by
    have q : ball (0 : ℂ) (1 / 4) ⊆ ball 0 (1 / 2) := ball_subset_ball (by norm_num)
    have d0 : DifferentiableOn ℂ (f 0) (ball 0 1) := by have := (near 0).hol; rwa [r0] at this
    have a : DifferentiableOn ℂ (fun z => f 0 (H j z)) (ball 0 (1 / 4)) :=
      d0.comp ((dH j).mono q) ((mH j).mono_left q)
    have b : DifferentiableOn ℂ (fun z => H j (f (j + 1) z)) (ball 0 (1 / 4)) :=
      (dH j).comp ((near (j + 1)).hol.mono (q.trans (half j)))
        (fun z hz => ball_subset_ball (by norm_num) (stay j z hz))
    exact (a.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      (b.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected
      (mem_ball_self (by norm_num)) (composed L j).2.2.2.2 hz
  -- a convergent subsequence
  obtain ⟨φ, g, hφ, dg, T⟩ := Conformal.Montel.montel (f := H) isOpen_ball dH
    (fun c s _ sub => ⟨1, fun n z hz => by simpa using (mem_ball.mp (mH n (sub hz))).le⟩)
  have T' := T 0 (3 / 8) (closedBall_subset_ball (by norm_num))
  have pt (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) (3 / 8)) :
      Tendsto (fun j => H (φ j) z) atTop (𝓝 (g z)) := T'.tendsto_at hz
  refine ⟨g, dg.analyticAt (ball_mem_nhds _ (by norm_num)), ?_, ?_, ?_⟩
  · refine tendsto_nhds_unique (pt 0 (by simp; norm_num)) ?_
    have fix (j) : H (φ j) 0 = 0 := (composed L (φ j)).2.2.1
    simp [fix]
  · have u := ((T'.mono ball_subset_closedBall).tendstoLocallyUniformlyOn).deriv
      (Eventually.of_forall fun j => (dH (φ j)).mono (ball_subset_ball (by norm_num))) isOpen_ball
    have v := u.tendsto_at (mem_ball_self (by norm_num : (0 : ℝ) < 3 / 8))
    refine tendsto_nhds_unique v ?_
    have fix (j) : deriv (H (φ j)) 0 = 1 := (composed L (φ j)).2.2.2.1
    simp [fix]
  · filter_upwards [ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 4)] with z hz
    have hz' : ‖z‖ < 1 / 4 := by simpa using hz
    have zc : z ∈ closedBall (0 : ℂ) (3 / 8) := by simp; linarith
    have gz : ‖g z‖ ≤ 1 / 2 := by
      refine le_of_tendsto (pt z zc).norm (Eventually.of_forall fun j => ?_)
      linarith [twice (φ j) z (ball_subset_ball (by norm_num) hz)]
    have cf : ContinuousAt (f 0) (g z) := by
      refine ((near 0).hol.differentiableAt (isOpen_ball.mem_nhds ?_)).continuousAt
      rw [r0]; simp; linarith
    have left := cf.tendsto.comp (pt z zc)
    have lz : l * z ∈ closedBall (0 : ℂ) (3 / 8) := by simp [hl]; linarith
    have x : Tendsto (fun j => f (φ j + 1) z) atTop (𝓝 (l * z)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have p : Tendsto (fun j => (1 / 8 : ℝ) ^ 2 ^ (φ j + 1)) atTop (𝓝 0) := by
        refine (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp ?_
        exact (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp
          ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop)
      exact squeeze_zero (fun _ => norm_nonneg _)
        (fun j => en (φ j) z (ball_subset_ball (by norm_num) hz)) p
    have right : Tendsto (fun j => H (φ j) (f (φ j + 1) z)) atTop (𝓝 (g (l * z))) := by
      refine T'.tendsto_comp (dg.continuousOn.mono (closedBall_subset_ball (by norm_num)) _ lz) ?_
      exact tendsto_nhdsWithin_iff.mpr ⟨x, Eventually.of_forall fun j =>
        ball_subset_closedBall (stay (φ j) z hz)⟩
    refine tendsto_nhds_unique left (right.congr fun j => ?_)
    exact (eq (φ j) z hz).symm

/-- A linearising function. -/
def Linearises (f : ℂ → ℂ) (l : ℂ) (h : ℂ → ℂ) : Prop :=
  AnalyticAt ℂ h 0 ∧ h 0 = 0 ∧ deriv h 0 = 1 ∧ ∀ᶠ z in 𝓝 0, f (h z) = h (l * z)

/-- Step 5. A linearising function exists, after a change of the scale. -/
lemma exists_linearises (hl : ‖l‖ = 1) (hC : 1 ≤ C) (S : Solves l τ C) {f : ℂ → ℂ}
    (an : AnalyticAt ℂ f 0) (f0 : f 0 = 0) (f1 : deriv f 0 = l) : ∃ h, Linearises f l h := by
  have k := Kpos (τ := τ) hC
  have d : HasDerivAt f l 0 := f1 ▸ an.differentiableAt.hasDerivAt
  have small : ∀ᶠ z in 𝓝 (0 : ℂ), ‖f z - l * z‖ ≤ 1 / (8 * K C τ) * ‖z‖ := by
    have := (hasDerivAt_iff_isLittleO.mp d).def (by positivity : 0 < 1 / (8 * K C τ))
    simpa [f0, mul_comm] using this
  obtain ⟨t, ht, H⟩ := Metric.eventually_nhds_iff_ball.mp (small.and an.eventually_analyticAt)
  let s : ℂ := ((t / 2 : ℝ) : ℂ)
  have sn : ‖s‖ = t / 2 := by simp [s, abs_of_pos ht]
  have s0 : s ≠ 0 := by rw [← norm_pos_iff, sn]; positivity
  have mem (z) (hz : z ∈ ball (0 : ℂ) 1) : s * z ∈ ball (0 : ℂ) t := by
    simp only [mem_ball, dist_zero_right, norm_mul, sn] at hz ⊢; nlinarith [norm_nonneg z]
  have N : Near l (fun z => s⁻¹ * f (s * z)) 1 (1 / (8 * K C τ)) := by
    refine ⟨fun z hz => ?_, by simp [f0], ?_, fun z hz => ?_⟩
    · have : DifferentiableAt ℂ f (s * z) := (H _ (mem z hz)).2.differentiableAt
      exact ((this.comp z (by fun_prop : DifferentiableAt ℂ (fun z => s * z) z)).const_mul
        s⁻¹).differentiableWithinAt
    · have a : HasDerivAt (fun z : ℂ => s * z) (s * 1) 0 := (hasDerivAt_id' (0 : ℂ)).const_mul s
      have b : HasDerivAt f l (s * 0) := by simpa using d
      have := ((b.comp (0 : ℂ) a).const_mul s⁻¹).deriv
      refine Eq.trans this ?_
      field_simp
    · have a := (H _ (mem z hz)).1
      have b : s⁻¹ * f (s * z) - l * z = s⁻¹ * (f (s * z) - l * (s * z)) := by field_simp
      have z1 : ‖z‖ ≤ 1 := by simpa using (mem_ball.mp hz).le
      rw [b, norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr s0)]
      calc _ ≤ _ := a
        _ = ‖s‖ * (1 / (8 * K C τ) * ‖z‖) := by rw [norm_mul]; ring
        _ ≤ ‖s‖ * (1 / (8 * K C τ) * 1) := by gcongr
        _ = _ := by ring
  obtain ⟨h, ah, h0, h1, eq⟩ := limit hl hC S N
  have div0 : HasDerivAt (fun z : ℂ => z / s) (1 / s) 0 := (hasDerivAt_id' (0 : ℂ)).div_const s
  have t0 : Tendsto (fun z : ℂ => z / s) (𝓝 0) (𝓝 0) := by
    have := div0.continuousAt.tendsto; simpa using this
  refine ⟨fun z => s * h (z / s), ?_, by simp [h0], ?_, ?_⟩
  · have a : AnalyticAt ℂ (fun z : ℂ => z / s) 0 := by fun_prop (disch := exact s0)
    exact analyticAt_const.mul (ah.comp_of_eq a (by simp))
  · have b : HasDerivAt h 1 (0 / s) := by
      rw [zero_div, ← h1]; exact ah.differentiableAt.hasDerivAt
    refine Eq.trans ((b.comp (0 : ℂ) div0).const_mul s).deriv ?_
    field_simp
  · filter_upwards [t0.eventually eq] with z hz
    rw [mul_div_assoc, ← hz]
    field_simp

/-- Step 6. Two linearising functions agree near `0`: the first coefficient in which they differ
would give `λ^m = λ`. -/
lemma unique (div : ∀ m : ℕ, 2 ≤ m → l ^ m ≠ l) {f h k : ℂ → ℂ}
    (an : AnalyticAt ℂ f 0) (f1 : deriv f 0 = l)
    (H : Linearises f l h) (G : Linearises f l k) : h =ᶠ[𝓝 0] k := by
  obtain ⟨ah, h0, h1, eh⟩ := H
  obtain ⟨ak, k0, k1, ek⟩ := G
  let D := fun z => h z - k z
  have aD : AnalyticAt ℂ D 0 := ah.sub ak
  by_cases top : analyticOrderAt D 0 = ⊤
  · exact (analyticOrderAt_eq_top.mp top).mono fun z hz => sub_eq_zero.mp hz
  exfalso
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp top
  obtain ⟨u, au, u0, eu⟩ := aD.analyticOrderAt_eq_natCast.mp hm.symm
  simp only [sub_zero, smul_eq_mul] at eu
  have m2 : 2 ≤ m := by
    by_contra lt
    have : m = 0 ∨ m = 1 := by omega
    rcases this with rfl | rfl
    · have := eu.self_of_nhds
      simp [D, h0, k0] at this; exact u0 this.symm
    · have a : HasDerivAt D (1 - 1) 0 := by
        have a := ah.differentiableAt.hasDerivAt.sub ak.differentiableAt.hasDerivAt
        rwa [h1, k1] at a
      have b : HasDerivAt (fun z => z ^ 1 * u z) (u 0) 0 := by
        have := ((hasDerivAt_id' (0 : ℂ)).pow 1).mul au.differentiableAt.hasDerivAt
        exact this.congr_deriv (by simp)
      have := a.unique (b.congr_of_eventuallyEq eu)
      exact u0 (by rw [← this, sub_self])
  -- `f (h z) - f (k z)` is about `l (h z - k z)`
  have lim : Tendsto (fun z => (f (h z) - f (k z) - l * D z) / D z) (𝓝[≠] 0) (𝓝 0) := by
    have s : HasStrictDerivAt f l 0 := f1 ▸ an.hasStrictDerivAt
    have t : Tendsto (fun z => (h z, k z)) (𝓝[≠] 0) (𝓝 ((0 : ℂ), (0 : ℂ))) := by
      have a := ah.continuousAt.tendsto; rw [h0] at a
      have b := ak.continuousAt.tendsto; rw [k0] at b
      exact (a.prodMk_nhds b).mono_left nhdsWithin_le_nhds
    have o := s.hasStrictFDerivAt.isLittleO.comp_tendsto t
    refine (o.tendsto_div_nhds_zero).congr fun z => ?_
    simp [D]; ring
  have tl : Tendsto (fun z => l * z) (𝓝 0) (𝓝 0) := by
    have : Continuous fun z : ℂ => l * z := by fun_prop
    simpa using this.tendsto 0
  have ev : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      (f (h z) - f (k z) - l * D z) / D z = l ^ m * u (l * z) / u z - l := by
    have nz : ∀ᶠ z in 𝓝 (0 : ℂ), u z ≠ 0 := au.continuousAt.eventually_ne u0
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds eh, nhdsWithin_le_nhds ek,
      nhdsWithin_le_nhds eu, nhdsWithin_le_nhds (tl.eventually eu), nhdsWithin_le_nhds nz]
      with z z0 a b c d n
    have z0' : z ≠ 0 := z0
    have : f (h z) - f (k z) = (l * z) ^ m * u (l * z) := by rw [a, b]; exact d
    rw [this, c, mul_pow]
    field_simp
  have lim2 : Tendsto (fun z => l ^ m * u (l * z) / u z - l) (𝓝[≠] 0) (𝓝 (l ^ m - l)) := by
    have a : Tendsto (fun z => u (l * z)) (𝓝 0) (𝓝 (u 0)) := au.continuousAt.tendsto.comp tl
    have := (((a.const_mul (l ^ m)).div au.continuousAt.tendsto u0).sub_const l)
    rw [mul_div_assoc, div_self u0, mul_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact div m m2 (sub_eq_zero.mp (tendsto_nhds_unique lim2 (lim.congr' ev)))

/-- Step 6. Part (b): the images of small discs are invariant. -/
lemma invariant (hl : ‖l‖ = 1) {f h : ℂ → ℂ} (H : Linearises f l h) {U : Set ℂ}
    (hU : U ∈ 𝓝 0) : ∃ V ⊆ U, IsOpen V ∧ 0 ∈ V ∧ BijOn f V V := by
  obtain ⟨ah, h0, h1, eh⟩ := H
  obtain ⟨s, hs, inj, dh⟩ := Shared.injectiveNear ah (by rw [h1]; exact one_ne_zero)
  have pre : ∀ᶠ z in 𝓝 0, h z ∈ U := by
    have := ah.continuousAt.tendsto; rw [h0] at this; exact this hU
  obtain ⟨t, ht, T⟩ := Metric.eventually_nhds_iff_ball.mp (eh.and pre)
  have m0 : 0 < min s t := lt_min hs ht
  let B := ball (0 : ℂ) (min s t)
  have Bs : B ⊆ ball 0 s := ball_subset_ball (min_le_left _ _)
  have eq (z) (hz : z ∈ B) := (T z (ball_subset_ball (min_le_right _ _) hz)).1
  have turn (z) : l * z ∈ B ↔ z ∈ B := by simp [B, hl]
  have l0 : l ≠ 0 := by rw [← norm_pos_iff, hl]; exact one_pos
  refine ⟨h '' B, ?_, ?_, ⟨0, mem_ball_self m0, h0⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (T z (ball_subset_ball (min_le_right _ _) hz)).2
  · exact (Conformal.Injective.injective isOpen_ball (dh.mono Bs) (inj.mono Bs)).2.1
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨l * z, (turn z).mpr hz, (eq z hz).symm⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
    rw [eq x hx, eq y hy] at e
    rw [mul_left_cancel₀ l0 (inj (Bs ((turn x).mpr hx)) (Bs ((turn y).mpr hy)) e)]
  · rintro _ ⟨z, hz, rfl⟩
    have e : l * (l⁻¹ * z) = z := mul_inv_cancel_left₀ l0 z
    have hw : l⁻¹ * z ∈ B := (turn _).mp (by rwa [e])
    exact ⟨h (l⁻¹ * z), ⟨_, hw, rfl⟩, by rw [eq _ hw, e]⟩

/-- Diophantine numbers. -/
def Diophantine (α : ℝ) : Prop := ∃ κ > 0, ∃ τ : ℕ, 1 ≤ τ ∧ Bounded α κ τ

open MeasureTheory in
/-- Step 7. In the unit interval almost every number is Diophantine, with the exponent `2`. -/
lemma unitInterval : volume (Icc (0 : ℝ) 1 ∩ {α | ¬ Diophantine α}) = 0 := by
  let A := fun (q : ℕ) (α : ℝ) => α ∈ Icc (0 : ℝ) 1 ∧ ∃ p : ℤ, |q * α - p| < 1 / (q : ℝ) ^ 2
  have size (q : ℕ) (hq : 2 ≤ q) : volume {α | A q α} ≤ ENNReal.ofReal (4 / (q : ℝ) ^ 2) := by
    have q2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have sq : 1 / (q : ℝ) ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have cover : {α | A q α} ⊆ ⋃ p ∈ Finset.range (q + 1), ball ((p : ℝ) / q) (1 / (q : ℝ) ^ 3) := by
      rintro α ⟨⟨h0, h1⟩, p, hp⟩
      obtain ⟨a, b⟩ := abs_lt.mp hp
      have p0 : 0 ≤ p := by
        have : (-1 : ℝ) < p := by nlinarith
        have : (-1 : ℤ) < p := by exact_mod_cast this
        omega
      have p1 : p ≤ q := by
        have : (p : ℝ) < q + 1 := by nlinarith
        have : p < (q : ℤ) + 1 := by exact_mod_cast this
        omega
      lift p to ℕ using p0
      simp only [mem_iUnion]
      refine ⟨p, Finset.mem_range.mpr (by omega), ?_⟩
      rw [mem_ball, Real.dist_eq]
      have e : α - (p : ℝ) / q = (q * α - ((p : ℤ) : ℝ)) / q := by push_cast; field_simp
      rw [e, abs_div, abs_of_pos (by linarith : (0 : ℝ) < q), div_lt_iff₀ (by linarith)]
      calc _ < 1 / (q : ℝ) ^ 2 := hp
        _ = _ := by field_simp
    refine (measure_mono cover).trans ((measure_biUnion_finset_le _ _).trans ?_)
    simp only [Real.volume_ball, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    push_cast
    rw [show ((q : ℝ) + 1) * (2 * (1 / (q : ℝ) ^ 3)) = 2 * (q + 1) / (q : ℝ) ^ 3 by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos (by linarith : (0 : ℝ) < q) 2]
  -- Borel and Cantelli
  have often : volume {α | ∃ᶠ q in atTop, A (q + 2) α} = 0 := by
    apply measure_setOfPred_frequently_eq_zero
    have sum : Summable fun q : ℕ => 4 / ((q + 2 : ℕ) : ℝ) ^ 2 := by
      have := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
      exact (summable_nat_add_iff (f := fun q : ℕ => 4 / (q : ℝ) ^ 2) 2).mpr
        ((this.mul_left 4).congr fun q => by ring)
    refine ne_top_of_le_ne_top sum.tsum_ofReal_ne_top (tsum_le_tsum fun q => ?_)
    exact size (q + 2) (by omega)
  have rational : volume (range ((↑) : ℚ → ℝ)) = 0 := (countable_range _).measure_zero _
  refine measure_mono_null ?_ (measure_union_null often rational)
  rintro α ⟨I, no⟩
  by_contra out
  simp only [mem_union, not_or] at out
  obtain ⟨few, irr⟩ := out
  apply no
  obtain ⟨M, hM⟩ := eventually_atTop.mp (not_frequently.mp few)
  -- the finitely many exceptional `q`
  have pos (q : ℕ) (hq : 1 ≤ q) : 0 < |q * α - round (q * α)| := by
    rw [abs_pos]
    intro z
    apply irr
    have q0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    refine ⟨(round (q * α) : ℚ) / q, ?_⟩
    push_cast
    rw [← sub_eq_zero.mp z]; field_simp
  have ex : ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ q ∈ Finset.Icc 1 (M + 2), κ < |q * α - round (q * α)| := by
    rw [Finset.eventually_all]
    intro q hq
    exact nhdsWithin_le_nhds (gt_mem_nhds (pos q (Finset.mem_Icc.mp hq).1))
  obtain ⟨κ, hκ, κ0, κ1⟩ := (ex.and (Ioo_mem_nhdsGT one_pos)).exists
  refine ⟨κ, κ0, 2, one_le_two, fun q hq p => ?_⟩
  have q1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  by_cases h : q ≤ M + 2
  · calc κ / (q : ℝ) ^ 2 ≤ κ := div_le_self κ0.le (one_le_pow₀ q1)
      _ ≤ _ := (hκ q (Finset.mem_Icc.mpr ⟨hq, h⟩)).le
      _ ≤ _ := round_le _ p
  · have := hM (q - 2) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at this
    have : 1 / (q : ℝ) ^ 2 ≤ |q * α - p| := by
      by_contra! lt; exact this ⟨I, p, lt⟩
    exact (div_le_div_of_nonneg_right κ1.le (by positivity)).trans this

lemma shift {α : ℝ} (n : ℤ) (h : Diophantine (α + n)) : Diophantine α := by
  obtain ⟨κ, h0, τ, h1, D⟩ := h
  refine ⟨κ, h0, τ, h1, fun q hq p => ?_⟩
  have := D q hq (p + q * n)
  convert this using 2
  push_cast; ring

open MeasureTheory in
/-- Step 7. Part (c): almost every real number is Diophantine. -/
lemma almostAll : volume {α | ¬ Diophantine α} = 0 := by
  have cover : {α | ¬ Diophantine α} ⊆ ⋃ n : ℤ,
      (fun x => x + (n : ℝ)) ⁻¹' (Icc (0 : ℝ) 1 ∩ {α | ¬ Diophantine α}) := by
    intro α hα
    refine mem_iUnion.mpr ⟨-⌊α⌋, ?_, fun h => hα (shift _ h)⟩
    have a := Int.floor_le α
    have b := Int.lt_floor_add_one α
    push_cast
    exact ⟨by linarith, by linarith⟩
  refine measure_mono_null cover (measure_iUnion_null fun n => ?_)
  rw [measure_preimage_add_right]; exact unitInterval

/-- ana.conformal.siegel.proof. Parts (a), (b) and (c). In (a) two linearising functions agree
near `0`. -/
theorem siegel :
    (∀ α : ℝ, Diophantine α → ∀ f : ℂ → ℂ, AnalyticAt ℂ f 0 → f 0 = 0 →
      deriv f 0 = Complex.exp (2 * Real.pi * Complex.I * α) →
      (∃ h, Linearises f (Complex.exp (2 * Real.pi * Complex.I * α)) h ∧
        ∀ k, Linearises f (Complex.exp (2 * Real.pi * Complex.I * α)) k → k =ᶠ[𝓝 0] h) ∧
      ∀ U ∈ 𝓝 (0 : ℂ), ∃ V ⊆ U, IsOpen V ∧ 0 ∈ V ∧ BijOn f V V) ∧
    MeasureTheory.volume {α | ¬ Diophantine α} = 0 := by
  refine ⟨?_, almostAll⟩
  rintro α ⟨κ, κ0, τ, τ1, D⟩ f an f0 f1
  obtain ⟨C, hC, S⟩ := linear κ0 τ1 D
  have hl : ‖rot α‖ = 1 := normRot α
  obtain ⟨h, H⟩ := exists_linearises hl hC S an f0 f1
  have div (m : ℕ) (hm : 2 ≤ m) : rot α ^ m ≠ rot α := by
    rw [← sub_ne_zero, ← norm_pos_iff]
    have : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    exact (by positivity : 0 < 4 * κ / (m : ℝ) ^ τ).trans_le (divisor κ0 D hm)
  exact ⟨⟨h, H, fun k G => unique div an f1 G H⟩, fun U hU => invariant hl H hU⟩

end Arche.Lessons.SmallDivisors.Siegel
