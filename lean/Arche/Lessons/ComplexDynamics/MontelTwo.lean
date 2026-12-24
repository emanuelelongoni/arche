import Arche.Lessons.ComplexDynamics.FatouJulia
import Arche.Lessons.Conformal.Hurwitz
import Arche.Lessons.Conformal.Picard

/-! Montel's theorem for functions that avoid two values, by the enlargement of Zalcman. -/

open Set Metric Filter Topology
open Arche.Lessons.ComplexDynamics.FatouJulia
noncomputable section
namespace Arche.Lessons.ComplexDynamics.MontelTwo

variable {f : ℕ → ℂ → ℂ} {a : ℂ} {r M : ℝ} {V : Set ℂ}

/-- The spherical derivative `|f'| / (1 + |f| ^ 2)`. -/
def sph (f : ℂ → ℂ) (z : ℂ) : ℝ := ‖deriv f z‖ / (1 + ‖f z‖^2)

lemma sph_nonneg (f : ℂ → ℂ) (z : ℂ) : 0 ≤ sph f z := by unfold sph; positivity

lemma sph_inv {f : ℂ → ℂ} {z : ℂ} (d : DifferentiableAt ℂ f z) (h : f z ≠ 0) :
    sph (fun w => (f w)⁻¹) z = sph f z := by
  have hn : ‖f z‖ ≠ 0 := norm_ne_zero_iff.mpr h
  unfold sph
  rw [deriv_fun_inv'' d h, norm_div, norm_neg, norm_pow, norm_inv]
  field_simp
  ring

/-- Uniform limits, finite or infinite, pass through `A + B * G` if `A` and `B` are bounded and
`B` is bounded away from zero. -/
lemma affine {A B : ℂ → ℂ} {G : ℕ → ℂ → ℂ} {K m : ℝ} (hA : ∀ z ∈ V, ‖A z‖ ≤ K)
    (hB : ∀ z ∈ V, ‖B z‖ ≤ K) (hm : 0 < m) (hb : ∀ z ∈ V, m ≤ ‖B z‖) :
    (∀ g, TendstoUniformlyOn G g atTop V →
      TendstoUniformlyOn (fun k z => A z + B z * G k z) (fun z => A z + B z * g z) atTop V) ∧
    (ToInfinity G V → ToInfinity (fun k z => A z + B z * G k z) V) := by
  constructor
  · intro g h
    rw [Metric.tendstoUniformlyOn_iff] at h ⊢
    intro ε hε
    filter_upwards [h (ε/(|K|+1)) (by positivity)] with k hk z hz
    have := hk z hz
    rw [dist_eq_norm] at this ⊢
    rw [show A z + B z * g z - (A z + B z * G k z) = B z * (g z - G k z) by ring, norm_mul]
    rw [lt_div_iff₀ (by positivity)] at this
    nlinarith [hB z hz, le_abs_self K, norm_nonneg (g z - G k z), norm_nonneg (B z)]
  · intro h N
    filter_upwards [h ((|N|+|K|)/m)] with k hk z hz
    have h1 := hk z hz
    rw [div_le_iff₀ hm] at h1
    have h2 := norm_sub_le (A z + B z * G k z) (A z)
    rw [add_sub_cancel_left, norm_mul] at h2
    nlinarith [hb z hz, hA z hz, le_abs_self N, le_abs_self K, norm_nonneg (G k z)]

/-! ### Step 1 -/

-- Along a segment `arctan |f|` changes at most by the bound for the spherical derivative.
lemma angle {f : ℂ → ℂ} (d : DifferentiableOn ℂ f (ball a r)) (n : ∀ z ∈ ball a r, f z ≠ 0)
    (b : ∀ z ∈ ball a r, sph f z ≤ M) (hM : r*M ≤ Real.pi/8) (h0 : 0 < M) {z : ℂ}
    (hz : z ∈ ball a r) : |Real.arctan ‖f z‖ - Real.arctan ‖f a‖| ≤ Real.pi/8 := by
  have hr : 0 < r := pos_of_mem_ball hz
  have main (w : ℂ) (hw : w ∈ ball a r) :
      ∃ D : ℂ →L[ℝ] ℝ, HasFDerivAt (fun z => Real.arctan ‖f z‖) D w ∧ ‖D‖ ≤ M := by
    have df := (d.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt.hasFDerivAt.restrictScalars ℝ
    have dn := ((contDiffAt_norm ℝ (n w hw) (n := 1)).differentiableAt one_ne_zero)
    refine ⟨_, ((dn.hasFDerivAt.comp w df).arctan), ?_⟩
    rw [norm_smul]
    have h1 := (fderiv ℝ norm (f w)).opNorm_comp_le
      ((ContinuousLinearMap.toSpanSingleton ℂ (deriv f w)).restrictScalars ℝ)
    rw [norm_fderiv_norm dn, one_mul, ContinuousLinearMap.norm_restrictScalars,
      ContinuousLinearMap.norm_toSpanSingleton] at h1
    refine le_trans ?_ (b w hw)
    unfold sph
    rw [Function.comp_apply, Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_eq_mul_div, one_mul]
    gcongr
  choose! D hD hb using main
  have := (convex_ball a r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun w hw => (hD w hw).hasFDerivWithinAt) hb (mem_ball_self hr) hz
  rw [Real.norm_eq_abs] at this
  rw [mem_ball, dist_eq_norm] at hz
  nlinarith

lemma le_tan {x y : ℝ} (h : Real.arctan x ≤ y) (hy : y < Real.pi/2) : x ≤ Real.tan y := by
  rw [← Real.tan_arctan x]
  exact Real.strictMonoOn_tan.monotoneOn (Real.arctan_mem_Ioo x)
    ⟨(Real.neg_pi_div_two_lt_arctan x).trans_le h, hy⟩ h

lemma tan_le {x y : ℝ} (h : y ≤ Real.arctan x) (hy : -(Real.pi/2) < y) : Real.tan y ≤ x := by
  rw [← Real.tan_arctan x]
  exact Real.strictMonoOn_tan.monotoneOn ⟨hy, h.trans_lt (Real.arctan_lt_pi_div_two x)⟩
    (Real.arctan_mem_Ioo x) h

-- The reciprocals of a sequence that converges to `g`, without zeros on a compact set.
lemma reciprocal {G : ℕ → ℂ → ℂ} {g : ℂ → ℂ} (hV : IsCompact V) (c : ContinuousOn g V)
    (n : ∀ z ∈ V, g z ≠ 0) (h : TendstoUniformlyOn G g atTop V) :
    TendstoUniformlyOn (fun k z => (G k z)⁻¹) (fun z => (g z)⁻¹) atTop V := by
  obtain ⟨m, hm, hb⟩ : ∃ m > 0, ∀ z ∈ V, m ≤ ‖g z‖ := by
    rcases V.eq_empty_or_nonempty with rfl | ne
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨x, hx, hm⟩ := hV.exists_isMinOn ne c.norm
      exact ⟨‖g x‖, norm_pos_iff.mpr (n x hx), fun z hz => hm hz⟩
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  filter_upwards [h (min (m/2) (ε*(m*(m/2)))) (by positivity)] with k hk z hz
  have h1 := hk z hz
  rw [dist_eq_norm] at h1 ⊢
  have h2 := h1.trans_le (min_le_left _ _)
  have h3 := h1.trans_le (min_le_right _ _)
  have h4 : m/2 < ‖G k z‖ := by linarith [hb z hz, norm_sub_norm_le (g z) (G k z)]
  have nz : G k z ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [inv_sub_inv (n z hz) nz, norm_div, norm_mul, norm_sub_rev, div_lt_iff₀ (by
    have := norm_pos_iff.mpr (n z hz); have := norm_pos_iff.mpr nz; positivity)]
  refine h3.trans_le ?_
  gcongr
  exact hb z hz

/-- Step 1: a small bound for the spherical derivative gives convergent subsequences. -/
lemma small (hr : 0 < r) (h0 : 0 < M) (hM : r*M ≤ Real.pi/8)
    (d : ∀ n, DifferentiableOn ℂ (f n) (ball a r)) (n : ∀ k, ∀ z ∈ ball a r, f k z ≠ 0)
    (b : ∀ k, ∀ z ∈ ball a r, sph (f k) z ≤ M) : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ((∃ g, DifferentiableOn ℂ g (ball a r) ∧ ∀ c s, closedBall c s ⊆ ball a r →
          TendstoUniformlyOn (fun k => f (ψ k)) g atTop (closedBall c s)) ∨
        ∀ c s, closedBall c s ⊆ ball a r → ToInfinity (fun k => f (ψ k)) (closedBall c s)) := by
  have an (k : ℕ) (z : ℂ) (hz : z ∈ ball a r) := abs_le.mp (angle (d k) (n k) (b k) hM h0 hz)
  have hp := Real.pi_pos
  by_cases low : ∃ᶠ k in atTop, Real.arctan ‖f k a‖ ≤ Real.pi/4
  · obtain ⟨φ, hφ, hl⟩ := extraction_of_frequently_atTop low
    obtain ⟨ψ, g, hψ, dg, hg⟩ := Conformal.Montel.montel (f := fun k => f (φ k)) isOpen_ball
      (fun k => d _) (fun c s _ hc => ⟨Real.tan (3*Real.pi/8), fun k z hz =>
        le_tan (by linarith [hl k, (an (φ k) z (hc hz)).2]) (by linarith)⟩)
    exact ⟨φ ∘ ψ, hφ.comp hψ, .inl ⟨g, dg, hg⟩⟩
  · have high : ∃ᶠ k in atTop, Real.pi/4 < Real.arctan ‖f k a‖ := by
      rw [not_frequently] at low
      exact (low.mono fun k h => not_le.mp h).frequently
    obtain ⟨φ, hφ, hl⟩ := extraction_of_frequently_atTop high
    have tp : 0 < Real.tan (Real.pi/8) := Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith)
      (by linarith)
    have di (k : ℕ) : DifferentiableOn ℂ (fun z => (f (φ k) z)⁻¹) (ball a r) :=
      (d _).fun_inv (n _)
    obtain ⟨ψ, g, hψ, dg, hg⟩ := Conformal.Montel.montel (f := fun k z => (f (φ k) z)⁻¹)
      isOpen_ball di (fun c s _ hc => ⟨(Real.tan (Real.pi/8))⁻¹, fun k z hz => by
        rw [norm_inv]
        exact inv_anti₀ tp (tan_le (by linarith [hl k, (an (φ k) z (hc hz)).1]) (by linarith))⟩)
    refine ⟨φ ∘ ψ, hφ.comp hψ, ?_⟩
    by_cases zero : EqOn g 0 (ball a r)
    · refine .inr fun c s hc N => ?_
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hg c s hc) (|N|+1)⁻¹ (by positivity)]
        with k hk z hz
      have h1 := hk z hz
      have nz := norm_pos_iff.mpr (n (φ (ψ k)) z (hc hz))
      rw [zero (hc hz), Pi.zero_apply, dist_zero_left] at h1
      change ‖(f (φ (ψ k)) z)⁻¹‖ < _ at h1
      rw [norm_inv, inv_lt_inv₀ nz (by positivity)] at h1
      change N ≤ ‖f (φ (ψ k)) z‖
      linarith [le_abs_self N]
    · have loc : TendstoLocallyUniformlyOn ((fun k z => (f (φ k) z)⁻¹) ∘ ψ) g atTop (ball a r) := by
        intro u hu x hx
        obtain ⟨s, hs, sub⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds hx)
        exact ⟨_, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x hs), hg x s sub u hu⟩
      have nz : ∀ z ∈ ball a r, g z ≠ 0 := by
        intro z hz e
        obtain ⟨k, w, hw, -, hk⟩ := (Conformal.Hurwitz.near isOpen_ball
          ((convex_ball a r).isConnected ⟨a, mem_ball_self hr⟩) (fun k => di (ψ k)) loc zero hz e
          one_pos).exists
        exact inv_ne_zero (n _ w hw) hk
      refine .inl ⟨fun z => (g z)⁻¹, dg.fun_inv nz, fun c s hc => ?_⟩
      have := reciprocal (isCompact_closedBall c s) (dg.continuousOn.mono hc)
        (fun z hz => nz z (hc hz)) (hg c s hc)
      simpa only [Function.comp_apply, inv_inv] using this

/-! ### Step 3 -/

lemma sph_scale (g : ℂ → ℂ) (w : ℂ) {ρ : ℝ} (hρ : 0 < ρ) (ζ : ℂ) :
    sph (fun ζ => g (w + ρ*ζ)) ζ = ρ * sph g (w + ρ*ζ) := by
  unfold sph
  have e : deriv (fun ζ => g (w + ρ*ζ)) ζ = ρ * deriv g (w + ρ*ζ) := by
    have := deriv_comp_mul_left (ρ:ℂ) (fun x => g (w + x)) ζ
    rw [deriv_comp_const_add] at this
    exact this
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, mul_div_assoc]

/-- Step 3: the enlargement of one function around a point `w` where `(r - |z - a|) g^#(z)` is
largest. -/
lemma enlarge {g : ℂ → ℂ} {U : Set ℂ} (o : IsOpen U) (d : DifferentiableOn ℂ g U)
    (hs : closedBall a r ⊆ U) {z : ℂ} (hz : z ∈ ball a r) (hp : 0 < sph g z) :
    ∃ (w : ℂ) (ρ M : ℝ), w ∈ ball a r ∧ 0 < ρ ∧ (r - dist z a) * sph g z ≤ M ∧ 0 < M ∧
      (∀ ζ : ℂ, ‖ζ‖ < M → w + ρ*ζ ∈ ball a r) ∧ sph (fun ζ => g (w + ρ*ζ)) 0 = 1 ∧
      ∀ ζ : ℂ, ‖ζ‖ < M → sph (fun ζ => g (w + ρ*ζ)) ζ ≤ 1/(1-‖ζ‖/M) := by
  have cont : ContinuousOn (fun z => (r - dist z a) * sph g z) (closedBall a r) := by
    have c1 := (d.deriv o).continuousOn.mono hs
    have c2 := d.continuousOn.mono hs
    unfold sph
    exact (by fun_prop : ContinuousOn (fun z => r - dist z a) _).mul
      (c1.norm.div (continuousOn_const.add (c2.norm.pow 2)) fun z _ =>
        (by positivity : (0:ℝ) < 1 + ‖g z‖^2).ne')
  obtain ⟨w, hw, mx⟩ := (isCompact_closedBall a r).exists_isMaxOn ⟨z, ball_subset_closedBall hz⟩ cont
  let M := (r - dist w a) * sph g w
  have le (x : ℂ) (hx : x ∈ closedBall a r) : (r - dist x a) * sph g x ≤ M := mx hx
  have hM : 0 < M := (mul_pos (sub_pos.mpr hz) hp).trans_le (le z (ball_subset_closedBall hz))
  have hw' : 0 ≤ r - dist w a := sub_nonneg.mpr hw
  have sp : 0 < sph g w := pos_of_mul_pos_right hM hw'
  have dp : 0 < r - dist w a := pos_of_mul_pos_left hM sp.le
  have eq : (sph g w)⁻¹ * M = r - dist w a := by simp only [M]; field_simp
  have ρp : 0 < (sph g w)⁻¹ := inv_pos.mpr sp
  have far (ζ : ℂ) : dist (w + ((sph g w)⁻¹:ℝ)*ζ) a ≤ dist w a + (sph g w)⁻¹*‖ζ‖ := by
    have := norm_add_le (w-a) (((sph g w)⁻¹:ℝ)*ζ)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ρp] at this
    rw [dist_eq_norm, dist_eq_norm]
    convert this using 2
    ring
  have inside (ζ : ℂ) (h : ‖ζ‖ < M) : w + ((sph g w)⁻¹:ℝ)*ζ ∈ ball a r := by
    rw [mem_ball]
    nlinarith [far ζ, mul_lt_mul_of_pos_left h ρp]
  refine ⟨w, (sph g w)⁻¹, M, by rw [mem_ball]; linarith, ρp, le z (ball_subset_closedBall hz), hM,
    inside, ?_, fun ζ h => ?_⟩
  · rw [sph_scale g w ρp, mul_zero, add_zero, inv_mul_cancel₀ sp.ne']
  · rw [sph_scale g w ρp]
    have h1 := le _ (ball_subset_closedBall (inside ζ h))
    have h2 := far ζ
    have h3 : 0 < 1 - ‖ζ‖/M := by rw [sub_pos, div_lt_one hM]; exact h
    rw [le_div_iff₀ h3]
    have h4 : (sph g w)⁻¹*‖ζ‖ = (r - dist w a) * (‖ζ‖/M) := by rw [← eq]; field_simp
    set y := w + ((sph g w)⁻¹:ℝ)*ζ
    have h5 : (r - dist w a)*(1-‖ζ‖/M) * sph g y ≤ M :=
      (mul_le_mul_of_nonneg_right (by linarith) (sph_nonneg g y)).trans h1
    have h6 := mul_le_mul_of_nonneg_left h5 (inv_pos.mpr dp).le
    rw [show (r - dist w a)⁻¹ * M = sph g w by simp only [M]; field_simp] at h6
    have h7 := mul_le_mul_of_nonneg_left h6 ρp.le
    rw [inv_mul_cancel₀ sp.ne'] at h7
    calc _ = _ := by field_simp
      _ ≤ 1 := h7

/-! ### Step 4 -/

lemma diagonal (p : ℕ → (ℕ → ℕ) → Prop)
    (st : ∀ n φ φ', p n φ → (∀ᶠ k in atTop, ∃ j ≥ k, φ' k = φ j) → p n φ')
    (h : ∀ n φ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ p n (φ ∘ ψ)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, p n φ := by
  choose! pick sm hp using h
  let row : ℕ → ℕ → ℕ := fun n => Nat.rec id (fun n q => q ∘ pick n q) n
  have rs (n : ℕ) : StrictMono (row n) := by
    induction n with
    | zero => exact strictMono_id
    | succ n h => exact h.comp (sm n _ h)
  have tail (n m : ℕ) (hn : n ≤ m) (k : ℕ) : ∃ j ≥ k, row m k = row n j := by
    induction hn generalizing k with
    | refl => exact ⟨k, le_rfl, rfl⟩
    | @step m _ h =>
      obtain ⟨j, hj, e⟩ := h (pick m (row m) k)
      exact ⟨j, ((sm m _ (rs m)).id_le k).trans hj, e⟩
  refine ⟨fun k => row k k, strictMono_nat_of_lt_succ fun k => ?_, fun n => ?_⟩
  · obtain ⟨j, hj, e⟩ := tail k (k+1) k.le_succ (k+1)
    rw [e]
    exact rs k hj
  · refine st n _ _ (hp n _ (rs n)) ?_
    filter_upwards [eventually_ge_atTop (n+1)] with k hk
    exact tail (n+1) k hk k

variable {h : ℕ → ℂ → ℂ} {L : ℕ → ℝ}

/-- Countably many discs of the radius `π / 32` cover the plane; one subsequence converges on each. -/
lemma cover (hL : Tendsto L atTop atTop) (d : ∀ k, DifferentiableOn ℂ (h k) (ball 0 (L k)))
    (n : ∀ k, ∀ z ∈ ball 0 (L k), h k z ≠ 0)
    (b : ∀ k, ∀ ζ : ℂ, ‖ζ‖ < L k → sph (h k) ζ ≤ 1/(1-‖ζ‖/L k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ z, ∃ t > 0,
      (∃ g, TendstoUniformlyOn (fun k => h (φ k)) g atTop (ball z t)) ∨
        ToInfinity (fun k => h (φ k)) (ball z t) := by
  have hp := Real.pi_pos
  let c := TopologicalSpace.denseSeq ℂ
  obtain ⟨φ, hφ, H⟩ := diagonal (fun j φ =>
      (∃ g, TendstoUniformlyOn (fun k => h (φ k)) g atTop (closedBall (c j) (Real.pi/32))) ∨
        ToInfinity (fun k => h (φ k)) (closedBall (c j) (Real.pi/32))) (by
    rintro j φ φ' (⟨g, hg⟩ | hi) hs
    · refine .inl ⟨g, Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_⟩
      obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hg ε hε)
      filter_upwards [hs, eventually_ge_atTop N] with k ⟨i, hi, e⟩ hk
      rw [e]
      exact hN i (hk.trans hi)
    · refine .inr fun M => ?_
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hi M)
      filter_upwards [hs, eventually_ge_atTop N] with k ⟨i, hi, e⟩ hk
      rw [e]
      exact hN i (hk.trans hi)) (by
    intro j φ hφ
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((hL.comp hφ.tendsto_atTop).eventually_ge_atTop (2*(‖c j‖+Real.pi/16)))
    have near (k : ℕ) (z : ℂ) (hz : z ∈ ball (c j) (Real.pi/16)) :
        2*‖z‖ < L (φ (k+N)) := by
      have h1 := hN (k+N) (by omega)
      rw [mem_ball, dist_eq_norm] at hz
      have h2 := norm_sub_norm_le z (c j)
      simp only [Function.comp_apply] at h1
      linarith
    have sub (k : ℕ) : ball (c j) (Real.pi/16) ⊆ ball 0 (L (φ (k+N))) := fun z hz => by
      rw [mem_ball_zero_iff]; linarith [near k z hz, norm_nonneg z]
    obtain ⟨ψ, hψ, H⟩ := small (f := fun k => h (φ (k+N))) (a := c j) (r := Real.pi/16) (M := 2)
      (by positivity) two_pos (by linarith) (fun k => (d _).mono (sub k))
      (fun k z hz => n _ z (sub k hz)) (fun k z hz => by
        have h1 := near k z hz
        have h0 : 0 < L (φ (k+N)) := by linarith [norm_nonneg z]
        refine (b _ z (by linarith [norm_nonneg z])).trans ?_
        have : ‖z‖/L (φ (k+N)) ≤ 1/2 := by rw [div_le_iff₀ h0]; linarith
        rw [div_le_iff₀ (by linarith)]
        linarith)
    have cs : closedBall (c j) (Real.pi/32) ⊆ ball (c j) (Real.pi/16) :=
      closedBall_subset_ball (by linarith)
    refine ⟨fun k => ψ k + N, fun x y hxy => Nat.add_lt_add_right (hψ hxy) N, ?_⟩
    rcases H with ⟨g, -, hg⟩ | hi
    · exact .inl ⟨g, hg _ _ cs⟩
    · exact .inr (hi _ _ cs))
  refine ⟨φ, hφ, fun z => ?_⟩
  obtain ⟨j, hj⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt z
    (show 0 < Real.pi/32 by positivity)
  have sub : ball z (Real.pi/32 - dist z (c j)) ⊆ closedBall (c j) (Real.pi/32) := fun w hw => by
    rw [mem_ball] at hw
    rw [mem_closedBall]
    linarith [dist_triangle w z (c j)]
  refine ⟨_, sub_pos.mpr hj, ?_⟩
  rcases H j with ⟨g, hg⟩ | hi
  · exact .inl ⟨g, hg.mono sub⟩
  · exact .inr fun M => (hi M).mono fun k hk z hz => hk z (sub hz)

lemma ToInfinity.not_tendsto {z l : ℂ} {V : Set ℂ} (hi : ToInfinity h V) (hz : z ∈ V) :
    ¬ Tendsto (fun k => h k z) atTop (𝓝 l) := by
  intro t
  obtain ⟨k, h1, h2⟩ := ((hi (‖l‖+1)).and (t.norm.eventually_lt_const (lt_add_one _))).exists
  linarith [h1 z hz]

-- The kind of the limit is the same everywhere because the plane is connected.
lemma one_kind (alt : ∀ z, ∃ t > 0, (∃ g, TendstoUniformlyOn h g atTop (ball z t)) ∨
      ToInfinity h (ball z t)) :
    (∀ z, ∃ t > 0, ToInfinity h (ball z t)) ∨
      ∀ z, ∃ t > 0, ∃ g, TendstoUniformlyOn h g atTop (ball z t) := by
  let A := {z | ∃ t > 0, ∃ g, TendstoUniformlyOn h g atTop (ball z t)}
  have oA : IsOpen A := by
    refine Metric.isOpen_iff.mpr ?_
    rintro z ⟨t, ht, g, hg⟩
    exact ⟨t, ht, fun w hw => ⟨t - dist w z, sub_pos.mpr hw, g,
      hg.mono (ball_subset_ball' (by linarith))⟩⟩
  have oB : IsOpen Aᶜ := by
    refine Metric.isOpen_iff.mpr fun z hz => ?_
    obtain ⟨t, ht, hg | hi⟩ := alt z
    · exact (hz ⟨t, ht, hg⟩).elim
    · refine ⟨t, ht, fun w hw => ?_⟩
      rintro ⟨s, hs, g, hg⟩
      exact ToInfinity.not_tendsto hi hw (hg.tendsto_at (mem_ball_self hs))
  rcases isClopen_iff.mp ⟨⟨oB⟩, oA⟩ with e | e
  · refine .inl fun z => ?_
    obtain ⟨t, ht, hg | hi⟩ := alt z
    · exact ((Set.ext_iff.mp e z).mp ⟨t, ht, hg⟩).elim
    · exact ⟨t, ht, hi⟩
  · exact .inr fun z => (Set.ext_iff.mp e z).mpr trivial

lemma inside (hL : Tendsto L atTop atTop) (R : ℝ) : ∀ᶠ k in atTop, ball (0:ℂ) R ⊆ ball 0 (L k) :=
  (hL.eventually_ge_atTop R).mono fun _ hk => ball_subset_ball hk

-- If all limits were infinite, the derivatives of `1 / h k` at `0` would tend to `0`.
lemma not_infinite (hL : Tendsto L atTop atTop)
    (d : ∀ k, DifferentiableOn ℂ (h k) (ball 0 (L k))) (n : ∀ k, ∀ z ∈ ball 0 (L k), h k z ≠ 0)
    (one : ∀ k, sph (h k) 0 = 1) {t : ℝ} (ht : 0 < t) : ¬ ToInfinity h (ball 0 t) := by
  intro hi
  have u : TendstoUniformlyOn (fun k z => (h k z)⁻¹) (fun _ => 0) atTop (ball 0 t) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hi (ε⁻¹+1)] with k hk z hz
    have := hk z hz
    rw [dist_zero_left, norm_inv]
    exact inv_lt_of_inv_lt₀ hε (by linarith)
  have l := (u.tendstoLocallyUniformlyOn.deriv ((inside hL t).mono fun k hk =>
    ((d k).mono hk).fun_inv fun z hz => n k z (hk hz)) isOpen_ball).tendsto_at (mem_ball_self ht)
  obtain ⟨k, h1, h2⟩ := ((l.norm.eventually_lt_const (u := 1) (by
    rw [show deriv (fun _ : ℂ => (0:ℂ)) 0 = 0 from deriv_const _ _, norm_zero]; exact one_pos)).and (inside hL t)).exists
  have h0 := h2 (mem_ball_self ht)
  have e := sph_inv ((d k).differentiableAt (isOpen_ball.mem_nhds h0)) (n k 0 h0)
  rw [one k, sph, div_eq_one_iff_eq (by positivity)] at e
  change ‖deriv (fun w => (h k w)⁻¹) 0‖ < 1 at h1
  nlinarith [sq_nonneg ‖(h k 0)⁻¹‖]

/-- Step 4: functions on growing discs without the values `0` and `1`, with the spherical derivative
`1` at the origin and controlled elsewhere, do not exist. -/
lemma impossible (hL : Tendsto L atTop atTop)
    (d : ∀ k, DifferentiableOn ℂ (h k) (ball 0 (L k))) (n : ∀ k, ∀ z ∈ ball 0 (L k), h k z ≠ 0)
    (n1 : ∀ k, ∀ z ∈ ball 0 (L k), h k z ≠ 1) (one : ∀ k, sph (h k) 0 = 1)
    (b : ∀ k, ∀ ζ : ℂ, ‖ζ‖ < L k → sph (h k) ζ ≤ 1/(1-‖ζ‖/L k)) : False := by
  obtain ⟨φ, hφ, alt⟩ := cover hL d n b
  have hL' := hL.comp hφ.tendsto_atTop
  rcases one_kind alt with hi | hf
  · obtain ⟨t, ht, hi⟩ := hi 0
    exact not_infinite hL' (fun k => d (φ k)) (fun k => n (φ k)) (fun k => one (φ k)) ht hi
  choose t ht g hg using hf
  let H := fun z => g z z
  have eq (z w : ℂ) (hw : w ∈ ball z (t z)) : g z w = H w :=
    tendsto_nhds_unique ((hg z).tendsto_at hw) ((hg w).tendsto_at (mem_ball_self (ht w)))
  have loc (R : ℝ) : TendstoLocallyUniformlyOn (fun k => h (φ k)) H atTop (ball 0 R) := by
    intro u hu x _
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (ht x)), ?_⟩
    filter_upwards [hg x u hu] with k hk y hy
    rw [← eq x y hy]
    exact hk y hy
  have ev (R : ℝ) : ∀ᶠ k in atTop, DifferentiableOn ℂ (h (φ k)) (ball 0 R) :=
    (inside hL' R).mono fun k hk => (d (φ k)).mono hk
  have dH : Differentiable ℂ H := fun z =>
    ((loc (‖z‖+1)).differentiableOn (ev _) isOpen_ball).differentiableAt
      (isOpen_ball.mem_nhds (by simp))
  -- The derivatives converge too.
  have nc : deriv H 0 ≠ 0 := by
    intro e
    have t1 := ((loc 1).deriv (ev 1) isOpen_ball).tendsto_at (mem_ball_self one_pos)
    have t2 := (loc 1).tendsto_at (mem_ball_self one_pos)
    have t3 : Tendsto (fun k => sph (h (φ k)) 0) atTop (𝓝 (sph H 0)) :=
      t1.norm.div ((t2.norm.pow 2).const_add 1) (by positivity)
    simp only [one] at t3
    have := tendsto_nhds_unique t3 tendsto_const_nhds
    simp [sph, e] at this
  -- By Hurwitz the limit omits the values that the `h k` omit.
  have avoid (c : ℂ) (hc : ∀ k, ∀ z ∈ ball 0 (L k), h k z ≠ c) (z : ℂ) : H z ≠ c := by
    intro e
    obtain ⟨N, hN⟩ := eventually_atTop.mp (inside hL' (‖z‖+1))
    have hz : z ∈ ball (0:ℂ) (‖z‖+1) := by simp
    have hd (k : ℕ) := (d (φ (k+N))).mono (hN (k+N) (by omega))
    have lc : TendstoLocallyUniformlyOn (fun k z => h (φ (k+N)) z - c) (fun z => H z - c) atTop
        (ball 0 (‖z‖+1)) := by
      rw [Metric.tendstoLocallyUniformlyOn_iff]
      intro ε hε x hx
      obtain ⟨s, hs, hk⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp (loc (‖z‖+1)) ε hε x hx
      exact ⟨s, hs, ((tendsto_add_atTop_nat N).eventually hk).mono fun k hk y hy => by
        rw [dist_sub_right]; exact hk y hy⟩
    obtain ⟨k, w, hw, -, hk⟩ := (Conformal.Hurwitz.near isOpen_ball
      ((convex_ball 0 _).isConnected ⟨z, hz⟩) (fun k => (hd k).sub_const c) lc (fun zero => nc (by
        have : H =ᶠ[𝓝 0] fun _ => c := by
          filter_upwards [ball_mem_nhds (0:ℂ) (show 0 < ‖z‖+1 by positivity)] with y hy
          exact sub_eq_zero.mp (zero hy)
        rw [this.deriv_eq, deriv_const])) hz (sub_eq_zero.mpr e) one_pos).exists
    exact hc _ w (hN (k+N) (by omega) hw) (sub_eq_zero.mp hk)
  have const := Conformal.Picard.picard dH zero_ne_one (avoid 0 n) (avoid 1 n1)
  exact nc (by rw [show H = fun _ => H 0 from funext const, deriv_const])

/-! ### Step 2 and the theorem -/

/-- Normality at `a` with limit functions that are holomorphic on a neighbourhood of the disc. -/
def HolNormalAt (F : ℕ → ℂ → ℂ) (U : Set ℂ) (a : ℂ) : Prop :=
  ∃ r > 0, closedBall a r ⊆ U ∧ ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
    ((∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall a r) ∧
        TendstoUniformlyOn (fun k => F (φ (ψ k))) g atTop (closedBall a r)) ∨
      ToInfinity (fun k => F (φ (ψ k))) (closedBall a r))

lemma HolNormalAt.normal {F : ℕ → ℂ → ℂ} {U : Set ℂ} (H : HolNormalAt F U a) : NormalAt F U a := by
  obtain ⟨r, hr, hs, H⟩ := H
  refine ⟨r, hr, hs, fun φ hφ => ?_⟩
  obtain ⟨ψ, hψ, ⟨g, -, hg⟩ | hi⟩ := H φ hφ
  exacts [⟨ψ, hψ, .inl ⟨g, hg⟩⟩, ⟨ψ, hψ, .inr hi⟩]

variable {F : ℕ → ℂ → ℂ} {U : Set ℂ}

lemma zero_one (o : IsOpen U) (d : ∀ n, DifferentiableOn ℂ (F n) U)
    (n0 : ∀ n, ∀ z ∈ U, F n z ≠ 0) (n1 : ∀ n, ∀ z ∈ U, F n z ≠ 1) (ha : a ∈ U) :
    HolNormalAt F U a := by
  obtain ⟨r, hr, hs⟩ := nhds_basis_closedBall.mem_iff.mp (o.mem_nhds ha)
  by_contra bad
  -- Step 2: points `z k → a` with large spherical derivatives.
  have large (k : ℕ) : ∃ n, ∃ z, dist z a < r/2/(k+1) ∧ (k+1:ℝ) < sph (F n) z := by
    by_contra! H
    have hp := Real.pi_pos
    have kp : (0:ℝ) < k+1 := by positivity
    let s := min (r/2/(k+1)) (Real.pi/8/(k+1))
    have sp : 0 < s := by positivity
    have sr : s < r := calc
      s ≤ r/2/(k+1) := min_le_left _ _
      _ ≤ r/2 := div_le_self (by positivity) (by linarith [(k.cast_nonneg : (0:ℝ) ≤ k)])
      _ < r := by linarith
    have sU : ball a s ⊆ U := (ball_subset_closedBall.trans (closedBall_subset_closedBall sr.le)).trans hs
    have cb : closedBall a (s/2) ⊆ ball a s := closedBall_subset_ball (by linarith)
    refine bad ⟨s/2, by positivity, cb.trans sU, fun φ _ => ?_⟩
    obtain ⟨ψ, hψ, ⟨g, dg, hg⟩ | hi⟩ := small (f := fun n => F (φ n)) sp kp
      ((le_div_iff₀ kp).mp (min_le_right _ _)) (fun n => (d _).mono sU)
      (fun n z hz => n0 _ z (sU hz))
      (fun n z hz => H _ z ((mem_ball.mp hz).trans_le (min_le_left _ _)))
    · exact ⟨ψ, hψ, .inl ⟨g, (dg.analyticOnNhd isOpen_ball).mono cb, hg _ _ cb⟩⟩
    · exact ⟨ψ, hψ, .inr (hi _ _ cb)⟩
  choose m z hz big using large
  have close (k : ℕ) : dist (z k) a < r/2 := (hz k).trans_le
    (div_le_self (by positivity) (by linarith [(k.cast_nonneg : (0:ℝ) ≤ k)]))
  choose w ρ L hw hρ hL Lp ins one b using fun k => enlarge o (d (m k)) hs
    (mem_ball.mpr ((close k).trans (half_lt_self hr))) ((by positivity : (0:ℝ) < k+1).trans (big k))
  have sub (k : ℕ) (ζ : ℂ) (h : ζ ∈ ball 0 (L k)) : w k + ρ k*ζ ∈ U :=
    hs (ball_subset_closedBall (ins k ζ (mem_ball_zero_iff.mp h)))
  refine impossible (h := fun k ζ => F (m k) (w k + ρ k*ζ)) (L := L) ?_ (fun k => ?_)
    (fun k ζ h => n0 _ _ (sub k ζ h)) (fun k ζ h => n1 _ _ (sub k ζ h)) one b
  · refine tendsto_atTop_mono (fun k => ?_)
      (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hr))
    refine le_trans ?_ (hL k)
    have := close k
    have := big k
    nlinarith
  · exact (d (m k)).comp (by fun_prop) (fun ζ h => sub k ζ h)

/-- ana.complex-dynamics.montel-two.proof. Holomorphic functions on an open set that avoid two
values are normal at every point, with limit functions that are holomorphic on a neighbourhood
of the disc: Zalcman's enlargement leads to an entire function, and Picard's theorem excludes it. -/
theorem montel_two (o : IsOpen U) {α β : ℂ} (ab : α ≠ β) (d : ∀ n, DifferentiableOn ℂ (F n) U)
    (nα : ∀ n, ∀ z ∈ U, F n z ≠ α) (nβ : ∀ n, ∀ z ∈ U, F n z ≠ β) :
    ∀ a ∈ U, NormalAt F U a ∧ HolNormalAt F U a := by
  intro a ha
  suffices H : HolNormalAt F U a from ⟨H.normal, H⟩
  have ne := sub_ne_zero.mpr ab.symm
  obtain ⟨r, hr, hs, H⟩ := zero_one (F := fun n z => (F n z - α)/(β-α)) o
    (fun n => ((d n).sub_const α).div_const _)
    (fun n z hz => div_ne_zero (sub_ne_zero.mpr (nα n z hz)) ne)
    (fun n z hz e => nβ n z hz (sub_left_inj.mp ((div_eq_one_iff_eq ne).mp e))) ha
  refine ⟨r, hr, hs, fun φ hφ => ?_⟩
  have back (n : ℕ) (z : ℂ) : α + (β-α)*((F n z - α)/(β-α)) = F n z := by field_simp; ring
  obtain ⟨ψ, hψ, H⟩ := H φ hφ
  have T := affine (V := closedBall a r) (A := fun _ => α) (B := fun _ => β-α)
    (G := fun k z => (F (φ (ψ k)) z - α)/(β-α)) (K := max ‖α‖ ‖β-α‖) (m := ‖β-α‖)
    (fun _ _ => le_max_left _ _) (fun _ _ => le_max_right _ _) (norm_pos_iff.mpr ne)
    (fun _ _ => le_rfl)
  simp only [back] at T
  refine ⟨ψ, hψ, H.imp ?_ T.2⟩
  rintro ⟨g, an, hg⟩
  exact ⟨_, fun z hz => analyticAt_const.add (analyticAt_const.mul (an z hz)), T.1 g hg⟩

end Arche.Lessons.ComplexDynamics.MontelTwo
