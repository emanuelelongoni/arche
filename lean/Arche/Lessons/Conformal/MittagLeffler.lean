import Mathlib

open Complex Filter Metric Topology Polynomial
namespace Arche.Lessons.Conformal.MittagLeffler

private theorem truncate {u : ℂ → ℂ} {r ε : ℝ} (hr : 0 < r) (he : 0 < ε)
    (hu : DifferentiableOn ℂ u (ball 0 r)) :
    ∃ q : Polynomial ℂ, ∀ z : ℂ, ‖z‖ ≤ r/2 → ‖u z - q.eval z‖ ≤ ε := by
  let c := fun n : ℕ => (n.factorial : ℂ)⁻¹ * iteratedDeriv n u 0
  let t := fun n (z : ℂ) => c n * z^n
  have series (z : ℂ) (hz : ‖z‖ ≤ r/2) : HasSum (fun n => t n z) (u z) := by
    have mem : z ∈ ball (0 : ℂ) r := by simpa using (show ‖z‖ < r by linarith)
    convert hasSum_taylorSeries_on_ball hu mem using 1
    ext n
    simp [t,c,smul_eq_mul]; ring
  have major := (series ↑(r/2) (by simp [abs_of_pos hr])).summable.norm
  have bound (n : ℕ) (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) (r/2)) :
      ‖t n z‖ ≤ ‖t n ↑(r/2)‖ := by
    simp only [t,norm_mul,norm_pow]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply pow_le_pow_left₀ (norm_nonneg _)
    simpa [abs_of_pos hr] using hz
  obtain ⟨s,hs⟩ := (Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_tsum (f := t) major bound) ε he).exists
  refine ⟨∑ n ∈ s, C (c n) * X^n, fun z hz => ?_⟩
  have h := hs z (by simpa using hz)
  rw [(series z hz).tsum_eq, dist_eq_norm] at h
  simpa [Polynomial.eval_finsetSum,t] using h.le

noncomputable def part (p : Polynomial ℂ) (a z : ℂ) := p.eval (z-a)⁻¹

private theorem regular (p : Polynomial ℂ) {a z : ℂ} (h : z ≠ a) :
    DifferentiableAt ℂ (part p a) z :=
  p.differentiableAt.comp z ((differentiableAt_id.sub_const a).inv (sub_ne_zero.mpr h))

/-- ana.conformal.mittag-leffler.proof. At each pole, totalized inversion
chooses the extension value of the regular difference. -/
theorem prescribed (a : ℕ → ℂ) (ha : Function.Injective a)
    (escape : Tendsto (fun n => ‖a n‖) atTop atTop)
    (p : ℕ → Polynomial ℂ) (_hp : ∀ n, (p n).coeff 0 = 0) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Set.range a)ᶜ ∧
      ∀ n, ∀ᶠ z in 𝓝 (a n), DifferentiableAt ℂ
        (fun w => f w - part (p n) (a n) w) z := by
  let u := fun n => part (p n) (a n)
  have approx (n : ℕ) : ∃ q : Polynomial ℂ, (a n = 0 → q = 0) ∧
      (a n ≠ 0 → ∀ z : ℂ, ‖z‖ ≤ ‖a n‖/2 → ‖u n z - q.eval z‖ ≤ (1/2:ℝ)^n) := by
    by_cases h : a n = 0
    · exact ⟨0,fun _ => rfl,fun hn => (hn h).elim⟩
    have d : DifferentiableOn ℂ (u n) (ball 0 ‖a n‖) := by
      intro z hz
      exact (regular _ (by rintro rfl; simp at hz : z ≠ a n)).differentiableWithinAt
    obtain ⟨q,hq⟩ := truncate (norm_pos_iff.mpr h) (by positivity : 0 < (1/2:ℝ)^n) d
    exact ⟨q,fun e => (h e).elim,fun _ => hq⟩
  choose q hq using approx
  let v := fun n (z : ℂ) => u n z - (q n).eval z
  let f := fun z => ∑' n, v n z
  have split (x : ℂ) (m : ℕ) : ∃ N > m, ∃ g : ℂ → ℂ,
      DifferentiableAt ℂ g x ∧ f =ᶠ[𝓝 x] fun z => (∑ i ∈ Finset.range N, v i z) + g z := by
    let R := ‖x‖ + 1
    obtain ⟨N,hN⟩ := eventually_atTop.1
      ((escape.eventually (eventually_gt_atTop (2*R))).and (eventually_gt_atTop m))
    have far (i : ℕ) (z : ℂ) (hz : z ∈ ball (0 : ℂ) R) : ‖z‖ < ‖a (i+N)‖/2 := by
      simp only [mem_ball,dist_zero_right] at hz
      linarith [(hN (i+N) (by omega)).1]
    have b (i : ℕ) (z : ℂ) (hz : z ∈ ball (0 : ℂ) R) :
        ‖v (i+N) z‖ ≤ (1/2:ℝ)^(i+N) :=
      (hq _).2 (norm_pos_iff.mp (by linarith [far i z hz,norm_nonneg z])) z (far i z hz).le
    have d (i : ℕ) : DifferentiableOn ℂ (v (i+N)) (ball 0 R) := by
      intro z hz
      have ne : z ≠ a (i+N) := by
        have h := far i z hz
        rintro rfl
        linarith [norm_nonneg (a (i+N))]
      exact ((regular _ ne).sub (q _).differentiableAt).differentiableWithinAt
    have s := (summable_nat_add_iff N).2
      (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    have dg := differentiableOn_tsum_of_summable_norm (F := fun i => v (i+N)) s d isOpen_ball b
    have hx : ball (0 : ℂ) R ∈ 𝓝 x := isOpen_ball.mem_nhds (by simp [R])
    refine ⟨N,(hN N le_rfl).2,_,dg.differentiableAt hx,?_⟩
    filter_upwards [hx] with z hz
    have sv : Summable (fun i => v i z) := (summable_nat_add_iff N).1
      (Summable.of_norm_bounded s fun i => b i z hz)
    exact (sv.sum_add_tsum_nat_add N).symm
  refine ⟨f, ?_, ?_⟩
  · intro x hx
    obtain ⟨N,_,g,dg,e⟩ := split x 0
    have d (i : ℕ) : DifferentiableAt ℂ (v i) x :=
      (regular _ (show x ≠ a i from fun h => hx ⟨i,h.symm⟩)).sub (q i).differentiableAt
    exact (((DifferentiableAt.fun_sum (u := Finset.range N) (A := v)
      (fun i _ => d i)).add dg).congr_of_eventuallyEq e).differentiableWithinAt
  · intro n
    have near : ∀ᶠ z in 𝓝 (a n), ∀ i, i ≠ n → z ≠ a i := by
      obtain ⟨N,hN⟩ := eventually_atTop.1 (escape.eventually (eventually_gt_atTop (‖a n‖+1)))
      have small : ∀ᶠ z in 𝓝 (a n), ‖z‖ < ‖a n‖+1 :=
        continuous_norm.continuousAt.eventually (gt_mem_nhds (by linarith))
      have few : ∀ᶠ z in 𝓝 (a n), ∀ i ∈ Finset.range N, i ≠ n → z ≠ a i := by
        apply (eventually_all_finset _).2
        intro i _
        by_cases h : i = n
        · simp [h]
        · exact (eventually_ne_nhds (ha.ne (Ne.symm h))).mono fun _ hz _ => hz
      filter_upwards [small,few] with z hz hf i hi
      by_cases h : i < N
      · exact hf i (Finset.mem_range.mpr h) hi
      · exact fun e => by rw [e] at hz; linarith [hN i (by omega)]
    filter_upwards [near] with x hx
    obtain ⟨N,hn,g,dg,e⟩ := split x n
    let s := (Finset.range N).erase n
    have ds : DifferentiableAt ℂ (fun z => ∑ i ∈ s, v i z) x :=
      DifferentiableAt.fun_sum (A := v) fun i hi =>
        (regular _ (hx i (Finset.mem_erase.mp hi).1)).sub (q i).differentiableAt
    apply ((ds.sub (q n).differentiableAt).add dg).congr_of_eventuallyEq
    filter_upwards [e] with z hz
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [hz, ← Finset.sum_erase_add _ _ (Finset.mem_range.mpr hn)]
    change (∑ i ∈ s, v i z) + (u n z - (q n).eval z) + g z - u n z = _
    ring

end Arche.Lessons.Conformal.MittagLeffler
