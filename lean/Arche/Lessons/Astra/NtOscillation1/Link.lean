import Arche.Lessons.Astra.NtOscillation1.Returning
import Arche.Lessons.Astra.NtOscillation1.Sided
import Arche.Lessons.Astra.NtOscillation1.Zeros
import Arche.Lessons.Astra.NtOscillation1.Waves
namespace Arche.Lessons.Astra.NtOscillation1.Link
noncomputable section
open Arche.Lessons.ExplicitFormula.Zeros
open Complex Filter Set
open scoped ComplexOrder Topology
def point (x : ℝ) := (1/2:ℂ) + x*I
def spec (K c x : ℝ) := if x = 0 then (K:ℂ) else
  -(c:ℂ) * (ord (point x) : ℂ) / point x
def W (T v : ℝ) : ℂ := ∑ z ∈ box T, (↑(1 - |z.im|/T) : ℂ) * ((ord z : ℂ)/z) *
  exp (z.im * I * v)

theorem combine (rh : ∀ z ∈ strip, z.re = 1/2) {K c : ℝ} {g}
    (h : Mean.Data g (spec K c)) (T v : ℝ) (ht : 0 < T) :
    0 ≤ (K:ℂ) - c*W T v := by
  classical
  let S := (box T).image Complex.im
  let A := insert (0:ℝ) S
  let s := A.filter (fun x => |x| < T ∧ spec K c x ≠ 0)
  have hs (x) : x ∈ s ↔ |x| < T ∧ spec K c x ≠ 0 := by
    rw [Finset.mem_filter]
    refine and_iff_right_of_imp ?_
    rintro ⟨hx,hc⟩
    by_cases h0 : x = 0
    · simp [A,h0]
    have hz : riemannZeta (point x) = 0 := by
      by_contra hz
      have he : analyticOrderAt riemannZeta (point x) = 0 := analyticOrderAt_eq_zero.mpr (.inr hz)
      exact hc (by simp [spec,h0,ord,analyticOrderNatAt,he])
    apply Finset.mem_insert_of_mem
    refine Finset.mem_image.mpr ⟨point x,memBox.mpr ⟨⟨hz,?_,?_⟩,?_⟩,?_⟩ <;>
      norm_num [point]
    linarith
  have hf (z) (hz : z ∈ box T) : point z.im = z := by
    apply Complex.ext <;> simp [point,rh z (memBox.mp hz).1]
  have nz : 0 ∉ S := by
    intro h0
    obtain ⟨z,hz,he⟩ := Finset.mem_image.mp h0
    have hp := hf z hz
    rw [he] at hp
    have hζ := (memBox.mp hz).1.1
    rw [← hp] at hζ
    exact Regular.regular (1/2) (by norm_num) (by
      rw [Regular.prod (by norm_num)]
      simpa [point] using congrArg (fun w => (((1/2:ℝ):ℂ)-1)*w) hζ)
  let P (x : ℝ) := (↑(1 - |x|/T) : ℂ) * spec K c x * Mean.wave x v
  have hh : 0 ≤ ∑ x ∈ s, P x := Returning.certificate h T v ht s hs
  refine hh.trans_eq ?_
  rw [Finset.sum_subset (show s ⊆ A from Finset.filter_subset _ _) (by
    intro x hx hx'
    have ht' : |x| ≤ T := by
      rcases Finset.mem_insert.mp hx with rfl|hx
      · simpa using ht.le
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
      exact (memBox.mp hz).2
    rcases ht'.eq_or_lt with he|he
    · simp [P,he,ht.ne']
    · have h0 : spec K c x = 0 := by by_contra hh; exact hx' ((hs x).mpr ⟨he,hh⟩)
      simp [P,h0])]
  unfold A
  rw [Finset.sum_insert nz,show P 0 = (K:ℂ) by simp [P,spec,Mean.wave],sub_eq_add_neg,
    ← neg_mul,W,Finset.mul_sum]
  congr 1
  unfold S
  rw [Finset.sum_image (by
    intro x hx y hy he
    exact (hf x hx).symm.trans ((congrArg point he).trans (hf y hy)))]
  refine Finset.sum_congr rfl fun z hz => ?_
  have h0 : z.im ≠ 0 := fun he => nz (Finset.mem_image.mpr ⟨z,hz,he⟩)
  simp only [P,Mean.wave,spec,ite_eq_right h0,hf z hz,mul_comm I (z.im:ℂ)]
  ring

def li (x : ℝ) := ∫ u in (2:ℝ)..x, 1 / Real.log u
def primes (x : ℝ) : ℝ := Nat.primeCounting ⌊x⌋₊
def scaled (x : ℝ) := (primes x - li x) * Real.log x / Real.sqrt x

theorem shifts (h : ∀ B : ℝ, (∃ᶠ x in atTop, B < scaled x) ∧
    (∃ᶠ x in atTop, scaled x < B)) (c : ℝ) :
    (∃ᶠ x in atTop, li x + c < primes x) ∧ (∃ᶠ x in atTop, primes x < li x + c) := by
  have ht : Tendsto (fun x : ℝ => c * Real.log x / Real.sqrt x) atTop (𝓝 0) := by
    simpa [Real.sqrt_eq_rpow, mul_div_assoc] using
      ((isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).tendsto_div_nhds_zero.const_mul c)
  constructor
  · refine (((h 1).1.and_eventually (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)))).and_eventually
      (eventually_gt_atTop 1)).mono ?_
    rintro x ⟨⟨hh,hc⟩,hx⟩
    have h' := lt_trans hc hh
    unfold scaled at h'
    have hp := (div_lt_div_iff_of_pos_right (Real.sqrt_pos.mpr (by linarith : 0 < x))).mp h'
    linarith [(mul_lt_mul_iff_left₀ (Real.log_pos hx)).mp hp]
  · refine (((h (-1)).2.and_eventually (ht.eventually (lt_mem_nhds (by norm_num : (-1:ℝ)<0)))).and_eventually
      (eventually_gt_atTop 1)).mono ?_
    rintro x ⟨⟨hh,hc⟩,hx⟩
    have h' := lt_trans hh hc
    unfold scaled at h'
    have hp := (div_lt_div_iff_of_pos_right (Real.sqrt_pos.mpr (by linarith : 0 < x))).mp h'
    linarith [(mul_lt_mul_iff_left₀ (Real.log_pos hx)).mp hp]

theorem impossible (rh : ∀ z ∈ strip, z.re = 1/2) {K c : ℝ} {g}
    (hc : c = 1 ∨ c = -1) (h : Mean.Data g (spec K c)) : False := by
  obtain ⟨T,v,ht,_,hp,hn⟩ := (Waves.waves rh Zeros.reciprocal
    (fun x _ => Zeros.mainSummable x) Zeros.growth).2 K
  change K < (W T v).re at hp
  change (W T (-v)).re < -K at hn
  have h1 := (Complex.nonneg_iff.mp (combine rh h T v ht)).1
  have h2 := (Complex.nonneg_iff.mp (combine rh h T (-v) ht)).1
  rcases hc with rfl|rfl <;> simp at h1 h2 <;> linarith

/-- The last contradiction in part (b), conditional on Steps 3–5. -/
theorem pi_of_transform
    (ht : ∀ K c : ℝ, (c = 1 ∨ c = -1) →
      (∀ᶠ u in atTop, 0 ≤ K + c * scaled (Real.exp u)) →
      (∀ z ∈ strip, z.re = 1/2) ∧
      ∃ g, Mean.Data g (spec (K-c) c)) :
    ∀ B : ℝ, (∃ᶠ x in atTop, B < scaled x) ∧ (∃ᶠ x in atTop, scaled x < B) := by
  intro B
  constructor
  · simp only [Filter.Frequently,not_lt]
    intro h
    obtain ⟨rh,g,hg⟩ := ht B (-1) (.inr rfl) (by
      filter_upwards [Real.tendsto_exp_atTop.eventually h] with u hu
      linarith)
    exact impossible rh (.inr rfl) hg
  · simp only [Filter.Frequently,not_lt]
    intro h
    obtain ⟨rh,g,hg⟩ := ht (-B) 1 (.inl rfl) (by
      filter_upwards [Real.tendsto_exp_atTop.eventually h] with u hu
      linarith)
    exact impossible rh (.inl rfl) hg
end
end Arche.Lessons.Astra.NtOscillation1.Link
