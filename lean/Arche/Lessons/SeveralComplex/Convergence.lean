import Mathlib
import Arche.Lessons.SeveralComplex.Cauchy

namespace Arche.Lessons.SeveralComplex.Convergence
noncomputable section
open Real Set Filter Topology Function
open Arche.Lessons.SeveralComplex.Cauchy

abbrev Coeff := (Fin 2 → ℕ) → ℂ
def term (c : Coeff) (k : Fin 2 → ℕ) (p : Point 2) : ℂ := c k * ∏ j, p j ^ k j
def major (c : Coeff) (a b : ℝ) (k : Fin 2 → ℕ) := ‖c k‖ * a ^ k 0 * b ^ k 1

/-- The double series converges absolutely at the point p = (z,w). -/
def converges (c : Coeff) (p : Point 2) := Summable fun k => ‖term c k p‖

lemma norm_term (c : Coeff) (k : Fin 2 → ℕ) (p : Point 2) :
    ‖term c k p‖ = major c ‖p 0‖ ‖p 1‖ k := by
  simp [term, major, Fin.prod_univ_two, mul_assoc]

lemma converges_iff {c : Coeff} {p : Point 2} :
    converges c p ↔ Summable (major c ‖p 0‖ ‖p 1‖) := by
  unfold converges; simp only [norm_term]

lemma converges_real {c : Coeff} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    converges c ![(a : ℂ), (b : ℂ)] ↔ Summable (major c a b) := by
  rw [converges_iff]; simp [abs_of_pos ha, abs_of_pos hb]

lemma monoMajor (c : Coeff) {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : x ≤ a) (hb : y ≤ b) (k : Fin 2 → ℕ) : major c x y k ≤ major c a b k := by
  unfold major
  have a0 := hx.trans ha
  gcongr

/-- Step 1 for radii: the term at the middle point is the geometric mean of the two terms. -/
lemma middle {c : Coeff} {a b d e x y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (he : 0 < e)
    (h : Summable (major c a b)) (g : Summable (major c d e))
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : x ≤ √(a*d)) (hv : y ≤ √(b*e)) :
    Summable (major c x y) := by
  refine Summable.of_nonneg_of_le (fun i => by unfold major; positivity) ?_
    ((h.add g).mul_left (1/2))
  intro i
  apply (monoMajor c hx hy hu hv i).trans
  let A := major c a b i
  let B := major c d e i
  have eq : major c (√(a*d)) (√(b*e)) i = √(A * B) := by
    symm
    rw [Real.sqrt_eq_iff_mul_self_eq (by unfold A B major; positivity)
      (by unfold major; positivity)]
    unfold A B major
    have p := Real.mul_self_sqrt (show 0 ≤ a*d by positivity)
    have q := Real.mul_self_sqrt (show 0 ≤ b*e by positivity)
    symm
    calc _ = ‖c i‖ * ‖c i‖ * (√(a*d) * √(a*d)) ^ i 0 * (√(b*e) * √(b*e)) ^ i 1 := by ring
      _ = _ := by rw [p, q]; ring
  have pos : 0 ≤ A ∧ 0 ≤ B := by unfold A B major; constructor <;> positivity
  rw [eq]
  change √(A * B) ≤ 1/2 * (A + B)
  apply Real.sqrt_le_iff.mpr
  constructor
  · linarith
  · nlinarith [sq_nonneg (A-B)]

/-- x.ana.several-complex.convergence.solution, step 1. -/
theorem partA {c : Coeff} {a b a' b' : ℝ} (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a') (hb' : 0 < b')
    (h : converges c ![(a : ℂ), (b : ℂ)]) (g : converges c ![(a' : ℂ), (b' : ℂ)])
    (p : Point 2) (hz : ‖p 0‖ ≤ √(a*a')) (hw : ‖p 1‖ ≤ √(b*b')) : converges c p :=
  converges_iff.mpr (middle ha hb ha' hb' ((converges_real ha hb).mp h)
    ((converges_real ha' hb').mp g) (norm_nonneg _) (norm_nonneg _) hz hw)

def box (a b : ℝ) := {p : Point 2 | ‖p 0‖ < a ∧ ‖p 1‖ < b}

lemma isOpen_box (a b : ℝ) : IsOpen (box a b) :=
  IsOpen.inter (s := {p : Point 2 | ‖p 0‖ < a}) (t := {p : Point 2 | ‖p 1‖ < b})
    (isOpen_lt (by fun_prop) continuous_const) (isOpen_lt (by fun_prop) continuous_const)

/-- Step 2: part (a) at (s,s) and (4,1/4), and s → 1. -/
lemma larger {c : Coeff} (h : ∀ s : ℝ, 0 < s → s < 1 → Summable (major c s s))
    (g : Summable (major c 4 (1/4))) {p : Point 2} (hp : p ∈ box 2 (1/2)) :
    ∃ a b, p ∈ box a b ∧ Summable (major c a b) := by
  obtain ⟨t, ht, ht'⟩ := exists_between (max_lt (show ‖p 0‖/2 < 1 by linarith [hp.1])
    (show 2*‖p 1‖ < 1 by linarith [hp.2]))
  obtain ⟨u,v⟩ := max_lt_iff.mp ht
  have t0 : 0 < t := lt_of_le_of_lt (by positivity) u
  refine ⟨2*t,t/2,⟨by linarith, by linarith⟩, middle (by norm_num) (by norm_num)
    (sq_pos_of_pos t0) (sq_pos_of_pos t0) g (h _ (by positivity) (by nlinarith))
    (by positivity) (by positivity) ?_ ?_⟩
  · rw [show 4*t^2 = (2*t)^2 by ring, Real.sqrt_sq (by positivity)]
  · rw [show 1/4*t^2 = (t/2)^2 by ring, Real.sqrt_sq (by positivity)]

/-- The sum of a series that converges absolutely at (a,b) is holomorphic inside. -/
lemma sum_holomorphic {c : Coeff} {a b : ℝ} (H : Summable (major c a b)) :
    holomorphic (box a b) (fun p => ∑' k, term c k p) := by
  have bound : ∀ k q, q ∈ box a b → ‖term c k q‖ ≤ major c a b k := fun k q hq => by
    rw [norm_term]
    exact monoMajor c (norm_nonneg _) (norm_nonneg _) hq.1.le hq.2.le k
  refine ⟨continuousOn_tsum (fun k => by unfold term; fun_prop) H bound, fun p hp j => ?_⟩
  have o : IsOpen {t : ℂ | update p j t ∈ box a b} := (isOpen_box a b).preimage (by fun_prop)
  refine (Complex.differentiableOn_tsum_of_summable_norm
    (F := fun k t => term c k (update p j t)) H (fun k t _ => ?_) o
    fun k t ht => bound k _ ht).differentiableAt (o.mem_nhds (by simpa using hp))
  have d (i : Fin 2) : Differentiable ℂ fun t => update p j t i := by
    intro t
    exact differentiableAt_pi.mp (hasFDerivAt_update p t).differentiableAt i
  unfold term
  simp only [Fin.prod_univ_two]
  exact (((d 0 t).pow _).mul ((d 1 t).pow _) |>.const_mul _).differentiableWithinAt

/-- By Cauchy (b), the power series of f at 0 converges absolutely to f on the whole bidisc. -/
lemma expansion {f : Point 2 → ℂ} (hf : holomorphic (box 1 1) f) {c : Coeff}
    (hc : ∀ᶠ p in 𝓝 (0 : Point 2), HasSum (fun k => term c k p) (f p)) {p : Point 2}
    (hp : p ∈ box 1 1) : converges c p ∧ HasSum (fun k => term c k p) (f p) := by
  obtain ⟨s, hs, hs'⟩ := exists_between (max_lt hp.1 hp.2)
  obtain ⟨h0, h1⟩ := max_lt_iff.mp hs
  have pos := (norm_nonneg _).trans_lt h0
  have sub : closedPoly (0 : Point 2) s ⊆ box 1 1 := fun x hx =>
    ⟨by simpa using (hx 0).trans_lt hs', by simpa using (hx 1).trans_lt hs'⟩
  -- the coefficients are determined by f near 0
  have eq : c = coeff f 0 s := by
    obtain ⟨q, hq, hqc⟩ := taylor (isOpen_box 1 1) hf sub (half_pos pos) (half_lt_self pos)
    obtain ⟨δ, hδ, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hc
    have eδ : ((δ.toNNReal : NNReal) : ℝ) = δ := Real.coe_toNNReal _ hδ.le
    have at_δ : Summable (major c δ δ) := by
      have m : (fun _ => (δ : ℂ) : Point 2) ∈ Metric.closedBall 0 δ := by
        rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hδ.le]
        intro i; simp [abs_of_pos hδ]
      have := (hb m).summable.norm
      simpa [norm_term, abs_of_pos hδ] using this
    obtain ⟨q', hq', hqc'⟩ := TauCeti.exists_hasFPowerSeriesOnBall_of_hasSum (𝕜 := ℂ)
      (x := (0 : Point 2)) (f := f) (c := c) (Real.toNNReal_pos.mpr hδ)
      (by
        rw [eδ]
        refine at_δ.congr fun k => ?_
        rw [Fin.sum_univ_two, pow_add, major, mul_assoc])
      (fun y hy => by
        have h := hb (mem_closedBall_zero_iff.mpr (by rw [eδ] at hy; exact hy.le))
        simpa [term, mul_comm] using h)
    funext k
    rw [← hqc, ← hqc']
    exact hq'.hasFPowerSeriesAt.mvCoeff_eq_of_eventuallyEq hq.hasFPowerSeriesAt
      EventuallyEq.rfl k
  have H := series (isOpen_box 1 1) pos hf sub (z := p) (fun j => by
    fin_cases j
    · simpa using h0
    · simpa using h1)
  simp only [Pi.zero_apply, sub_zero, ← eq] at H
  exact ⟨H.summable.norm, H⟩

/-- x.ana.several-complex.convergence.solution, step 2. -/
theorem partB {f : Point 2 → ℂ} (hf : holomorphic (box 1 1) f) {c : Coeff}
    (hc : ∀ᶠ p in 𝓝 (0 : Point 2), HasSum (fun k => term c k p) (f p))
    (g : converges c ![4, 1/4]) :
    ∃ F, holomorphic (box 2 (1/2)) F ∧ EqOn F f (box 1 1 ∩ box 2 (1/2)) := by
  have diag : ∀ s : ℝ, 0 < s → s < 1 → Summable (major c s s) := fun s hs hs' =>
    (converges_real hs hs).mp (expansion hf hc
      ⟨by simpa [abs_of_pos hs] using hs', by simpa [abs_of_pos hs] using hs'⟩).1
  have g' : Summable (major c 4 (1/4)) := by
    refine (converges_real (by norm_num) (by norm_num)).mp ?_
    convert g using 2
    simp
  have loc (p) (hp : p ∈ box 2 (1/2)) : ∃ a b, p ∈ box a b ∧
      holomorphic (box a b) (fun p => ∑' k, term c k p) := by
    obtain ⟨a, b, hab, H⟩ := larger diag g' hp
    exact ⟨a, b, hab, sum_holomorphic H⟩
  refine ⟨fun p => ∑' k, term c k p, ⟨fun p hp => ?_, fun p hp => ?_⟩,
    fun p hp => (expansion hf hc hp.1).2.tsum_eq⟩
  · obtain ⟨a, b, hab, H⟩ := loc p hp
    exact (H.1.continuousAt ((isOpen_box a b).mem_nhds hab)).continuousWithinAt
  · obtain ⟨a, b, hab, H⟩ := loc p hp
    exact H.2 p hab

/-- x.ana.several-complex.convergence.solution: both parts. -/
theorem convergence :
    (∀ (c : Coeff) (a b a' b' : ℝ), 0 < a → 0 < b → 0 < a' → 0 < b' →
      converges c ![(a : ℂ), (b : ℂ)] → converges c ![(a' : ℂ), (b' : ℂ)] →
      ∀ p : Point 2, ‖p 0‖ ≤ √(a*a') → ‖p 1‖ ≤ √(b*b') → converges c p) ∧
    ∀ f : Point 2 → ℂ, holomorphic (box 1 1) f → ∀ c : Coeff,
      (∀ᶠ p in 𝓝 (0 : Point 2), HasSum (fun k => term c k p) (f p)) → converges c ![4, 1/4] →
      ∃ F, holomorphic (box 2 (1/2)) F ∧ EqOn F f (box 1 1 ∩ box 2 (1/2)) :=
  ⟨fun _ _ _ _ _ ha hb ha' hb' h g p hz hw => partA ha hb ha' hb' h g p hz hw,
    fun _ hf _ hc g => partB hf hc g⟩

end
end Arche.Lessons.SeveralComplex.Convergence
