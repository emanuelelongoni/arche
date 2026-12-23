import Mathlib

namespace Arche.Lessons.SeveralComplex.Convergence
noncomputable section
open Real Set Filter Topology

abbrev Coeff := ℕ × ℕ → ℂ
def major (c : Coeff) (a b : ℝ) (i : ℕ × ℕ) := ‖c i‖ * a ^ i.1 * b ^ i.2
def term (c : Coeff) (i : ℕ × ℕ) (p : ℂ × ℂ) := c i * p.1 ^ i.1 * p.2 ^ i.2

lemma monoMajor (c : Coeff) {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : x ≤ a) (hb : y ≤ b) (i : ℕ × ℕ) : major c x y i ≤ major c a b i := by
  unfold major
  have a0 := hx.trans ha
  gcongr

/-- x.ana.several-complex.convergence.solution (a), in absolute radii. -/
theorem middle {c : Coeff} {a b d e x y : ℝ}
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
  let G := major c (√(a*d)) (√(b*e)) i
  have sq : G ^ 2 = A * B := by
    unfold G A B major
    rw [mul_pow, mul_pow, pow_right_comm (√(a*d)), pow_right_comm (√(b*e)),
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), mul_pow, mul_pow]
    ring
  have pos : 0 ≤ A + B := by unfold A B major; positivity
  change G ≤ 1/2 * (A+B)
  nlinarith [sq_nonneg (A-B)]

def box (a b : ℝ) := {p : ℂ × ℂ | ‖p.1‖ < a ∧ ‖p.2‖ < b}

lemma larger {c : Coeff} (h : ∀ s : ℝ, 0 < s → s < 1 → Summable (major c s s))
    (g : Summable (major c 4 (1/4))) {p : ℂ × ℂ} (hp : p ∈ box 2 (1/2)) :
    ∃ a b, p ∈ box a b ∧ Summable (major c a b) := by
  obtain ⟨t, ht, ht'⟩ := exists_between (max_lt (show ‖p.1‖/2 < 1 by linarith [hp.1])
    (show 2*‖p.2‖ < 1 by linarith [hp.2]))
  obtain ⟨u,v⟩ := max_lt_iff.mp ht
  have t0 : 0 < t := lt_of_le_of_lt (by positivity) u
  refine ⟨2*t,t/2,⟨by linarith, by linarith⟩, middle (by norm_num) (by norm_num)
    (sq_pos_of_pos t0) (sq_pos_of_pos t0) g (h _ (by positivity) (by nlinarith))
    (by positivity) (by positivity) ?_ ?_⟩
  · rw [show 4*t^2 = (2*t)^2 by ring, Real.sqrt_sq (by positivity)]
  · rw [show 1/4*t^2 = (t/2)^2 by ring, Real.sqrt_sq (by positivity)]

def holo (f : ℂ × ℂ → ℂ) (U : Set (ℂ × ℂ)) :=
  ∀ p ∈ U, ContinuousAt f p ∧ DifferentiableAt ℂ (fun z => f (z,p.2)) p.1 ∧
    DifferentiableAt ℂ (fun w => f (p.1,w)) p.2

/-- x.ana.several-complex.convergence.solution (b), starting from the expansion
on the unit bidisc supplied by Cauchy (b). -/
theorem continuation {c : Coeff} {f : ℂ × ℂ → ℂ}
    (expansion : ∀ p ∈ box 1 1, Summable (major c ‖p.1‖ ‖p.2‖) ∧
      (∑' i, term c i p) = f p) (g : Summable (major c 4 (1/4))) :
    ∃ F, holo F (box 2 (1/2)) ∧ EqOn F f (box 1 1 ∩ box 2 (1/2)) := by
  have diag : ∀ s : ℝ, 0 < s → s < 1 → Summable (major c s s) := by
    intro s hs hs'
    have ns : ‖(s : ℂ)‖ = s := by simp [abs_of_pos hs]
    simpa only [ns] using (expansion (s,s) ⟨ns.trans_lt hs', ns.trans_lt hs'⟩).1
  refine ⟨fun p => ∑' i, term c i p, ?_, fun p hp => (expansion p hp.1).2⟩
  intro p hp
  obtain ⟨a,b,hab,H⟩ := larger diag g hp
  have bound : ∀ i q, q ∈ box a b → ‖term c i q‖ ≤ major c a b i := by
    intro i q hq
    simpa only [term, norm_mul, norm_pow, major] using
      monoMajor c (norm_nonneg q.1) (norm_nonneg q.2) hq.1.le hq.2.le i
  have op : IsOpen (box a b) :=
    (isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const)
  refine ⟨(continuousOn_tsum (fun i => by unfold term; fun_prop) H bound).continuousAt
    (op.mem_nhds hab), ?_, ?_⟩
  · have oa : IsOpen {z : ℂ | ‖z‖ < a} := isOpen_lt continuous_norm continuous_const
    exact (Complex.differentiableOn_tsum_of_summable_norm
      (F := fun i z => term c i (z,p.2)) H (fun i => by unfold term; fun_prop) oa
      (fun i z hz => bound i _ ⟨hz,hab.2⟩)).differentiableAt (oa.mem_nhds hab.1)
  · have ob : IsOpen {w : ℂ | ‖w‖ < b} := isOpen_lt continuous_norm continuous_const
    exact (Complex.differentiableOn_tsum_of_summable_norm
      (F := fun i w => term c i (p.1,w)) H (fun i => by unfold term; fun_prop) ob
      (fun i w hw => bound i _ ⟨hab.1,hw⟩)).differentiableAt (ob.mem_nhds hab.2)

end
end Arche.Lessons.SeveralComplex.Convergence
