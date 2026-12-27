import Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns1.Travel

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns1.Barrier
open Set Real Travel

def p (x : ℝ) := 1/7+x
def t (x : ℝ) := 2*√(p x)
def K := 5*π/tau
def phase (x : ℝ) := K*(t x - t 0)
def Q (x : ℝ) := K^2 - 1/(4*(t x)^2)
def u (x : ℝ) := sin (phase x) / √(t x)
def U (x : ℝ) := K/2 * √(t x) * cos (phase x) - sin (phase x)/(4*√(t x))

lemma pp (x : ℝ) (hx : x ∈ Icc 0 1) : 0 < p x := by
  unfold p; linarith [hx.1]
lemma tp (x : ℝ) (hx : x ∈ Icc 0 1) : 0 < t x :=
  mul_pos (by norm_num) (Real.sqrt_pos.mpr (pp x hx))
lemma kk : 11 < K := by
  unfold K; rw [mul_div_assoc]; linarith [travel.2.2.2.1]
lemma tsq (x : ℝ) (hx : x ∈ Icc 0 1) : (t x)^2 = 4*p x := by
  rw [t,mul_pow,sq_sqrt (pp x hx).le]; ring

lemma bound (x : ℝ) (hx : x ∈ Icc 0 1) : 83 < Q x := by
  have c : 2 < 4*t x^2 := by rw [tsq x hx,p]; linarith [hx.1]
  have m : 1/(4*t x^2) < 1 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
  unfold Q
  nlinarith [kk]

lemma cont : ContinuousOn Q (Icc 0 1) := by
  have den : Continuous (fun x => 4*t x^2) := by unfold t p; fun_prop
  have nzDen (x : ℝ) (hx : x ∈ Icc 0 1) : 4*t x^2 ≠ 0 := by have := tp x hx; positivity
  exact (continuousOn_const (c := K^2)).sub ((continuousOn_const (c := (1:ℝ))).div den.continuousOn nzDen)

lemma dt (x : ℝ) (hx : x ∈ Icc 0 1) : HasDerivAt t (2/t x) x := by
  have a : HasDerivAt p 1 x := (hasDerivAt_id' x).const_add _
  convert (a.sqrt (pp x hx).ne').const_mul 2 using 1 <;> try rfl
  unfold t
  ring

lemma ds (x : ℝ) (hx : x ∈ Icc 0 1) :
    HasDerivAt (fun y => √(t y)) (1/(t x * √(t x))) x := by
  convert (dt x hx).sqrt (tp x hx).ne' using 1
  ring

lemma angle (x : ℝ) (hx : x ∈ Icc 0 1) : HasDerivAt phase (K*(2/t x)) x :=
  ((dt x hx).sub_const (t 0)).const_mul K

lemma du (x : ℝ) (hx : x ∈ Icc 0 1) :
    HasDerivWithinAt u (U x / p x) (Icc 0 1) x := by
  have a := tp x hx
  have b := Real.sqrt_pos.mpr a
  apply HasDerivAt.hasDerivWithinAt
  convert (angle x hx).sin.div (ds x hx) b.ne' using 1 <;> try rfl
  unfold U
  rw [show p x = t x ^ 2/4 by linarith [tsq x hx]]
  field_simp
  ring_nf
  rw [show √(t x)^4 = t x^2 by rw [show 4 = 2*2 by rfl, pow_mul, sq_sqrt a.le],sq_sqrt a.le]
  ring

lemma dU (x : ℝ) (hx : x ∈ Icc 0 1) :
    HasDerivWithinAt U (-Q x * u x) (Icc 0 1) x := by
  have a := tp x hx
  have b := Real.sqrt_pos.mpr a
  have v := ds x hx
  have w := angle x hx
  apply HasDerivAt.hasDerivWithinAt
  convert (((v.const_mul (K/2)).mul w.cos).sub
    (w.sin.div (v.const_mul 4) (by dsimp; positivity))) using 1 <;> try rfl
  unfold Q u
  field_simp
  ring_nf
  rw [show √(t x)^4 = t x^2 by rw [show 4 = 2*2 by rfl, pow_mul, sq_sqrt a.le],sq_sqrt a.le]
  ring

lemma phase0 : phase 0 = 0 := by simp [phase]
lemma phase1 : phase 1 = 5*π := by
  have r : t 1 - t 0 = tau := by
    rw [integral,t,t,p,p,add_zero,show (1:ℝ)/7 + 1 = 8/7 by norm_num,mul_sub]
  rw [phase,r,K,div_mul_cancel₀ _ (show tau ≠ 0 by linarith [travel.2.1])]

lemma start : u 0 = 0 := by simp [u,phase0]
lemma finish : u 1 = 0 := by
  have e : sin (5 * π) = 0 := by simpa using sin_nat_mul_pi 5
  simp [u,phase1,e]

lemma phaseMono : StrictMonoOn phase (Icc 0 1) := by
  intro x hx y _ h
  have hp : 0 < p x := pp x hx
  have g : p x < p y := by unfold p; linarith
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right
    (mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hp.le g) (by norm_num : (0:ℝ) < 2)) _)
    (show 0 < K by linarith [kk])

lemma simple (x : ℝ) (hx : x ∈ Icc 0 1) (e : u x = 0) : U x / p x ≠ 0 := by
  have b := Real.sqrt_pos.mpr (tp x hx)
  have s := (div_eq_zero_iff.mp e).resolve_right b.ne'
  have c : cos (phase x) ≠ 0 := by
    intro h
    have k := sin_sq_add_cos_sq (phase x)
    rw [s,h] at k
    norm_num at k
  unfold U
  rw [s,zero_div,sub_zero]
  have hp := pp x hx
  have : 0 < K := by linarith [kk]
  positivity

lemma nz : ∃ x ∈ Icc (0:ℝ) 1, u x ≠ 0 := by
  have h : ContinuousOn phase (Icc 0 1) := fun x hx => (angle x hx).continuousAt.continuousWithinAt
  obtain ⟨x,hx,e⟩ := intermediate_value_Icc zero_le_one h
    (show π/2 ∈ Icc (phase 0) (phase 1) by rw [phase0,phase1]; constructor <;> linarith [pi_pos])
  refine ⟨x,hx,?_⟩
  rw [u,e,sin_pi_div_two]
  exact div_ne_zero one_ne_zero (Real.sqrt_pos.mpr (tp x hx)).ne'

lemma few (x : Fin 5 → ℝ) (h : StrictMono x) (hx : ∀ i, x i ∈ Ioo 0 1) :
    ¬ ∀ i, u (x i) = 0 := by
  intro e
  have mem (i) := Ioo_subset_Icc_self (hx i)
  have z (i) : ∃ n : ℤ, (n : ℝ) * π = phase (x i) :=
    sin_eq_zero_iff.mp ((div_eq_zero_iff.mp (e i)).resolve_right
      (Real.sqrt_pos.mpr (tp _ (mem i))).ne')
  choose n hn using z
  have inc : StrictMono n := by
    intro i j ij
    have w := phaseMono (mem i) (mem j) (h ij)
    rw [← hn,← hn] at w
    exact_mod_cast (lt_of_mul_lt_mul_right w pi_pos.le)
  have lo : 0 < n 0 := by
    have w := phaseMono (left_mem_Icc.mpr zero_le_one) (mem 0) (hx 0).1
    rw [phase0,← hn] at w
    exact_mod_cast pos_of_mul_pos_left w pi_pos.le
  have hi : n 4 < 5 := by
    have w := phaseMono (mem 4) (right_mem_Icc.mpr zero_le_one) (hx 4).2
    rw [phase1,← hn] at w
    exact_mod_cast (lt_of_mul_lt_mul_right w pi_pos.le)
  have a := inc (by decide : (0:Fin 5) < 1)
  have b := inc (by decide : (1:Fin 5) < 2)
  have c := inc (by decide : (2:Fin 5) < 3)
  have d := inc (by decide : (3:Fin 5) < 4)
  omega
end Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns1.Barrier
