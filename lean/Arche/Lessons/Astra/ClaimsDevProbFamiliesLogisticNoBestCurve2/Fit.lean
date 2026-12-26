import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsDevProbFamiliesLogisticNoBestCurve2.Fit

open Real
noncomputable section

def σ (s : ℝ) := 1 / (1 + exp (-s))

lemma pos (s : ℝ) : 0 < σ s := by unfold σ; positivity

lemma neg (s : ℝ) : 0 < 1 - σ s := by
  unfold σ
  exact sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith [exp_pos (-s)]))

lemma odds (s : ℝ) : σ s = exp s / (1 + exp s) := by
  unfold σ
  rw [exp_neg]
  have h := exp_pos s
  field_simp
  ring

def grouped (a b : ℝ) :=
  σ a ^ 10 * (1 - σ a) ^ 20 * σ (a + b) ^ 30 * (1 - σ (a + b)) ^ 10

def best (L : ℝ → ℝ → ℝ) (a b : ℝ) := ∀ u v, L u v ≤ L a b

lemma bound {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : log x - log y ≤ x / y - 1 := by
  rw [← log_div hx.ne' hy.ne']
  exact log_le_sub_one_of_pos (by positivity)

lemma optimal : best grouped (log (1 / 2)) (log 6) := by
  have p : σ (log (1 / 2)) = 1 / 3 := by rw [odds, exp_log (by norm_num)]; norm_num
  have q : σ (log (1 / 2) + log 6) = 3 / 4 := by
    rw [odds, exp_add, exp_log (by norm_num), exp_log (by norm_num)]; norm_num
  have gp (a b : ℝ) : 0 < grouped a b := by
    have := pos a
    have := neg a
    have := pos (a+b)
    have := neg (a+b)
    unfold grouped
    positivity
  intro u v
  apply (log_le_log_iff (gp _ _) (gp _ _)).mp
  unfold grouped
  rw [p, q]
  have pu := pos u
  have nu := neg u
  have pv := pos (u+v)
  have nv := neg (u+v)
  simp (disch := positivity) only [log_mul, log_pow, Nat.cast_ofNat]
  linarith [bound pu (by norm_num : (0:ℝ) < 1/3),
    bound nu (by norm_num : (0:ℝ) < 1-1/3),
    bound pv (by norm_num : (0:ℝ) < 3/4),
    bound nv (by norm_num : (0:ℝ) < 1-3/4)]

lemma yes {s : ℝ → ℝ} {d : ℝ} (h : HasDerivAt s d 0) :
    HasDerivAt (fun t => log (σ (s t))) ((1 - σ (s 0)) * d) 0 := by
  have eq (z : ℝ) : log (σ z) = z - log (1 + exp z) := by
    rw [odds, log_div (by positivity) (by positivity), log_exp]
  simp only [eq]
  convert h.sub ((h.exp.const_add 1).log (by dsimp; positivity)) using 1
  rw [odds]
  ring

lemma no {s : ℝ → ℝ} {d : ℝ} (h : HasDerivAt s d 0) :
    HasDerivAt (fun t => log (1 - σ (s t))) (-σ (s 0) * d) 0 := by
  have eq (z : ℝ) : log (1 - σ z) = -log (1 + exp z) := by
    rw [odds, ← log_inv]
    congr 1
    field_simp
    ring
  simp only [eq]
  convert ((h.exp.const_add 1).log (by dsimp; positivity)).neg using 1
  rw [odds]
  ring

lemma group_score (a b u v : ℝ) (h : best grouped a b) :
    (10 - 30 * σ a) * u + (30 - 40 * σ (a+b)) * (u+v) = 0 := by
  let L := fun t : ℝ => log (grouped (a+t*u) (b+t*v))
  have top : IsLocalMax L 0 := by
    apply Filter.Eventually.of_forall
    intro t
    simp only [L, zero_mul, add_zero]
    apply log_le_log _ (h _ _)
    have := pos (a+t*u)
    have := neg (a+t*u)
    have := pos (a+t*u+(b+t*v))
    have := neg (a+t*u+(b+t*v))
    unfold grouped
    positivity
  have eq (x y : ℝ) : log (grouped x y) = 10 * log (σ x) + 20 * log (1 - σ x) +
      30 * log (σ (x+y)) + 10 * log (1 - σ (x+y)) := by
    have := pos x
    have := neg x
    have := pos (x+y)
    have := neg (x+y)
    simp (disch := positivity) only [grouped, log_mul, log_pow, Nat.cast_ofNat]
  have line (x w : ℝ) : HasDerivAt (fun t : ℝ => x+t*w) w 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const w).const_add x)
  have f := line a u
  have g := f.add (line b v)
  have j := ((((yes f).const_mul 10).add ((no f).const_mul 20)).add
    ((yes g).const_mul 30)).add ((no g).const_mul 10)
  simp only [L, eq] at top
  have e := top.hasDerivAt_eq_zero j
  simp only [zero_mul, add_zero, Pi.add_apply] at e
  linarith
