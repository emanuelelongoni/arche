import Arche.Lessons.Astra.AnaPiecesComputation3.Shared

namespace Arche.Lessons.Astra.ClaimsDevAnaPiecesMeshPaperLantern1.Moments
open Arche.Lessons.Astra.AnaPiecesComputation3.Shared

abbrev Terms := List (ℤ × ℕ × ℕ)

def moment (i : ℕ) : ℚ := if i % 2 = 0 then 1 / (i + 1 : ℚ) else 0

def averageQ : Terms → ℚ
  | [] => 0
  | (c,i,j)::p => c/10000000 * moment i * moment j + averageQ p

def times (a : ℤ × ℕ × ℕ) (p : Terms) : Terms :=
  p.map fun b => (a.1 * b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

def squared (p : Terms) := p.flatMap (fun a => times a p)

def energyQ (p : Terms) := averageQ (squared p) / 10000000

def dx (p : Terms) : Terms := p.map fun a => (2 * a.1 * (a.2.1:ℤ), a.2.1 - 1, a.2.2)
def dy (p : Terms) : Terms := p.map fun a => (2 * a.1 * (a.2.2:ℤ), a.2.1, a.2.2 - 1)

noncomputable section

def z (x : ℝ) := 2*x-1

def eval : Terms → F
  | [] => fun _ _ => 0
  | (c,i,j)::p => fun x y => (c:ℝ)/10000000 * z x ^ i * z y ^ j + eval p x y

lemma dz (x : ℝ) : HasDerivAt z 2 x := by
  unfold z; simpa using ((hasDerivAt_id' x).const_mul (2:ℝ)).sub_const 1

lemma cont' (p : Terms) : Continuous (Function.uncurry (eval p)) := by
  induction p with
  | nil => exact continuous_const
  | cons a p ih =>
    rcases a with ⟨c,i,j⟩
    change Continuous (fun t : ℝ × ℝ => (c:ℝ)/10000000 * z t.1 ^ i * z t.2 ^ j +
      Function.uncurry (eval p) t)
    unfold z
    fun_prop

lemma cont (p : Terms) : OnSq (eval p) := (cont' p).continuousOn

theorem partialX (p : Terms) : PartialX (eval p) (eval (dx p)) := by
  intro x hx y hy
  induction p with
  | nil => exact hasDerivWithinAt_const _ _ _
  | cons a p ih =>
    rcases a with ⟨c,i,j⟩
    convert! (((((dz x).pow i).const_mul ((c:ℝ)/10000000)).mul_const (z y ^ j)).hasDerivWithinAt.add ih) using 1
    simp only [dx, List.map_cons, eval]
    push_cast
    ring

theorem partialY (p : Terms) : PartialY (eval p) (eval (dy p)) := by
  intro x hx y hy
  induction p with
  | nil => exact hasDerivWithinAt_const _ _ _
  | cons a p ih =>
    rcases a with ⟨c,i,j⟩
    convert! ((((dz y).pow j).const_mul ((c:ℝ)/10000000 * z x ^ i)).hasDerivWithinAt.add ih) using 1
    simp only [dy, List.map_cons, eval]
    push_cast
    ring

lemma integral (i : ℕ) : (∫ x in (0:ℝ)..1, z x ^ i) = (moment i : ℝ) := by
  let g (t : ℝ) := z t ^ (i+1) / (2 * (i+1:ℝ))
  have dg (t : ℝ) : HasDerivAt g (z t ^ i) t := by
    convert! ((dz t).pow (i+1)).div_const (2 * (i+1:ℝ)) using 1
    push_cast
    field_simp
  have hc : Continuous (fun x => z x ^ i) := by unfold z; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => dg t)
    (hc.intervalIntegrable _ _)]
  unfold g moment
  rw [show z 0 = -1 by norm_num [z], show z 1 = 1 by norm_num [z], one_pow, pow_succ]
  by_cases he : Even i
  · rw [he.neg_one_pow, ite_eq_left (Nat.even_iff.mp he)]
    push_cast
    field_simp
    ring
  · rw [(Nat.not_even_iff_odd.mp he).neg_one_pow, ite_eq_right (mt Nat.even_iff.mpr he)]
    simp

private def half : Terms → ℝ → ℝ
  | [] => fun _ => 0
  | (c,i,j)::p => fun x => (c:ℝ)/10000000 * z x ^ i * moment j + half p x

private lemma half_cont (p : Terms) : Continuous (half p) := by
  induction p with
  | nil => exact continuous_const
  | cons a p ih =>
    rcases a with ⟨c,i,j⟩
    rw [half]
    unfold z
    fun_prop

private lemma innerAvg (p : Terms) (x : ℝ) :
    (∫ y in (0:ℝ)..1, eval p x y) = half p x := by
  induction p with
  | nil => simp [eval,half]
  | cons a p ih =>
    rcases a with ⟨c,i,j⟩
    have hc : Continuous (eval p x) := (cont' p).comp (continuous_const.prodMk continuous_id)
    simp only [eval,half]
    rw [intervalIntegral.integral_add _ (hc.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral, ih]
    exact (show Continuous _ by unfold z; fun_prop).intervalIntegrable _ _

theorem average (p : Terms) : avg (eval p) = (averageQ p : ℝ) := by
  unfold avg
  simp only [innerAvg]
  induction p with
  | nil => simp [half,averageQ]
  | cons a p ih =>
    rcases a with ⟨c,i,j⟩
    simp only [half,averageQ]
    rw [intervalIntegral.integral_add _ ((half_cont p).intervalIntegrable _ _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, integral, ih]
    · push_cast
      rfl
    exact (show Continuous _ by unfold z; fun_prop).intervalIntegrable _ _

lemma eval_append (p q : Terms) (x y : ℝ) :
    eval (p ++ q) x y = eval p x y + eval q x y := by
  induction p with
  | nil => simp [eval]
  | cons a p ih =>
    rcases a with ⟨c,i,j⟩
    simp [eval, ih, add_assoc]

lemma avg_append (p q : Terms) :
    averageQ (p ++ q) = averageQ p + averageQ q := by
  induction p with
  | nil => simp [averageQ]
  | cons a p ih =>
    rcases a with ⟨c,i,j⟩
    simp [averageQ, ih, add_assoc]

lemma eval_times (c : ℤ) (i j : ℕ) (p : Terms) (x y : ℝ) :
    eval (times (c,i,j) p) x y = c * z x ^ i * z y ^ j * eval p x y := by
  induction p with
  | nil => simp [eval, times]
  | cons a p ih =>
    rcases a with ⟨d,k,l⟩
    simp only [times, List.map_cons, eval, pow_add] at *
    rw [ih]
    push_cast
    ring

lemma eval_mul (p q : Terms) (x y : ℝ) :
    eval (p.flatMap (fun a => times a q)) x y = 10000000 * eval p x y * eval q x y := by
  induction p with
  | nil => simp [eval]
  | cons a p ih =>
    rcases a with ⟨c,i,j⟩
    rw [List.flatMap_cons, eval_append, eval_times, ih, eval]
    ring

theorem energy (a b : Terms) :
    avg (fun x y => (eval a x y)^2 + (eval b x y)^2) =
      ((energyQ a + energyQ b : ℚ) : ℝ) := by
  have eq (x y : ℝ) : (eval a x y)^2 + (eval b x y)^2 =
      eval (squared a ++ squared b) x y / 10000000 := by
    rw [eval_append, squared, squared, eval_mul, eval_mul]
    ring
  unfold avg
  simp only [eq, intervalIntegral.integral_div]
  change avg (eval (squared a ++ squared b)) / 10000000 = _
  rw [average, avg_append]
  unfold energyQ
  push_cast
  ring

end
end Arche.Lessons.Astra.ClaimsDevAnaPiecesMeshPaperLantern1.Moments
