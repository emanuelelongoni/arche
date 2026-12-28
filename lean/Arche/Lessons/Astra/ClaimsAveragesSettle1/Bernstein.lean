import Mathlib
namespace Arche.Lessons.Astra.ClaimsAveragesSettle1.Bernstein
open MeasureTheory Set Real Filter Topology
noncomputable section

open Finset

def expect (n : ℕ) (x : ℝ) (g : ℕ → ℝ) :=
  ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) * x^k * (1-x)^(n-k) * g k

def bern (n : ℕ) (f : ℝ → ℝ) (x : ℝ) := expect n x fun i => f (i/(n:ℝ))

lemma step (n : ℕ) (x : ℝ) (g : ℕ → ℝ) :
    expect (n+1) x g = expect n x (fun k => (1-x)*g k + x*g (k+1)) := by
  unfold expect
  simp_rw [mul_add]
  rw [sum_add_distrib]
  rw [sum_range_succ' _ (n+1)]
  conv_rhs => lhs; rw [sum_range_succ']
  simp only [Nat.choose_succ_succ, Nat.cast_add, Nat.choose_zero_right, Nat.cast_one,
    pow_zero, tsub_zero, Nat.add_sub_add_right]
  simp_rw [add_mul, sum_add_distrib]
  conv_lhs => lhs; rhs; rw [sum_range_succ]
  simp only [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), Nat.cast_zero, zero_mul, add_zero]
  have e : (∑ i ∈ Finset.range n, (n.choose (i+1):ℝ) * x^(i+1) * (1-x)^(n-i) * g (i+1)) =
      ∑ i ∈ Finset.range n, (n.choose (i+1):ℝ) * x^(i+1) * (1-x)^(n-(i+1)) * ((1-x)*g (i+1)) := by
    apply Finset.sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [show n-i=n-(i+1)+1 by omega,pow_succ]
    ring
  simp_rw [pow_succ, mul_assoc] at *
  rw [e]
  have q : (∑ i ∈ Finset.range (n+1), (n.choose i:ℝ) * (x^i * (x * ((1-x)^(n-i)*g (i+1))))) =
      ∑ i ∈ Finset.range (n+1), (n.choose i:ℝ) * (x^i * ((1-x)^(n-i) * (x*g (i+1)))) := by
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [q]
  ring

lemma mono (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) {g h : ℕ → ℝ}
    (le : ∀ k ≤ n, g k ≤ h k) : expect n x g ≤ expect n x h := by
  have xp := hx.1
  have yp := sub_nonneg.mpr hx.2
  exact Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
    (le k (Nat.le_of_lt_succ (mem_range.mp hk))) (by positivity)

lemma rise (n : ℕ) (g : ℕ → ℝ) (up : ∀ i < n, g i ≤ g (i+1)) :
    MonotoneOn (fun x => expect n x g) (Icc 0 1) := by
  induction n generalizing g with
  | zero => intro x _ y _ _; simp [expect]
  | succ n ih =>
    intro x hx y hy h
    dsimp only
    rw [step,step]
    refine le_trans (mono n hx (h := fun i => (1-y)*g i+y*g (i+1)) ?_) (ih _ ?_ hx hy h)
    · intro i hi
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (up i (by omega)))]
    · intro i hi
      exact add_le_add (mul_le_mul_of_nonneg_left (up i (by omega)) (sub_nonneg.mpr hy.2))
        (mul_le_mul_of_nonneg_left (up (i+1) (by omega)) hy.1)

theorem rising (n : ℕ) (f : ℝ → ℝ) (hf : MonotoneOn f (Icc 0 1)) :
    MonotoneOn (bern n f) (Icc 0 1) := by
  apply rise
  intro i hi
  have p : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hi
  have h : (i:ℝ)+1 ≤ n := by exact_mod_cast hi
  push_cast
  exact hf ⟨by positivity,(div_le_one p).mpr (by linarith)⟩
    ⟨by positivity,(div_le_one p).mpr h⟩ (by gcongr; linarith)
def z (n k : ℕ) : ℝ := 2*k-(n:ℝ)

lemma lin (n : ℕ) (a b : ℝ) (f g : ℕ → ℝ) :
    expect n (1/2) (fun i => a*f i + b*g i) =
      a*expect n (1/2) f + b*expect n (1/2) g := by
  unfold expect
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma mass (n : ℕ) : expect n (1/2) (fun _ => 1) = 1 := by
  induction n with
  | zero => simp [expect]
  | succ n ih => rw [step]; norm_num; exact ih

lemma moments (n : ℕ) :
    expect n (1/2) (fun i => z n i ^ 2) = n ∧
    expect n (1/2) (fun i => z n i ^ 4) = 3*(n:ℝ)^2-2*n := by
  induction n with
  | zero => simp [expect,z]
  | succ n ih =>
    constructor
    · rw [step]
      refine Eq.trans ?_ ((lin n 1 1 (fun i => z n i^2) (fun _ => 1)).trans ?_)
      · congr 1; funext i; unfold z; push_cast; ring
      · rw [ih.1,mass]; push_cast; ring
    · rw [step]
      refine Eq.trans ?_ ((lin n 1 1 (fun i => z n i^4) (fun i => 6*z n i^2 + 1*1)).trans ?_)
      · congr 1; funext i; unfold z; push_cast; ring
      · rw [ih.2,lin n 6 1 (fun i => z n i^2) (fun _ => 1),ih.1,mass]; push_cast; ring

lemma point (x t : ℝ) (ht : 0 ≤ t) : t^2*x^2 ≤ t^3*|x| + x^4 := by
  rcases le_total |x| t with e|e
  · have p := mul_le_mul_of_nonneg_left e (show 0 ≤ t^2*|x| by positivity)
    rw [mul_assoc,← sq,sq_abs] at p
    linarith [sq_nonneg (x^2)]
  · have p : t^2 ≤ x^2 := by nlinarith [sq_abs x,pow_le_pow_left₀ ht e 2]
    linarith [mul_le_mul_of_nonneg_right p (sq_nonneg x),show 0 ≤ t^3*|x| by positivity]

theorem corner : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    let f := fun x : ℝ => |x - 1/2|
    c/√n ≤ bern n f (1/2) - f (1/2) ∧ bern n f (1/2) - f (1/2) ≤ C/√n := by
  refine ⟨1/16,1/2,by norm_num,by norm_num,?_⟩
  intro n hn f
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  let t := √(n:ℝ)
  have tp : 0 < t := by unfold t; positivity
  have sqt : t^2 = (n:ℝ) := sq_sqrt np.le
  let D := expect n (1/2) (fun i => |z n i|)
  have hhalf : (1/2:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  have low : 4*n*(n:ℝ) + 0*1 ≤ 8*n*t*D + 1*(3*(n:ℝ)^2-2*n) := by
    have h := mono n hhalf (g := fun i => 4*n*z n i^2 + 0*1)
      (h := fun i => 8*n*t*|z n i| + 1*z n i^4) (fun i _ => by
        have p := point (z n i) (2*t) (by positivity)
        rw [mul_pow, mul_pow, pow_succ t 2,sqt] at p
        linarith)
    rwa [lin n (4*n) 0 (fun i => z n i^2) (fun _ => 1),
      lin n (8*n*t) 1 (fun i => |z n i|) (fun i => z n i^4),
      (moments n).1,(moments n).2,mass] at h
  have high : 2*t*D + 0*1 ≤ 1*n + (n:ℝ)*1 := by
    have h := mono n hhalf (g := fun i => 2*t*|z n i| + 0*1)
      (h := fun i => 1*z n i^2 + n*1) (fun i _ => by
        nlinarith [sq_nonneg (t-|z n i|),sq_abs (z n i)])
    rwa [lin n (2*t) 0 (fun i => |z n i|) (fun _ => 1),
      lin n 1 n (fun i => z n i^2) (fun _ => 1), (moments n).1,mass] at h
  have b : bern n f (1/2) = D/(2*n) := by
    unfold bern D expect
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    have eq : f (i/(n:ℝ)) = |z n i|/(2*n) := by
      unfold f z
      rw [← abs_of_pos (show (0:ℝ) < 2*n by positivity), ← abs_div]
      congr 1
      field_simp
    dsimp only
    rw [eq,← mul_div_assoc]
  rw [b,show f (1/2) = 0 by simp [f],sub_zero]
  change 1/16/t ≤ _ ∧ _ ≤ 1/2/t
  constructor
  · field_simp
    apply le_of_mul_le_mul_left _ np
    linarith
  · field_simp
    linarith

end
end Arche.Lessons.Astra.ClaimsAveragesSettle1.Bernstein
