import Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Shared

/-! Finite distributions with arbitrary nonnegative real weights. A
finite-valued variable is represented by its masses on the finite range. -/
namespace Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Moments
noncomputable section
open Finset Filter Topology
open Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Shared

variable {Ω : Type*} [Fintype Ω]

def law (p : Ω → ℝ) := (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

def E (p X : Ω → ℝ) := ∑ x, p x * X x

def masses (m : ℝ) : Fin 3 → ℝ := ![1/(2*m^4), 1/(2*m^4), 1-1/m^4]
def rare (m : ℝ) : Fin 3 → ℝ := ![m^3,-m^3,0]

/-- Three possible outcomes suffice. At m = 1 the third has mass zero.
The test function g specifies the full pushforward distribution. -/
theorem rare_outcomes (m : ℤ) (hm : 1 ≤ m) :
    law (masses m) ∧
    (∀ g : ℝ → ℝ, E (masses m) (g ∘ rare m) =
      (g ((m:ℝ)^3) + g (-((m:ℝ)^3)))/(2*(m:ℝ)^4) + (1-1/(m:ℝ)^4)*g 0) ∧
    E (masses m) (fun x => rare m x ^ 2) = (m:ℝ)^2 ∧
    E (masses m) (fun x => |rare m x|) = 1/(m:ℝ) := by
  have h : (1:ℝ) ≤ m := by exact_mod_cast hm
  have p : (0:ℝ) < m := by linarith
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · intro x
    fin_cases x <;> simp [masses]
    all_goals first | positivity | exact inv_le_one_of_one_le₀ (one_le_pow₀ h)
  · simp [Fin.sum_univ_succ,masses]
    ring
  · intro g
    simp [E,Fin.sum_univ_succ,masses,rare]
    ring
  · simp [E,Fin.sum_univ_succ,masses,rare]
    field_simp
    ring
  · simp [E,Fin.sum_univ_succ,masses,rare,abs_of_pos p]
    field_simp
    ring

variable {m : ℕ}

def A (c : ℕ → ℝ) (m : ℕ) := ∑ i ∈ range m, c i ^ 2
def singles (c : ℕ → ℝ) (m : ℕ) := ∑ i ∈ range m, c i ^ 4
def pairs (c : ℕ → ℝ) (m : ℕ) := ∑ j ∈ range m, ∑ i ∈ range j, c i ^ 2 * c j ^ 2

lemma addA (c : ℕ → ℝ) (m : ℕ) : A c (m+1) = A c m + c m ^ 2 := sum_range_succ _ _

lemma addSingles (c : ℕ → ℝ) (m : ℕ) :
    singles c (m+1) = singles c m + c m ^ 4 := sum_range_succ _ _

lemma addPairs (c : ℕ → ℝ) (m : ℕ) :
    pairs c (m+1) = pairs c m + A c m * c m ^ 2 := by
  rw [pairs,sum_range_succ,pairs,A,sum_mul]

lemma identity (c : ℕ → ℝ) (m : ℕ) : A c m ^ 2 = singles c m + 2*pairs c m := by
  induction m with
  | zero => simp [A,singles,pairs]
  | succ m ih =>
    rw [addA,addSingles,addPairs]
    linear_combination ih

lemma avg_add (X Y : Toss m → ℝ) :
    avg (fun v => X v + Y v) = avg X + avg Y := by
  simp only [avg,sum_add_distrib,add_div]

lemma avg_mul (a : ℝ) (X : Toss m → ℝ) :
    avg (fun v => a * X v) = a * avg X := by
  simp only [avg,← mul_sum,mul_div_assoc]

lemma second_fourth (c : ℕ → ℝ) (m : ℕ) :
    avg (fun v : Toss m => total c v ^ 2) = A c m ∧
    avg (fun v : Toss m => total c v ^ 4) = singles c m + 6*pairs c m := by
  induction m with
  | zero => simp [avg,A,singles,pairs,total]
  | succ m ih =>
    constructor
    · rw [avg_last,addA,← ih.1]
      conv_rhs => rhs; rw [← avg_const m (c m ^ 2)]
      rw [← avg_add]
      congr 1
      funext v
      rw [total_last,total_last,plus,minus]
      ring
    · rw [avg_last,addSingles,addPairs]
      calc
        _ = avg (fun v : Toss m =>
            (total c v ^ 4 + (6*c m ^ 2)*total c v ^ 2) + c m ^ 4) := by
              congr 1
              funext v
              rw [total_last,total_last,plus,minus]
              ring
        _ = _ := by
          rw [avg_add,avg_add,avg_mul,avg_const,ih.1,ih.2]
          ring

lemma fourth_le (c : ℕ → ℝ) (m : ℕ) :
    singles c m + 6*pairs c m ≤ 3*A c m ^ 2 := by
  rw [identity]
  have h : 0 ≤ singles c m := sum_nonneg fun _ _ => by positivity
  linarith

/-- At each outcome y = |S| use y (y−t)² (y+2t) ≥ 0 for t = √(3A). -/
lemma lower (p X : Ω → ℝ) (hp : law p) {a : ℝ} (ha : 0 < a)
    (h2 : E p (fun x => X x ^ 2) = a) (h4 : E p (fun x => X x ^ 4) ≤ 3*a^2) :
    Real.sqrt (a/3) ≤ E p (fun x => |X x|) := by
  let t := Real.sqrt (3*a)
  have ht : 0 < t := by unfold t; positivity
  have t2 : t^2 = 3*a := Real.sq_sqrt (by positivity)
  have k : 3*t^2*E p (fun x => X x ^ 2) - E p (fun x => X x ^ 4) ≤
      2*t^3*E p (fun x => |X x|) := by
    unfold E
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_le_sum
    intro x _
    have z := mul_nonneg (hp.1 x)
      (mul_nonneg (mul_nonneg (abs_nonneg (X x)) (sq_nonneg (|X x|-t)))
        (by positivity : 0 ≤ |X x|+2*t))
    have z2 := sq_abs (X x)
    have z4 : |X x|^4 = X x ^ 4 := by rw [show (4:ℕ) = 2*2 by rfl, pow_mul,pow_mul,z2]
    linear_combination z - 3*p x*t^2*z2 + p x*z4
  have sq : Real.sqrt (a/3) = t/3 := by
    rw [← Real.sqrt_sq (show 0 ≤ t/3 by positivity),div_pow,t2]
    ring_nf
  rw [sq]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*t^3)
  rw [h2,t2] at k
  have z : 2*t^3*(t/3) = 6*a^2 := by
    calc
      _ = 2/3*(t^2)^2 := by ring
      _ = _ := by rw [t2]; ring
  linarith

/-- The probability of a string is the product of its one-half factors.
The last inequality applies to any finite distribution, including atoms
of zero probability. -/
theorem moments :
    (∀ m : ℕ, ∀ c : ℕ → ℝ,
      avg (fun v : Toss m => total c v ^ 2) = A c m ∧
      avg (fun v : Toss m => total c v ^ 4) = singles c m + 6*pairs c m ∧
      singles c m + 6*pairs c m ≤ 3*A c m ^ 2) ∧
    (∀ (p X : Ω → ℝ), law p → ∀ a : ℝ, 0 < a → E p (fun x => X x ^ 2) = a →
       E p (fun x => X x ^ 4) ≤ 3*a^2 → Real.sqrt (a/3) ≤ E p (fun x => |X x|)) := by
  exact ⟨fun m c => ⟨(second_fourth c m).1,(second_fourth c m).2,fourth_le c m⟩,
    fun p X hp _ => lower p X hp⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Moments


