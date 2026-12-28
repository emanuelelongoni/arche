import Mathlib

noncomputable section

open Finset
namespace Arche.Lessons.Astra.ClaimsStatistics1.Quarter

abbrev Tosses (m : ℕ) := Fin m → Bool

def S {m : ℕ} (x : Tosses m) : ℝ := ∑ i, if x i then (1:ℝ) else -1

lemma count (m : ℕ) : Fintype.card (Tosses m) = 2^m := by
  simp [Tosses]

lemma step (m : ℕ) (f : ℝ → ℝ) :
    (∑ x : Tosses (m+1), f (S x)) = ∑ x : Tosses m, (f (S x+1) + f (S x-1)) := by
  rw [← (Fin.consEquiv fun _ : Fin (m+1) => Bool).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  simp [S,Fin.sum_univ_succ,Fin.consEquiv, sub_eq_add_neg,add_comm]

lemma moments (m : ℕ) :
    (∑ x : Tosses m, S x ^ 2) = 2^m * (m:ℝ) ∧
    (∑ x : Tosses m, S x ^ 4) = 2^m * (3*(m:ℝ)^2-2*m) := by
  induction m with
  | zero => simp [S]
  | succ m ih =>
    have p (s : ℝ) : (s+1)^2+(s-1)^2 = 2*s^2+2 := by ring
    have q (s : ℝ) : (s+1)^4+(s-1)^4 = 2*s^4+12*s^2+2 := by ring
    rw [step m (fun s => s^2),step m (fun s => s^4)]
    simp only [p,q,sum_add_distrib,← mul_sum,ih.1,ih.2,sum_const,nsmul_eq_mul,card_univ,count]
    push_cast
    constructor <;> ring

def flip (m : ℕ) : Tosses m ≃ Tosses m :=
  ⟨fun x i => !(x i),fun x i => !(x i), by intros; simp, by intros; simp⟩

lemma neg {m : ℕ} (x : Tosses m) : S (flip m x) = -S x := by
  unfold S
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  simp [flip]
  split <;> simp_all

def hit (m : ℕ) (s : ℝ) : ℝ := if Real.sqrt m / 2 ≤ s then 1 else 0

/-- Apply the square bound to S² on the two tails, and use S² ≤ m/4
in the remaining region. -/
lemma point (m : ℕ) (s : ℝ) :
    8*(m:ℝ)*s^2 ≤ s^4 + 2*(m:ℝ)^2 + 16*(m:ℝ)^2*(hit m s + hit m (-s)) := by
  have hm : 0 ≤ (m:ℝ) := by positivity
  have ht : 0 ≤ Real.sqrt m := Real.sqrt_nonneg _
  have hs := Real.sq_sqrt hm
  unfold hit
  split_ifs with h k k
  · nlinarith [sq_nonneg (s^2 - 4*m)]
  · nlinarith [sq_nonneg (s^2 - 4*m)]
  · nlinarith [sq_nonneg (s^2 - 4*m)]
  · have hb : s^2 ≤ (m:ℝ)/4 := by
      nlinarith [mul_nonneg (show 0 ≤ Real.sqrt m / 2 - s by linarith)
        (show 0 ≤ Real.sqrt m / 2 + s by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hb hm, sq_nonneg (s^2)]

