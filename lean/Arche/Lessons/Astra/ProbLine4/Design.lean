import Arche.Lessons.Astra.ProbLine4.Shared

namespace Arche.Lessons.Astra.ProbLine4.Design

open Shared
noncomputable section
variable {n : ℕ}

def ends (s : Finset (Fin n)) (m l : ℝ) (i : Fin n) :=
  if i ∈ s then m - l/2 else m + l/2

def Bounds : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ) (m l : ℝ), 0 < n →
    (∀ i, |x i - m| ≤ l / 2) →
    (∀ a : ℝ, spread x ≤ ∑ i, (x i - a)^2) ∧
    (∑ i, (x i - m)^2) ≤ n*l^2/4 ∧ spread x ≤ n*l^2/4

theorem bound : Bounds := by
  intro n x m l hn h
  have minimum (a : ℝ) : spread x ≤ ∑ i, (x i - a)^2 := by
    have zero : ∑ i, dev x i = 0 := by
      simp only [dev, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, avg, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne' : (n : ℝ) ≠ 0),
        sub_self]
    have expand (i) : (x i - a)^2 =
        (dev x i)^2 + dev x i * (2*(avg x - a)) + (avg x - a)^2 := by
      unfold dev
      ring
    simp_rw [expand]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, zero,
      zero_mul, add_zero, spread]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have total : (∑ i, (x i - m)^2) ≤ n*l^2/4 := calc
    _ ≤ ∑ _i : Fin n, (l/2)^2 := Finset.sum_le_sum fun i _ => by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    _ = _ := by simp; ring
  exact ⟨minimum,total,(minimum m).trans total⟩

def Equality : Prop :=
  ∀ (n : ℕ) (s : Finset (Fin n)) (m l : ℝ), 0 < n → 2*s.card = n → 0 < l →
    (∀ i, |ends s m l i - m| = l/2) ∧ avg (ends s m l) = m ∧
    spread (ends s m l) = n*l^2/4 ∧
    (∀ c d : ℝ, ∃ f : ℝ → ℝ, (∀ i, f (ends s m l i) = c + d * ends s m l i) ∧
      ¬ ∃ a b : ℝ, ∀ x, f x = a + b*x)

theorem equality : Equality := by
  intro n s m l hn hs hl
  have dist (i) : |ends s m l i - m| = l/2 := by
    unfold ends
    split
    · rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_pos (by positivity)]
    · rw [add_sub_cancel_left, abs_of_pos (by positivity)]
  have mean : avg (ends s m l) = m := by
    have he (i) : ends s m l i = m + l/2 - l * (if i ∈ s then 1 else 0) := by
      unfold ends
      split <;> ring
    have hc : (∑ i, if i ∈ s then (1:ℝ) else 0) = (s.card : ℝ) := by simp
    have hr : 2 * (s.card : ℝ) = n := by exact_mod_cast hs
    unfold avg
    simp_rw [he]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum,hc,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,div_eq_iff (Nat.cast_ne_zero.mpr hn.ne'),← hr]
    ring
  refine ⟨dist,mean,?_,?_⟩
  · have he (i) : dev (ends s m l) i ^ 2 = (l/2)^2 := by
      rw [dev, mean, ← sq_abs,dist]
    simp [spread,he]
    ring
  · intro c d
    refine ⟨fun x => c + d*x + ((x-m)^2 - (l/2)^2),fun i => ?_,?_⟩
    · dsimp only
      rw [← sq_abs (ends s m l i - m),dist,sub_self,add_zero]
    · rintro ⟨a,b,h⟩
      linarith [h (m+1), h (m-1), h m]

def Small : Prop :=
  ∀ (m l t ε : ℝ), 0 < l → 0 < ε →
    ∀ n₀ : ℕ, ∃ (n : ℕ) (s : Finset (Fin n)), n₀ < n ∧ 2*s.card = n ∧
      0 < spread (ends s m l) ∧ 0 < lev (ends s m l) t ∧ lev (ends s m l) t < ε ∧
      1 < 1 + lev (ends s m l) t

theorem small : Small := by
  intro m l t ε hl hε n₀
  let B := 1 + 4 * (t-m)^2 / l^2
  obtain ⟨k,hk⟩ := exists_nat_gt (B / ε)
  let n := 2 * (k + n₀ + 1)
  have hn : n₀ < n := by unfold n; omega
  obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin n))) (n := k + n₀ + 1) (by simp [n])
  have hh : 2*s.card = n := by rw [hs]
  have np : 0 < n := by omega
  obtain ⟨_,ha,hS,_⟩ := equality n s m l np hh hl
  have pos : 0 < lev (ends s m l) t := by rw [lev,hS]; positivity
  refine ⟨n,s,hn,hh,by rw [hS]; positivity,pos,?_,by linarith⟩
  have lt : B / ε < (n:ℝ) := hk.trans_le (by exact_mod_cast (show k ≤ n by unfold n; omega))
  have e : lev (ends s m l) t = B/n := by
    rw [lev,ha,hS]
    unfold B
    field_simp
  rw [e,div_lt_iff₀ (by positivity),mul_comm]
  exact (div_lt_iff₀ hε).mp lt

theorem certificate : Bounds ∧ Equality ∧ Small := ⟨bound,equality,small⟩

end
end Arche.Lessons.Astra.ProbLine4.Design
