import Mathlib

namespace Arche.Lessons.Astra.ClaimsAnaIneqCauchySchwarz2.Applications
noncomputable section
open Finset
theorem anotherPower :
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x*y ≤ x^3/3 + 2*y^((3:ℝ)/2)/3) ∧
    ∀ (n : ℕ) (a b : Fin n → ℝ), (∀ i, 0 ≤ a i) → (∀ i, 0 ≤ b i) →
      ∑ i, a i*b i ≤ (∑ i, a i^3)^((1:ℝ)/3) * (∑ i, b i^((3:ℝ)/2))^((2:ℝ)/3) := by
  have hc : Real.HolderConjugate 3 (3/2) := by norm_num [Real.holderConjugate_iff]
  have r (x : ℝ) : x ^ (3:ℝ) = x ^ 3 := by simp
  constructor
  · intro x y hx hy
    have h := Real.young_inequality_of_nonneg hx hy hc
    rw [r] at h
    linarith
  intro n a b ha hb
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg univ (f:=a) (g:=b) hc (fun i _ => ha i) (fun i _ => hb i)
  simp_rw [r,show (1:ℝ)/(3/2) = 2/3 by norm_num] at h
  exact h

theorem table {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    ((∑ i, x i)/n)^2 ≤ (∑ i, x i^2)/n ∧
    ((∀ i, 0 < x i) → (n:ℝ)^2 ≤ (∑ i, x i)*(∑ i, 1/x i)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  constructor
  · have h := sum_mul_sq_le_sq_mul_sq univ x (fun _ => (1:ℝ))
    simp at h
    rw [div_pow,div_le_div_iff₀ (by positivity) hn']
    nlinarith [mul_le_mul_of_nonneg_right h hn'.le]
  intro hx
  have h := sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (x i)) (fun i => 1/Real.sqrt (x i))
  have e (i : Fin n) : Real.sqrt (x i) * (1/Real.sqrt (x i)) = 1 := by
    have := hx i
    field_simp
  simpa only [e,div_pow,one_pow,Real.sq_sqrt (hx _).le,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one] using h

theorem problems :
    (∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      1 ≤ Fintype.card V →
      let n : ℝ := Fintype.card V
      let m : ℝ := G.edgeFinset.card
      4*m^2/n ≤ ∑ v, (G.degree v : ℝ)^2 ∧
      ((∑ v, (G.degree v : ℝ)^2) = 4*m^2/n ↔ ∀ v w, G.degree v = G.degree w)) ∧
    ∀ (n : ℕ) (a b : Fin n → ℝ), Real.sqrt (∑ i, (a i + b i)^2) ≤
      Real.sqrt (∑ i, a i^2) + Real.sqrt (∑ i, b i^2) := by
  constructor
  · intro V inst G dec hn
    let m : ℝ := G.edgeFinset.card
    let n : ℝ := Fintype.card V
    have hn' : 0 < n := by unfold n; exact_mod_cast (show 0 < Fintype.card V from hn)
    let d := fun v => (G.degree v : ℝ)
    have s : ∑ v, d v = 2*m := by unfold d m; exact_mod_cast G.sum_degrees_eq_twice_card_edges
    let t := 2*m/n
    have e : ∑ v, (d v - t)^2 = (∑ v, d v^2) - 4*m^2/n := by
      simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,
        sum_const,card_univ,nsmul_eq_mul]
      rw [s]
      change _ - _ + n * t^2 = _
      unfold t
      field_simp
      ring
    have pos (v : V) (_ : v ∈ univ) := sq_nonneg (d v - t)
    have ge := sum_nonneg pos
    rw [e] at ge
    refine ⟨sub_nonneg.mp ge,?_⟩
    change (∑ v, d v^2) = 4*m^2/n ↔ _
    rw [← sub_eq_zero,← e,sum_eq_zero_iff_of_nonneg pos]
    constructor
    · intro h v w
      have h' (i : V) : d i = t := sub_eq_zero.mp (sq_eq_zero_iff.mp (h i (mem_univ i)))
      exact Nat.cast_injective (R := ℝ) ((h' v).trans (h' w).symm)
    intro h v _
    have dv (w : V) : d w = d v := by unfold d; exact_mod_cast h w v
    have eq : n * d v = 2*m := by simpa [dv,n] using s
    rw [show d v = t from (eq_div_iff hn'.ne').mpr ((mul_comm _ _).trans eq),sub_self]
    norm_num
  intro n a b
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  have h := Real.sum_mul_le_sqrt_mul_sqrt univ a b
  rw [add_sq,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  simp only [add_sq,sum_add_distrib,mul_assoc,← mul_sum]
  linarith
end
end Arche.Lessons.Astra.ClaimsAnaIneqCauchySchwarz2.Applications
