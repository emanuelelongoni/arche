import Mathlib
namespace Arche.Lessons.Astra.ClaimsFourierSeries1.Dice
open MeasureTheory Set Real Filter Topology
noncomputable section

open Finset
/-- Index zero denotes face one. -/
def chance (p q : Fin 6 → ℝ) (k : ℕ) :=
  ∑ i, ∑ j, if (i:Fin 6).val + (j:Fin 6).val = k then p i * q j else 0

def poly (p : Fin 6 → ℝ) (x : ℝ) :=
  ∑ i : Fin 6, p i * (x^i.val * (x-1)^(5-i.val))

lemma product (p q : Fin 6 → ℝ) (x : ℝ) :
    (∑ k ∈ range 11, chance p q k * (x^k * (x-1)^(10-k))) = poly p x * poly q x := by
  unfold chance poly
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [sum_ite_eq, ite_eq_left (show i.val+j.val ∈ range 11 by simp; omega),
    pow_add, show 10-(i.val+j.val) = (5-i.val)+(5-j.val) by omega, pow_add]
  ring

theorem independent (p q : Fin 6 → ℝ) (hp : ∀ i, 0 ≤ p i) :
    ¬ ∀ k ∈ range 11, chance p q k = 1/11 := by
  intro eq
  have a : poly p 0 ≤ 0 := by
    norm_num [poly,Fin.sum_univ_succ];exact hp 0
  have b : 0 ≤ poly p 1 := by
    simpa [poly,Fin.sum_univ_succ] using hp 5
  have cont : Continuous (poly p) := by unfold poly; fun_prop
  obtain ⟨x,hx,h⟩ := intermediate_value_Icc zero_le_one cont.continuousOn ⟨a,b⟩
  have e := product p q x
  rw [h,zero_mul] at e
  have ex : (∑ k ∈ range 11, x^k * (x-1)^(10-k)) = 0 := by
    have v := sum_congr (s₂ := range 11) rfl (fun k hk => congrArg
      (fun r : ℝ => r * (x^k * (x-1)^(10-k))) (eq k hk))
    rw [← mul_sum, e] at v
    linarith
  have g := geom_sum₂_mul x (x-1) 11
  norm_num only [show 11-1= (10:ℕ) from rfl] at g
  rw [ex, zero_mul] at g
  exact (show x-1 < x by linarith).ne (Odd.strictMono_pow (by decide : Odd 11) |>.injective (sub_eq_zero.mp g.symm).symm)

/-- A joint law on the eleven equally likely outcomes 0,...,10,
showing why independence is essential. -/
def dieA (i : Fin 11) : Fin 6 := ⟨min i.val 5, by omega⟩
def dieB (i : Fin 11) : Fin 6 := ⟨i.val - min i.val 5, by omega⟩

theorem dependent :
    (∀ i, (dieA i).val + 1 + ((dieB i).val + 1) = i.val + 2) ∧
    (∀ k : Fin 11, (∑ i : Fin 11, if (dieA i).val + 1 + ((dieB i).val + 1) = k.val+2
      then (1/11:ℝ) else 0) = 1/11) := by
  have e (i : Fin 11) : (dieA i).val + 1 + ((dieB i).val + 1) = i.val + 2 := by
    simp only [dieA,dieB]; omega
  exact ⟨e, fun k => by simp [e, Fin.val_inj]⟩

end
end Arche.Lessons.Astra.ClaimsFourierSeries1.Dice
