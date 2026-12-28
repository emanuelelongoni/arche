import Mathlib

namespace Arche.Lessons.Astra.ClaimsStraightLine1.Tournament
open Finset
noncomputable section

abbrev Match (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}
variable {n : ℕ}

def diff (z : Fin n → ℝ) (e : Match n) := z e.val.1 - z e.val.2

def Unbiased (a b : Fin n) (w : Match n → ℝ) :=
  ∀ θ : Fin n → ℝ, ∑ e, w e * diff θ e = θ a - θ b

def cost (w : Match n → ℝ) := ∑ e, w e ^ 2

lemma pairs (z θ : Fin n → ℝ) :
    ∑ e, diff z e * diff θ e = (n:ℝ) * (∑ i, z i * θ i) - (∑ i, z i) * (∑ i, θ i) := by
  let F (i j : Fin n) := (z i - z j) * (θ i - θ j)
  let G (i j : Fin n) := if i < j then F i j else 0
  have gs : ∑ e, diff z e * diff θ e = ∑ i, ∑ j, G i j := by
    change ∑ e : Match n, F e.val.1 e.val.2 = _
    rw [← sum_subtype (univ.filter fun p : Fin n × Fin n => p.1 < p.2)
      (by simp) (fun p => F p.1 p.2), sum_filter, Fintype.sum_prod_type]
  have sym (i j : Fin n) : F i j = G i j + G j i := by
    unfold G F
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, not_lt.mpr h.le]
    · simp
    · simp [h, not_lt.mpr h.le]; ring
  have twice : ∑ i, ∑ j, F i j = 2 * ∑ i, ∑ j, G i j := by
    simp_rw [sym, sum_add_distrib]
    rw [sum_comm (f := fun i j => G j i), two_mul]
  have ex (i j : Fin n) : F i j = z i * θ i - z i * θ j - z j * θ i + z j * θ j := by
    unfold F; ring
  rw [gs]
  simp only [ex, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum, ← sum_mul] at twice
  linarith

def potentials (a b i : Fin n) : ℝ :=
  (if i = a then 1/(n:ℝ) else 0) - (if i = b then 1/(n:ℝ) else 0)

lemma solution (a b : Fin n) (hne : a ≠ b) :
    Unbiased a b (diff (potentials a b)) ∧
    ∀ w : Match n → ℝ, Unbiased a b w →
      2/(n:ℝ) ≤ cost w ∧ (cost w = 2/(n:ℝ) ↔ w = diff (potentials a b)) := by
  let z := potentials a b
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt a.isLt).ne'
  have test : Unbiased a b (diff z) := by
    intro θ
    rw [pairs]
    simp [z, potentials, sum_sub_distrib, sub_mul, ite_mul]
    field_simp
  have dot (w : Match n → ℝ) (h : Unbiased a b w) : ∑ e, w e * diff z e = 2/(n:ℝ) := by
    rw [h]
    simp [z,potentials,hne,hne.symm]
    ring
  have cost0 : cost (diff z) = 2/(n:ℝ) := by simpa [cost,sq] using dot _ test
  refine ⟨test, ?_⟩
  intro w h
  have e : ∑ i, (w i - diff z i)^2 = cost w - 2/(n:ℝ) := by
    simp only [sub_sq, mul_assoc, sum_add_distrib, sum_sub_distrib, ← mul_sum, dot w h]
    unfold cost at *
    linarith
  have pos (i : Match n) (_ : i ∈ univ) := sq_nonneg (w i - diff z i)
  refine ⟨sub_nonneg.mp (e ▸ sum_nonneg pos), ?_⟩
  rw [← sub_eq_zero, ← e, sum_eq_zero_iff_of_nonneg pos]
  simp [funext_iff, z, sub_eq_zero]

/-- Team indices start at zero. Each edge occurs exactly once with the smaller
index first. Only games involving one of the first two teams carry weight. -/
theorem certificate (n : ℕ) (hn : 2 ≤ n) :
    let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨1, by omega⟩
    (∀ w : Match n → ℝ, Unbiased a b w → 2/(n:ℝ) ≤ cost w) ∧
    (∃! w : Match n → ℝ, Unbiased a b w ∧ cost w = 2/(n:ℝ)) ∧
    (∀ w : Match n → ℝ, Unbiased a b w → cost w = 2/(n:ℝ) →
      ∀ e : Match n, 2 ≤ e.val.1.val → w e = 0) := by
  intro a b
  have ne : a ≠ b := by simp [a,b]
  obtain ⟨test, opt⟩ := solution a b ne
  refine ⟨fun w hw => (opt w hw).1,
    ⟨_, ⟨test, (opt _ test).2.mpr rfl⟩, fun w hw => (opt w hw.1).2.mp hw.2⟩, ?_⟩
  intro w hw he e hi
  rw [(opt w hw).2.mp he]
  have hj := e.property
  have ha : e.val.1 ≠ a := by simp [a, Fin.ext_iff]; omega
  have hb : e.val.1 ≠ b := by simp [b, Fin.ext_iff]; omega
  have hc : e.val.2 ≠ a := by simp [a, Fin.ext_iff]; omega
  have hd : e.val.2 ≠ b := by simp [b, Fin.ext_iff]; omega
  simp [diff, potentials, ha,hb,hc,hd]

end
end Arche.Lessons.Astra.ClaimsStraightLine1.Tournament
