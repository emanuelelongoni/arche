import Mathlib

namespace Arche.Lessons.MarkovChains.Commute

open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
variable (A : V → V → ℝ)

def deg (x : V) := ∑ y, A x y
def lap (f : V → ℝ) (x : V) := deg A x * f x - ∑ y, A x y * f y

def Hit (b : V) (h : V → ℝ) :=
  h b = 0 ∧ ∀ x, x ≠ b → h x = 1 + (∑ y, A x y * h y) / deg A x

omit [DecidableEq V] in
lemma cancel (sym : ∀ x y, A x y = A y x) (h : V → ℝ) : ∑ x, lap A h x = 0 := by
  unfold lap
  rw [sum_sub_distrib,sum_comm (f := fun x y => A x y * h y),sub_eq_zero]
  apply sum_congr rfl
  intro i _
  rw [deg,sum_mul]
  exact sum_congr rfl fun j _ => by rw [sym i j]

lemma current (sym : ∀ x y, A x y = A y x) (pos : ∀ x, 0 < deg A x)
    (e : ℕ) (hand : ∑ x, deg A x = 2 * e) (b : V) (h : V → ℝ) (hit : Hit A b h)
    (x : V) : lap A h x = deg A x - if x = b then 2 * (e : ℝ) else 0 := by
  have away (i : V) (ne : i ≠ b) : lap A h i = deg A i := by
    unfold lap
    rw [hit.2 i ne,mul_add,mul_one,mul_div_cancel₀ _ (pos i).ne']
    ring
  by_cases ne : x = b
  · subst x
    simp only [↓reduceIte]
    have z := cancel A sym h
    rw [← add_sum_erase _ _ (mem_univ b)] at z hand
    have eq : ∑ i ∈ univ.erase b, lap A h i = ∑ i ∈ univ.erase b, deg A i :=
      sum_congr rfl fun i hi => away i (ne_of_mem_erase hi)
    linarith
  simp [away x ne,ne]

-- Resistance is specified by the unit current voltage drop.
/-- prob.chains.commute.proof -/
theorem commute (sym : ∀ x y, A x y = A y x) (pos : ∀ x, 0 < deg A x)
    (e : ℕ) (hand : ∑ x, deg A x = 2 * e)
    (a b : V) (ne : a ≠ b) (h k : V → ℝ) (hb : Hit A b h) (ka : Hit A a k)
    (R : ℝ) (res : ∀ f : V → ℝ, (∀ x, lap A f x =
      if x = a then 1 else if x = b then -1 else 0) → f a - f b = R) :
    h a + k b = 2 * e * R := by
  have lh := current A sym pos e hand b h hb
  have lk := current A sym pos e hand a k ka
  have net (x) : lap A (h-k) x = 2 * e * (if x = a then 1 else if x = b then -1 else 0) := by
    have lin : lap A (h-k) x = lap A h x - lap A k x := by
      simp only [lap,Pi.sub_apply,mul_sub,sum_sub_distrib]
      ring
    rw [lin,lh,lk]
    split_ifs <;> grind
  have nz : 2 * (e : ℝ) ≠ 0 := by
    rw [← hand]
    exact (sum_pos (fun i _ => pos i) ⟨a,mem_univ _⟩).ne'
  let f := fun x => (h-k) x / (2 * e)
  have unit (x) : lap A f x = if x = a then 1 else if x = b then -1 else 0 := by
    have lin : lap A f x = lap A (h-k) x / (2 * e) := by
      simp only [lap,f,← mul_div_assoc,← sum_div,sub_div]
    rw [lin,net,mul_div_cancel_left₀ _ nz]
  have drop := res f unit
  simp only [f,Pi.sub_apply,hb.1,ka.1,sub_zero,zero_sub, neg_div,sub_neg_eq_add,← add_div] at drop
  exact ((div_eq_iff nz).mp drop).trans (mul_comm _ _)

end Arche.Lessons.MarkovChains.Commute
