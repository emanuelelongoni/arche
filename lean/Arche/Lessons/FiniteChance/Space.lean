import Mathlib

noncomputable section
namespace Arche.Lessons.FiniteChance.Space
open Finset

variable {Ω : Type} [Fintype Ω]

structure Law (Ω : Type) [Fintype Ω] where
  w : Ω → ℝ
  pos : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1

variable (p : Law Ω)
def E (X : Ω → ℝ) := ∑ i, X i * p.w i

open Classical in
def P (A : Ω → Prop) := E p (fun i => if A i then 1 else 0)

def indep (X Y : Ω → ℝ) : Prop := ∀ x y,
  P p (fun i => X i = x ∧ Y i = y) =
  P p (fun i => X i = x) * P p (fun i => Y i = y)

def variance (X : Ω → ℝ) := E p fun i => (X i - E p X)^2

lemma linear (a b : ℝ) (X Y : Ω → ℝ) :
    E p (fun i => a * X i + b * Y i) = a * E p X + b * E p Y := by
  simp [E, add_mul, sum_add_distrib, mul_sum, mul_assoc]

lemma const (a : ℝ) : E p (fun _ => a) = a := by
  simp [E, ← mul_sum, p.total]

lemma sums {ι : Type} (s : Finset ι) (X : ι → Ω → ℝ) :
    E p (fun i => ∑ j ∈ s, X j i) = ∑ j ∈ s, E p (X j) := by
  simp only [E, sum_mul]
  exact sum_comm

lemma mono {X Y : Ω → ℝ} (h : ∀ i, X i ≤ Y i) : E p X ≤ E p Y :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (p.pos i)

lemma eventMono {A B : Ω → Prop} (h : ∀ i, A i → B i) : P p A ≤ P p B := by
  apply mono
  intro i
  by_cases a : A i
  · simp [a, h i a]
  · simp [a]
    split <;> norm_num

def uniform (Ω : Type) [Fintype Ω] [Nonempty Ω] : Law Ω where
  w _ := (Fintype.card Ω : ℝ)⁻¹
  pos _ := by positivity
  total := by simp [Fintype.card_ne_zero]

lemma uniformE [Nonempty Ω] (X : Ω → ℝ) :
    E (uniform Ω) X = (∑ i, X i) / Fintype.card Ω := by
  simp [E, uniform, div_eq_mul_inv, sum_mul]

lemma reaches [Nonempty Ω] (X : Ω → ℝ) : ∃ i, E p X ≤ X i := by
  obtain ⟨i, _, hi⟩ := exists_max_image univ X univ_nonempty
  exact ⟨i, (mono p (Y := fun _ => X i) fun j => hi j (mem_univ _)).trans_eq (const p _)⟩

lemma varIdentity (X : Ω → ℝ) :
    variance p X = E p (fun i => X i ^ 2) - E p X ^ 2 := by
  have t := linear p 1 (-2 * E p X) (fun i => X i ^ 2) X
  have u := linear p 1 (E p X ^ 2) (fun i => 1 * X i ^ 2 + -2 * E p X * X i) (fun _ => 1)
  rw [t, const] at u
  unfold variance
  convert u using 1
  · congr 1
    ext
    ring
  · ring

end Arche.Lessons.FiniteChance.Space
