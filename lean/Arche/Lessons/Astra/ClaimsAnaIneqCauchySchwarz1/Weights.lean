import Mathlib

namespace Arche.Lessons.Astra.ClaimsAnaIneqCauchySchwarz1.Weights
noncomputable section
open Real Finset

abbrev ListOf (n : ℕ) := Fin n → ℝ
variable {n : ℕ}

def options (a b : ListOf n) : Fin 4 → ListOf n × ListOf n :=
  ![(a,b), (a,fun i => 1 / b i), (fun i => a i / √(b i), fun i => √(b i)),
    (fun i => a i ^ 2 / b i, fun _ => 1)]

def sides (u v : ListOf n) : ℝ × ℝ :=
  ((∑ i, u i * v i)^2, (∑ i, u i^2) * (∑ i, v i^2))

def target (a b : ListOf n) : ℝ × ℝ :=
  ((∑ i, a i)^2, ∑ i, a i^2 / b i)

lemma split (a b : ListOf n) (hb : ∀ i, 0 < b i) (hs : ∑ i, b i = 1) :
    let u := (options a b 2).1
    let v := (options a b 2).2
    (∀ i, u i * v i = a i) ∧ (∑ i, u i^2) = ∑ i, a i^2 / b i ∧
    (∑ i, v i^2) = 1 ∧ sides u v = target a b ∧ (∑ i, a i)^2 ≤ ∑ i, a i^2 / b i := by
  let u := fun i => a i / √(b i)
  let v := fun i => √(b i)
  have h (i) : u i * v i = a i := div_mul_cancel₀ _ (sqrt_pos_of_pos (hb i)).ne'
  have hu : (∑ i, u i^2) = ∑ i, a i^2 / b i :=
    sum_congr rfl fun i _ => by rw [show u i = a i / √(b i) from rfl, div_pow,sq_sqrt (hb i).le]
  have hv : (∑ i, v i^2) = 1 := (sum_congr rfl fun i _ => sq_sqrt (hb i).le).trans hs
  refine ⟨h,hu,hv,?_,?_⟩
  · change sides u v = target a b
    simp only [sides,target,h,hu,hv,mul_one]
  · simpa only [h,hu,hv,mul_one] using sum_mul_sq_le_sq_mul_sq univ u v

/-- At a = (1,1), b = (1/3,2/3), none of the other three choices even
produces a common multiple of the requested two sides. -/
lemma wrong (j : Fin 4) (hj : j ≠ 2) :
    let a : ListOf 2 := ![1,1]
    let b : ListOf 2 := ![1/3,2/3]
    let p := options a b j
    let r := sides p.1 p.2
    let t := target a b
    (∀ i, 0 < b i) ∧ ∑ i, b i = 1 ∧ r.1 * t.2 ≠ r.2 * t.1 := by
  fin_cases j <;> first | exact (hj rfl).elim | norm_num [options,sides,target,Fin.sum_univ_two,Fin.forall_fin_two]

theorem choose_lists (j : Fin 4) :
    (∀ (n : ℕ) (a b : ListOf n), (∀ i, 0 < b i) → ∑ i, b i = 1 →
      sides (options a b j).1 (options a b j).2 = target a b) ↔ j = 2 := by
  constructor
  · intro h
    by_contra hj
    obtain ⟨hp,hs,ne⟩ := wrong j hj
    have e := h 2 ![1,1] ![1/3,2/3] hp hs
    apply ne
    rw [e,mul_comm]
  · rintro rfl n a b hb hs
    exact (split a b hb hs).2.2.2.1

theorem two_denominators :
    IsLeast {r : ℝ | ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x+y = 1 ∧ r = 4/x + 25/y} 49 := by
  refine ⟨⟨2/7,5/7,by norm_num,by norm_num,by norm_num,by norm_num⟩,?_⟩
  rintro _ ⟨x,y,hx,hy,hs,rfl⟩
  have h := (split (n := 2) ![2,5] ![x,y]
    (by simpa [Fin.forall_fin_two] using And.intro hx hy)
    (by simpa [Fin.sum_univ_two] using hs)).2.2.2.2
  norm_num [Fin.sum_univ_two] at h
  exact h

end
end Arche.Lessons.Astra.ClaimsAnaIneqCauchySchwarz1.Weights
