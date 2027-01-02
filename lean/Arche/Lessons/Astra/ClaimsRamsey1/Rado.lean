import Arche.Lessons.Astra.ClaimsRamsey1.Last
import Arche.Lessons.Astra.ClaimsRamsey1.Steps

namespace Arche.Lessons.Astra.ClaimsRamsey1.Rado
open Finset Last

lemma signed (a b : ℤ) (ha : a ≠ 0) {c : ℕ} (hc : 0 < c) (f : ℕ → Fin c) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ f x = f y ∧ f y = f z ∧
      a*((x:ℤ)-y) + b*z = 0 := by
  by_cases hb : b = 0
  · exact ⟨1,1,1,by simp [hb]⟩
  obtain ⟨_,h⟩ := Steps.step a.natAbs b.natAbs c (by omega) (by omega) hc
  obtain ⟨x,y,z,hx,_,hy,_,hz,_,e,g,t⟩ := h f
  have u : |a| * ((x:ℤ)-y) = |b| * z := by
    have r := congrArg (fun n : ℕ => (n:ℤ)) t
    push_cast at r
    rw [mul_sub]
    linarith
  rcases le_total 0 a with p|p <;> rcases le_total 0 b with q|q
  · rw [abs_of_nonneg p,abs_of_nonneg q] at u
    exact ⟨y,x,z,hy,hx,hz,e.symm,e.trans g,by linear_combination -u⟩
  · rw [abs_of_nonneg p,abs_of_nonpos q] at u
    exact ⟨x,y,z,hx,hy,hz,e,g,by linear_combination u⟩
  · rw [abs_of_nonpos p,abs_of_nonneg q] at u
    exact ⟨x,y,z,hx,hy,hz,e,g,by linear_combination -u⟩
  · rw [abs_of_nonpos p,abs_of_nonpos q] at u
    exact ⟨y,x,z,hy,hx,hz,e.symm,e.trans g,by linear_combination u⟩

theorem certificate {n : ℕ} (hn : 0 < n) (a : Fin n → ℤ) (ha : ∀ i, a i ≠ 0) :
    Regular a ↔ ∃ s : Finset (Fin n), s.Nonempty ∧ ∑ i ∈ s, a i = 0 := by
  refine ⟨necessary hn a,?_⟩
  rintro ⟨s,⟨j,hj⟩,hs⟩ c hc f
  obtain ⟨x,y,z,hx,hy,hz,e,g,t⟩ := signed (a j) (∑ i ∈ sᶜ, a i) (ha j) hc f
  let w (i : Fin n) := if i ∈ s then (if i = j then x else y) else z
  have same (i : Fin n) : f (w i) = f y := by unfold w; split_ifs <;> simp [e,g]
  refine ⟨w,fun i => ?_,fun i k => (same i).trans (same k).symm,?_⟩
  · unfold w; split_ifs <;> assumption
  rw [← sum_add_sum_compl s,← add_sum_erase _ _ hj]
  have h : ∑ i ∈ s.erase j, a i = -a j := by
    rw [← add_sum_erase _ _ hj] at hs
    omega
  have h₁ : ∑ i ∈ s.erase j, a i * (w i : ℤ) = -a j * y := by
    rw [← h,sum_mul]
    apply sum_congr rfl
    intro i hi
    obtain ⟨ne,mem⟩ := mem_erase.mp hi
    simp [w,mem,ne]
  have h₂ : ∑ i ∈ sᶜ, a i * (w i : ℤ) = (∑ i ∈ sᶜ, a i) * z := by
    rw [sum_mul]
    apply sum_congr rfl
    intro i hi
    simp [w,mem_compl.mp hi]
  rw [h₁,h₂,show w j = x by simp [w,hj]]
  linear_combination t
end Arche.Lessons.Astra.ClaimsRamsey1.Rado
