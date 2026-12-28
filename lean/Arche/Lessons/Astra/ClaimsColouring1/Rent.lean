import Arche.Lessons.Matchings.ErdosKoRado

namespace Arche.Lessons.Astra.ClaimsColouring1.Rent
open Finset Arche.Lessons.Matchings.ErdosKoRado Arche.Lessons.Matchings.Sperner
open scoped Classical
noncomputable section

def cards (n k : ℕ) := (univ : Finset (Fin n)).powersetCard k
def boxes (n k : ℕ) := (cards n k).powerset.filter Meet

def Cover (n k : ℕ) (w : Family n → ℝ) :=
  (∀ F ∈ boxes n k, 0 ≤ w F) ∧
  ∀ s ∈ cards n k, 1 ≤ ∑ F ∈ boxes n k, if s ∈ F then w F else 0

def costs (n k : ℕ) := {r : ℝ | ∃ w, Cover n k w ∧ (∑ F ∈ boxes n k, w F) = r}

variable {n k : ℕ}

lemma valid (hk : 1 ≤ k) (a : Fin n) : star a k ∈ boxes n k := by
  exact mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), (sharpStar a hk).2.1⟩

def price (k : ℕ) (F : Family n) :=
  ∑ a : Fin n, if star a k = F then 1/(k:ℝ) else 0

lemma upper (hk : 1 ≤ k) : (n:ℝ)/k ∈ costs n k := by
  have hpos : 0 < (k:ℝ) := by exact_mod_cast hk
  refine ⟨price k,⟨fun F _ => by unfold price; positivity,?_⟩,?_⟩
  · intro s hs
    have hcard := (mem_powersetCard.mp hs).2
    apply le_of_eq
    unfold price
    simp_rw [ite_sum_zero]
    rw [sum_comm]
    have calcOne (a : Fin n) :
        (∑ F ∈ boxes n k, if s ∈ F then (if star a k = F then 1/(k:ℝ) else 0) else 0) =
          if a ∈ s then 1/(k:ℝ) else 0 := by
      rw [sum_eq_single_of_mem (star a k) (valid hk a)]
      · simp [Arche.Lessons.Matchings.ErdosKoRado.star,hcard]
      · intro F _ ne
        simp [Ne.symm ne]
    simp_rw [calcOne]
    rw [← sum_filter]
    simp [hcard,hpos.ne']
  · unfold price
    rw [sum_comm]
    simp [valid hk,div_eq_mul_inv]


lemma minimumCost (hk : 1 ≤ k) (hn : 2*k ≤ n) : IsLeast (costs n k) ((n:ℝ)/k) := by
  refine ⟨upper hk,?_⟩
  rintro _ ⟨w,⟨hw,cover⟩,rfl⟩
  have one (F : Family n) (hf : F ∈ boxes n k) :
      (∑ s ∈ cards n k, if s ∈ F then w F else 0) ≤
        ((n-1).choose (k-1) : ℝ) * w F := by
    obtain ⟨sub,hf'⟩ := mem_filter.mp hf
    have hs : F ⊆ cards n k := mem_powerset.mp sub
    have cap := (katona hk hn F (fun s h => (mem_powersetCard.mp (hs h)).2) hf').1
    rw [← sum_filter,show (cards n k).filter (· ∈ F) = F by
      ext s; rw [mem_filter,and_iff_right_of_imp (fun e => hs e)],sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast cap) (hw F hf)
  have bound : (n.choose k : ℝ) ≤ ((n-1).choose (k-1) : ℝ) * ∑ F ∈ boxes n k, w F := by
    have h := sum_le_sum cover
    rw [sum_comm] at h
    rw [mul_sum]
    have total := h.trans (sum_le_sum one)
    simpa [cards] using total
  have pos : 0 < ((n-1).choose (k-1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k-1 ≤ n-1)
  have eq : (n:ℝ) * ((n-1).choose (k-1) : ℝ) = n.choose k * (k:ℝ) := by
    have h := Nat.add_one_mul_choose_eq (n-1) (k-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.sub_add_cancel hk] at h
    exact_mod_cast h
  apply (mul_le_mul_iff_right₀ pos).mp
  rw [← mul_div_assoc,mul_comm _ (n:ℝ),eq,mul_div_cancel_right₀ _ (by positivity)]
  exact bound

theorem certificate : IsLeast (costs 200 90) (200/90) := by
  exact_mod_cast minimumCost (n := 200) (k := 90) (by decide) (by decide)
end
end Arche.Lessons.Astra.ClaimsColouring1.Rent
