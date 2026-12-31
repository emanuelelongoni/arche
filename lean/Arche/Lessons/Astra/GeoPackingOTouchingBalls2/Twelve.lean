import Arche.Lessons.Astra.GeoPackingOTouchingBalls2.Bound
import Arche.Lessons.Astra.GeoPackingOTouchingBalls2.Cap
import Arche.Lessons.Astra.GeoPackingOTouchingBalls2.Legendre

namespace Arche.Lessons.Astra.GeoPackingOTouchingBalls2.Twelve
open Finset Cap Arche.Lessons.Astra.GeoPackingOTouchingBalls2.Bound
open scoped RealInnerProductSpace

private lemma two (S T : ℝ) (l : 2*(7071/10000) ≤ S) (u : S^2 ≤ 2*(2+1)/2)
    (a : T ≤ 1/2 + S^2/(2+1))
    (b : T ≤ (S-(2-1)*(7071/10000))^2 + (2-1)*(7071/10000)^2) :
    1950*T-2225*S+2*599 < 270 := by
  have v : S ≤ 173206/100000 := by nlinarith
  by_cases h : S ≤ 167304/100000
  · linarith only [b,l,h, mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr h)]
  · linarith only [a,v,h, mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr v)]

private lemma three (S T : ℝ) (l : 3*(7071/10000) ≤ S) (u : S^2 ≤ 3*(3+1)/2)
    (a : T ≤ 1/2 + S^2/(3+1))
    (b : T ≤ (S-(3-1)*(7071/10000))^2 + (3-1)*(7071/10000)^2) :
    1400*T-1325*S+3*238 < 270 := by
  have v : S ≤ 244949/100000 := by nlinarith
  by_cases h : S ≤ 235703/100000
  · linarith only [b,l,h,mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr h)]
  · linarith only [a,v,h,mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr v)]

variable {N : ℕ} (x : Fin N → V) (hx : ∀ i, ‖x i‖ = 1)
  (hs : ∀ i j, i ≠ j → ⟪x i, x j⟫ ≤ 1/2)
include hx hs

lemma near (p : V) (hp : ‖p‖ = 1) (s : Finset (Fin N))
    (ha : ∀ i ∈ s, 70711/100000 < ⟪p,x i⟫) :
    ∑ i ∈ s, F (-⟪p,x i⟫) < 270 := by
  have cnt := Cap.count x hs p hp s ha
  have h := Cap.estimates x hx hs p hp s ha
  have bound (i) (hi : i ∈ s) := high _ (ha i hi).le
    ((real_inner_le_norm p (x i)).trans (by rw [hp,hx,one_mul]))
  interval_cases e : s.card
  · simp [card_eq_zero.mp e]
  · obtain ⟨i,rfl⟩ := card_eq_one.mp e
    simpa using (bound i (mem_singleton_self _)).1
  · refine lt_of_le_of_lt (sum_le_sum fun i hi => (bound i hi).2.1.le) ?_
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul,e,
      Nat.cast_ofNat] at h ⊢
    exact two _ _ h.1 h.2.1 h.2.2.1 h.2.2.2
  · refine lt_of_le_of_lt (sum_le_sum fun i hi => (bound i hi).2.2.le) ?_
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul,e,
      Nat.cast_ofNat] at h ⊢
    exact three _ _ h.1 h.2.1 h.2.2.1 h.2.2.2

lemma row (i : Fin N) : ∑ j, F ⟪x i,x j⟫ < 1365 := by
  let s := univ.erase i
  let P := fun j => 70711/100000 < ⟪-x i,x j⟫
  have h := near x hx hs (-x i) (by simp [hx]) (s.filter P) (fun _ hj => (mem_filter.mp hj).2)
  simp only [inner_neg_left, neg_neg] at h
  have h' : ∑ j ∈ s.filter (fun j => ¬ P j), F ⟪x i,x j⟫ ≤ 0 := by
    refine sum_nonpos fun j hj => ?_
    obtain ⟨hj,hp⟩ := mem_filter.mp hj
    simp only [P,inner_neg_left,not_lt] at hp
    exact low _ (by linarith) (hs i j (ne_of_mem_erase hj).symm)
  rw [← add_sum_erase _ _ (mem_univ i),real_inner_self_eq_norm_sq,hx,one_pow,
    show F 1 = 1095 by norm_num [F], ← sum_filter_add_sum_filter_not s P]
  linarith

theorem upper : N ≤ 12 := by
  by_contra! h
  have hn : (13:ℝ) ≤ N := by exact_mod_cast h
  have : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  have hi := sum_lt_sum_of_nonempty univ_nonempty fun i _ => row x hx hs i
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hi
  have hl : 105*(N : ℝ)^2 ≤ ∑ i, ∑ j, F ⟪x i,x j⟫ := Legendre.lower x hx
  nlinarith

end Arche.Lessons.Astra.GeoPackingOTouchingBalls2.Twelve
