import Arche.Lessons.Astra.NtClassOneTheLastOne1.Shared

namespace Arche.Lessons.Astra.NtClassOneTheLastOne1.Differences
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.NtClassOneTheLastOne1.Shared


variable {a b c g k j : ℂ}

/-- The cubic root singled out by the first of the three half-period values. -/
def mark (a b c : ℂ) : ℂ := 16*(b-c)^2 / ((c-a)*(a-b))

lemma mark_map (σ : Sym) (a b c : ℂ) : σ (mark a b c) = mark (σ a) (σ b) (σ c) := by
  simp [mark, map_ofNat]

lemma invariant_calc {d e f : ℂ} (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0)
    (hS : 4*(d^2-e*f) = 3*g) (hj : j = 1728*g^3 / (16*(d*e*f)^2)) :
    (16*d^2/(e*f)-16)^3 = j*(16*d^2/(e*f)) := by
  have hh : g = 4*(d^2-e*f)/3 := by linear_combination -hS/3
  rw [hj,hh]
  field_simp
  ring

lemma root (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hs : a+b+c = 0) (hg : g = 4*(a^2+a*b+b^2))
    (hj : j = 1728*g^3 / (16*((a-b)*(a-c)*(b-c))^2)) :
    (mark a b c-16)^3 = j * mark a b c := by
  have ec : c = -a-b := by linear_combination hs
  refine invariant_calc (g := g) (sub_ne_zero.mpr hbc) (sub_ne_zero.mpr hca) (sub_ne_zero.mpr hab) ?_ ?_
  · rw [hg,ec]; ring
  · rw [hj]
    congr 2
    ring

/-- A nontrivial rotation cannot fix the marked root. Equality
would force equal cubes of two differences. The linear factor then
forces a zero half-period value, the other factor forces g₂ = 0. -/
lemma different (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hs : a+b+c = 0) (hg : g = 4*(a^2+a*b+b^2)) (ng : g ≠ 0) (nc : c ≠ 0) :
    mark a b c ≠ mark b c a := by
  have n₁ := sub_ne_zero.mpr hab
  have n₂ := sub_ne_zero.mpr hbc
  have n₃ := sub_ne_zero.mpr hca
  intro he
  unfold mark at he
  field_simp at he
  have fact : ((b-c)-(c-a))*((b-c)^2+(b-c)*(c-a)+(c-a)^2) = 0 := by
    linear_combination he
  rcases mul_eq_zero.mp fact with h|h
  · apply nc; linear_combination (hs - h)/3
  · apply ng
    have hc : c = -a-b := by linear_combination hs
    rw [hc] at h
    linear_combination hg + 4*h/3

def num (g e x : ℂ) := (x-e)^2-(3*e^2-g/4)

/-- Duplication in the coordinates (℘,℘'). -/
lemma squared {x y e : ℂ} (hy : y ≠ 0) (hc : y^2 = 4*x^3-g*x-k)
    (he : 4*e^3-g*e-k = 0) :
    (num g e x/y)^2 = ((3*x^2-g/4)/y)^2-x-x-e := by
  unfold num
  rw [div_pow, div_pow]
  apply mul_left_cancel₀ (pow_ne_zero 2 hy)
  rw [mul_div_cancel₀ _ (pow_ne_zero 2 hy), mul_sub, mul_sub, mul_sub,
    mul_div_cancel₀ _ (pow_ne_zero 2 hy)]
  linear_combination (2*x+e) * (hc + he)

/-- Translation by a half period with value a. -/
lemma translate {x y r s e : ℂ} (hy : y ≠ 0) (hs : s ≠ 0) (hx : x ≠ a)
    (hp : (r-a)*(x-a) = 3*a^2-g/4)
    (hq : s = -(y/(x-a))*(r-x)-y)
    (he : e = a ∨ g = 4*(a^2+a*e+e^2)) :
    num g e r/s = (if e = a then 1 else -1) * (num g e x/y) := by
  have nx := sub_ne_zero.mpr hx
  have hv : s*(x-a) = -y*(r-a) := by rw [hq]; field_simp; ring
  apply (div_eq_iff hs).mpr
  apply mul_right_cancel₀ nx
  rw [mul_assoc _ s _, hv]
  split_ifs with h
  · subst e
    unfold num
    field_simp
    linear_combination 4*(r+x-2*a)*hp
  · have gg := he.resolve_left h
    unfold num
    field_simp
    rw [gg] at hp ⊢
    linear_combination 4*(r-x)*hp
end
end Arche.Lessons.Astra.NtClassOneTheLastOne1.Differences

