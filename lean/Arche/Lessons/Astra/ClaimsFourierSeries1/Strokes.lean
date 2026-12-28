import Arche.Lessons.Astra.ClaimsFourierSeries1.Canon

namespace Arche.Lessons.Astra.ClaimsFourierSeries1.Strokes

open Finset ZMod AddChar Arche.Lessons.Astra.ClaimsFourierSeries1
open Canon Factors
open scoped ComplexConjugate
noncomputable section
variable {n : ℕ} [NeZero n]

lemma silence (A B : Finset (ZMod n)) (h : Fills A B) (ha : A.card = 3) :
    ∃ k : ZMod n, k ≠ 0 ∧ share A k = 0 := by
  by_contra! hn
  obtain ⟨hc, hf⟩ := (Canon.certificate A B).mp h
  rw [ha] at hc
  let g := fun x : ZMod n => if x ∈ B then (3:ℂ) else 0
  have hg : g = 1 := by
    apply bij.1
    funext k
    have eg : factor g k = share B k * 3 := by
      simp [factor, g, share, sum_mul, mul_ite]
    rw [eg]
    by_cases h0 : k = 0
    · rw [h0, dc]
      have e : factor (1 : ZMod n → ℂ) 0 = n := by
        simp [factor, map_zero_eq_one, ZMod.card]
      rw [e, mul_comm]
      exact_mod_cast hc
    · rw [flat k h0, (hf k h0).resolve_left (hn k h0), zero_mul]
  have := congrFun hg 0
  simp only [g, Pi.one_apply] at this
  split at this <;> norm_num at this

lemma thirds (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : 1 + u + v = 0) :
    u^3 = 1 ∧ v^3 = 1 ∧ u ≠ 1 ∧ v ≠ 1 ∧ u ≠ v := by
  have h' : 1 + conj u + conj v = 0 := by simpa using congrArg conj h
  have e : u * conj u = 1 := by rw [Complex.mul_conj', hu]; norm_num
  have f : v * conj v = 1 := by rw [Complex.mul_conj', hv]; norm_num
  have uv : u*v = 1 := by linear_combination u*v*h' - v*e - u*f - h
  have a : u^2+u+1 = 0 := by linear_combination u*h - uv
  have b : v^2+v+1 = 0 := by linear_combination v*h - uv
  refine ⟨by linear_combination (u-1)*a, by linear_combination (v-1)*b, ?_, ?_, ?_⟩
  · rintro rfl
    norm_num at a
  · rintro rfl
    norm_num at b
  · rintro rfl
    have : (3:ℂ) = 0 := by linear_combination (2*u-1)*h - 4*uv
    norm_num at this

lemma triple (x : ZMod n) (h : stdAddChar x ^ 3 = 1) : 3*x = 0 := by
  apply injective_stdAddChar
  rw [map_zero_eq_one, ← h, ← map_nsmul_eq_pow, nsmul_eq_mul]
  norm_num

theorem certificate (a b : ℤ) (cop : IsCoprime a b)
    (B : Finset (ZMod n)) (ha : (a : ZMod n) ≠ 0) (hb : (b : ZMod n) ≠ 0)
    (hab : (a : ZMod n) ≠ b) (h : Fills {0, (a : ZMod n), (b : ZMod n)} B) :
    (a % 3 = 1 ∧ b % 3 = 2) ∨ (a % 3 = 2 ∧ b % 3 = 1) := by
  obtain ⟨k, _, hk⟩ := silence _ _ h (by simp [ha.symm, hb.symm, hab])
  let u := stdAddChar ((a : ZMod n) * k)
  let v := stdAddChar ((b : ZMod n) * k)
  have hs : 1 + u + v = 0 := by
    simpa [share, ha.symm, hb.symm, hab, map_zero_eq_one, u, v, add_assoc] using hk
  obtain ⟨hu,hv,nu,nv,ne⟩ := thirds u v (Circle.norm_coe _) (Circle.norm_coe _) hs
  have ta := triple _ hu
  have tb := triple _ hv
  obtain ⟨s,t,st⟩ := cop
  have st' : (s:ZMod n)*a + (t:ZMod n)*b = 1 := by
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_one] using congrArg (fun z : ℤ => (z : ZMod n)) st
  have tk : 3*k = 0 := by
    linear_combination (s:ZMod n)*ta + (t:ZMod n)*tb - 3*k*st'
  have zero (x : ℤ) (hx : x % 3 = 0) : (x : ZMod n) * k = 0 := by
    obtain ⟨y,rfl⟩ := Int.dvd_of_emod_eq_zero hx
    push_cast
    linear_combination (y:ZMod n)*tk
  have na : a % 3 ≠ 0 := fun hh => nu (by unfold u; rw [zero a hh, map_zero_eq_one])
  have nb : b % 3 ≠ 0 := fun hh => nv (by unfold v; rw [zero b hh, map_zero_eq_one])
  have nab : a % 3 ≠ b % 3 := by
    intro he
    have hz := zero (a-b) (by omega)
    rw [Int.cast_sub, sub_mul, sub_eq_zero] at hz
    exact ne (congrArg stdAddChar hz)
  omega

end
end Arche.Lessons.Astra.ClaimsFourierSeries1.Strokes
