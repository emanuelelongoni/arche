import Mathlib

namespace Arche.Lessons.Astra.ClaimsFourierSeries1.Factors

open Finset ZMod AddChar Function
noncomputable section

variable {n : ℕ} [NeZero n]

def factor (a : ZMod n → ℂ) (k : ZMod n) : ℂ :=
  ∑ m, stdAddChar (m*k) * a m

def rule (a z : ZMod n → ℂ) (j : ZMod n) : ℂ :=
  ∑ m, a m * z (j+m)

lemma bij : Bijective (factor (n := n)) := by
  have h : ∀ (a : ZMod n → ℂ) k, factor a k = dft a (-k) := by
    intro a k
    simp [factor, dft_apply]
  constructor
  · intro a b e
    apply dft.injective
    funext k
    simpa only [h, neg_neg] using congrFun e (-k)
  · intro b
    obtain ⟨a, ha⟩ := dft.surjective (fun k => b (-k))
    exact ⟨a, funext fun k => by simp [h, ha]⟩

lemma diagonal (a z : ZMod n → ℂ) (k : ZMod n) :
    dft (rule a z) k = factor a k * dft z k := by
  simp only [dft_apply, smul_eq_mul, rule, factor, mul_sum]
  simp only [sum_mul]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  refine Fintype.sum_equiv (Equiv.addRight m) _ _ fun j => ?_
  change _ = _ * (stdAddChar (-((j+m)*k)) * z (j+m))
  rw [show -(j*k) = m*k + -((j+m)*k) by ring, map_add_eq_mul]
  ring

lemma distinguishes : Injective (rule (n := n)) := by
  intro a b h
  obtain ⟨z,hz⟩ := (dft (N := n) (E := ℂ)).surjective 1
  apply bij.1
  funext k
  simpa only [diagonal, hz, Pi.one_apply, mul_one] using
    congrArg (fun r : (ZMod n → ℂ) → ZMod n → ℂ => dft (r z) k) h

lemma compose (a b : ZMod n → ℂ) :
    ∃ c, rule c = rule a ∘ rule b ∧ factor c = factor a * factor b := by
  obtain ⟨c, hc⟩ := bij.2 (factor a * factor b)
  refine ⟨c, ?_, hc⟩
  funext z
  apply dft.injective
  funext k
  simp only [comp_apply, diagonal, hc, Pi.mul_apply, mul_assoc]

lemma undo (a : ZMod n → ℂ) :
    Bijective (rule a) ↔ ∀ k, factor a k ≠ 0 := by
  constructor
  · intro h k hk
    obtain ⟨z,hz⟩ := (dft (N := n) (E := ℂ)).surjective 1
    obtain ⟨w,rfl⟩ := h.2 z
    simpa [diagonal, hk] using congrFun hz k
  · intro h
    obtain ⟨b,hb⟩ := bij.2 (fun k => (factor a k)⁻¹)
    have l : LeftInverse (rule b) (rule a) := by
      intro z
      apply dft.injective
      funext k
      rw [diagonal, diagonal, hb, inv_mul_cancel_left₀ (h k)]
    have r : RightInverse (rule b) (rule a) := by
      intro z
      apply dft.injective
      funext k
      rw [diagonal, diagonal, hb, mul_inv_cancel_left₀ (h k)]
    exact ⟨l.injective, r.surjective⟩

def mid (m : ZMod n) : ℂ :=
  (if m = 0 then 1/2 else 0) + (if m = 1 then 1/2 else 0)

lemma midpoint (z : ZMod n → ℂ) (j : ZMod n) :
    rule mid z j = (z j + z (j+1))/2 := by
  simp [rule, mid, add_mul, sum_add_distrib, ite_mul]
  ring

lemma midfactor (k : ZMod n) : factor mid k = (1 + stdAddChar k)/2 := by
  simp [factor, mid, mul_add, sum_add_distrib, mul_ite, map_zero_eq_one]
  ring

lemma mid_iff : Bijective (rule (mid (n := n))) ↔ Odd n := by
  rw [undo]
  constructor
  · intro h
    by_contra hn
    obtain ⟨m,hm⟩ := Nat.not_odd_iff_even.mp hn
    let k : ZMod n := m
    have hne : k ≠ 0 := by
      have := NeZero.ne n
      exact fun hk => (Nat.not_dvd_of_pos_of_lt (by omega : 0 < m) (by omega : m < n))
        ((natCast_eq_zero_iff m n).mp hk)
    have h2 : k+k = 0 := by
      unfold k
      rw [← Nat.cast_add, ← hm, ZMod.natCast_self]
    have e : (stdAddChar k)^2 = (1:ℂ)^2 := by
      rw [sq, ← map_add_eq_mul, h2, map_zero_eq_one, one_pow]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with e|e
    · exact hne (injective_stdAddChar (e.trans stdAddChar.map_zero_eq_one.symm))
    · exact h k (by rw [midfactor,e]; ring)
  · intro hn k hk
    rw [midfactor, div_eq_zero_iff] at hk
    have e : stdAddChar k = -1 := by
      rcases hk with h|h
      · linear_combination h
      · norm_num at h
    have ne : n • k = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    have := congrArg (stdAddChar (N := n)) ne
    rw [map_nsmul_eq_pow, e, hn.neg_one_pow, map_zero_eq_one] at this
    norm_num at this

theorem certificate (n : ℕ) [NeZero n] :
    Bijective (factor (n := n)) ∧ Injective (rule (n := n)) ∧
    (∀ (a b : ZMod n → ℂ), ∃ c, rule c = rule a ∘ rule b ∧ factor c = factor a * factor b) ∧
    (∀ a : ZMod n → ℂ, Bijective (rule a) ↔ ∀ k, factor a k ≠ 0) ∧
    (Bijective (fun z : ZMod n → ℂ => fun j => (z j + z (j+1))/2) ↔ Odd n) := by
  refine ⟨bij, distinguishes, compose, undo, ?_⟩
  simpa only [show rule (mid (n := n)) = fun z j => (z j + z (j+1))/2 from
    funext fun z => funext fun j => midpoint z j] using (mid_iff (n := n))

end
end Arche.Lessons.Astra.ClaimsFourierSeries1.Factors
