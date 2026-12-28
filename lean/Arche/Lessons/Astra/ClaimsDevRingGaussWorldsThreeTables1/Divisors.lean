import Arche.Lessons.Next.N1Gaussian.Worlds

namespace Arche.Lessons.Astra.ClaimsDevRingGaussWorldsThreeTables1.Divisors

open Arche.Lessons.Next.N1Gaussian.Worlds

theorem divisors (p : ℕ) (hp : p.Prime) :
    ((∃ z w : GaussianInt, (p : GaussianInt) ∣ z*w ∧ ¬ (p : GaussianInt) ∣ z ∧
        ¬ (p : GaussianInt) ∣ w) ↔ ∃ a : ℤ, (a : ZMod p)^2 = -1) ∧
    ((¬ ∃ a : ℤ, (a : ZMod p)^2 = -1) → ∀ r : R p, r ≠ 0 → ∃ s, r*s = 1) := by
  let : Fact p.Prime := ⟨hp⟩
  have inv (hn : ¬ ∃ a : ℤ, (a : ZMod p)^2 = -1) : ∀ r : R p, r ≠ 0 → ∃ s, r*s = 1 := by
    intro r hr
    obtain ⟨x,y,rfl⟩ := exists_el r
    have h : x^2 + y^2 ≠ 0 := by
      intro he
      by_cases hy : y = 0
      · have hx : x = 0 := by simpa [hy] using he
        exact hr (by rw [hx,hy,el_zero])
      obtain ⟨a,ha⟩ := ZMod.intCast_surjective (x/y)
      refine hn ⟨a, ?_⟩
      rw [ha, div_pow, div_eq_iff (pow_ne_zero 2 hy)]
      linear_combination he
    refine ⟨ι (x^2+y^2)⁻¹ * el x (-y), ?_⟩
    rw [mul_left_comm, el_conj, ← map_mul, inv_mul_cancel₀ h, map_one]
  have zero (z : G) : (p : G) ∣ z ↔ cl p z = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  refine ⟨⟨?_,?_⟩,inv⟩
  · rintro ⟨z,w,h,hn,hk⟩
    by_contra ht
    obtain ⟨s,hs⟩ := inv ht (cl p z) (mt (zero z).mpr hn)
    rw [zero,map_mul] at h
    apply hk
    rw [zero, ← one_mul (cl p w), ← hs, mul_comm (cl p z), mul_assoc,h,mul_zero]
  · rintro ⟨a,ha⟩
    refine ⟨⟨a,1⟩,⟨a,-1⟩,?_,?_,?_⟩
    · rw [zero,map_mul,cl_mk,cl_mk,Int.cast_neg,el_conj,ha,Int.cast_one,one_pow,neg_add_cancel,map_zero]
    · rw [zero,cl_mk,← el_zero,el_inj]
      simp
    · rw [zero,cl_mk,← el_zero,el_inj]
      simp

end Arche.Lessons.Astra.ClaimsDevRingGaussWorldsThreeTables1.Divisors
