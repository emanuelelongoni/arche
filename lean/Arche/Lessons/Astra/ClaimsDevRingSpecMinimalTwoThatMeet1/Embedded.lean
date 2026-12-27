import Arche.Lessons.Next.N1Shape.Minimal
import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevRingSpecMinimalTwoThatMeet1.Embedded

open Arche.Lessons.Next.N1Shape.Minimal

private theorem split (z : E) : ∃ u : E, z = (const z : E) + x * u := by
  have h : z - (const z : E) ∈ RingHom.ker const := by simp
  rw [ker_const, Ideal.mem_span_singleton] at h
  obtain ⟨u, hu⟩ := h
  exact ⟨u, by rw [← hu]; ring⟩

theorem normal (z : E) : ∃ c d : ℤ, z = (c : E) + d * x := by
  obtain ⟨u, h⟩ := split z
  obtain ⟨v, hv⟩ := split u
  refine ⟨const z, const u, ?_⟩
  calc
    z = (const z : E) + x * ((const u : E) + x * v) := h.trans (by rw [← hv])
    _ = _ := by linear_combination v * x_sq

theorem test (c d : ℤ) :
    (∃ w : E, w ≠ 0 ∧ ((c : E) + d * x) * w = 0) ↔ 5 ∣ c := by
  constructor
  · rintro ⟨w, hw, he⟩
    by_contra hn
    have hn' : c ≠ 0 := fun h => hn (h ▸ dvd_zero 5)
    have hz := congrArg const he
    have hx : const x = 0 := by simp [const]
    simp [hx, hn'] at hz
    have hm : w ∈ RingHom.ker const := hz
    rw [ker_const, Ideal.mem_span_singleton] at hm
    obtain ⟨u, rfl⟩ := hm
    obtain ⟨a,b,hab⟩ := (show Prime (5 : ℤ) by norm_num).coprime_iff_not_dvd.mpr hn
    have hE := congrArg (Int.castRingHom E) hab
    simp only [map_add, map_mul, map_one, map_ofNat, Int.coe_castRingHom] at hE
    apply hw
    linear_combination (a:E) * u * five_x + (b:E) * he - (b:E) * d * u * x_sq - x * u * hE
  · rintro ⟨k,rfl⟩
    refine ⟨x, x_ne_zero, ?_⟩
    push_cast
    linear_combination (k:E) * five_x + (d:E) * x_sq

theorem embedded :
    (∀ P : Ideal E, Arche.Lessons.Next.N1Shape.Minimal.IsMinimalPrime P ↔ P = Ideal.span {x}) ∧
    (5 : E) ∉ Ideal.span {x} ∧
    (∀ z : E, ∃ c d : ℤ, z = (c : E) + d * x) ∧
    (∀ c d : ℤ, (∃ w : E, w ≠ 0 ∧ ((c : E) + d * x) * w = 0) ↔ 5 ∣ c) ∧
    ∃ P : Ideal E, P.IsPrime ∧ ¬ Arche.Lessons.Next.N1Shape.Minimal.IsMinimalPrime P ∧
      ∀ z : E, z ∈ P ↔ ∃ w : E, w ≠ 0 ∧ z * w = 0 := by
  refine ⟨minimal_iff, five_notMem, normal, test, Ideal.comap const (Ideal.span {(5:ℤ)}),
    ?_, ?_, ?_⟩
  · have : (Ideal.span {(5:ℤ)}).IsPrime :=
      (Ideal.span_singleton_prime (by norm_num : (5:ℤ) ≠ 0)).mpr (by norm_num)
    exact Ideal.comap_isPrime _ _
  · intro h
    apply five_notMem
    rw [← (minimal_iff _).mp h, Ideal.mem_comap, Ideal.mem_span_singleton, map_ofNat]
  · intro z
    obtain ⟨c,d,rfl⟩ := normal z
    rw [test, Ideal.mem_comap, Ideal.mem_span_singleton]
    simp [show const x = 0 by simp [const]]

end Arche.Lessons.Astra.ClaimsDevRingSpecMinimalTwoThatMeet1.Embedded
