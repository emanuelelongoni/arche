import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsDevRingNearCompleteNameAnyElement2.Points

private lemma maximal (p : ℕ) (hp : p.Prime) (h : p ∣ 42) :
    (Ideal.span {(p : ZMod 42)}).IsMaximal := by
  let : Fact p.Prime := ⟨hp⟩
  let f := ZMod.castHom h (ZMod p)
  have he : Ideal.span {(p : ZMod 42)} = RingHom.ker f := by
    apply le_antisymm
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]
    intro x hx
    have hz : f (x.val : ZMod 42) = 0 := by rw [ZMod.natCast_zmod_val]; exact hx
    rw [map_natCast, ZMod.natCast_eq_zero_iff] at hz
    rw [Ideal.mem_span_singleton, ← ZMod.natCast_zmod_val x]
    exact Nat.cast_dvd_cast hz
  rw [he]
  exact RingHom.ker_isMaximal_of_surjective f (ZMod.castHom_surjective h)

theorem one_at_a_point :
    (∀ P : Ideal (ZMod 42), P.IsMaximal ↔
      P = Ideal.span {2} ∨ P = Ideal.span {3} ∨ P = Ideal.span {7}) ∧
    (∀ e : ℤ, 0 ≤ e → e < 42 →
      (e % 2 = 1 ∧ e % 3 = 0 ∧ e % 7 = 0 ↔ e = 21) ∧
      (e % 2 = 0 ∧ e % 3 = 1 ∧ e % 7 = 0 ↔ e = 28) ∧
      (e % 2 = 0 ∧ e % 3 = 0 ∧ e % 7 = 1 ↔ e = 36)) ∧
    (21+28+36 : ℤ) = 85 ∧ (85 : ZMod 42) = 1 := by
  refine ⟨fun P => ?_,by intros; omega,by decide,by decide⟩
  have a := maximal 2 (by decide) (by decide)
  have b := maximal 3 (by decide) (by decide)
  have c := maximal 7 (by decide) (by decide)
  norm_num at a b c
  constructor
  · intro hm
    have hz : (2*(3*7) : ZMod 42) ∈ P := by
      rw [show (2*(3*7) : ZMod 42) = 0 by decide]
      exact P.zero_mem
    rcases hm.isPrime.mem_or_mem hz with h | h
    · exact .inl (a.eq_of_le hm.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr h)).symm
    rcases hm.isPrime.mem_or_mem h with k | k
    · exact .inr (.inl (b.eq_of_le hm.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr k)).symm)
    · exact .inr (.inr (c.eq_of_le hm.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr k)).symm)
  · rintro (rfl|rfl|rfl) <;> assumption

end Arche.Lessons.Astra.ClaimsDevRingNearCompleteNameAnyElement2.Points
