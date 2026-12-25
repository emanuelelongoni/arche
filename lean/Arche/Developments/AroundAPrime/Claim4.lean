import Arche.Lessons.First.W6Points.LocalPrime
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.AroundAPrime.Claim4

/-!
Certificate for the claim `m4` of `dev.ring.points.near.around-a-prime`, stated in "Back from all points".
`Localization P.primeCompl` is `R_P`, `Localization.mk a s` is the fraction `a/s`, and `P.ResidueField` is the residue
field of `P`.
-/

open Localization
open Arche.Lessons.First.W6Points

/-- The elements that kill `x`. -/
def killers {R : Type*} [CommRing R] (x : R) : Ideal R where
  carrier := {r | r * x = 0}
  zero_mem' := zero_mul x
  add_mem' := fun {r s} (hr : r * x = 0) (hs : s * x = 0) => by
    change (r + s) * x = 0
    rw [add_mul, hr, hs, add_zero]
  smul_mem' := fun c r (hr : r * x = 0) => by
    change c * r * x = 0
    rw [mul_assoc, hr, mul_zero]

theorem mem_killers {R : Type*} [CommRing R] {r x : R} : r ∈ killers x ↔ r * x = 0 := Iff.rfl

/-- The multiples of `2` are the only prime ideal of `ℤ/4`. -/
theorem prime_four (P : Ideal (ZMod 4)) : P.IsPrime ↔ P = Ideal.span {2} := by
  have mem (x : ZMod 4) : x ∈ Ideal.span {(2 : ZMod 4)} ↔ ∃ y, x = 2 * y := Ideal.mem_span_singleton
  constructor
  · intro hP
    have h2 : (2 : ZMod 4) ∈ P := by
      have h : (2 : ZMod 4) * 2 ∈ P := (show (2 : ZMod 4) * 2 = 0 by decide) ▸ P.zero_mem
      exact (hP.mem_or_mem h).elim id id
    refine le_antisymm (fun x hx => ?_) ((Ideal.span_singleton_le_iff_mem P).2 h2)
    rw [mem]
    have : ∀ x : ZMod 4, (∃ y, x = 2 * y) ∨ ∃ y, 1 = x + y * 2 := by decide
    refine (this x).resolve_right ?_
    rintro ⟨y, hy⟩
    exact hP.ne_top ((Ideal.eq_top_iff_one P).2 (hy ▸ P.add_mem hx (P.mul_mem_left y h2)))
  · rintro rfl
    refine ⟨(Ideal.ne_top_iff_one _).2 (by rw [mem]; decide), fun {x y} => ?_⟩
    rw [mem, mem, mem]
    revert x y
    decide

theorem two_six : ((Ideal.span {2} : Ideal (ZMod 6)) : Set (ZMod 6)) = {0, 2, 4} := by
  ext x
  rw [SetLike.mem_coe, Ideal.mem_span_singleton]
  change (∃ y, x = 2 * y) ↔ x = 0 ∨ x = 2 ∨ x = 4
  revert x
  decide

theorem three_six : ((Ideal.span {3} : Ideal (ZMod 6)) : Set (ZMod 6)) = {0, 3} := by
  ext x
  rw [SetLike.mem_coe, Ideal.mem_span_singleton]
  change (∃ y, x = 3 * y) ↔ x = 0 ∨ x = 3
  revert x
  decide

theorem prime_six (P : Ideal (ZMod 6)) : P.IsPrime ↔ P = Ideal.span {2} ∨ P = Ideal.span {3} := by
  rw [LocalPrime.primesSix, ← two_six, ← three_six, SetLike.coe_set_eq, SetLike.coe_set_eq]

/-- The maximal ideals of `ℤ/6` are the multiples of `2` and the multiples of `3`. -/
theorem maximal_six (P : Ideal (ZMod 6)) : P.IsMaximal ↔ P = Ideal.span {2} ∨ P = Ideal.span {3} := by
  rw [← prime_six]
  refine ⟨fun h => h.isPrime, fun hP => ?_⟩
  obtain ⟨M, hM, le⟩ := Ideal.exists_le_maximal P hP.ne_top
  have two : ∀ Q : Ideal (ZMod 6), Q.IsPrime → ¬ (2 ∈ Q ∧ 3 ∈ Q) := fun Q hQ h =>
    hQ.ne_top ((Ideal.eq_top_iff_one Q).2 (by
      have := Q.sub_mem h.2 h.1
      rwa [show (3 : ZMod 6) - 2 = 1 by decide] at this))
  have hM' := (prime_six M).1 hM.isPrime
  have key : P = M := by
    rcases (prime_six P).1 hP with h | h <;> rcases hM' with h' | h'
    · rw [h, h']
    · exact absurd ⟨le (h ▸ Ideal.mem_span_singleton_self _), h' ▸ Ideal.mem_span_singleton_self _⟩
        (two M hM.isPrime)
    · exact absurd ⟨h' ▸ Ideal.mem_span_singleton_self _, le (h ▸ Ideal.mem_span_singleton_self _)⟩
        (two M hM.isPrime)
    · rw [h, h']
  exact key ▸ hM

/-- The claim `m4`. -/
theorem certificate :
    -- `ℤ/4`
    ((∀ P : Ideal (ZMod 4), P.IsPrime ↔ P = Ideal.span {2}) ∧
      ∀ (P : Ideal (ZMod 4)) [P.IsPrime], algebraMap (ZMod 4) P.ResidueField 2 = 0 ∧
        (mk 2 1 : Localization P.primeCompl) ≠ 0) ∧
    -- `ℤ/6`
    ((∀ P : Ideal (ZMod 6), P.IsMaximal ↔ P = Ideal.span {2} ∨ P = Ideal.span {3}) ∧
      (∀ (P : Ideal (ZMod 6)) [P.IsPrime], P = Ideal.span {2} →
        Nonempty (Localization P.primeCompl ≃+* ZMod 2)) ∧
      (∀ (P : Ideal (ZMod 6)) [P.IsPrime], P = Ideal.span {3} →
        Nonempty (Localization P.primeCompl ≃+* ZMod 3)) ∧
      (2 : ZMod 6) * 3 = 0) ∧
    -- the elements that kill `2`, and those that kill `3`
    ((∀ r : ZMod 6, r ∈ killers 2 ↔ r * 2 = 0) ∧ (∀ r : ZMod 6, r ∈ killers 3 ↔ r * 3 = 0) ∧
      1 ∉ killers (2 : ZMod 6) ∧ 1 ∉ killers (3 : ZMod 6) ∧
      ∀ P : Ideal (ZMod 6), P.IsMaximal → ¬ (killers 2 ≤ P ∧ killers 3 ≤ P)) := by
  refine ⟨⟨prime_four, fun P hP => ⟨?_, ?_⟩⟩, ⟨maximal_six, fun P _ h => ?_, fun P _ h => ?_, by decide⟩,
    fun _ => mem_killers, fun _ => mem_killers, by rw [mem_killers]; decide, by rw [mem_killers]; decide, ?_⟩
  · rw [Ideal.algebraMap_residueField_eq_zero, (prime_four P).1 hP]
    exact Ideal.mem_span_singleton_self _
  · rw [Ne, LocalPrime.mk_zero_iff]
    rintro ⟨u, hu, h⟩
    refine hu ?_
    rw [(prime_four P).1 hP]
    rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    change ∃ y, u = 2 * y
    clear hu
    revert u
    decide
  · obtain ⟨e, -⟩ := (LocalPrime.atTwo P (h ▸ two_six)).2.1
    exact ⟨e⟩
  · obtain ⟨e, -⟩ := (LocalPrime.atThree P (h ▸ three_six)).2.1
    exact ⟨e⟩
  · rintro P hP ⟨h, h'⟩
    have h3 : (3 : ZMod 6) ∈ P := h (mem_killers.2 (by decide))
    have h2 : (2 : ZMod 6) ∈ P := h' (mem_killers.2 (by decide))
    exact hP.ne_top ((Ideal.eq_top_iff_one P).2 (by
      have := P.sub_mem h3 h2
      rwa [show (3 : ZMod 6) - 2 = 1 by decide] at this))

end Arche.Developments.AroundAPrime.Claim4
