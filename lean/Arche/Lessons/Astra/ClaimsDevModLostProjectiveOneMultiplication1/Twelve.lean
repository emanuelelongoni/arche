import Arche.Lessons.Astra.ClaimsDevModLostProjectiveOneMultiplication1.General

namespace Arche.Lessons.Astra.ClaimsDevModLostProjectiveOneMultiplication1.Twelve
open General

lemma cyclic (n m : ℕ) (hm : 0 < m) (h : m ∣ n) [Module (ZMod n) (ZMod m)] :
    Module.Projective (ZMod n) (ZMod m) ↔ (n/m).Coprime m := by
  let g := (ZMod.castHom h (ZMod m)).toAddMonoidHom.toZModLinearMap n
  have surj : Function.Surjective g := ZMod.castHom_surjective h
  rw [Module.Projective.iff_split_of_projective g surj, ← criterion hm h]
  constructor
  · rintro ⟨s,hs⟩
    refine ⟨s 1, LinearMap.congr_fun hs 1, ?_⟩
    rw [← nsmul_eq_mul, ← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]
  · rintro ⟨e,he,hk⟩
    let s : ZMod m →+ ZMod n :=
      ZMod.lift m ⟨zmultiplesHom (ZMod n) e, by simpa [zsmul_eq_mul] using hk⟩
    refine ⟨s.toZModLinearMap n, ?_⟩
    ext x
    obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
    change ZMod.castHom h (ZMod m) (s (a : ZMod m)) = (a : ZMod m)
    have es : s (a : ZMod m) = (a : ZMod n) * e := by simp [s, zsmul_eq_mul]
    rw [es, map_mul, he, mul_one, map_intCast]

def multiples (e : ZMod 12) := Finset.univ.image fun r : ZMod 12 => r * e

lemma groupSize (e : ZMod 12) :
    Nat.card (Ideal.span ({e} : Set (ZMod 12))) = (multiples e).card := by
  have eq : (Ideal.span ({e} : Set (ZMod 12)) : Set (ZMod 12)) = ↑(multiples e) := by
    ext x
    simp [Ideal.mem_span_singleton, multiples, dvd_def, mul_comm, eq_comm]
  change Nat.card ↥(Ideal.span ({e} : Set (ZMod 12)) : Set (ZMod 12)) = _
  rw [eq]
  change Nat.card ↥(multiples e) = _
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]

theorem certificate :
    (∀ m : ℕ, m ∣ 12 → Nonempty (Module (ZMod 12) (ZMod m)) ∧
      ∀ [Module (ZMod 12) (ZMod m)], Module.Projective (ZMod 12) (ZMod m) ↔
        m = 1 ∨ m = 3 ∨ m = 4 ∨ m = 12) ∧
    (∀ e : ZMod 12, e*e = e ↔ e = 0 ∨ e = 1 ∨ e = 4 ∨ e = 9) ∧
    Nat.card (Ideal.span ({0} : Set (ZMod 12))) = 1 ∧
    Nat.card (Ideal.span ({1} : Set (ZMod 12))) = 12 ∧
    Nat.card (Ideal.span ({4} : Set (ZMod 12))) = 3 ∧
    Nat.card (Ideal.span ({9} : Set (ZMod 12))) = 4 := by
  refine ⟨?_, by decide +kernel, ?_⟩
  · intro m h
    refine ⟨⟨Module.compHom (ZMod m) (ZMod.castHom h (ZMod m))⟩, ?_⟩
    intro inst
    have hm := Nat.pos_of_dvd_of_pos h (by decide)
    have hu := Nat.le_of_dvd (by decide) h
    rw [cyclic _ _ hm h]
    interval_cases m <;> first | decide | contradiction
  · simp only [groupSize]
    decide +kernel

end Arche.Lessons.Astra.ClaimsDevModLostProjectiveOneMultiplication1.Twelve
