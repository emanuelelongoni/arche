import Mathlib

namespace Arche.Lessons.Astra.TreatisesHalvesZero.Fields

open Polynomial Ideal

/-- For both quotients the same Bézout identity furnishes the inverse. -/
lemma fieldImage {R S : Type*} [CommRing R] [IsBezout R] [CommRing S]
    {p : R} (hp : Irreducible p) (φ : R →+* S) (surj : Function.Surjective φ)
    (ker : ∀ a, φ a = 0 ↔ p ∣ a) : IsField S := by
  refine ⟨⟨1,0,?_⟩,mul_comm,?_⟩
  · intro h
    exact hp.not_isUnit (isUnit_iff_dvd_one.mpr ((ker 1).mp ((map_one φ).trans h)))
  intro z hz
  obtain ⟨a,rfl⟩ := surj z
  obtain ⟨u,v,he⟩ := (hp.coprime_iff_not_dvd.mpr (mt (ker a).mpr hz)).symm
  have hh := congrArg φ he
  rw [map_add,map_mul,map_mul,(ker p).mpr dvd_rfl,mul_zero,add_zero,map_one] at hh
  exact ⟨φ u,(mul_comm _ _).trans hh⟩

lemma roots_bound {D : Type*} [CommRing D] [IsDomain D] (s : Finset D)
    (p : D[X]) (hp : p ≠ 0) (hs : ∀ x ∈ s, p.eval x = 0) :
    s.card ≤ p.natDegree := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨q,rfl⟩ := dvd_iff_isRoot.mpr (show p.IsRoot a from hs a (by simp))
    have hq : q ≠ 0 := right_ne_zero_of_mul hp
    have ht (x) (hx : x ∈ s) : q.eval x = 0 := by
      have h := hs x (Finset.mem_insert_of_mem hx)
      rw [eval_mul,eval_sub,eval_X,eval_C] at h
      exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (by rintro rfl; contradiction))
    rw [Finset.card_insert_of_notMem ha,natDegree_mul (X_sub_C_ne_zero _) hq,
      natDegree_X_sub_C]
    exact (Nat.add_le_add_right (ih q hq ht) 1).trans_eq (Nat.add_comm _ _)

theorem zero_field (p : ℕ) (hp : p.Prime) {K : Type*} [Field K]
    (f : K[X]) (hf : Irreducible f) (D : Type*) [CommRing D] [IsDomain D] :
    IsField (ZMod p) ∧ IsField (K[X] ⧸ Ideal.span {f}) ∧
    (∀ (q : D[X]), q ≠ 0 → ∀ s : Finset D, (∀ x ∈ s, q.eval x = 0) → s.card ≤ q.natDegree) ∧
    (∀ x : ZMod 8, x^2 - 1 = 0 ↔ x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 7) := by
  have h : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  exact ⟨fieldImage h.irreducible (Int.castRingHom (ZMod p)) ZMod.intCast_surjective
      (fun a => ZMod.intCast_zmod_eq_zero_iff_dvd a p),
    fieldImage hf (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
      (fun a => Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton),
    fun q hq s => roots_bound s q hq, by decide⟩

end Arche.Lessons.Astra.TreatisesHalvesZero.Fields
