import Arche.Lessons.Next.N1Near.Squarefree

namespace Arche.Lessons.Astra.ClaimsDevRingNearCheckingBringASolution2.Fractions

open Arche.Lessons.Next.N1Near.Squarefree
open Arche.Lessons.CommutativeRings
open LocalizedModule

/-- Membership may be checked on the reduced denominator. -/
theorem reduced (x : ℚ) : x ∈ M ↔ ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ x.den := by
  constructor
  · rintro ⟨a,b,hb,rfl⟩ p hp h
    apply hb.2 p hp
    apply h.trans
    have e := Int.natCast_dvd_natCast.mp (Rat.den_dvd a b)
    simpa [Rat.divInt_eq_div] using e
  · intro h
    exact ⟨x.num,x.den,⟨x.den_pos,h⟩,(Rat.num_div_den x).symm⟩

private theorem local_iso (p : ℕ) [hp : Fact p.Prime] :
    ∃ e : LocalizedModule (ideal p).primeCompl ℤ ≃ₗ[Localization (ideal p).primeCompl]
        LocalizedModule (ideal p).primeCompl M,
      Function.Injective e ∧ Function.Surjective e ∧
      ∀ a s, e (mk a s) = Localization.mk a s • gen p := by
  let v : M := ⟨1 / p,inv_mem hp.out⟩
  let f := LinearMap.toSpanSingleton ℤ M v
  have hinj : Function.Injective f := by
    intro a b h
    have hz : (a : ℚ) * (1 / p) = (b : ℚ) * (1 / p) := by
      simpa [f,v,zsmul_eq_mul] using congrArg Subtype.val h
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    exact_mod_cast mul_right_cancel₀ (one_div_ne_zero hp0) hz
  have hmk (a : ℤ) (s : (ideal p).primeCompl) :
      map (ideal p).primeCompl f (mk a s) = Localization.mk a s • gen p := by
    rw [map_mk,gen,mk_smul_mk,mul_one]
    rfl
  have hsurj : Function.Surjective (map (ideal p).primeCompl f) := by
    intro y
    obtain ⟨z,rfl⟩ := (iso p).surjective y
    induction z using Localization.induction_on with | _ z
    obtain ⟨a,s⟩ := z
    exact ⟨mk a s,hmk a s⟩
  let e := LinearEquiv.ofBijective (map (ideal p).primeCompl f)
    ⟨LocalizedModule.map_injective _ _ hinj,hsurj⟩
  exact ⟨e,e.injective,e.surjective,hmk⟩

theorem a_map_from_nowhere :
    (∀ x : ℚ, x ∈ M ↔ ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ x.den) ∧
    (∀ (P : Ideal ℤ) [P.IsMaximal],
      ∃ e : LocalizedModule P.primeCompl ℤ ≃ₗ[Localization P.primeCompl]
          LocalizedModule P.primeCompl M, Function.Injective e ∧ Function.Surjective e) ∧
    (∀ (p : ℕ) [hp : Fact p.Prime],
      ∃ e : LocalizedModule (ideal p).primeCompl ℤ ≃ₗ[Localization (ideal p).primeCompl]
          LocalizedModule (ideal p).primeCompl M,
        ∀ a s, e (mk a s) = Localization.mk a s • mk ⟨1 / p,inv_mem hp.out⟩ 1) ∧
    (¬ ∃ f : ℤ →ₗ[ℤ] M, ∀ (P : Ideal ℤ) [P.IsMaximal],
      Function.Bijective (map P.primeCompl f)) ∧
    IsEmpty (ℤ ≃ₗ[ℤ] M) ∧
    (∀ (R U V : Type*) [CommRing R] [AddCommGroup U] [Module R U]
      [AddCommGroup V] [Module R V] (f : U →ₗ[R] V),
      (∀ (P : Ideal R) [P.IsMaximal], Function.Bijective (map P.primeCompl f)) →
      Function.Bijective f ∧ ∃ e : U ≃ₗ[R] V, e.toLinearMap = f) := by
  refine ⟨reduced, ?_, ?_, fun ⟨f,h⟩ => no_map f h, ⟨fun e => not_iso.false e.symm⟩, ?_⟩
  · intro P hP
    obtain ⟨p,hp,rfl⟩ := maximal_eq P
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨e,hi,hs,_⟩ := local_iso p
    exact ⟨e,hi,hs⟩
  · intro p hp
    obtain ⟨e,_,_,he⟩ := local_iso p
    exact ⟨e,he⟩
  · intro R U V _ _ _ _ _ f h
    have hb : Function.Bijective f :=
      ⟨(LocalZero.maps f).1.mpr fun P _ => (h P).1,(LocalZero.maps f).2.mpr fun P _ => (h P).2⟩
    exact ⟨hb, LinearEquiv.ofBijective f hb, rfl⟩
