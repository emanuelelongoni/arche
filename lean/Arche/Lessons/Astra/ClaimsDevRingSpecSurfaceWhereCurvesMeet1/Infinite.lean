import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevRingSpecSurfaceWhereCurvesMeet1.Infinite
open Polynomial

lemma overPrime (f : ℤ[X]) (hf : 0 < f.natDegree) (p : ℕ) (hp : p.Prime)
    (h : ¬ (p : ℤ) ∣ f.leadingCoeff) :
    ∃ I : Ideal ℤ[X], I.IsPrime ∧ f ∈ I ∧ (p : ℤ[X]) ∈ I := by
  let : Fact p.Prime := ⟨hp⟩
  let r := Int.castRingHom (ZMod p)
  have hn : r f.leadingCoeff ≠ 0 :=
    mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
  have hd : 0 < (f.map r).natDegree := by
    rwa [natDegree_map_of_leadingCoeff_ne_zero r hn]
  obtain ⟨M,hm,hle⟩ := Ideal.exists_le_maximal (Ideal.span {f.map r})
    (fun e => hd.ne' (natDegree_eq_zero_of_isUnit (Ideal.span_singleton_eq_top.mp e)))
  refine ⟨M.comap (mapRingHom r),Ideal.comap_isPrime _ _,
    hle (Ideal.subset_span (Set.mem_singleton _)),?_⟩
  rw [Ideal.mem_comap,map_natCast,CharP.cast_eq_zero _ p]
  exact M.zero_mem

theorem certificate :
    (∀ f : ℤ[X], 0 < f.natDegree →
      {I : Ideal ℤ[X] | I.IsPrime ∧ f ∈ I}.Infinite) ∧
    (∀ I : Ideal ℤ[X], I.IsPrime → 2 ∈ I → 2*X + 1 ∉ I) := by
  constructor
  · intro f hf hfin
    let char := fun I : Ideal ℤ[X] => ringChar (ℤ[X] ⧸ I)
    obtain ⟨n,hn⟩ := (hfin.image char).bddAbove
    obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (n + f.leadingCoeff.natAbs + 1)
    have nz : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hf)
    have hnz := Int.natAbs_pos.mpr nz
    have hnd : ¬ (p : ℤ) ∣ f.leadingCoeff := by
      intro h
      have hle := Nat.le_of_dvd hnz (show p ∣ f.leadingCoeff.natAbs by
        simpa using Int.natAbs_dvd_natAbs.mpr h)
      omega
    obtain ⟨I,hi,hfI,hpI⟩ := overPrime f hf p pr hnd
    have hc : char I = p := CharP.ringChar_of_prime_eq_zero pr (by
      rw [← map_natCast (Ideal.Quotient.mk I),Ideal.Quotient.eq_zero_iff_mem]
      exact hpI)
    have hle : p ≤ n := hn ⟨I,⟨hi,hfI⟩,hc⟩
    omega
  · intro I hi h2 h
    have h1 := I.sub_mem h (I.mul_mem_right X h2)
    exact hi.one_notMem (by simpa using h1)

end Arche.Lessons.Astra.ClaimsDevRingSpecSurfaceWhereCurvesMeet1.Infinite
