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

def Obtains (g x : ℚ) : Prop := ∃ a s : ℤ, ¬ 3 ∣ s ∧ x = (a : ℚ) / s * g

def Enough (g : ℚ) : Prop := ∀ x ∈ M, Obtains g x

private theorem scale (u v : ℤ) (hu : ¬ 3 ∣ u) (hv : ¬ 3 ∣ v) :
    Enough ((u : ℚ) / v * (1 / 3)) := by
  intro x hx
  obtain ⟨c,d,hd,he⟩ := times_prime Nat.prime_three hx
  have hd' : ¬ (3 : ℤ) ∣ d := by exact_mod_cast hd
  refine ⟨c*v, (d : ℤ)*u, fun h => ((by norm_num : Prime (3 : ℤ)).dvd_mul.mp h).elim hd' hu, ?_⟩
  have hu0 : (u : ℚ) ≠ 0 := Int.cast_ne_zero.mpr fun h => hu (h ▸ dvd_zero _)
  have hv0 : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr fun h => hv (h ▸ dvd_zero _)
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr fun h => hd (h ▸ dvd_zero _)
  norm_num at he
  push_cast
  field_simp at he ⊢
  linear_combination he

private theorem fails (v : ℤ) (hv : ¬ 3 ∣ v) : ¬ Obtains (1 / (v : ℚ)) (1 / 3) := by
  rintro ⟨a,s,hs,h⟩
  have hv0 : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr fun e => hv (e ▸ dvd_zero _)
  have hs0 : (s : ℚ) ≠ 0 := Int.cast_ne_zero.mpr fun e => hs (e ▸ dvd_zero _)
  have h' : (s : ℚ) * v = 3 * a := by
    field_simp at h
    linarith
  have he : s * v = 3 * a := by exact_mod_cast h'
  exact ((by norm_num : Prime (3 : ℤ)).dvd_mul.mp ⟨a, he⟩).elim hs hv

theorem one_for_all_near_three :
    (∀ x : ℚ, x ∈ M ↔ ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ x.den) ∧
    (1 / 3 : ℚ) ∈ M ∧ (1 / 6 : ℚ) ∈ M ∧ (1 : ℚ) ∈ M ∧
    (5 / 3 : ℚ) ∈ M ∧ (1 / 2 : ℚ) ∈ M ∧
    (∀ u v : ℤ, ¬ 3 ∣ u → ¬ 3 ∣ v → Enough ((u : ℚ) / v * (1 / 3))) ∧
    ¬ Obtains 1 (1 / 3) ∧ ¬ Obtains (1 / 2) (1 / 3) ∧
    Enough (1 / 3) ∧ Enough (1 / 6) ∧ ¬ Enough 1 ∧ Enough (5 / 3) ∧ ¬ Enough (1 / 2) := by
  have hm : (1 / 3 : ℚ) ∈ M := by simpa using inv_mem Nat.prime_three
  have h1 : ¬ Obtains 1 (1 / 3) := by simpa using fails 1 (by decide)
  have h2 : ¬ Obtains (1 / 2) (1 / 3) := by simpa using fails 2 (by decide)
  refine ⟨reduced, hm, ⟨1,6,(good_prime Nat.prime_two).lcm (good_prime Nat.prime_three),by norm_num⟩,
    ⟨1,1,good_one,by norm_num⟩, ⟨5,3,good_prime Nat.prime_three,by norm_num⟩,
    by simpa using inv_mem Nat.prime_two, scale,h1,h2,?_,?_,fun h => h1 (h _ hm),?_,
    fun h => h2 (h _ hm)⟩
  · simpa using scale 1 1 (by decide) (by decide)
  · convert scale 1 2 (by decide) (by decide) using 1
    norm_num
  · convert scale 5 1 (by decide) (by decide) using 1
    norm_num

end Arche.Lessons.Astra.ClaimsDevRingNearCheckingBringASolution2.Fractions
