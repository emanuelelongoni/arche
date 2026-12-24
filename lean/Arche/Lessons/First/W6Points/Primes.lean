import Arche.Lessons.Rings.LocalisationClasses

/-!
# The prime ideals of a ring of fractions

Certificate for `ring.points.primes.proof`.  The ring `S⁻¹R` is Mathlib's `Localization S`, and
`mk a s` is the fraction `a / s`.  Fractions are compared by the certified test of
`ring.localisation.relation`: `a / s = b / t` exactly if `u (a t - b s) = 0` for some `u ∈ S`.
-/

namespace Arche.Lessons.First.W6Points.Primes

open Localization (mk)
open Arche.Rings.LocalisationClasses (test direct sum names zeroNeg unit identity)

variable {R : Type*} [CommRing R] (S : Submonoid R)

/-- The map `j : R → S⁻¹R`. -/
abbrev j : R →+* Localization S := algebraMap R (Localization S)

/-- `j a = a / 1`. -/
theorem j_eq (a : R) : j S a = mk a 1 := (Localization.mk_one_eq_algebraMap a).symm

/-- Step 1: the set `S⁻¹I = {a / s : a ∈ I, s ∈ S}` is an ideal. -/
def fractions (I : Ideal R) : Ideal (Localization S) where
  carrier := {x | ∃ a ∈ I, ∃ s : S, x = mk a s}
  zero_mem' := ⟨0, I.zero_mem, 1, (zeroNeg 0 1).1.symm⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, s, rfl⟩ ⟨b, hb, t, rfl⟩
    exact ⟨a * t + s * b, I.add_mem (I.mul_mem_right _ ha) (I.mul_mem_left _ hb), s * t,
      sum a b s t⟩
  smul_mem' := by
    rintro y _ ⟨a, ha, s, rfl⟩
    obtain ⟨r, t, rfl⟩ := names y
    exact ⟨r * a, I.mul_mem_left _ ha, t * s, Localization.mk_mul r a t s⟩

theorem mem_fractions (I : Ideal R) (x : Localization S) :
    x ∈ fractions S I ↔ ∃ a ∈ I, ∃ s : S, x = mk a s := Iff.rfl

/-- `a / 1 = (s / 1) (a / s)`. -/
theorem numerator (a : R) (s : S) : mk a 1 = mk (s : R) 1 * mk a s := by
  rw [Localization.mk_mul]
  apply direct
  simp only [Submonoid.coe_mul, Submonoid.coe_one]
  ring

/-- `a / s = (1 / s) (a / 1)`. -/
theorem divided (a : R) (s : S) : mk a s = mk 1 s * mk a 1 := by
  rw [Localization.mk_mul, one_mul, mul_one]

/-- Step 1: a fraction lies in `J` exactly if its numerator lies in `j⁻¹(J)`. -/
theorem mem_iff_numerator (J : Ideal (Localization S)) (a : R) (s : S) :
    mk a s ∈ J ↔ a ∈ J.comap (j S) := by
  rw [Ideal.mem_comap, j_eq]
  constructor
  · intro h
    rw [numerator S a s]
    exact J.mul_mem_left _ h
  · intro h
    rw [divided S a s]
    exact J.mul_mem_left _ h

/-- Step 1: `J = S⁻¹(j⁻¹(J))` for each ideal `J` of `S⁻¹R`. -/
theorem recover (J : Ideal (Localization S)) : fractions S (J.comap (j S)) = J := by
  ext x
  constructor
  · rintro ⟨a, ha, s, rfl⟩
    exact (mem_iff_numerator S J a s).mpr ha
  · intro hx
    obtain ⟨a, s, rfl⟩ := names x
    exact ⟨a, (mem_iff_numerator S J a s).mp hx, s, rfl⟩

/-- Step 2: the inverse image of a prime ideal is prime and contains no element of `S`. -/
theorem fromAbove (Q : Ideal (Localization S)) (hQ : Q.IsPrime) :
    (Q.comap (j S)).IsPrime ∧ ∀ s ∈ S, s ∉ Q.comap (j S) := by
  have none : ∀ s ∈ S, s ∉ Q.comap (j S) := by
    intro s hs h
    rw [Ideal.mem_comap, j_eq] at h
    have one : (1 : Localization S) ∈ Q := by
      rw [← (unit (⟨s, hs⟩ : S)).1]
      exact Q.mul_mem_right _ h
    exact hQ.ne_top ((Ideal.eq_top_iff_one Q).mpr one)
  refine ⟨⟨(Ideal.ne_top_iff_one _).mpr (none 1 S.one_mem), ?_⟩, none⟩
  intro a b h
  rw [Ideal.mem_comap, map_mul] at h
  exact hQ.mem_or_mem h

/-- Step 3: `a / s ∈ S⁻¹P` exactly if `a ∈ P`, for a prime ideal `P` without denominators. -/
theorem numerator_mem (P : Ideal R) (hP : P.IsPrime) (hS : ∀ s ∈ S, s ∉ P) (a : R) (s : S) :
    mk a s ∈ fractions S P ↔ a ∈ P := by
  constructor
  · rintro ⟨b, hb, t, h⟩
    obtain ⟨u, hu⟩ := test.mp h
    have e : (u : R) * (t * a) = u * s * b := by linear_combination hu
    have mem : (u : R) * (t * a) ∈ P := e ▸ P.mul_mem_left _ hb
    exact (hP.mem_or_mem ((hP.mem_or_mem mem).resolve_left (hS u u.2))).resolve_left (hS t t.2)
  · exact fun ha => ⟨a, ha, s, rfl⟩

/-- Step 3: `S⁻¹P` is prime. -/
theorem fromBelow (P : Ideal R) (hP : P.IsPrime) (hS : ∀ s ∈ S, s ∉ P) :
    (fractions S P).IsPrime := by
  have num := numerator_mem S P hP hS
  refine ⟨(Ideal.ne_top_iff_one _).mpr ?_, ?_⟩
  · rw [← Localization.mk_one, num]
    exact hS 1 S.one_mem
  · intro x y h
    obtain ⟨a, s, rfl⟩ := names x
    obtain ⟨b, t, rfl⟩ := names y
    rw [Localization.mk_mul, num] at h
    rw [num, num]
    exact hP.mem_or_mem h

/-- Step 3: `j⁻¹(S⁻¹P) = P`, the case `s = 1`. -/
theorem contract (P : Ideal R) (hP : P.IsPrime) (hS : ∀ s ∈ S, s ∉ P) :
    (fractions S P).comap (j S) = P := by
  ext a
  rw [Ideal.mem_comap, j_eq, numerator_mem S P hP hS]

theorem fractions_mono {I I' : Ideal R} (h : I ≤ I') : fractions S I ≤ fractions S I' :=
  fun _ ⟨a, ha, s, e⟩ => ⟨a, h ha, s, e⟩

/-- The two inverse maps of part (b), both respecting inclusions.  The condition that `P` has no
element of `S` may be given in any equivalent form `c P`. -/
def primesIso (c : Ideal R → Prop) (hc : ∀ P : Ideal R, (∀ s ∈ S, s ∉ P) ↔ c P) :
    {Q : Ideal (Localization S) // Q.IsPrime} ≃o {P : Ideal R // P.IsPrime ∧ c P} where
  toFun Q := ⟨Q.1.comap (j S), (fromAbove S Q.1 Q.2).1, (hc _).mp (fromAbove S Q.1 Q.2).2⟩
  invFun P := ⟨fractions S P.1, fromBelow S P.1 P.2.1 ((hc _).mpr P.2.2)⟩
  left_inv Q := Subtype.ext (recover S Q.1)
  right_inv P := Subtype.ext (contract S P.1 P.2.1 ((hc _).mpr P.2.2))
  map_rel_iff' := by
    intro Q Q'
    constructor
    · intro h
      have := fractions_mono S (show Q.1.comap (j S) ≤ Q'.1.comap (j S) from h)
      rwa [recover, recover] at this
    · exact fun h => Ideal.comap_mono h

/-- **ring.points.primes.proof**, parts (a) and (b). -/
theorem certificate :
    (∀ I : Ideal R, ∃ K : Ideal (Localization S),
      (K : Set (Localization S)) = {x | ∃ a ∈ I, ∃ s : S, x = mk a s}) ∧
    (∀ J : Ideal (Localization S), (J : Set (Localization S)) =
      {x | ∃ a ∈ J.comap (j S), ∃ s : S, x = mk a s}) ∧
    ∃ e : {Q : Ideal (Localization S) // Q.IsPrime} ≃o
        {P : Ideal R // P.IsPrime ∧ Disjoint (P : Set R) (S : Set R)},
      (∀ Q, (e Q).1 = Q.1.comap (j S)) ∧
      ∀ P, ((e.symm P).1 : Set (Localization S)) = {x | ∃ a ∈ P.1, ∃ s : S, x = mk a s} := by
  have same (P : Ideal R) : (∀ s ∈ S, s ∉ P) ↔ Disjoint (P : Set R) (S : Set R) :=
    Set.disjoint_right.symm
  refine ⟨fun I => ⟨fractions S I, rfl⟩,
    fun J => congrArg (SetLike.coe (A := Ideal (Localization S))) (recover S J).symm, ?_⟩
  exact ⟨primesIso S _ same, fun _ => rfl, fun _ => rfl⟩

end Arche.Lessons.First.W6Points.Primes
