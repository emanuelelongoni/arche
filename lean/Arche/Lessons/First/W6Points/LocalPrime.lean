import Arche.Lessons.CommutativeRings.LocalZero
import Arche.Lessons.First.W6Points.Primes
import Arche.Lessons.Rings.PrimeIdeals

/-!
# The ring of fractions at a prime ideal

Certificates for `ring.points.local-prime.proof` and `ring.points.false-local-domain.witness`.
The ring `R_P` is `Localization P.primeCompl`, where `P.primeCompl` is the multiplicative set
`R \ P`.  Mathlib's local ring structure on it, its maximal ideal and its residue field are not
used.
-/

namespace Arche.Lessons.First.W6Points.LocalPrime

open Localization (mk)
open Arche.Rings.LocalisationClasses (test names zeroNeg)
open Arche.Lessons.First.W6Points.Primes

section Local

variable {R : Type*} [CommRing R] (P : Ideal R) [hP : P.IsPrime]

/-- The elements outside `P` form a multiplicative set. -/
theorem multiplicative : (1 : R) ∉ P ∧ ∀ s t : R, s ∉ P → t ∉ P → s * t ∉ P :=
  ⟨(Ideal.ne_top_iff_one P).mp hP.ne_top,
    fun _ _ hs ht h => (hP.mem_or_mem h).elim hs ht⟩

/-- The ideal `𝔪 = {a / s : a ∈ P, s ∉ P}` of `R_P`. -/
abbrev m : Ideal (Localization P.primeCompl) := fractions P.primeCompl P

theorem mem_m (a : R) (s : P.primeCompl) : mk a s ∈ m P ↔ a ∈ P :=
  numerator_mem P.primeCompl P hP (fun _ h => h) a s

/-- Step 1: a fraction with numerator outside `P` can be turned over. -/
theorem turn (a : R) (ha : a ∉ P) (s : P.primeCompl) :
    mk a s * mk (s : R) (⟨a, ha⟩ : P.primeCompl) = 1 := by
  rw [Localization.mk_mul, ← Localization.mk_one]
  apply Arche.Rings.LocalisationClasses.direct
  simp only [Submonoid.coe_mul, Submonoid.coe_one]
  ring

/-- Step 1: `𝔪` consists of the elements that are not invertible. -/
theorem mem_iff_not_unit (x : Localization P.primeCompl) : x ∈ m P ↔ ¬ IsUnit x := by
  constructor
  · intro hx hu
    exact (fromBelow P.primeCompl P hP fun _ h => h).ne_top (Ideal.eq_top_of_isUnit_mem _ hx hu)
  · intro hu
    by_contra hx
    obtain ⟨a, s, rfl⟩ := names x
    exact hu (IsUnit.of_mul_eq_one _ (turn P a (fun ha => hx ((mem_m P a s).mpr ha)) s))

/-- Step 1: every proper ideal lies in `𝔪`. -/
theorem proper_le (J : Ideal (Localization P.primeCompl)) (hJ : J ≠ ⊤) : J ≤ m P := fun x hx =>
  (mem_iff_not_unit P x).mpr fun hu => hJ (Ideal.eq_top_of_isUnit_mem J hx hu)

/-- Step 1: `𝔪` is maximal, and there is no other maximal ideal. -/
theorem maximal : (m P).IsMaximal ∧
    ∀ J : Ideal (Localization P.primeCompl), J.IsMaximal → J = m P := by
  have proper : m P ≠ ⊤ := (fromBelow P.primeCompl P hP fun _ h => h).ne_top
  refine ⟨Ideal.isMaximal_def.mpr ⟨proper, fun J h => ?_⟩,
    fun J hJ => hJ.eq_of_le proper (proper_le P J hJ.ne_top)⟩
  by_contra hJ
  exact h.not_ge (proper_le P J hJ)

section Residue

variable (k : Type*) [Field k] [Algebra (R ⧸ P) k] [IsFractionRing (R ⧸ P) k]

/-- Step 2: the composite `f : R → R/P → k`. -/
def toField : R →+* k := (algebraMap (R ⧸ P) k).comp (Ideal.Quotient.mk P)

omit hP in
/-- Step 2: `f a = 0` exactly if `a ∈ P`, as `R/P` lies in `k`. -/
theorem toField_zero (a : R) : toField P k a = 0 ↔ a ∈ P := by
  rw [toField, RingHom.comp_apply, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

/-- Step 2: the homomorphism `F : R_P → k` of the universal property. -/
noncomputable def F : Localization P.primeCompl →+* k :=
  IsLocalization.lift (M := P.primeCompl) (g := toField P k)
    fun s => isUnit_iff_ne_zero.mpr (mt (toField_zero P k s).mp s.2)

theorem F_mk (a : R) (s : P.primeCompl) : F P k (mk a s) = toField P k a / toField P k s := by
  have hs : toField P k s ≠ 0 := mt (toField_zero P k s).mp s.2
  rw [Localization.mk_eq_mk'_apply]
  apply (IsLocalization.lift_mk'_spec _ _ _ _).mpr
  rw [mul_div_cancel₀ _ hs]

/-- Step 2: `F` is surjective, since `k` consists of the fractions of elements of `R/P`. -/
theorem F_surjective : Function.Surjective (F P k) := by
  have : IsDomain (R ⧸ P) := (Arche.PrimeIdeals.quotient P).mpr hP
  intro y
  obtain ⟨a', s', hs', rfl⟩ := IsFractionRing.div_surjective (R ⧸ P) y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a'
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s'
  have hs : s ∉ P := fun h =>
    nonZeroDivisors.ne_zero hs' (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  exact ⟨mk a ⟨s, hs⟩, F_mk P k a ⟨s, hs⟩⟩

/-- Step 2: the kernel of `F` is `𝔪`. -/
theorem F_ker : RingHom.ker (F P k) = m P := by
  ext x
  obtain ⟨a, s, rfl⟩ := names x
  have hs : toField P k s ≠ 0 := mt (toField_zero P k s).mp s.2
  rw [RingHom.mem_ker, F_mk, div_eq_zero_iff, or_iff_left hs, toField_zero, mem_m]

/-- Step 2: `F` gives the isomorphism from `R_P / 𝔪` to `k`. -/
theorem residue : ∃ e : (Localization P.primeCompl ⧸ m P) ≃+* k,
    ∀ (a : R) (s : P.primeCompl), e (Ideal.Quotient.mk (m P) (mk a s)) =
      algebraMap (R ⧸ P) k (Ideal.Quotient.mk P a) /
        algebraMap (R ⧸ P) k (Ideal.Quotient.mk P s) :=
  ⟨(Ideal.quotEquivOfEq (F_ker P k).symm).trans
    (RingHom.quotientKerEquivOfSurjective (F_surjective P k)), fun a s => F_mk P k a s⟩

end Residue

/-- Step 3: `P' ∩ S = ∅` means `P' ⊆ P`. -/
theorem below (P' : Ideal R) : (∀ s ∈ P.primeCompl, s ∉ P') ↔ P' ≤ P :=
  ⟨fun h a ha => by_contra fun hn => h a hn ha, fun h _ hs hs' => hs (h hs')⟩

/-- **ring.points.local-prime.proof**: the set `S`, and parts (a), (b), (c). -/
theorem certificate (k : Type*) [Field k] [Algebra (R ⧸ P) k] [IsFractionRing (R ⧸ P) k] :
    ((1 : R) ∉ P ∧ ∀ s t : R, s ∉ P → t ∉ P → s * t ∉ P) ∧
    ((∀ x : Localization P.primeCompl,
        ¬ IsUnit x ↔ ∃ a ∈ P, ∃ s : P.primeCompl, x = mk a s) ∧
      ∃ M : Ideal (Localization P.primeCompl),
        (M : Set (Localization P.primeCompl)) = {x | ∃ a ∈ P, ∃ s : P.primeCompl, x = mk a s} ∧
        M.IsMaximal ∧ (∀ J : Ideal (Localization P.primeCompl), J.IsMaximal → J = M) ∧
        ∃ e : (Localization P.primeCompl ⧸ M) ≃+* k,
          ∀ (a : R) (s : P.primeCompl), e (Ideal.Quotient.mk M (mk a s)) =
            algebraMap (R ⧸ P) k (Ideal.Quotient.mk P a) /
              algebraMap (R ⧸ P) k (Ideal.Quotient.mk P s)) ∧
    ∃ e : {Q : Ideal (Localization P.primeCompl) // Q.IsPrime} ≃o
        {P' : Ideal R // P'.IsPrime ∧ P' ≤ P},
      ∀ Q, (e Q).1 = Q.1.comap (algebraMap R (Localization P.primeCompl)) := by
  refine ⟨multiplicative P, ⟨fun x => (mem_iff_not_unit P x).symm, m P, rfl, (maximal P).1,
    (maximal P).2, residue P k⟩, ?_⟩
  exact ⟨primesIso P.primeCompl _ (below P), fun _ => rfl⟩

end Local

section LocalDomain

/-- `a / s = 0` exactly if some `u ∈ S` satisfies `u a = 0`. -/
theorem mk_zero_iff {R : Type*} [CommRing R] {S : Submonoid R} (a : R) (s : S) :
    mk a s = 0 ↔ ∃ u ∈ S, u * a = 0 := by
  rw [← (zeroNeg 0 (1 : S)).1, test]
  simp only [Submonoid.coe_one, mul_one, zero_mul, sub_zero, Subtype.exists, exists_prop]

/-- The criterion of `ring.points.fractions-universal` (b), used in `ring.points.eg-six`, for a
surjective homomorphism to a field: denominators do not become `0`, and what becomes `0` is
killed by a denominator. -/
theorem identify {R K : Type*} [CommRing R] [Field K] (S : Submonoid R) (f : R →+* K)
    (units : ∀ s ∈ S, f s ≠ 0) (kills : ∀ a, f a = 0 → ∃ s ∈ S, s * a = 0)
    (onto : Function.Surjective f) :
    ∃ e : Localization S ≃+* K, ∀ (a : R) (s : S), e (mk a s) = f a / f s := by
  let G : Localization S →+* K :=
    IsLocalization.lift (M := S) (g := f) fun s => isUnit_iff_ne_zero.mpr (units s s.2)
  have val (a : R) (s : S) : G (mk a s) = f a / f s := by
    rw [Localization.mk_eq_mk'_apply]
    apply (IsLocalization.lift_mk'_spec _ _ _ _).mpr
    rw [mul_div_cancel₀ _ (units s s.2)]
  have inj : Function.Injective G := by
    apply (injective_iff_map_eq_zero G).mpr
    intro x hx
    obtain ⟨a, s, rfl⟩ := names x
    rw [val, div_eq_zero_iff, or_iff_left (units s s.2)] at hx
    exact (mk_zero_iff a s).mpr (kills a hx)
  have surj : Function.Surjective G := fun y => by
    obtain ⟨a, rfl⟩ := onto y
    exact ⟨mk a 1, by rw [val, Submonoid.coe_one, map_one, div_one]⟩
  exact ⟨RingEquiv.ofBijective G ⟨inj, surj⟩, val⟩

/-- The ideals of `ℤ/6` that contain `2` or `3` are `{0,2,4}`, `{0,3}` and the whole ring. -/
theorem idealsSix (I : Ideal (ZMod 6)) (h : (2 : ZMod 6) ∈ I ∨ (3 : ZMod 6) ∈ I) :
    (I : Set (ZMod 6)) = {0, 2, 4} ∨ (I : Set (ZMod 6)) = {0, 3} ∨ I = ⊤ := by
  by_cases one : (1 : ZMod 6) ∈ I
  · exact Or.inr (Or.inr ((Ideal.eq_top_iff_one I).mpr one))
  rcases h with h | h
  · left
    have odd : ∀ x : ZMod 6, x ∈ I → x ∈ ({0, 2, 4} : Set (ZMod 6)) := by
      intro x hx
      by_contra hn
      have : ∀ x : ZMod 6, ¬ (x = 0 ∨ x = 2 ∨ x = 4) → ∃ c, 1 = x + c * 2 := by decide
      obtain ⟨c, hc⟩ := this x hn
      exact one (hc ▸ I.add_mem hx (I.mul_mem_left c h))
    refine Set.Subset.antisymm odd ?_
    rintro x (rfl | rfl | rfl)
    · exact I.zero_mem
    · exact h
    · exact (show (2 : ZMod 6) * 2 = 4 by decide) ▸ I.mul_mem_left 2 h
  · right; left
    have rest : ∀ x : ZMod 6, x ∈ I → x ∈ ({0, 3} : Set (ZMod 6)) := by
      intro x hx
      by_contra hn
      have : ∀ x : ZMod 6, ¬ (x = 0 ∨ x = 3) → ∃ c d, 1 = d * x + c * 3 := by decide
      obtain ⟨c, d, hc⟩ := this x hn
      exact one (hc ▸ I.add_mem (I.mul_mem_left d hx) (I.mul_mem_left c h))
    refine Set.Subset.antisymm rest ?_
    rintro x (rfl | rfl)
    · exact I.zero_mem
    · exact h

/-- The prime ideals of `ℤ/6` are `{0,2,4}` and `{0,3}`. -/
theorem primesSix (P : Ideal (ZMod 6)) : P.IsPrime ↔
    (P : Set (ZMod 6)) = {0, 2, 4} ∨ (P : Set (ZMod 6)) = {0, 3} := by
  constructor
  · intro hP
    have h : (2 : ZMod 6) * 3 ∈ P := (show (2 : ZMod 6) * 3 = 0 by decide) ▸ P.zero_mem
    rcases idealsSix P (hP.mem_or_mem h) with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hP.ne_top
  · rintro (h | h)
    · have e (x : ZMod 6) : x ∈ P ↔ x = 0 ∨ x = 2 ∨ x = 4 := by
        rw [← SetLike.mem_coe, h]; rfl
      refine ⟨(Ideal.ne_top_iff_one P).mpr (by rw [e]; decide), ?_⟩
      intro x y
      rw [e, e, e]
      revert x y
      decide
    · have e (x : ZMod 6) : x ∈ P ↔ x = 0 ∨ x = 3 := by
        rw [← SetLike.mem_coe, h]; rfl
      refine ⟨(Ideal.ne_top_iff_one P).mpr (by rw [e]; decide), ?_⟩
      intro x y
      rw [e, e, e]
      revert x y
      decide

/-- At `{0,2,4}`: the denominators are `1,3,5`, the ring of fractions is `ℤ/2`, and there `2`
becomes `0` and `3` does not. -/
theorem atTwo (P : Ideal (ZMod 6)) [P.IsPrime] (h : (P : Set (ZMod 6)) = {0, 2, 4}) :
    (P.primeCompl : Set (ZMod 6)) = {1, 3, 5} ∧
    (∃ e : Localization P.primeCompl ≃+* ZMod 2, ∀ (a : ZMod 6) (s : P.primeCompl),
      e (mk a s) = ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2) a /
        ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2) (s : ZMod 6)) ∧
    mk (2 : ZMod 6) (1 : P.primeCompl) = 0 ∧ mk (3 : ZMod 6) (1 : P.primeCompl) ≠ 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have e (x : ZMod 6) : x ∈ P.primeCompl ↔ x = 1 ∨ x = 3 ∨ x = 5 := by
    have : x ∈ P.primeCompl ↔ ¬ (x = 0 ∨ x = 2 ∨ x = 4) := by
      rw [Ideal.mem_primeCompl_iff, ← SetLike.mem_coe, h]; rfl
    rw [this]
    clear this
    revert x
    decide
  refine ⟨Set.ext e, identify P.primeCompl _ ?_ ?_ ?_, ?_, ?_⟩
  · intro s hs
    rw [e] at hs
    revert s
    decide
  · intro a ha
    refine ⟨3, (e 3).mpr (by decide), ?_⟩
    revert a
    decide
  · decide
  · exact (mk_zero_iff _ _).mpr ⟨3, (e 3).mpr (by decide), by decide⟩
  · rw [Ne, mk_zero_iff]
    rintro ⟨u, hu, hz⟩
    rw [e] at hu
    revert u
    decide

/-- At `{0,3}`: the denominators are `1,2,4,5`, the ring of fractions is `ℤ/3`, and there `3`
becomes `0` and `2` does not. -/
theorem atThree (P : Ideal (ZMod 6)) [P.IsPrime] (h : (P : Set (ZMod 6)) = {0, 3}) :
    (P.primeCompl : Set (ZMod 6)) = {1, 2, 4, 5} ∧
    (∃ e : Localization P.primeCompl ≃+* ZMod 3, ∀ (a : ZMod 6) (s : P.primeCompl),
      e (mk a s) = ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3) a /
        ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3) (s : ZMod 6)) ∧
    mk (3 : ZMod 6) (1 : P.primeCompl) = 0 ∧ mk (2 : ZMod 6) (1 : P.primeCompl) ≠ 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have e (x : ZMod 6) : x ∈ P.primeCompl ↔ x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 5 := by
    have : x ∈ P.primeCompl ↔ ¬ (x = 0 ∨ x = 3) := by
      rw [Ideal.mem_primeCompl_iff, ← SetLike.mem_coe, h]; rfl
    rw [this]
    clear this
    revert x
    decide
  refine ⟨Set.ext e, identify P.primeCompl _ ?_ ?_ ?_, ?_, ?_⟩
  · intro s hs
    rw [e] at hs
    revert s
    decide
  · intro a ha
    refine ⟨2, (e 2).mpr (by decide), ?_⟩
    revert a
    decide
  · decide
  · exact (mk_zero_iff _ _).mpr ⟨2, (e 2).mpr (by decide), by decide⟩
  · rw [Ne, mk_zero_iff]
    rintro ⟨u, hu, hz⟩
    rw [e] at hu
    revert u
    decide

/-- Every ring of fractions of `ℤ/6` at a prime ideal is a field. -/
theorem fieldsSix (P : Ideal (ZMod 6)) [hP : P.IsPrime] : IsField (Localization P.primeCompl) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rcases (primesSix P).mp hP with h | h
  · obtain ⟨e, -⟩ := (atTwo P h).2.1
    exact e.toMulEquiv.isField (Field.toIsField (ZMod 2))
  · obtain ⟨e, -⟩ := (atThree P h).2.1
    exact e.toMulEquiv.isField (Field.toIsField (ZMod 3))

/-- *What is true*: an element is `0` if it becomes `0` in the localization at every maximal ideal. -/
theorem zeroLocally {R : Type*} [CommRing R] (x : R)
    (h : ∀ (P : Ideal R) [P.IsMaximal], mk x (1 : P.primeCompl) = 0) : x = 0 := by
  refine (Arche.Lessons.CommutativeRings.LocalZero.element R x).mpr fun P _ => ?_
  exact LocalizedModule.mem_ker_mkLinearMap_iff.mpr ((mk_zero_iff x 1).mp (h P))

/-- *What is true*, the example: having no nonzero element with a power `0` is checked locally. -/
theorem reducedLocally {R : Type*} [CommRing R]
    (h : ∀ (P : Ideal R) [P.IsMaximal], ¬ ∃ y : Localization P.primeCompl,
      y ≠ 0 ∧ ∃ n ≥ 1, y ^ n = 0) :
    ¬ ∃ x : R, x ≠ 0 ∧ ∃ n ≥ 1, x ^ n = 0 := by
  rintro ⟨x, hx, n, hn, e⟩
  refine hx (zeroLocally x fun P _ => by_contra fun hy => h P ⟨_, hy, n, hn, ?_⟩)
  rw [Localization.mk_pow, e]
  exact (zeroNeg 0 _).1

/-- **ring.points.false-local-domain.witness**: the ring `ℤ/6`, the negation of the claim, where
the argument breaks, and what is true. -/
theorem falseLocalDomain :
    (∀ I : Ideal (ZMod 6), (2 : ZMod 6) ∈ I ∨ (3 : ZMod 6) ∈ I →
      (I : Set (ZMod 6)) = {0, 2, 4} ∨ (I : Set (ZMod 6)) = {0, 3} ∨ I = ⊤) ∧
    (∀ P : Ideal (ZMod 6), P.IsPrime ↔
      (P : Set (ZMod 6)) = {0, 2, 4} ∨ (P : Set (ZMod 6)) = {0, 3}) ∧
    (∀ (P : Ideal (ZMod 6)) [P.IsPrime], (P : Set (ZMod 6)) = {0, 2, 4} →
      (P.primeCompl : Set (ZMod 6)) = {1, 3, 5} ∧
      Nonempty (Localization P.primeCompl ≃+* ZMod 2) ∧
      mk (2 : ZMod 6) (1 : P.primeCompl) = 0 ∧ mk (3 : ZMod 6) (1 : P.primeCompl) ≠ 0) ∧
    (∀ (P : Ideal (ZMod 6)) [P.IsPrime], (P : Set (ZMod 6)) = {0, 3} →
      (P.primeCompl : Set (ZMod 6)) = {1, 2, 4, 5} ∧
      Nonempty (Localization P.primeCompl ≃+* ZMod 3) ∧
      mk (3 : ZMod 6) (1 : P.primeCompl) = 0 ∧ mk (2 : ZMod 6) (1 : P.primeCompl) ≠ 0) ∧
    (∀ (P : Ideal (ZMod 6)) [P.IsPrime], IsField (Localization P.primeCompl)) ∧
    ((2 : ZMod 6) * 3 = 0 ∧ (2 : ZMod 6) ≠ 0 ∧ (3 : ZMod 6) ≠ 0 ∧ ¬ IsDomain (ZMod 6)) ∧
    (¬ ∀ (R : Type) [CommRing R] [Nontrivial R],
      (∀ (P : Ideal R) [P.IsPrime], IsDomain (Localization P.primeCompl)) → IsDomain R) ∧
    (∀ (R : Type*) [CommRing R] (a b : R), a * b = 0 → ∀ (P : Ideal R) [P.IsPrime],
      IsDomain (Localization P.primeCompl) →
        mk a (1 : P.primeCompl) = 0 ∨ mk b (1 : P.primeCompl) = 0) ∧
    (∀ (R : Type*) [CommRing R] (x : R),
      (∀ (P : Ideal R) [P.IsMaximal], mk x (1 : P.primeCompl) = 0) → x = 0) ∧
    ∀ (R : Type*) [CommRing R],
      (∀ (P : Ideal R) [P.IsMaximal], ¬ ∃ y : Localization P.primeCompl,
        y ≠ 0 ∧ ∃ n ≥ 1, y ^ n = 0) →
      ¬ ∃ x : R, x ≠ 0 ∧ ∃ n ≥ 1, x ^ n = 0 := by
  have notDomain : ¬ IsDomain (ZMod 6) := fun h =>
    (mul_eq_zero.mp (show (2 : ZMod 6) * 3 = 0 by decide)).elim (by decide) (by decide)
  refine ⟨idealsSix, primesSix, ?_, ?_, fun P _ => fieldsSix P, ⟨by decide, by decide, by decide, notDomain⟩,
    ?_, ?_, fun R _ x h => zeroLocally x h, fun R _ h => reducedLocally h⟩
  · intro P _ h
    obtain ⟨h₁, ⟨e, -⟩, h₂⟩ := atTwo P h
    exact ⟨h₁, ⟨e⟩, h₂⟩
  · intro P _ h
    obtain ⟨h₁, ⟨e, -⟩, h₂⟩ := atThree P h
    exact ⟨h₁, ⟨e⟩, h₂⟩
  · intro claim
    have : Nontrivial (ZMod 6) := ⟨2, 3, by decide⟩
    exact notDomain (claim (ZMod 6) fun P _ => (fieldsSix P).isDomain)
  · intro R _ a b hab P _ hd
    apply mul_eq_zero.mp
    rw [Localization.mk_mul, hab]
    exact (zeroNeg 0 _).1

/-- A limit of *What is true*: "`x` is `0` or invertible" speaks of one element at a time and holds
for all elements of every `R_P` with `R = ℤ/6`, but it fails for `2` in `ℤ/6`. -/
theorem zeroOrUnit_not_local :
    (∀ (P : Ideal (ZMod 6)) [P.IsPrime] (y : Localization P.primeCompl), y = 0 ∨ IsUnit y) ∧
    ¬ ((2 : ZMod 6) = 0 ∨ IsUnit (2 : ZMod 6)) := by
  refine ⟨fun P _ y => ?_, ?_⟩
  · by_cases hy : y = 0
    · exact Or.inl hy
    · obtain ⟨z, hz⟩ := (fieldsSix P).mul_inv_cancel hy
      exact Or.inr (IsUnit.of_mul_eq_one z hz)
  · rintro (h | h)
    · exact absurd h (by decide)
    · obtain ⟨z, hz⟩ := h.exists_right_inv
      revert z
      decide

end LocalDomain

end Arche.Lessons.First.W6Points.LocalPrime
