import Mathlib.RingTheory.Localization.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Maps out of a ring of fractions

Certificates for `ring.points.fractions-universal.proof` and `ring.points.false-cross.witness`.
The ring `S⁻¹R` is Mathlib's `Localization S`, the ring of classes `Localization.mk a s` of pairs.
The equality of two classes, the formulas for sums and products, how a map is defined on classes and
general facts on units and injective homomorphisms are taken from Mathlib; the universal property
(`IsLocalization.lift`) is not used. The inverse of a unit `u` is written
`Ring.inverse u`.
-/

universe u v

namespace Arche.Lessons.First.W6Points.Fractions

open Localization Function

section Universal

variable {R : Type u} {T : Type v} [CommRing R] [CommRing T] {S : Submonoid R}

/-- `a/s = b/t` exactly if `u(at - bs) = 0` for some `u ∈ S` (`ring.localisation.relation`). -/
theorem mk_eq_iff (a b : R) (s t : S) :
    mk a s = mk b t ↔ ∃ u ∈ S, u * (a * t - b * s) = 0 := by
  rw [mk_eq_mk_iff, r_iff_exists]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, c.2, by linear_combination hc⟩
  · rintro ⟨c, hcS, hc⟩
    exact ⟨⟨c, hcS⟩, by linear_combination hc⟩

/-- `a/s = 0` exactly if some element of `S` kills `a`. -/
theorem mk_eq_zero_iff (a : R) (s : S) : mk a s = 0 ↔ ∃ u ∈ S, u * a = 0 := by
  rw [← mk_zero (1 : S), mk_eq_iff]
  simp

/-- `a/s · s/1 = a/1`. -/
theorem mk_mul_den (a : R) (s : S) : mk a s * mk (s : R) 1 = mk a 1 := by
  rw [mk_mul, mk_eq_iff]
  exact ⟨1, S.one_mem, by push_cast; ring⟩

/-- `s/1` is invertible in `S⁻¹R`. -/
theorem isUnit_den (s : S) : IsUnit (mk (s : R) (1 : S)) := by
  refine .of_mul_eq_one (mk 1 s) ?_
  rw [mul_comm, mk_mul_den, mk_one]

/-- Step 1: the denominators become invertible. -/
theorem denominators {f : R →+* T} {F : Localization S →+* T} (hF : ∀ a, F (mk a 1) = f a)
    (s : S) : IsUnit (f s) := by
  rw [← hF]
  exact (isUnit_den s).map F

/-- Step 1: the value of a fraction is forced, by `F(a/s) f(s) = f(a)`. -/
theorem forced {f : R →+* T} {F : Localization S →+* T} (hF : ∀ a, F (mk a 1) = f a)
    (a : R) (s : S) : F (mk a s) = f a * Ring.inverse (f s) := by
  have h : F (mk a s) * f s = f a := by rw [← hF s, ← map_mul, mk_mul_den, hF]
  rw [← h, mul_assoc, Ring.mul_inverse_cancel _ (denominators hF s), mul_one]

/-- Step 2: equal fractions have equal values. -/
theorem value_eq {f : R →+* T} (h : ∀ s : S, IsUnit (f s)) {a b : R} {s t : S}
    (hab : mk a s = mk b t) : f a * Ring.inverse (f s) = f b * Ring.inverse (f t) := by
  obtain ⟨u, hu, hz⟩ := (mk_eq_iff a b s t).1 hab
  have h1 : f u * (f a * f t - f b * f s) = 0 := by
    rw [← map_mul, ← map_mul, ← map_sub, ← map_mul, hz, map_zero]
  have h2 : f a * f t = f b * f s := sub_eq_zero.1 (((h ⟨u, hu⟩).mul_right_eq_zero).1 h1)
  have hs := Ring.mul_inverse_cancel _ (h s)
  have ht := Ring.mul_inverse_cancel _ (h t)
  linear_combination Ring.inverse (f s) * Ring.inverse (f t) * h2
    - f a * Ring.inverse (f s) * ht + f b * Ring.inverse (f t) * hs

/-- Step 2: the function `a/s ↦ f(a) f(s)⁻¹`. -/
noncomputable def value (f : R →+* T) (h : ∀ s : S, IsUnit (f s)) (x : Localization S) : T :=
  x.liftOn (fun a s => f a * Ring.inverse (f s)) fun hr => value_eq h (mk_eq_mk_iff.2 hr)

theorem value_mk (f : R →+* T) (h : ∀ s : S, IsUnit (f s)) (a : R) (s : S) :
    value f h (mk a s) = f a * Ring.inverse (f s) := liftOn_mk _ _ _ _

/-- The inverse of `f(s)f(t)`. -/
theorem inverse_den (f : R →+* T) (s t : S) :
    Ring.inverse (f ((s * t : S) : R)) = Ring.inverse (f s) * Ring.inverse (f t) := by
  rw [Submonoid.coe_mul, map_mul, Ring.mul_inverse_rev, mul_comm]

/-- Step 2: the homomorphism `F`. -/
noncomputable def hom (f : R →+* T) (h : ∀ s : S, IsUnit (f s)) : Localization S →+* T :=
  RingHom.mk'
    { toFun := value f h
      map_one' := by rw [← mk_one, value_mk]; simp
      map_mul' := fun x y => by
        induction x using Localization.induction_on with | _ x
        induction y using Localization.induction_on with | _ y
        rw [mk_mul, value_mk, value_mk, value_mk, inverse_den, map_mul]
        ring }
    fun x y => by
      induction x using Localization.induction_on with | _ x
      induction y using Localization.induction_on with | _ y
      obtain ⟨a, s⟩ := x
      obtain ⟨b, t⟩ := y
      change value f h (mk a s + mk b t) = value f h (mk a s) + value f h (mk b t)
      rw [add_mk, value_mk, value_mk, value_mk, inverse_den, map_add, map_mul, map_mul]
      have hs := Ring.mul_inverse_cancel _ (h s)
      have ht := Ring.mul_inverse_cancel _ (h t)
      linear_combination f b * Ring.inverse (f t) * hs + f a * Ring.inverse (f s) * ht

theorem hom_mk (f : R →+* T) (h : ∀ s : S, IsUnit (f s)) (a : R) (s : S) :
    hom f h (mk a s) = f a * Ring.inverse (f s) := value_mk f h a s

/-- Step 2: `F(a/1) = f(a)`. -/
theorem hom_one (f : R →+* T) (h : ∀ s : S, IsUnit (f s)) (a : R) : hom f h (mk a 1) = f a := by
  rw [hom_mk]; simp

/-- Two homomorphisms that agree on all `a/1` are equal. -/
theorem unique {F G : Localization S →+* T} (h : ∀ a, F (mk a 1) = G (mk a 1)) : F = G := by
  let f : R →+* T := G.comp (algebraMap R (Localization S))
  have hG : ∀ a, G (mk a 1) = f a := fun a => by rw [mk_one_eq_algebraMap]; rfl
  refine RingHom.ext fun x => ?_
  induction x using Localization.induction_on with | _ x
  rw [forced (fun a => (h a).trans (hG a)), forced hG]

/-- Step 3: injectivity. -/
theorem injective_iff {f : R →+* T} {F : Localization S →+* T} (hF : ∀ a, F (mk a 1) = f a) :
    Injective F ↔ ∀ a, f a = 0 → ∃ s ∈ S, s * a = 0 := by
  have hzero (a : R) (s : S) : F (mk a s) = 0 ↔ f a = 0 := by
    rw [forced hF]
    exact (denominators hF s).ringInverse.mul_left_eq_zero
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h a ha
    exact (mk_eq_zero_iff a 1).1 (h _ ((hzero a 1).2 ha))
  · intro h x
    induction x using Localization.induction_on with | _ x
    exact fun hx => (mk_eq_zero_iff _ _).2 (h _ ((hzero _ _).1 hx))

/-- Step 3: surjectivity. -/
theorem surjective_iff {f : R →+* T} {F : Localization S →+* T} (hF : ∀ a, F (mk a 1) = f a) :
    Surjective F ↔ ∀ t, ∃ a, ∃ s ∈ S, t = f a * Ring.inverse (f s) := by
  constructor
  · intro h t
    obtain ⟨x, rfl⟩ := h t
    induction x using Localization.induction_on with | _ x
    exact ⟨x.1, x.2, x.2.2, forced hF _ _⟩
  · intro h t
    obtain ⟨a, s, hs, rfl⟩ := h t
    exact ⟨mk a ⟨s, hs⟩, forced hF _ _⟩

/-- `ring.points.fractions-universal.proof`, parts (a) and (b). -/
theorem fractions_universal (S : Submonoid R) (f : R →+* T) :
    -- (a)
    (((∃ F : Localization S →+* T, ∀ a, F (mk a 1) = f a) ↔ ∀ s ∈ S, IsUnit (f s)) ∧
      ((∀ s ∈ S, IsUnit (f s)) → ∃! F : Localization S →+* T, ∀ a, F (mk a 1) = f a) ∧
      ∀ F : Localization S →+* T, (∀ a, F (mk a 1) = f a) →
        ∀ (a : R) (s : S), F (mk a s) = f a * Ring.inverse (f s)) ∧
    -- (b)
    ((∃ F : Localization S ≃+* T, ∀ a, F (mk a 1) = f a) ↔
      (∀ s ∈ S, IsUnit (f s)) ∧ (∀ a, f a = 0 → ∃ s ∈ S, s * a = 0) ∧
        ∀ t, ∃ a, ∃ s ∈ S, t = f a * Ring.inverse (f s)) := by
  refine ⟨⟨⟨fun ⟨F, hF⟩ s hs => denominators hF ⟨s, hs⟩,
      fun h => ⟨hom f fun s => h s s.2, hom_one f _⟩⟩,
    fun h => ⟨hom f fun s => h s s.2, hom_one f _,
      fun G hG => unique fun a => (hG a).trans (hom_one f _ a).symm⟩,
    fun F hF => forced hF⟩, ?_, ?_⟩
  · rintro ⟨F, hF⟩
    have hF' : ∀ a, (F : Localization S →+* T) (mk a 1) = f a := hF
    exact ⟨fun s hs => denominators hF' ⟨s, hs⟩, (injective_iff hF').1 F.injective,
      (surjective_iff hF').1 F.surjective⟩
  · rintro ⟨h, hi, hs⟩
    have hF := hom_one f fun s : S => h s s.2
    exact ⟨RingEquiv.ofBijective _ ⟨(injective_iff hF).2 hi, (surjective_iff hF).2 hs⟩, hF⟩

end Universal

section Cross

/-- The relation `at = bs` of `ring.points.false-cross`. -/
def Cross {R : Type u} [CommRing R] (S : Submonoid R) (x y : R × S) : Prop :=
  x.1 * y.2 = y.1 * x.2

/-- The multiplicative set `{1, 2, 4}` modulo 6. -/
def oneTwoFour : Submonoid (ZMod 6) where
  carrier := {1, 2, 4}
  one_mem' := by simp
  mul_mem' := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    decide +revert

theorem two_mem : (2 : ZMod 6) ∈ oneTwoFour := Or.inr (Or.inl rfl)

/-- The relation is not transitive. -/
theorem not_transitive :
    Cross oneTwoFour (3, 1) (0, ⟨2, two_mem⟩) ∧ Cross oneTwoFour (0, ⟨2, two_mem⟩) (0, 1) ∧
      ¬Cross oneTwoFour (3, 1) (0, 1) := by
  refine ⟨?_, ?_, ?_⟩
  · change (3 : ZMod 6) * 2 = 0 * 1
    decide
  · change (0 : ZMod 6) * 1 = 0 * 2
    decide
  · change ¬(3 : ZMod 6) * 1 = 0 * 1
    decide

/-- The step that the argument reaches without cancelling. -/
theorem before_cancelling {R : Type u} [CommRing R] {a b c s t u : R} (h : a * t = b * s)
    (h' : b * u = c * t) : t * (a * u - c * s) = 0 := by
  linear_combination u * h + s * h'

/-- `ring.points.false-cross.witness`. -/
theorem false_cross :
    -- the witness
    ((oneTwoFour : Set (ZMod 6)) = {1, 2, 4} ∧
      Cross oneTwoFour (3, 1) (0, ⟨2, two_mem⟩) ∧ Cross oneTwoFour (0, ⟨2, two_mem⟩) (0, 1) ∧
      ¬Cross oneTwoFour (3, 1) (0, 1)) ∧
    (¬∀ (R : Type) [CommRing R] (S : Submonoid R), Equivalence (Cross S)) ∧
    -- where the argument breaks
    ((∀ (R : Type u) [CommRing R] (a b c s t u : R), a * t = b * s → b * u = c * t →
        a * u * t = b * u * s ∧ b * u * s = c * t * s ∧ t * (a * u - c * s) = 0) ∧
      (2 : ZMod 6) * 3 = 0 ∧ (3 : ZMod 6) ≠ 0) ∧
    -- what is true
    (∀ (R : Type u) [CommRing R] (S : Submonoid R),
      (∀ s ∈ S, s ≠ 0 ∧ ¬∃ b, b ≠ 0 ∧ s * b = 0) → Equivalence (Cross S)) ∧
    ∀ (R : Type u) [CommRing R] (S : Submonoid R),
      Equivalence (fun x y : R × S => ∃ u ∈ S, u * (x.1 * y.2 - y.1 * x.2) = 0) ∧
      ∀ (a b : R) (s t : S), mk a s = mk b t ↔ ∃ u ∈ S, u * (a * t - b * s) = 0 := by
  refine ⟨⟨rfl, not_transitive⟩, fun h => ?_,
    ⟨fun R _ a b c s t u h h' => ⟨by linear_combination u * h, by rw [h'],
      before_cancelling h h'⟩, by decide, by decide⟩, fun R _ S hS => ?_,
    fun R _ S => ⟨?_, mk_eq_iff⟩⟩
  · exact not_transitive.2.2 ((h (ZMod 6) oneTwoFour).trans not_transitive.1 not_transitive.2.1)
  · refine ⟨fun _ => rfl, fun h => h.symm, fun {x y z} h h' => ?_⟩
    have h0 := before_cancelling h h'
    by_contra hne
    exact (hS _ y.2.2).2 ⟨_, sub_ne_zero.2 hne, h0⟩
  · simp only [← mk_eq_iff]
    exact ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩

end Cross

end Arche.Lessons.First.W6Points.Fractions
