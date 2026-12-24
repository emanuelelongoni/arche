import Arche.Lessons.RealClosed.Orders
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Cones in a ring (step 1 of logic.real.positivstellensatz.proof) -/

namespace Arche.Lessons.RealClosed.RingCones
open Shared

variable {A : Type*} [CommRing A]

/-- A cone of a commutative ring: closed under addition and multiplication, contains the squares, not
`-1`. -/
structure IsRingCone (P : Set A) : Prop where
  add : ∀ {a b}, a ∈ P → b ∈ P → a + b ∈ P
  mul : ∀ {a b}, a ∈ P → b ∈ P → a * b ∈ P
  sq : ∀ a, a ^ 2 ∈ P
  neg_one : (-1 : A) ∉ P

namespace IsRingCone
variable {P : Set A}

lemma zero (hP : IsRingCone P) : (0 : A) ∈ P := by simpa using hP.sq 0
lemma one (hP : IsRingCone P) : (1 : A) ∈ P := by simpa using hP.sq 1

/-- By Zorn's lemma each cone lies in a largest cone. -/
lemma exists_maximal {T : Set A} (hT : IsRingCone T) : ∃ P, T ⊆ P ∧ Maximal IsRingCone P := by
  refine zorn_subset_nonempty {Q : Set A | IsRingCone Q} (fun c hc hchain hne => ?_) T hT
  refine ⟨⋃₀ c, ⟨?_, ?_, ?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
  · rintro x y ⟨s, hs, hx⟩ ⟨t, ht, hy⟩
    rcases hchain.total hs ht with h | h
    · exact ⟨t, ht, (hc ht).add (h hx) hy⟩
    · exact ⟨s, hs, (hc hs).add hx (h hy)⟩
  · rintro x y ⟨s, hs, hx⟩ ⟨t, ht, hy⟩
    rcases hchain.total hs ht with h | h
    · exact ⟨t, ht, (hc ht).mul (h hx) hy⟩
    · exact ⟨s, hs, (hc hs).mul hx (h hy)⟩
  · obtain ⟨s, hs⟩ := hne
    exact fun b => ⟨s, hs, (hc hs).sq b⟩
  · rintro ⟨s, hs, h⟩
    exact (hc hs).neg_one h

/-- If `P` is a largest cone and `a ∉ P`, then `P + aP` is closed under both operations and larger than
`P`, so it contains `-1`. This gives `-aq = 1 + p`. -/
lemma exists_eq (hP : Maximal IsRingCone P) {a : A} (ha : a ∉ P) :
    ∃ p ∈ P, ∃ q ∈ P, -(a * q) = 1 + p := by
  have hc := hP.prop
  by_contra! h
  let E : Set A := {x | ∃ p ∈ P, ∃ q ∈ P, x = p + a * q}
  have hPE : P ⊆ E := fun p hp => ⟨p, hp, 0, hc.zero, by ring⟩
  have hE : IsRingCone E := by
    refine ⟨?_, ?_, fun x => hPE (hc.sq x), ?_⟩
    · rintro _ _ ⟨p, hp, q, hq, rfl⟩ ⟨p', hp', q', hq', rfl⟩
      exact ⟨p + p', hc.add hp hp', q + q', hc.add hq hq', by ring⟩
    · rintro _ _ ⟨p, hp, q, hq, rfl⟩ ⟨p', hp', q', hq', rfl⟩
      exact ⟨p * p' + a ^ 2 * (q * q'), hc.add (hc.mul hp hp') (hc.mul (hc.sq a) (hc.mul hq hq')),
        p * q' + p' * q, hc.add (hc.mul hp hq') (hc.mul hp' hq), by ring⟩
    · rintro ⟨p, hp, q, hq, h'⟩
      exact h p hp q hq (by linear_combination h')
  exact ha (hP.le_of_ge hE hPE ⟨0, hc.zero, 1, hc.one, by ring⟩)

/-- `P ∪ -P = A`. -/
lemma total (hP : Maximal IsRingCone P) (a : A) : a ∈ P ∨ -a ∈ P := by
  have hc := hP.prop
  by_contra! h
  obtain ⟨p, hp, q, hq, h1⟩ := exists_eq hP h.1
  obtain ⟨p', hp', q', hq', h2⟩ := exists_eq hP h.2
  -- `-a²qq' = 1 + p''`
  refine hc.neg_one ?_
  have : (-1 : A) = p + p' + p * p' + a ^ 2 * (q * q') := by
    linear_combination (1 + p') * h1 - a * q * h2
  rw [this]
  exact hc.add (hc.add (hc.add hp hp') (hc.mul hp hp')) (hc.mul (hc.sq a) (hc.mul hq hq'))

/-- The ideal `I = P ∩ -P`. -/
def support (hP : Maximal IsRingCone P) : Ideal A where
  carrier := {a | a ∈ P ∧ -a ∈ P}
  zero_mem' := by simpa using hP.prop.zero
  add_mem' := by
    rintro a b ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨hP.prop.add h1 h3, by rw [neg_add]; exact hP.prop.add h2 h4⟩
  smul_mem' := by
    rintro c a ⟨h1, h2⟩
    rw [smul_eq_mul]
    rcases total hP c with h | h
    · exact ⟨hP.prop.mul h h1, by rw [← mul_neg]; exact hP.prop.mul h h2⟩
    · exact ⟨by rw [← neg_mul_neg]; exact hP.prop.mul h h2,
        by rw [← neg_mul]; exact hP.prop.mul h h1⟩

lemma mem_support (hP : Maximal IsRingCone P) {a : A} : a ∈ support hP ↔ a ∈ P ∧ -a ∈ P := Iff.rfl

/-- `I` is a prime ideal. -/
lemma isPrime (hP : Maximal IsRingCone P) : (support hP).IsPrime := by
  have hc := hP.prop
  refine ⟨fun h => ?_, fun {a b} hab => ?_⟩
  · have : (1 : A) ∈ support hP := h ▸ Submodule.mem_top
    exact hc.neg_one this.2
  -- After a change of signs `a, b ∉ P`.
  have key : ∀ a b : A, a ∉ P → b ∉ P → a * b ∉ support hP := by
    intro a b ha hb hab
    obtain ⟨p, hp, q, hq, h1⟩ := exists_eq hP ha
    obtain ⟨p', hp', q', hq', h2⟩ := exists_eq hP hb
    refine hc.neg_one ?_
    have : (-1 : A) = p + p' + p * p' + -(a * b) * (q * q') := by
      linear_combination (1 + p') * h1 - a * q * h2
    rw [this]
    exact hc.add (hc.add (hc.add hp hp') (hc.mul hp hp')) (hc.mul hab.2 (hc.mul hq hq'))
  by_contra! h
  have hneg : ∀ {c : A}, c ∉ support hP → ∃ c', c' ∉ P ∧ (c' = c ∨ c' = -c) := by
    intro c hc'
    by_cases h1 : c ∈ P
    · exact ⟨-c, fun h2 => hc' ⟨h1, h2⟩, .inr rfl⟩
    · exact ⟨c, h1, .inl rfl⟩
  obtain ⟨a', ha', ha⟩ := hneg h.1
  obtain ⟨b', hb', hb⟩ := hneg h.2
  refine key a' b' ha' hb' ?_
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact hab
  · rw [mul_neg]; exact neg_mem hab
  · rw [neg_mul]; exact neg_mem hab
  · rw [neg_mul_neg]; exact hab

/-- For `K`, the field of fractions of `A/I`, the condition `ā/b̄ ≥ 0 ⇔ ab ∈ P` defines an order. -/
lemma exists_order (hP : Maximal IsRingCone P) (K : Type*) [Field K] [Algebra A K]
    [Algebra (A ⧸ support hP) K] [IsScalarTower A (A ⧸ support hP) K]
    [IsFractionRing (A ⧸ support hP) K] :
    ∃ _ : LinearOrder K, IsStrictOrderedRing K ∧ ∀ a b : A, algebraMap A K b ≠ 0 →
      (0 ≤ algebraMap A K a / algebraMap A K b ↔ a * b ∈ P) := by
  have hc := hP.prop
  have hker : ∀ a : A, algebraMap A K a = 0 ↔ a ∈ support hP := by
    intro a
    rw [IsScalarTower.algebraMap_apply A (A ⧸ support hP) K,
      map_eq_zero_iff _ (IsFractionRing.injective (A ⧸ support hP) K)]
    exact Ideal.Quotient.eq_zero_iff_mem
  have := isPrime hP
  have hsurj : ∀ x : K, ∃ a b : A, algebraMap A K b ≠ 0 ∧ x = algebraMap A K a / algebraMap A K b := by
    intro x
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A ⧸ support hP) x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    refine ⟨a, b, ?_, ?_⟩
    · rw [IsScalarTower.algebraMap_apply A (A ⧸ support hP) K]
      exact (map_ne_zero_iff _ (IsFractionRing.injective (A ⧸ support hP) K)).2
        (nonZeroDivisors.ne_zero hb)
    · rw [IsScalarTower.algebraMap_apply A (A ⧸ support hP) K,
        IsScalarTower.algebraMap_apply A (A ⧸ support hP) K]
      rfl
  -- The condition depends only on the fraction.
  have hwell : ∀ a b c d : A, algebraMap A K b ≠ 0 → algebraMap A K d ≠ 0 →
      algebraMap A K a / algebraMap A K b = algebraMap A K c / algebraMap A K d →
      a * b ∈ P → c * d ∈ P := by
    intro a b c d hb hd h hab
    have h0 : a * d - c * b ∈ support hP := by
      rw [← hker, map_sub, map_mul, map_mul, sub_eq_zero]
      field_simp at h
      linear_combination h
    by_contra hcd
    have h1 : -(c * d) ∈ P := (total hP _).resolve_left hcd
    -- `ab d² = cd b² + …`, so `cd b²` lies in `I`.
    have h2 : c * d * b ^ 2 ∈ support hP := by
      refine ⟨?_, by rw [← neg_mul]; exact hc.mul h1 (hc.sq b)⟩
      have : c * d * b ^ 2 = a * b * d ^ 2 + -((a * d - c * b) * (b * d)) := by ring
      rw [this]
      exact hc.add (hc.mul hab (hc.sq d)) ((support hP).mul_mem_right _ h0).2
    rcases (isPrime hP).mem_or_mem h2 with h3 | h3
    · exact hcd h3.1
    · exact hb ((hker b).2 ((isPrime hP).mem_of_pow_mem 2 h3))
  let Q : Set K := {x | ∃ a b, algebraMap A K b ≠ 0 ∧ x = algebraMap A K a / algebraMap A K b ∧
    a * b ∈ P}
  have hQ : IsCone Q := by
    refine ⟨?_, ?_, fun x => ?_, ?_⟩
    · rintro _ _ ⟨a, b, hb, rfl, h⟩ ⟨c, d, hd, rfl, h'⟩
      refine ⟨a * d + c * b, b * d, by simp [hb, hd], ?_, ?_⟩
      · simp only [map_add, map_mul]; field_simp
      · have : (a * d + c * b) * (b * d) = a * b * d ^ 2 + c * d * b ^ 2 := by ring
        rw [this]; exact hc.add (hc.mul h (hc.sq d)) (hc.mul h' (hc.sq b))
    · rintro _ _ ⟨a, b, hb, rfl, h⟩ ⟨c, d, hd, rfl, h'⟩
      refine ⟨a * c, b * d, by simp [hb, hd], ?_, ?_⟩
      · simp only [map_mul]; field_simp
      · rw [mul_mul_mul_comm]; exact hc.mul h h'
    · obtain ⟨a, b, hb, rfl⟩ := hsurj x
      exact ⟨a ^ 2, b ^ 2, by simp [hb], by simp only [map_pow, div_pow],
        by rw [← mul_pow]; exact hc.sq _⟩
    · rintro ⟨a, b, hb, h, h'⟩
      have := hwell a b (-1) 1 hb (by simp) (by simp [← h]) h'
      exact hc.neg_one (by simpa using this)
  obtain ⟨o, ho, hle⟩ := Orders.exists_order hQ fun x => by
    obtain ⟨a, b, hb, rfl⟩ := hsurj x
    rcases total hP (a * b) with h | h
    · exact .inl ⟨a, b, hb, rfl, h⟩
    · exact .inr ⟨-a, b, hb, by rw [map_neg, neg_div], by rwa [neg_mul]⟩
  refine ⟨o, ho, fun a b hb => ?_⟩
  rw [hle, sub_zero]
  exact ⟨fun ⟨c, d, hd, h, h'⟩ => hwell c d a b hd hb h.symm h', fun h => ⟨a, b, hb, rfl, h⟩⟩

end IsRingCone
end Arche.Lessons.RealClosed.RingCones
