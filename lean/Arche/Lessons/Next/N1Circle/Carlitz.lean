import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.Tactic

/-!
# Carlitz: when every factorisation has the same length
-/

namespace Arche.Lessons.Next.N1Circle.Carlitz

open Ideal UniqueFactorizationMonoid
open scoped nonZeroDivisors

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-! ## Step 1: the group of classes -/

variable (R) in
/-- Two nonzero ideals belong to the same class if `α I = β J` with `α, β ≠ 0` in `R`. The product
of ideals respects classes. -/
def classCon : Con (Ideal R)⁰ where
  r I J := ∃ α β : R, α ≠ 0 ∧ β ≠ 0 ∧ span {α} * (I : Ideal R) = span {β} * (J : Ideal R)
  iseqv :=
    { refl := fun _ => ⟨1, 1, one_ne_zero, one_ne_zero, rfl⟩
      symm := fun ⟨α, β, h1, h2, h⟩ => ⟨β, α, h2, h1, h.symm⟩
      trans := by
        rintro I J K ⟨α, β, h1, h2, h⟩ ⟨γ, δ, h3, h4, h'⟩
        refine ⟨γ * α, β * δ, mul_ne_zero h3 h1, mul_ne_zero h2 h4, ?_⟩
        rw [← span_singleton_mul_span_singleton, ← span_singleton_mul_span_singleton, mul_assoc,
          h, mul_left_comm, h', mul_assoc] }
  mul' := by
    rintro I J K L ⟨α, β, h1, h2, h⟩ ⟨γ, δ, h3, h4, h'⟩
    refine ⟨α * γ, β * δ, mul_ne_zero h1 h3, mul_ne_zero h2 h4, ?_⟩
    rw [← span_singleton_mul_span_singleton, ← span_singleton_mul_span_singleton,
      Submonoid.coe_mul, Submonoid.coe_mul, mul_mul_mul_comm, h, h', mul_mul_mul_comm]

variable (R) in
/-- The classes of nonzero ideals, with the multiplication that comes from ideals. -/
abbrev Classes : Type _ := (classCon R).Quotient

/-- Every class has an inverse: if `0 ≠ α ∈ I`, then `(α) = I L`. -/
theorem exists_inv (x : Classes R) : ∃ y : Classes R, y * x = 1 := by
  induction x using Con.induction_on with | _ I => ?_
  obtain ⟨α, hα, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (nonZeroDivisors.coe_ne_zero I)
  obtain ⟨L, hL⟩ := dvd_iff_le.2 ((span_singleton_le_iff_mem (I : Ideal R)).2 hα)
  have hL0 : L ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hL
    exact h0 (span_singleton_eq_bot.1 hL)
  refine ⟨((⟨L, mem_nonZeroDivisors_of_ne_zero hL0⟩ : (Ideal R)⁰) : Classes R), ?_⟩
  rw [← Con.coe_mul, ← Con.coe_one, Con.eq]
  refine ⟨1, α, one_ne_zero, h0, ?_⟩
  simp only [Submonoid.coe_mul, Submonoid.coe_one, span_singleton_one, mul_one, hL]
  rw [mul_comm L, ← one_eq_top, one_mul]

/-- The classes form an abelian group. -/
noncomputable instance : CommGroup (Classes R) :=
  { (inferInstance : CommMonoid (Classes R)) with
    inv := fun x => (exists_inv x).choose
    inv_mul_cancel := fun x => (exists_inv x).choose_spec }

open Classical in
/-- The class of an ideal `I ≠ 0`. (The ideal `0` has no class and gets the value `1`.) -/
noncomputable def cls (I : Ideal R) : Classes R :=
  if h : I = 0 then 1 else ((⟨I, mem_nonZeroDivisors_of_ne_zero h⟩ : (Ideal R)⁰) : Classes R)

theorem cls_of_ne {I : Ideal R} (h : I ≠ 0) :
    cls I = ((⟨I, mem_nonZeroDivisors_of_ne_zero h⟩ : (Ideal R)⁰) : Classes R) := by
  unfold cls
  split_ifs with h0
  · exact absurd h0 h
  · rfl

theorem cls_eq_iff {I J : Ideal R} (hI : I ≠ 0) (hJ : J ≠ 0) :
    cls I = cls J ↔ ∃ α β : R, α ≠ 0 ∧ β ≠ 0 ∧ span {α} * I = span {β} * J := by
  rw [cls_of_ne hI, cls_of_ne hJ, Con.eq]
  rfl

theorem cls_mul {I J : Ideal R} (hI : I ≠ 0) (hJ : J ≠ 0) : cls (I * J) = cls I * cls J := by
  rw [cls_of_ne hI, cls_of_ne hJ, cls_of_ne (mul_ne_zero hI hJ), ← Con.coe_mul]
  rfl

theorem cls_surjective (x : Classes R) : ∃ I : Ideal R, I ≠ 0 ∧ cls I = x := by
  induction x using Con.induction_on with | _ I => ?_
  exact ⟨I, nonZeroDivisors.coe_ne_zero I, cls_of_ne (nonZeroDivisors.coe_ne_zero I)⟩

/-- The identity contains exactly the principal ideals. -/
theorem cls_eq_one_iff {I : Ideal R} (hI : I ≠ 0) : cls I = 1 ↔ ∃ γ : R, I = span {γ} := by
  have h1 : cls (1 : Ideal R) = 1 := by
    rw [cls_of_ne one_ne_zero, ← Con.coe_one]; rfl
  rw [← h1, cls_eq_iff hI one_ne_zero]
  constructor
  · rintro ⟨α, β, hα, hβ, h⟩
    rw [mul_one] at h
    -- `β = α γ` with `γ ∈ I`, and `I = γ R`
    have hm : β ∈ span {α} * I := h ▸ mem_span_singleton_self β
    obtain ⟨γ, -, rfl⟩ := mem_span_singleton_mul.1 hm
    refine ⟨γ, ?_⟩
    rw [← span_singleton_mul_span_singleton] at h
    exact mul_left_cancel₀ (by simpa using hα) h
  · rintro ⟨γ, rfl⟩
    have hγ : γ ≠ 0 := by simpa using hI
    exact ⟨1, γ, one_ne_zero, hγ, by rw [span_singleton_one, mul_one, ← one_eq_top, one_mul]⟩

theorem cls_pow {I : Ideal R} (hI : I ≠ 0) (k : ℕ) : cls (I ^ k) = cls I ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, cls_eq_one_iff one_ne_zero]; exact ⟨1, by simp⟩
  | succ k ih => rw [pow_succ, cls_mul (pow_ne_zero k hI) hI, ih, pow_succ]

/-! ## Step 2: which products of prime ideals belong to irreducible elements -/

omit [IsDedekindDomain R] in
theorem prod_eq_one {T : Multiset (Ideal R)} (hT : ∀ P ∈ T, Prime P) (h : T.prod = 1) : T = 0 := by
  by_contra h0
  obtain ⟨P, hP⟩ := Multiset.exists_mem_of_ne_zero h0
  exact (hT P hP).not_isUnit (isUnit_of_dvd_one (h ▸ Multiset.dvd_prod hP))

theorem prod_ne_zero' {T : Multiset (Ideal R)} (hT : ∀ P ∈ T, Prime P) :
    T.prod ≠ 0 :=
  Multiset.prod_ne_zero fun h => (hT 0 h).ne_zero rfl

/-- Step 2. Let `(a) = P₁ ⋯ P_k` with prime ideals and `k ≥ 1`. Then `a` is irreducible if and only
if no product of some but not all of the `Pᵢ`, and at least one, is principal. -/
theorem step2 {a : R} {T : Multiset (Ideal R)} (hT : ∀ P ∈ T, Prime P) (h0 : T ≠ 0)
    (h : span {a} = T.prod) :
    Irreducible a ↔ ∀ U ≤ T, U ≠ 0 → U ≠ T → cls U.prod ≠ 1 := by
  classical
  constructor
  · intro hirr U hU hU0 hUT hc
    have hU' : ∀ P ∈ U, Prime P := fun P hP => hT P (Multiset.mem_of_le hU hP)
    obtain ⟨V, rfl⟩ := Multiset.le_iff_exists_add.1 hU
    have hV' : ∀ P ∈ V, Prime P := fun P hP => hT P (Multiset.mem_add.2 (Or.inr hP))
    obtain ⟨b, hb⟩ := (cls_eq_one_iff (prod_ne_zero' hU')).1 hc
    rw [Multiset.prod_add] at h
    -- `b` divides `a`, and `a = b c`, where `(c)` is the product of the others
    obtain ⟨c, rfl⟩ : b ∣ a := by
      rw [← span_singleton_le_span_singleton, h, ← hb]; exact mul_le_left
    have hcV : span {c} = V.prod := by
      rw [← span_singleton_mul_span_singleton, ← hb] at h
      exact mul_left_cancel₀ (prod_ne_zero' hU') h
    rcases hirr.isUnit_or_isUnit rfl with hu | hu
    · exact hU0 (prod_eq_one hU' (by rw [hb, one_eq_top, span_singleton_eq_top]; exact hu))
    · have : V = 0 :=
        prod_eq_one hV' (by rw [← hcV, one_eq_top, span_singleton_eq_top]; exact hu)
      exact hUT (by rw [this, add_zero])
  · intro H
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact prod_ne_zero' hT (by rw [← h]; simp)
    refine ⟨fun hu => h0 (prod_eq_one hT ?_), fun b c hbc => ?_⟩
    · rw [← h, one_eq_top, span_singleton_eq_top]; exact hu
    · by_contra hn
      push Not at hn
      have hb0 : span {b} ≠ (0 : Ideal R) := by
        simpa using left_ne_zero_of_mul (hbc ▸ ha0)
      have hc0 : span {c} ≠ (0 : Ideal R) := by
        simpa using right_ne_zero_of_mul (hbc ▸ ha0)
      -- the factorisation of ideals is unique
      have e : normalizedFactors (span {b}) + normalizedFactors (span {c}) = T := by
        rw [← normalizedFactors_mul hb0 hc0, span_singleton_mul_span_singleton, ← hbc, h,
          normalizedFactors_prod_of_prime hT]
      have hne {x : R} (hx0 : span {x} ≠ (0 : Ideal R)) (hx : ¬ IsUnit x) :
          normalizedFactors (span {x}) ≠ 0 := by
        rw [Ne, normalizedFactors_eq_zero_iff hx0, Ideal.isUnit_iff, span_singleton_eq_top]
        exact hx
      refine H (normalizedFactors (span {b})) (e ▸ Multiset.le_add_right _ _) (hne hb0 hn.1)
        (fun h' => hne hc0 hn.2 ?_) ?_
      · rw [h'] at e
        exact add_eq_left.1 e
      · rw [prod_normalizedFactors_eq_self hb0, cls_eq_one_iff hb0]
        exact ⟨b, rfl⟩

/-! ## Step 3: the number of factors -/

/-- A multiset with at least `k` members has a part with `k` members. -/
theorem exists_part {A : Type*} {T : Multiset A} {k : ℕ} (h : k ≤ T.card) :
    ∃ U ≤ T, U.card = k := by
  induction T using Quotient.inductionOn with
  | _ l => exact ⟨(l.take k : List A), (List.take_sublist k l).subperm, by simpa using h⟩

open Classical in
/-- The number of principal prime factors of an ideal. -/
noncomputable def principalCount (I : Ideal R) : ℕ :=
  ((normalizedFactors I).filter fun P => cls P = 1).card

open Classical in
/-- The number of the other prime factors of an ideal. -/
noncomputable def otherCount (I : Ideal R) : ℕ :=
  ((normalizedFactors I).filter fun P => cls P ≠ 1).card

theorem mem_prime {I P : Ideal R} (h : P ∈ normalizedFactors I) : Prime P :=
  prime_of_normalized_factor P h

/-- An irreducible element belongs either to one principal prime ideal or to a product of at least
two prime ideals, none of them principal. -/
theorem irreducible_shape {x : R} (hx : Irreducible x) :
    (principalCount (span {x}) = 1 ∧ otherCount (span {x}) = 0) ∨
    (principalCount (span {x}) = 0 ∧
      otherCount (span {x}) = (normalizedFactors (span {x})).card ∧
      2 ≤ (normalizedFactors (span {x})).card ∧
      ∀ P ∈ normalizedFactors (span {x}), cls P ≠ 1) := by
  classical
  have hx0 : span {x} ≠ (0 : Ideal R) := by simpa using hx.ne_zero
  have h0 : normalizedFactors (span {x}) ≠ 0 := by
    rw [Ne, normalizedFactors_eq_zero_iff hx0, Ideal.isUnit_iff, span_singleton_eq_top]
    exact hx.not_isUnit
  have hprod := prod_normalizedFactors_eq_self hx0
  have H := (step2 (fun P hP => mem_prime hP) h0 hprod.symm).1 hx
  have hpr : cls (span {x}) = 1 := (cls_eq_one_iff hx0).2 ⟨x, rfl⟩
  unfold principalCount otherCount
  generalize normalizedFactors (span {x}) = T at *
  by_cases h : ∃ P ∈ T, cls P = 1
  · left
    obtain ⟨P, hP, h1⟩ := h
    have : {P} = T := by
      by_contra hne
      exact H {P} (Multiset.singleton_le.2 hP) (Multiset.singleton_ne_zero P) hne (by simpa using h1)
    subst this
    simp [Multiset.filter_singleton, h1]
  · right
    push Not at h
    refine ⟨?_, ?_, ?_, h⟩
    · rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]; exact h
    · rw [Multiset.filter_eq_self.2 h]
    · by_contra hlt
      have h1 : T.card = 1 := by
        have := Multiset.card_pos.2 h0
        omega
      obtain ⟨P, rfl⟩ := Multiset.card_eq_one.1 h1
      exact h P (Multiset.mem_singleton_self P) (by rw [← hpr, ← hprod]; simp)

/-- The count in Step 3. Suppose that at most `B` nonprincipal prime ideals belong to an irreducible
element. Let `(a)` have `r` principal prime factors and `N` others. Then each factorisation of `a`
has `r + k'` factors with `2k' ≤ N ≤ Bk'`. -/
theorem count (B : ℕ) (hB : ∀ x : R, Irreducible x → otherCount (span {x}) ≤ B)
    (s : Multiset R) (hs : ∀ x ∈ s, Irreducible x) :
    ∃ k', s.card = principalCount (span {s.prod}) + k' ∧
      2 * k' ≤ otherCount (span {s.prod}) ∧ otherCount (span {s.prod}) ≤ B * k' := by
  classical
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨0, ?_, ?_, ?_⟩ <;>
      simp [principalCount, otherCount, span_singleton_one, ← one_eq_top]
  | cons x s ih =>
    obtain ⟨hx, hs⟩ := Multiset.forall_mem_cons.1 hs
    obtain ⟨k, h1, h2, h3⟩ := ih hs
    have hx0 : span {x} ≠ (0 : Ideal R) := by simpa using hx.ne_zero
    have hs0 : span {s.prod} ≠ (0 : Ideal R) := by
      simpa using fun h => (hs 0 h).ne_zero rfl
    have e1 : principalCount (span {(x ::ₘ s).prod}) =
        principalCount (span {x}) + principalCount (span {s.prod}) := by
      rw [Multiset.prod_cons, ← span_singleton_mul_span_singleton]
      simp only [principalCount]
      rw [normalizedFactors_mul hx0 hs0, Multiset.filter_add, Multiset.card_add]
    have e2 : otherCount (span {(x ::ₘ s).prod}) =
        otherCount (span {x}) + otherCount (span {s.prod}) := by
      rw [Multiset.prod_cons, ← span_singleton_mul_span_singleton]
      simp only [otherCount]
      rw [normalizedFactors_mul hx0 hs0, Multiset.filter_add, Multiset.card_add]
    have hBx := hB x hx
    rw [e1, e2, Multiset.card_cons]
    rcases irreducible_shape hx with ⟨h4, h5⟩ | ⟨h4, h5, h6, -⟩
    · exact ⟨k, by omega, by omega, by omega⟩
    · exact ⟨k + 1, by omega, by omega, by rw [mul_add]; omega⟩

/-- If `G` has at most two elements, the product of two classes other than the identity is the
identity. -/
theorem mul_eq_one_of_card {G : Type*} [Group G] (hG : ENat.card G ≤ 2) {x y : G} (hx : x ≠ 1)
    (hy : y ≠ 1) : x * y = 1 := by
  by_contra h
  have h3 : ({1, x, x * y} : Set G).encard = 3 := by
    rw [Set.encard_eq_three]
    exact ⟨1, x, x * y, hx.symm, Ne.symm h, by simpa using hy, rfl⟩
  have := (Set.encard_le_encard (Set.subset_univ ({1, x, x * y} : Set G))).trans
    (Set.encard_univ G ▸ hG)
  rw [h3] at this
  exact absurd this (by decide)

/-- Step 3: part (a). -/
theorem step3 (hG : ENat.card (Classes R) ≤ 2) (s t : Multiset R) (hs : ∀ x ∈ s, Irreducible x)
    (ht : ∀ x ∈ t, Irreducible x) (h : Associated s.prod t.prod) : s.card = t.card := by
  have hB (x : R) (hx : Irreducible x) : otherCount (span {x}) ≤ 2 := by
    classical
    rcases irreducible_shape hx with ⟨-, h5⟩ | ⟨-, h5, h6, h7⟩
    · omega
    · have hx0 : span {x} ≠ (0 : Ideal R) := by simpa using hx.ne_zero
      obtain ⟨U, hU, hU2⟩ := exists_part h6
      obtain ⟨P, Q, rfl⟩ := Multiset.card_eq_two.1 hU2
      have hP : P ∈ normalizedFactors (span {x}) := Multiset.mem_of_le hU (by simp)
      have hQ : Q ∈ normalizedFactors (span {x}) := Multiset.mem_of_le hU (by simp)
      have : ({P, Q} : Multiset (Ideal R)) = normalizedFactors (span {x}) := by
        by_contra hne
        refine (step2 (fun P hP => mem_prime hP) ?_ (prod_normalizedFactors_eq_self hx0).symm).1 hx
          _ hU (by simp) hne ?_
        · rintro h0; simp [h0] at hP
        · rw [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton,
            cls_mul (mem_prime hP).ne_zero (mem_prime hQ).ne_zero]
          exact mul_eq_one_of_card hG (h7 P hP) (h7 Q hQ)
      rw [h5, ← this, hU2]
  obtain ⟨k, h1, h2, h3⟩ := count 2 hB s hs
  obtain ⟨l, h4, h5, h6⟩ := count 2 hB t ht
  rw [span_singleton_eq_span_singleton.2 h] at h1 h2 h3
  omega

/-! ## Steps 4 to 6: different numbers of factors -/

/-- Two or three prime ideals, none of them principal, whose product is `(a)`, belong to an
irreducible element: a product of two out of three has the inverse class of the third one. -/
theorem irreducible_of_card_le {a : R} {T : Multiset (Ideal R)} (hT : ∀ P ∈ T, Prime P)
    (h0 : T ≠ 0) (h3 : T.card ≤ 3) (h1 : ∀ P ∈ T, cls P ≠ 1) (h : span {a} = T.prod) :
    Irreducible a := by
  classical
  refine (step2 hT h0 h).2 fun U hU hU0 hUT hc => ?_
  obtain ⟨V, rfl⟩ := Multiset.le_iff_exists_add.1 hU
  have hV0 : V ≠ 0 := by rintro rfl; simp at hUT
  have c1 := Multiset.card_pos.2 hU0
  have c2 := Multiset.card_pos.2 hV0
  rw [Multiset.card_add] at h3
  have hU' : ∀ P ∈ U, Prime P := fun P hP => hT P (Multiset.mem_add.2 (Or.inl hP))
  have hV' : ∀ P ∈ V, Prime P := fun P hP => hT P (Multiset.mem_add.2 (Or.inr hP))
  have hV : cls V.prod = 1 := by
    have e : cls (U.prod * V.prod) = 1 := by
      rw [← Multiset.prod_add, cls_eq_one_iff (prod_ne_zero' hT)]
      exact ⟨a, h.symm⟩
    rwa [cls_mul (prod_ne_zero' hU') (prod_ne_zero' hV'), hc, one_mul] at e
  have : U.card = 1 ∨ V.card = 1 := by omega
  rcases this with hh | hh <;> obtain ⟨P, rfl⟩ := Multiset.card_eq_one.1 hh
  · exact h1 P (by simp) (by simpa using hc)
  · exact h1 P (by simp) (by simpa using hV)

variable (R) in
/-- Some element has factorisations with different numbers of factors. -/
def HasTwoLengths : Prop :=
  ∃ s t : Multiset R, (∀ x ∈ s, Irreducible x) ∧ (∀ x ∈ t, Irreducible x) ∧ s.prod = t.prod ∧
    s.card ≠ t.card

/-- If two products of irreducible elements generate the same ideal, the unit between them goes
into one of the factors. -/
theorem twoLengths_of_span {s : Multiset R} {c : R} {t : Multiset R} (hs : ∀ x ∈ s, Irreducible x)
    (hc : Irreducible c) (ht : ∀ x ∈ t, Irreducible x)
    (h : span {s.prod} = span {c * t.prod}) (hne : s.card ≠ t.card + 1) : HasTwoLengths R := by
  obtain ⟨u, hu⟩ := (span_singleton_eq_span_singleton.1 h).symm
  refine ⟨s, (c * u) ::ₘ t, hs, Multiset.forall_mem_cons.2 ⟨?_, ht⟩, ?_, by simpa using hne⟩
  · exact (associated_mul_unit_right c u u.isUnit).irreducible hc
  · rw [Multiset.prod_cons, ← hu]; ring

section Lengths

variable (H : ∀ g : Classes R, ∃ P : Ideal R, P.IsPrime ∧ P ≠ ⊥ ∧ cls P = g)

include H

theorem choose_prime (g : Classes R) : ∃ P : Ideal R, Prime P ∧ cls P = g := by
  obtain ⟨P, h1, h2, h3⟩ := H g
  exact ⟨P, prime_of_isPrime h2 h1, h3⟩

omit H in
/-- A pair of prime ideals with inverse classes other than the identity. -/
theorem pair {P Q : Ideal R} (hP : Prime P) (hQ : Prime Q) (h : cls P * cls Q = 1)
    (h1 : cls P ≠ 1) : ∃ c, Irreducible c ∧ span {c} = P * Q := by
  obtain ⟨c, hc⟩ := (cls_eq_one_iff (mul_ne_zero hP.ne_zero hQ.ne_zero)).1
    ((cls_mul hP.ne_zero hQ.ne_zero).trans h)
  have h2 : cls Q ≠ 1 := fun h2 => h1 (by simpa [h2] using h)
  exact ⟨c, irreducible_of_card_le (T := {P, Q}) (by simp [hP, hQ]) (by simp) (by simp)
    (by simp [h1, h2]) (by simp [hc]), hc.symm⟩

omit H in
/-- Three prime ideals, none of them principal, with a principal product. -/
theorem triple {P Q S : Ideal R} (hP : Prime P) (hQ : Prime Q) (hS : Prime S)
    (h : cls P * cls Q * cls S = 1) (h1 : cls P ≠ 1) (h2 : cls Q ≠ 1) (h3 : cls S ≠ 1) :
    ∃ d, Irreducible d ∧ span {d} = P * Q * S := by
  have hPQ := mul_ne_zero hP.ne_zero hQ.ne_zero
  obtain ⟨c, hc⟩ := (cls_eq_one_iff (mul_ne_zero hPQ hS.ne_zero)).1
    (by rw [cls_mul hPQ hS.ne_zero, cls_mul hP.ne_zero hQ.ne_zero, h])
  exact ⟨c, irreducible_of_card_le (T := {P, Q, S}) (by simp [hP, hQ, hS]) (by simp) (by simp)
    (by simp [h1, h2, h3]) (by simp [← hc, mul_assoc]), hc.symm⟩

omit H in
/-- The power `P^m`, where `m` is the order of the class of `P`. -/
theorem power {P : Ideal R} (hP : Prime P) {m : ℕ} (hm : orderOf (cls P) = m) (h0 : 0 < m) :
    ∃ a, Irreducible a ∧ span {a} = P ^ m := by
  obtain ⟨a, ha⟩ := (cls_eq_one_iff (pow_ne_zero m hP.ne_zero)).1
    ((cls_pow hP.ne_zero m).trans (hm ▸ pow_orderOf_eq_one _))
  refine ⟨a, (step2 (T := Multiset.replicate m P)
    (fun Q hQ => (Multiset.eq_of_mem_replicate hQ) ▸ hP) ?_ (by simp [ha])).2 ?_, ha.symm⟩
  · intro h
    have := congrArg Multiset.card h
    simp at this
    omega
  · intro U hU hU0 hUm
    obtain ⟨k, hk, rfl⟩ := Multiset.le_replicate_iff.1 hU
    have hk0 : k ≠ 0 := by rintro rfl; simp at hU0
    have hkm : k ≠ m := by rintro rfl; exact hUm rfl
    rw [Multiset.prod_replicate, cls_pow hP.ne_zero]
    exact pow_ne_one_of_lt_orderOf hk0 (by omega)

/-- Step 4: a class of finite order `m ≥ 3` gives an element with factorisations of `2` and of `m`
factors. -/
theorem step4 (g : Classes R) (h3 : 3 ≤ orderOf g) : HasTwoLengths R := by
  obtain ⟨P, hP, rfl⟩ := choose_prime H g
  obtain ⟨Q, hQ, hQg⟩ := choose_prime H (cls P)⁻¹
  have h1 : cls P ≠ 1 := fun h => by rw [h, orderOf_one] at h3; omega
  obtain ⟨a, ha, ha'⟩ := power hP rfl (by omega)
  obtain ⟨b, hb, hb'⟩ := power hQ (m := orderOf (cls P)) (by rw [hQg, orderOf_inv]) (by omega)
  obtain ⟨c, hc, hc'⟩ := pair hP hQ (by rw [hQg, mul_inv_cancel]) h1
  obtain ⟨n, hn⟩ : ∃ n, orderOf (cls P) = n + 1 := ⟨orderOf (cls P) - 1, by omega⟩
  refine twoLengths_of_span (s := {a, b}) (c := c) (t := Multiset.replicate n c)
    (by simp [ha, hb]) hc (fun x hx => Multiset.eq_of_mem_replicate hx ▸ hc) ?_ ?_
  · rw [Multiset.prod_replicate, ← pow_succ', ← span_singleton_pow, hc', ← hn, mul_pow, ← ha',
      ← hb', span_singleton_mul_span_singleton]
    simp
  · simp; omega

/-- Step 5: a class of infinite order gives an element with factorisations of `2` and of `3`
factors. -/
theorem step5 (g : Classes R) (hg : orderOf g = 0) : HasTwoLengths R := by
  have hk (k : ℕ) (hk : 0 < k) : g ^ k ≠ 1 := fun h =>
    orderOf_eq_zero_iff'.1 hg k hk h
  have h1 : g ≠ 1 := by simpa using hk 1 one_pos
  have h2 : g ^ 2 ≠ 1 := hk 2 two_pos
  obtain ⟨P, hP, hPg⟩ := choose_prime H g
  obtain ⟨Q, hQ, hQg⟩ := choose_prime H g⁻¹
  obtain ⟨S, hS, hSg⟩ := choose_prime H (g ^ 2)
  obtain ⟨U, hU, hUg⟩ := choose_prime H (g ^ 2)⁻¹
  obtain ⟨a, ha, ha'⟩ := triple hP hP hU (by rw [hPg, hUg]; group) (hPg ▸ h1) (hPg ▸ h1)
    (by rw [hUg]; exact inv_ne_one.2 h2)
  obtain ⟨b, hb, hb'⟩ := triple hQ hQ hS (by rw [hQg, hSg]; group)
    (by rw [hQg]; exact inv_ne_one.2 h1) (by rw [hQg]; exact inv_ne_one.2 h1) (hSg ▸ h2)
  obtain ⟨c, hc, hc'⟩ := pair hP hQ (by rw [hPg, hQg, mul_inv_cancel]) (hPg ▸ h1)
  obtain ⟨d, hd, hd'⟩ := pair hS hU (by rw [hSg, hUg, mul_inv_cancel]) (hSg ▸ h2)
  refine twoLengths_of_span (s := {a, b}) (c := c) (t := {c, d}) (by simp [ha, hb]) hc
    (by simp [hc, hd]) ?_ (by simp)
  simp only [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton,
    ← span_singleton_mul_span_singleton, ha', hb', hc', hd']
  ring

/-- Step 6: two different classes of order two give an element with factorisations of `2` and of
`3` factors. -/
theorem step6 (hall : ∀ g : Classes R, g * g = 1) {g h : Classes R} (hg : g ≠ 1) (hh : h ≠ 1)
    (hgh : g ≠ h) : HasTwoLengths R := by
  have hk : g * h ≠ 1 := fun e => hgh (mul_right_cancel (e.trans (hall h).symm))
  obtain ⟨P, hP, hPg⟩ := choose_prime H g
  obtain ⟨Q, hQ, hQg⟩ := choose_prime H h
  obtain ⟨S, hS, hSg⟩ := choose_prime H (g * h)
  obtain ⟨a, ha, ha'⟩ := pair hP hP (hall _) (hPg ▸ hg)
  obtain ⟨b, hb, hb'⟩ := pair hQ hQ (hall _) (hQg ▸ hh)
  obtain ⟨c, hc, hc'⟩ := pair hS hS (hall _) (hSg ▸ hk)
  obtain ⟨d, hd, hd'⟩ := triple hP hQ hS (by rw [hPg, hQg, hSg]; exact hall _) (hPg ▸ hg)
    (hQg ▸ hh) (hSg ▸ hk)
  refine twoLengths_of_span (s := {a, b, c}) (c := d) (t := {d}) (by simp [ha, hb, hc]) hd
    (by simp [hd]) ?_ (by simp)
  simp only [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton,
    ← span_singleton_mul_span_singleton, ha', hb', hc', hd']
  ring

/-- Part (b): the three cases together. -/
theorem partb (hG : 2 < ENat.card (Classes R)) : HasTwoLengths R := by
  -- two different classes other than the identity
  obtain ⟨g, h, hg, hh, hgh⟩ : ∃ g h : Classes R, g ≠ 1 ∧ h ≠ 1 ∧ g ≠ h := by
    by_contra hn
    push Not at hn
    obtain ⟨g, hg⟩ : ∃ g : Classes R, ∀ x, x ≠ 1 → x = g := by
      by_cases h1 : ∃ g : Classes R, g ≠ 1
      · obtain ⟨g, hg⟩ := h1
        exact ⟨g, fun x hx => hn x g hx hg⟩
      · push Not at h1
        exact ⟨1, fun x _ => h1 x⟩
    have hsub : (Set.univ : Set (Classes R)) ⊆ {1, g} := fun x _ => by
      by_cases hx : x = 1
      · exact Or.inl hx
      · exact Or.inr (hg x hx)
    have := (Set.encard_le_encard hsub).trans (Set.encard_insert_le {g} 1)
    rw [Set.encard_univ, Set.encard_singleton, one_add_one_eq_two] at this
    exact absurd hG (not_lt.2 this)
  by_cases h0 : ∃ x : Classes R, orderOf x = 0
  · obtain ⟨x, hx⟩ := h0
    exact step5 H x hx
  by_cases h3 : ∃ x : Classes R, 3 ≤ orderOf x
  · obtain ⟨x, hx⟩ := h3
    exact step4 H x hx
  push Not at h0 h3
  refine step6 H (fun x => ?_) hg hh hgh
  have h1 := h0 x
  have h2 := h3 x
  have h4 : orderOf x ∣ 2 := by
    have : orderOf x = 1 ∨ orderOf x = 2 := by omega
    rcases this with e | e <;> rw [e]
    exact one_dvd 2
  rw [← pow_two]
  exact orderOf_dvd_iff_pow_eq_one.1 h4

end Lengths

/-- `ring.factors.carlitz.proof`. The classes of nonzero ideals of a Dedekind domain form an abelian
group under multiplication of ideals, whose identity is the class of the principal ideals.
(a) If it has at most two elements, any two factorisations of an element have the same number of
factors, also when the products agree only up to a unit. (b) If it has more than two elements and
every class contains a prime ideal other than `0`, some element has two factorisations with
different numbers of factors. -/
theorem carlitz (R : Type*) [CommRing R] [IsDedekindDomain R] :
    ((∀ x : Classes R, ∃ I : Ideal R, I ≠ 0 ∧ cls I = x) ∧
      (∀ I J : Ideal R, I ≠ 0 → J ≠ 0 →
        (cls I = cls J ↔ ∃ α β : R, α ≠ 0 ∧ β ≠ 0 ∧ span {α} * I = span {β} * J)) ∧
      (∀ I J : Ideal R, I ≠ 0 → J ≠ 0 → cls (I * J) = cls I * cls J) ∧
      (∀ I : Ideal R, I ≠ 0 → (cls I = 1 ↔ ∃ γ : R, I = span {γ}))) ∧
    (ENat.card (Classes R) ≤ 2 → ∀ s t : Multiset R, (∀ x ∈ s, Irreducible x) →
      (∀ x ∈ t, Irreducible x) → Associated s.prod t.prod → s.card = t.card) ∧
    (2 < ENat.card (Classes R) →
      (∀ g : Classes R, ∃ P : Ideal R, P.IsPrime ∧ P ≠ ⊥ ∧ cls P = g) →
      ∃ s t : Multiset R, (∀ x ∈ s, Irreducible x) ∧ (∀ x ∈ t, Irreducible x) ∧
        s.prod = t.prod ∧ s.card ≠ t.card) :=
  ⟨⟨cls_surjective, fun _ _ => cls_eq_iff, fun _ _ => cls_mul, fun _ => cls_eq_one_iff⟩,
    step3, fun hG H => partb H hG⟩

/-! ## Three classes -/

/-- In a group with exactly three elements, two different elements other than the identity have the
product `1`. -/
theorem mul_eq_one_of_three {G : Type*} [Group G] (hG : ENat.card G = 3) {x y : G} (hx : x ≠ 1)
    (hy : y ≠ 1) (hxy : x ≠ y) : x * y = 1 := by
  by_contra h
  have h3 : ({1, x, y, x * y} : Set G).encard = 4 := by
    rw [Set.encard_insert_of_notMem, Set.encard_eq_three.2
      ⟨x, y, x * y, hxy, by simpa using hy, by simpa using hx, rfl⟩]
    · rfl
    · simp [hx.symm, hy.symm, Ne.symm h]
  have := (Set.encard_le_encard (Set.subset_univ ({1, x, y, x * y} : Set G))).trans
    (Set.encard_univ G ▸ hG).le
  rw [h3] at this
  exact absurd this (by decide)

/-- `x.ring.factors.three-classes.solution`, Step 1: with exactly three classes, an irreducible
element belongs to one principal prime ideal, or to two or three that are not principal. -/
theorem threeClasses_step1 (hG : ENat.card (Classes R) = 3) {a : R} (ha : Irreducible a)
    {T : Multiset (Ideal R)} (hT : ∀ P ∈ T, Prime P) (h : span {a} = T.prod) :
    (T.card = 1 ∧ ∀ P ∈ T, cls P = 1) ∨ ((T.card = 2 ∨ T.card = 3) ∧ ∀ P ∈ T, cls P ≠ 1) := by
  classical
  have h0 : T ≠ 0 := by
    rintro rfl
    exact ha.not_isUnit (span_singleton_eq_top.1 (by rw [h, ← one_eq_top]; simp))
  have H := (step2 hT h0 h).1 ha
  by_cases hp : ∃ P ∈ T, cls P = 1
  · left
    obtain ⟨P, hP, h1⟩ := hp
    have : {P} = T := by
      by_contra hne
      exact H {P} (Multiset.singleton_le.2 hP) (Multiset.singleton_ne_zero P) hne (by simpa using h1)
    subst this
    simpa using h1
  · right
    push Not at hp
    refine ⟨?_, hp⟩
    have h2 : 2 ≤ T.card := by
      by_contra hlt
      have h1 : T.card = 1 := by
        have := Multiset.card_pos.2 h0
        omega
      obtain ⟨P, rfl⟩ := Multiset.card_eq_one.1 h1
      refine hp P (by simp) ((cls_eq_one_iff (hT P (by simp)).ne_zero).2 ⟨a, ?_⟩)
      simpa using h.symm
    by_cases hd : ∃ P ∈ T, ∃ Q ∈ T, cls P ≠ cls Q
    · -- both nontrivial classes occur
      left
      obtain ⟨P, hP, Q, hQ, hPQ⟩ := hd
      have hle : ({P, Q} : Multiset (Ideal R)) ≤ T := by
        obtain ⟨T', rfl⟩ := Multiset.exists_cons_of_mem hP
        have hQ' : Q ∈ T' := (Multiset.mem_cons.1 hQ).resolve_left (by rintro rfl; exact hPQ rfl)
        exact Multiset.cons_le_cons P (Multiset.singleton_le.2 hQ')
      have : ({P, Q} : Multiset (Ideal R)) = T := by
        by_contra hne
        refine H _ hle (by simp) hne ?_
        rw [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton,
          cls_mul (hT P hP).ne_zero (hT Q hQ).ne_zero]
        exact mul_eq_one_of_three hG (hp P hP) (hp Q hQ) hPQ
      rw [← this]; simp
    · -- all classes are equal
      push Not at hd
      by_contra hn
      push Not at hn
      obtain ⟨U, hU, hU3⟩ := exists_part (show 3 ≤ T.card by omega)
      have hne : U ≠ T := by rintro rfl; exact hn.2 hU3
      obtain ⟨P, Q, S, rfl⟩ := Multiset.card_eq_three.1 hU3
      have hP : P ∈ T := Multiset.mem_of_le hU (by simp)
      have hQ : Q ∈ T := Multiset.mem_of_le hU (by simp)
      have hS : S ∈ T := Multiset.mem_of_le hU (by simp)
      refine H _ hU (by simp) hne ?_
      simp only [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton]
      rw [cls_mul (hT P hP).ne_zero (mul_ne_zero (hT Q hQ).ne_zero (hT S hS).ne_zero),
        cls_mul (hT Q hQ).ne_zero (hT S hS).ne_zero, ← hd P hP Q hQ, ← hd P hP S hS, ← pow_two,
        ← pow_succ']
      have hc : Nat.card (Classes R) = 3 := by
        rw [← ENat.toNat_card, hG]; rfl
      have := pow_card_eq_one' (x := cls P)
      rwa [hc] at this

/-- `x.ring.factors.three-classes.solution`. Let a Dedekind domain have exactly three classes of
ideals. If an element has a factorisation with `k` irreducible factors and another one with `l`,
then `l ≤ (3/2) k`. -/
theorem threeClasses (R : Type*) [CommRing R] [IsDedekindDomain R]
    (hG : ENat.card (Classes R) = 3) (s t : Multiset R) (hs : ∀ x ∈ s, Irreducible x)
    (ht : ∀ x ∈ t, Irreducible x) (h : s.prod = t.prod) :
    (t.card : ℚ) ≤ 3 / 2 * s.card := by
  have hB (x : R) (hx : Irreducible x) : otherCount (span {x}) ≤ 3 := by
    rcases irreducible_shape hx with ⟨-, h5⟩ | ⟨-, h5, h6, -⟩
    · omega
    · have hx0 : span {x} ≠ (0 : Ideal R) := by simpa using hx.ne_zero
      rcases threeClasses_step1 hG hx (fun P hP => mem_prime hP)
        (prod_normalizedFactors_eq_self hx0).symm with ⟨h7, -⟩ | ⟨h7, -⟩ <;> omega
  -- `2 l' ≤ N ≤ 3 k'`
  obtain ⟨k', h1, h2, h3⟩ := count 3 hB s hs
  obtain ⟨l', h4, h5, h6⟩ := count 3 hB t ht
  rw [h] at h1 h2 h3
  have : 2 * t.card ≤ 3 * s.card := by omega
  have : (2 : ℚ) * t.card ≤ 3 * s.card := by exact_mod_cast this
  linarith

end Arche.Lessons.Next.N1Circle.Carlitz
