import Arche.Lessons.Next.N6Sides.Completion
import Mathlib.Data.EReal.Basic
import Mathlib.NumberTheory.Real.Irrational

/-!
# How many points are missing?
-/

namespace Arche.Lessons.Next.N6Sides.CompletionNewPoints

open Set Completion

universe u

/-- The members of `C(P)` that are not of the form `↓x`. -/
def New (P : Type u) [PartialOrder P] : Set (C P) := {A | ∀ x, A ≠ down x}

/-- A set with a greatest element `x` gives `↓x`. -/
theorem ul_of_greatest {P : Type u} [PartialOrder P] {A : Set P} {x : P} (h : IsGreatest A x) :
    lowerBounds (upperBounds A) = Iic x := ul_eq_down h.isLUB

/-- A set without upper bounds gives the whole set. -/
theorem ul_of_unbounded {P : Type u} [PartialOrder P] {A : Set P} (h : upperBounds A = ∅) :
    lowerBounds (upperBounds A) = univ := by rw [h, lowerBounds_empty]

/-! ### Step 1: antichains -/

section Antichain
variable {P : Type u} [PartialOrder P] (hP : ∀ x y : P, x ≤ y → x = y)
include hP

theorem anti_down (x : P) : Iic x = {x} :=
  Set.ext fun y => ⟨fun h => hP y x h, fun h => (show y = x from h).le⟩

variable [Nontrivial P]

/-- `∅^u = P` and `P^l = ∅`. -/
theorem anti_empty : lowerBounds (upperBounds (∅ : Set P)) = ∅ := by
  rw [upperBounds_empty]
  refine eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨y, hy⟩ := exists_ne x
  exact hy (hP x y (hx (mem_univ y))).symm

theorem anti_members (A : Set P) :
    lowerBounds (upperBounds A) = A ↔ A = ∅ ∨ A = univ ∨ ∃ x, A = Iic x := by
  constructor
  · intro h
    rcases A.eq_empty_or_nonempty with e | ⟨x, hx⟩
    · exact Or.inl e
    · by_cases hs : ∃ y ∈ A, y ≠ x
      · obtain ⟨y, hy, hyx⟩ := hs
        have : upperBounds A = ∅ := eq_empty_of_forall_notMem fun u hu =>
          hyx ((hP y u (hu hy)).trans (hP x u (hu hx)).symm)
        exact Or.inr (Or.inl (h.symm.trans (ul_of_unbounded this)))
      · push Not at hs
        refine Or.inr (Or.inr ⟨x, ?_⟩)
        rw [anti_down hP]
        exact Set.ext fun y => ⟨hs y, fun e => (show y = x from e) ▸ hx⟩
  · rintro (rfl | rfl | ⟨x, rfl⟩)
    · exact anti_empty hP
    · exact Subset.antisymm (subset_univ _) (subset_ul _)
    · exact down_mem x

theorem anti_new : Subtype.val '' New P = {∅, univ} := by
  ext A
  constructor
  · rintro ⟨B, hB, rfl⟩
    rcases (anti_members hP B.1).1 B.2 with h | h | ⟨x, h⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd (Subtype.ext h) (hB x)
  · intro h
    have hm : lowerBounds (upperBounds A) = A :=
      (anti_members hP A).2 (h.elim Or.inl fun h => Or.inr (Or.inl h))
    refine ⟨⟨A, hm⟩, fun x e => ?_, rfl⟩
    have e' : A = {x} := (congrArg Subtype.val e).trans (anti_down hP x)
    rcases h with h | h
    · exact (singleton_nonempty x).ne_empty (e'.symm.trans h)
    · obtain ⟨y, hy⟩ := exists_ne x
      have : y ∈ ({x} : Set P) := e' ▸ (show A = univ from h) ▸ mem_univ y
      exact hy this

end Antichain

/-! ### Step 2: natural numbers and integers -/

theorem nat_empty : lowerBounds (upperBounds (∅ : Set ℕ)) = {0} := by
  rw [upperBounds_empty]
  exact Set.ext fun x => ⟨fun h => Nat.le_zero.1 (h (mem_univ 0)),
    fun h => (show x = 0 from h) ▸ fun y _ => Nat.zero_le y⟩

theorem nat_members (A : Set ℕ) :
    lowerBounds (upperBounds A) = A ↔ A = univ ∨ ∃ x, A = Iic x := by
  constructor
  · intro h
    rcases A.eq_empty_or_nonempty with rfl | hne
    · rw [nat_empty] at h
      exact absurd h (singleton_nonempty 0).ne_empty
    · by_cases hf : A.Finite
      · obtain ⟨x, hx, hm⟩ := hf.exists_maximalFor id A hne
        have : IsGreatest A x := ⟨hx, fun y hy => (le_total y x).elim id fun h => hm hy h⟩
        exact Or.inr ⟨x, h.symm.trans (ul_of_greatest this)⟩
      · have : upperBounds A = ∅ := eq_empty_of_forall_notMem fun u hu =>
          hf ((finite_Iic u).subset fun _ ha => hu ha)
        exact Or.inl (h.symm.trans (ul_of_unbounded this))
  · rintro (rfl | ⟨x, rfl⟩)
    · exact Subset.antisymm (subset_univ _) (subset_ul _)
    · exact down_mem x

theorem nat_new : Subtype.val '' New ℕ = {univ} := by
  ext A
  constructor
  · rintro ⟨B, hB, rfl⟩
    rcases (nat_members B.1).1 B.2 with h | ⟨x, h⟩
    · exact h
    · exact absurd (Subtype.ext h) (hB x)
  · rintro rfl
    refine ⟨⟨univ, (nat_members _).2 (Or.inl rfl)⟩, fun x e => ?_, rfl⟩
    have : x + 1 ∈ Iic x := (show univ = Iic x from congrArg Subtype.val e) ▸ mem_univ (x + 1)
    exact absurd this (Nat.not_succ_le_self x)

theorem int_empty : lowerBounds (upperBounds (∅ : Set ℤ)) = ∅ := by
  rw [upperBounds_empty]
  exact eq_empty_of_forall_notMem fun x hx => by have := hx (mem_univ (x - 1)); omega

theorem int_members (A : Set ℤ) :
    lowerBounds (upperBounds A) = A ↔ A = ∅ ∨ A = univ ∨ ∃ x, A = Iic x := by
  constructor
  · intro h
    rcases A.eq_empty_or_nonempty with e | hne
    · exact Or.inl e
    · by_cases hg : ∃ x, IsGreatest A x
      · obtain ⟨x, hx⟩ := hg
        exact Or.inr (Or.inr ⟨x, h.symm.trans (ul_of_greatest hx)⟩)
      · have : upperBounds A = ∅ := eq_empty_of_forall_notMem fun u hu => hg <| by
          obtain ⟨m, hm, hm'⟩ := Int.exists_greatest_of_bdd (P := (· ∈ A)) ⟨u, fun z hz => hu hz⟩ hne
          exact ⟨m, hm, fun z hz => hm' z hz⟩
        exact Or.inr (Or.inl (h.symm.trans (ul_of_unbounded this)))
  · rintro (rfl | rfl | ⟨x, rfl⟩)
    · exact int_empty
    · exact Subset.antisymm (subset_univ _) (subset_ul _)
    · exact down_mem x

theorem int_new : Subtype.val '' New ℤ = {∅, univ} := by
  ext A
  constructor
  · rintro ⟨B, hB, rfl⟩
    rcases (int_members B.1).1 B.2 with h | h | ⟨x, h⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd (Subtype.ext h) (hB x)
  · intro h
    have hm := (int_members A).2 (h.elim Or.inl fun h => Or.inr (Or.inl h))
    refine ⟨⟨A, hm⟩, fun x e => ?_, rfl⟩
    have e' : A = Iic x := congrArg Subtype.val e
    rcases h with h | h
    · exact (nonempty_Iic (a := x)).ne_empty (e'.symm.trans h)
    · have : x + 1 ∈ Iic x := e' ▸ (show A = univ from h) ▸ mem_univ (x + 1)
      have : x + 1 ≤ x := this
      omega

/-- The number of new members is counted on the underlying sets. -/
theorem new_ncard {P : Type u} [PartialOrder P] {F : Set (Set P)}
    (h : Subtype.val '' New P = F) : (New P).ncard = F.ncard := by
  rw [← h, ncard_image_of_injective _ Subtype.val_injective]

/-! ### Step 3: the divisors of 36 -/

/-- The divisors of `36` with divisibility. -/
abbrev D36 : Type := Dv (Nat.divisors 36)

noncomputable instance : CompleteLattice D36 :=
  Dv.completeLattice 36 fun d => by simp

/-- The inclusion of `{2,3,12,18}` in the divisors of `36`. -/
def inc (x : Four) : D36 :=
  ⟨x.1, (by decide : ∀ x : Four, x.1 ∈ Nat.divisors 36) x⟩

theorem isEmb_inc : IsEmb inc := fun _ _ => Iff.rfl

/-- The supremum of numbers of a finite set `F` in the divisors of `36` is their least common
multiple. -/
theorem phi_lcm (F : Finset Four) (h : lowerBounds (upperBounds (F : Set Four)) = F) :
    (phi inc ⟨F, h⟩).1 = F.lcm Subtype.val := by
  have hd : F.lcm Subtype.val ∈ Nat.divisors 36 :=
    Nat.mem_divisors.2 ⟨Finset.lcm_dvd fun x _ => Nat.dvd_of_mem_divisors (inc x).2, by decide⟩
  have : IsLUB (inc '' (F : Set Four)) (⟨F.lcm Subtype.val, hd⟩ : D36) := by
    constructor
    · rintro _ ⟨x, hx, rfl⟩
      exact Finset.dvd_lcm (f := Subtype.val) hx
    · intro u hu
      exact Finset.lcm_dvd fun x hx => hu ⟨x, hx, rfl⟩
  exact congrArg Subtype.val this.sSup_eq

theorem phi_values (A : C Four) :
    (A.1 = ∅ → (phi inc A).1 = 1) ∧ (A.1 = {n2, n3} → (phi inc A).1 = 6) ∧
    (A.1 = univ → (phi inc A).1 = 36) ∧ (A.1 = {n2, n3, n12} → (phi inc A).1 = 12) ∧
    (A.1 = {n2, n3, n18} → (phi inc A).1 = 18) ∧ (A.1 = {n2} → (phi inc A).1 = 2) ∧
    (A.1 = {n3} → (phi inc A).1 = 3) := by
  obtain ⟨A, hA⟩ := A
  obtain ⟨F, rfl⟩ := exists_finset A
  rw [phi_lcm F hA]
  simp only [← Finset.coe_empty, ← Finset.coe_singleton, ← Finset.coe_insert,
    ← Finset.coe_univ, Finset.coe_inj]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> decide

theorem not_reached (d : D36) : (∀ A, phi inc A ≠ d) ↔ d.1 = 4 ∨ d.1 = 9 := by
  constructor
  · intro h
    have h' : ∀ A : C Four, (phi inc A).1 ≠ d.1 := fun A e => h A (Subtype.ext e)
    have m := fun A => (four_members A).2
    have v := phi_values
    have hd : ∀ d : D36, d.1 = 1 ∨ d.1 = 2 ∨ d.1 = 3 ∨ d.1 = 4 ∨ d.1 = 6 ∨ d.1 = 9 ∨
      d.1 = 12 ∨ d.1 = 18 ∨ d.1 = 36 := by decide
    rcases hd d with e | e | e | e | e | e | e | e | e
    · exact absurd ((v ⟨∅, m _ (by simp)⟩).1 rfl) (e ▸ h' _)
    · exact absurd ((v ⟨{n2}, m _ (by simp)⟩).2.2.2.2.2.1 rfl) (e ▸ h' _)
    · exact absurd ((v ⟨{n3}, m _ (by simp)⟩).2.2.2.2.2.2 rfl) (e ▸ h' _)
    · exact Or.inl e
    · exact absurd ((v ⟨{n2, n3}, m _ (by simp)⟩).2.1 rfl) (e ▸ h' _)
    · exact Or.inr e
    · exact absurd ((v ⟨{n2, n3, n12}, m _ (by simp)⟩).2.2.2.1 rfl) (e ▸ h' _)
    · exact absurd ((v ⟨{n2, n3, n18}, m _ (by simp)⟩).2.2.2.2.1 rfl) (e ▸ h' _)
    · exact absurd ((v ⟨univ, m _ (by simp)⟩).2.2.1 rfl) (e ▸ h' _)
  · intro h A e
    have e' : (phi inc A).1 = d.1 := congrArg Subtype.val e
    obtain ⟨v1, v2, v3, v4, v5, v6, v7⟩ := phi_values A
    rcases (four_members A.1).1 A.2 with a | a | a | a | a | a | a
    · have := v1 a; omega
    · have := v6 a; omega
    · have := v7 a; omega
    · have := v2 a; omega
    · have := v4 a; omega
    · have := v5 a; omega
    · have := v3 a; omega

/-! ### Step 4: the fractions -/

/-- The fractions among the real numbers with two ends. -/
def frac (q : ℚ) : EReal := ((q : ℝ) : EReal)

theorem isEmb_frac : IsEmb frac := fun q q' => by simp [frac]

theorem frac_sup (l : EReal) : ∃ T : Set ℚ, IsLUB (frac '' T) l := by
  induction l using EReal.rec with
  | bot => exact ⟨∅, by simp⟩
  | top =>
    refine ⟨univ, fun _ _ => le_top, fun u hu => ?_⟩
    induction u using EReal.rec with
    | bot => exact absurd (hu ⟨0, mem_univ _, rfl⟩) (by simp [frac])
    | top => exact le_rfl
    | coe r =>
      obtain ⟨q, hq, _⟩ := exists_rat_btwn (lt_add_one r)
      exact absurd (EReal.coe_le_coe_iff.1 (hu ⟨q, mem_univ _, rfl⟩)) (not_le.2 hq)
  | coe r =>
    refine ⟨{q | (q : ℝ) < r}, ?_, fun u hu => ?_⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact EReal.coe_le_coe_iff.2 (le_of_lt hq)
    · induction u using EReal.rec with
      | bot =>
        obtain ⟨q, _, hq⟩ := exists_rat_btwn (sub_one_lt r)
        exact absurd (hu ⟨q, hq, rfl⟩) (by simp [frac])
      | top => exact le_top
      | coe s =>
        refine EReal.coe_le_coe_iff.2 (not_lt.1 fun hs => ?_)
        obtain ⟨q, h1, h2⟩ := exists_rat_btwn hs
        exact absurd (EReal.coe_le_coe_iff.1 (hu ⟨q, h2, rfl⟩)) (not_le.2 h1)

theorem frac_inf (l : EReal) : ∃ U : Set ℚ, IsGLB (frac '' U) l := by
  induction l using EReal.rec with
  | top => exact ⟨∅, by simp⟩
  | bot =>
    refine ⟨univ, fun _ _ => bot_le, fun u hu => ?_⟩
    induction u using EReal.rec with
    | top => exact absurd (hu ⟨0, mem_univ _, rfl⟩) (by simp [frac])
    | bot => exact le_rfl
    | coe r =>
      obtain ⟨q, _, hq⟩ := exists_rat_btwn (sub_one_lt r)
      exact absurd (EReal.coe_le_coe_iff.1 (hu ⟨q, mem_univ _, rfl⟩)) (not_le.2 hq)
  | coe r =>
    refine ⟨{q | r < (q : ℝ)}, ?_, fun u hu => ?_⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact EReal.coe_le_coe_iff.2 (le_of_lt hq)
    · induction u using EReal.rec with
      | top =>
        obtain ⟨q, hq, _⟩ := exists_rat_btwn (lt_add_one r)
        exact absurd (hu ⟨q, hq, rfl⟩) (by simp [frac])
      | bot => exact bot_le
      | coe s =>
        refine EReal.coe_le_coe_iff.2 (not_lt.1 fun hs => ?_)
        obtain ⟨q, h1, h2⟩ := exists_rat_btwn hs
        exact absurd (EReal.coe_le_coe_iff.1 (hu ⟨q, h1, rfl⟩)) (not_le.2 h2)

theorem frac_iso : ∃ e : C ℚ ≃o EReal, (∀ A : C ℚ, e A = sSup (frac '' A.1)) ∧
    (∀ q, e (down q) = ((q : ℝ) : EReal)) ∧
    e '' New ℚ = ({⊥, ⊤} ∪ {l | ∃ r : ℝ, Irrational r ∧ l = r} : Set EReal) := by
  obtain ⟨e, he⟩ := iso_of_surjective (isEmb_phi isEmb_frac)
    (phi_surjective isEmb_frac frac_sup frac_inf)
  have hq : ∀ q, e (down q) = ((q : ℝ) : EReal) := fun q =>
    (he _).trans (phi_down isEmb_frac q)
  refine ⟨e, he, hq, ?_⟩
  have hn : e '' New ℚ = {l | ∀ q : ℚ, l ≠ ((q : ℝ) : EReal)} := by
    ext l
    constructor
    · rintro ⟨A, hA, rfl⟩ q h
      exact hA q (e.injective (h.trans (hq q).symm))
    · intro h
      refine ⟨e.symm l, fun q h' => h q ?_, e.apply_symm_apply l⟩
      rw [← hq q, ← h', e.apply_symm_apply]
  rw [hn]
  ext l
  induction l using EReal.rec with
  | bot => simp
  | top => simp
  | coe r => simp [Irrational, eq_comm]

/-- **x.cat.sides.new-points.solution.** Parts (a) to (d). -/
theorem newPoints :
    -- (a)
    (∀ (P : Type u) [PartialOrder P] (n : ℕ), 2 ≤ n → Nat.card P = n →
      (∀ x y : P, x ≤ y → x = y) →
      (∀ A : Set P, lowerBounds (upperBounds A) = A ↔ A = ∅ ∨ A = univ ∨ ∃ x, A = {x}) ∧
      Subtype.val '' New P = {∅, univ} ∧ (New P).ncard = 2 ∧
      (∀ A : Set P, IsLowerSet A) ∧ {A : Set P | IsLowerSet A}.ncard = 2 ^ n) ∧
    -- (b)
    ((∀ A : Set ℕ, lowerBounds (upperBounds A) = A ↔ A = univ ∨ ∃ x, A = Iic x) ∧
      Subtype.val '' New ℕ = {univ} ∧ (New ℕ).ncard = 1) ∧
    ((∀ A : Set ℤ, lowerBounds (upperBounds A) = A ↔ A = ∅ ∨ A = univ ∨ ∃ x, A = Iic x) ∧
      Subtype.val '' New ℤ = {∅, univ} ∧ (New ℤ).ncard = 2) ∧
    -- (c)
    ((∀ A : Set Four, lowerBounds (upperBounds A) = A ↔
        A = ∅ ∨ A = {n2} ∨ A = {n3} ∨ A = {n2, n3} ∨ A = {n2, n3, n12} ∨ A = {n2, n3, n18} ∨
          A = univ) ∧
      (New Four).ncard = 3 ∧
      ∃ f : C Four → D36, IsEmb f ∧ (∀ x, (f (down x)).1 = x.1) ∧
        (∀ (F : Finset Four) (h : lowerBounds (upperBounds (F : Set Four)) = F),
          (f ⟨F, h⟩).1 = F.lcm Subtype.val) ∧
        (∀ A : C Four, (A.1 = ∅ → (f A).1 = 1) ∧ (A.1 = {n2, n3} → (f A).1 = 6) ∧
          (A.1 = univ → (f A).1 = 36) ∧ (A.1 = {n2, n3, n12} → (f A).1 = 12) ∧
          (A.1 = {n2, n3, n18} → (f A).1 = 18)) ∧
        ∀ d : D36, (∀ A, f A ≠ d) ↔ d.1 = 4 ∨ d.1 = 9) ∧
    -- (d)
    ∃ e : C ℚ ≃o EReal, (∀ A : C ℚ, e A = sSup (frac '' A.1)) ∧
      (∀ q, e (down q) = ((q : ℝ) : EReal)) ∧
      e '' New ℚ = ({⊥, ⊤} ∪ {l | ∃ r : ℝ, Irrational r ∧ l = r} : Set EReal) := by
  refine ⟨fun P _ n hn hc hP => ?_, ⟨nat_members, nat_new, ?_⟩, ⟨int_members, int_new, ?_⟩,
    ⟨four_members, four_new_ncard, phi inc, isEmb_phi isEmb_inc,
      fun x => congrArg Subtype.val (phi_down isEmb_inc x), phi_lcm, fun A => ?_, not_reached⟩,
    frac_iso⟩
  · have : Finite P := Nat.finite_of_card_ne_zero (by omega)
    have : Nontrivial P := Finite.one_lt_card_iff_nontrivial.1 (by omega)
    have hl : ∀ A : Set P, IsLowerSet A := fun A a b hb ha => hP b a hb ▸ ha
    refine ⟨fun A => ?_, anti_new hP, ?_, hl, ?_⟩
    · rw [anti_members hP]
      simp only [anti_down hP]
    · rw [new_ncard (anti_new hP), ncard_pair (empty_ne_univ)]
    · rw [eq_univ_of_forall (s := {A : Set P | IsLowerSet A}) hl, ncard_univ, ← hc]
      have := Fintype.ofFinite P
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_set]
  · rw [new_ncard nat_new, ncard_singleton]
  · rw [new_ncard int_new, ncard_pair (empty_ne_univ)]
  · obtain ⟨v1, v2, v3, v4, v5, -, -⟩ := phi_values A
    exact ⟨v1, v2, v3, v4, v5⟩

end Arche.Lessons.Next.N6Sides.CompletionNewPoints
