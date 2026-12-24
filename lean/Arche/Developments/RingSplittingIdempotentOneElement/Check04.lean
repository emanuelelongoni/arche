import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.Finite

namespace Arche.Developments.RingSplittingIdempotentOneElement.Check04

/-- The unordered pairs `{I, J}` of nonzero ideals with `R = I ⊕ J`. -/
def splittings (R : Type) [CommRing R] : Set (Set (Ideal R)) :=
  {P | ∃ I J : Ideal R, P = {I, J} ∧ I ≠ ⊥ ∧ J ≠ ⊥ ∧ I ⊔ J = ⊤ ∧ I ⊓ J = ⊥}

/-- The pair of ideals that an idempotent `e` gives. -/
def pairOf {R : Type} [CommRing R] (e : R) : Set (Ideal R) :=
  {Ideal.span {e}, Ideal.span {1 - e}}

/-- A splitting of a commutative ring comes from an idempotent. -/
theorem from_ideals {R : Type} [CommRing R] (I J : Ideal R)
    (hsup : I ⊔ J = ⊤) (hinf : I ⊓ J = ⊥) :
    ∃ e : R, e * e = e ∧ I = Ideal.span {e} ∧ J = Ideal.span {1 - e} := by
  have h1 : (1 : R) ∈ I ⊔ J := by rw [hsup]; trivial
  obtain ⟨e, he, f, hf, hef⟩ := Submodule.mem_sup.mp h1
  have zero : ∀ z : R, z ∈ I → z ∈ J → z = 0 := by
    intro z hzI hzJ
    have : z ∈ I ⊓ J := ⟨hzI, hzJ⟩
    rwa [hinf, Ideal.mem_bot] at this
  have hf' : f = 1 - e := by rw [← hef, add_sub_cancel_left]
  have onI : ∀ x ∈ I, x * e = x := by
    intro x hx
    have h0 : x * f = 0 := zero _ (I.mul_mem_right f hx) (J.mul_mem_left x hf)
    have : x * (e + f) = x := by rw [hef, mul_one]
    rwa [mul_add, h0, add_zero] at this
  have onJ : ∀ x ∈ J, x * f = x := by
    intro x hx
    have h0 : x * e = 0 := zero _ (I.mul_mem_left x he) (J.mul_mem_right e hx)
    have : x * (e + f) = x := by rw [hef, mul_one]
    rwa [mul_add, h0, zero_add] at this
  refine ⟨e, onI e he, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · intro x hx
    exact Ideal.mem_span_singleton'.mpr ⟨x, onI x hx⟩
  · exact (Ideal.span_singleton_le_iff_mem _).mpr he
  · intro x hx
    rw [← hf']
    exact Ideal.mem_span_singleton'.mpr ⟨x, onJ x hx⟩
  · rw [← hf']
    exact (Ideal.span_singleton_le_iff_mem _).mpr hf

/-- An idempotent other than `0` and `1` gives a splitting into nonzero ideals. -/
theorem from_idempotent {R : Type} [CommRing R] (e : R) (he : e * e = e)
    (h0 : e ≠ 0) (h1 : e ≠ 1) : pairOf e ∈ splittings R := by
  refine ⟨_, _, rfl, ?_, ?_, ?_, ?_⟩
  · rwa [Ne, Ideal.span_singleton_eq_bot]
  · rw [Ne, Ideal.span_singleton_eq_bot, sub_eq_zero]
    exact fun h => h1 h.symm
  · rw [Ideal.eq_top_iff_one]
    have h : e + (1 - e) ∈ Ideal.span {e} ⊔ Ideal.span {1 - e} :=
      Submodule.add_mem_sup (Ideal.mem_span_singleton_self _) (Ideal.mem_span_singleton_self _)
    rwa [add_sub_cancel] at h
  · rw [eq_bot_iff]
    intro x hx
    obtain ⟨hI, hJ⟩ := Submodule.mem_inf.mp hx
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hI
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hJ
    have hxe : x * e = x := by rw [← ha, mul_assoc, he]
    rw [Ideal.mem_bot, ← hxe, ← hb, mul_assoc, sub_mul, one_mul, he, sub_self, mul_zero]

/-- Every splitting is the pair of some idempotent other than `0` and `1`. -/
theorem idempotent_of_splitting {R : Type} [CommRing R] (P : Set (Ideal R))
    (hP : P ∈ splittings R) : ∃ e : R, e * e = e ∧ e ≠ 0 ∧ e ≠ 1 ∧ P = pairOf e := by
  obtain ⟨I, J, rfl, hI, hJ, hsup, hinf⟩ := hP
  obtain ⟨e, he, rfl, rfl⟩ := from_ideals I J hsup hinf
  refine ⟨e, he, ?_, ?_, rfl⟩
  · rintro rfl
    exact hI (Ideal.span_singleton_eq_bot.mpr rfl)
  · rintro rfl
    exact hJ (Ideal.span_singleton_eq_bot.mpr (sub_self 1))

theorem pairOf_compl {R : Type} [CommRing R] (e : R) : pairOf (1 - e) = pairOf e := by
  rw [pairOf, pairOf, sub_sub_cancel, Set.pair_comm]

theorem span_ne (a b : ZMod 30) (h : ¬ ((∃ k, k * b = a) ∧ (∃ k, k * a = b))) :
    Ideal.span ({a} : Set (ZMod 30)) ≠ Ideal.span {b} := by
  intro e
  exact h ⟨Ideal.mem_span_singleton'.mp (e ▸ Ideal.mem_span_singleton_self a),
    Ideal.mem_span_singleton'.mp (e.symm ▸ Ideal.mem_span_singleton_self b)⟩

theorem nine : splittings (ZMod 9) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun P hP => ?_
  obtain ⟨e, he, h0, h1, -⟩ := idempotent_of_splitting P hP
  have key : ∀ x : ZMod 9, x * x = x → x = 0 ∨ x = 1 := by decide
  exact (key e he).elim h0 h1

theorem twenty : splittings (ZMod 20) = {pairOf 5} := by
  refine Set.eq_singleton_iff_unique_mem.mpr
    ⟨from_idempotent 5 (by decide) (by decide) (by decide), fun P hP => ?_⟩
  obtain ⟨e, he, h0, h1, rfl⟩ := idempotent_of_splitting P hP
  have key : ∀ x : ZMod 20, x * x = x → x = 0 ∨ x = 1 ∨ x = 5 ∨ x = 1 - 5 := by decide
  rcases key e he with h | h | h | h
  · exact absurd h h0
  · exact absurd h h1
  · rw [h]
  · rw [h, pairOf_compl]

theorem thirty : splittings (ZMod 30) = {pairOf 6, pairOf 10, pairOf 15} := by
  ext P
  constructor
  · intro hP
    obtain ⟨e, he, h0, h1, rfl⟩ := idempotent_of_splitting P hP
    have key : ∀ x : ZMod 30, x * x = x →
        x = 0 ∨ x = 1 ∨ x = 6 ∨ x = 1 - 6 ∨ x = 10 ∨ x = 1 - 10 ∨ x = 15 ∨ x = 1 - 15 := by
      decide
    rcases key e he with h | h | h | h | h | h | h | h
    · exact absurd h h0
    · exact absurd h h1
    all_goals rw [h]; simp [pairOf_compl]
  · rintro (rfl | rfl | rfl) <;>
      exact from_idempotent _ (by decide) (by decide) (by decide)

theorem thirty_card : (splittings (ZMod 30)).ncard = 3 := by
  have c6 : (1 - 6 : ZMod 30) = 25 := by decide
  have c10 : (1 - 10 : ZMod 30) = 21 := by decide
  have c15 : (1 - 15 : ZMod 30) = 16 := by decide
  have ne : ∀ a b : ZMod 30, (¬ ((∃ k, k * b = a) ∧ (∃ k, k * a = b))) →
      (¬ ((∃ k, k * (1 - b) = a) ∧ (∃ k, k * a = 1 - b))) → pairOf a ≠ pairOf b := by
    intro a b h1 h2 h
    have : Ideal.span ({a} : Set (ZMod 30)) ∈ pairOf b := h ▸ Set.mem_insert _ _
    rcases this with h3 | h3
    · exact span_ne a b h1 h3
    · exact span_ne a (1 - b) h2 h3
  have h1 : pairOf (6 : ZMod 30) ≠ pairOf 10 := ne 6 10 (by decide) (by rw [c10]; decide)
  have h2 : pairOf (6 : ZMod 30) ≠ pairOf 15 := ne 6 15 (by decide) (by rw [c15]; decide)
  have h3 : pairOf (10 : ZMod 30) ≠ pairOf 15 := ne 10 15 (by decide) (by rw [c15]; decide)
  rw [thirty, Set.ncard_insert_of_notMem, Set.ncard_pair h3]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  exact ⟨h1, h2⟩

/-- The table: `ℤ/9`, `ℤ/20`, `ℤ/30` have `2, 4, 8` idempotents and can be written as a
direct sum of two nonzero ideals, the order not counted, in `0, 1, 3` ways. -/
theorem certificate :
    (Nat.card {x : ZMod 9 // x * x = x} = 2 ∧ (splittings (ZMod 9)).ncard = 0) ∧
    (Nat.card {x : ZMod 20 // x * x = x} = 4 ∧ (splittings (ZMod 20)).ncard = 1) ∧
    (Nat.card {x : ZMod 30 // x * x = x} = 8 ∧ (splittings (ZMod 30)).ncard = 3) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, thirty_card⟩⟩
  · rw [Nat.card_eq_fintype_card]; decide
  · rw [nine, Set.ncard_empty]
  · rw [Nat.card_eq_fintype_card]; decide
  · rw [twenty, Set.ncard_singleton]
  · rw [Nat.card_eq_fintype_card]; decide

end Arche.Developments.RingSplittingIdempotentOneElement.Check04
