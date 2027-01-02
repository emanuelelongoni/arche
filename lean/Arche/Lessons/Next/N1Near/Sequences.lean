import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Tactic

/-!
# Sequences of zeros and ones

The ring of all sequences of elements of `ℤ/2` is a field near every prime ideal, and the ideal of
the sequences with finitely many entries `1` is not finitely generated.
-/

namespace Arche.Lessons.Next.N1Near.Sequences

/-- The ring of all sequences of elements of `ℤ/2`, entry by entry. -/
abbrev Seq : Type := ℕ → ZMod 2

theorem square (x : Seq) : x ^ 2 = x := by
  funext n
  have : ∀ a : ZMod 2, a ^ 2 = a := by decide
  exact this (x n)

section Near

variable (P : Ideal Seq) [P.IsPrime]

/-- Step 1: `x/1` is `0` or `1` in `R_P`. -/
theorem numerator (x : Seq) : algebraMap Seq (Localization.AtPrime P) x = 0 ∨
    algebraMap Seq (Localization.AtPrime P) x = 1 := by
  set y := algebraMap Seq (Localization.AtPrime P) x with hy
  have e : y * (1 - y) = 0 := by
    have : y ^ 2 = y := by rw [hy, ← map_pow, square]
    linear_combination -this
  -- the ring is local, so one of the factors is a unit
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self y with h | h
  · exact Or.inr (sub_eq_zero.mp (h.mul_right_eq_zero.mp e)).symm
  · exact Or.inl (h.mul_left_eq_zero.mp e)

/-- Step 1: a denominator is `1` in `R_P`. -/
theorem denominator (s : P.primeCompl) :
    algebraMap Seq (Localization.AtPrime P) s = 1 :=
  (numerator P s).resolve_left (IsLocalization.map_units (Localization.AtPrime P) s).ne_zero

/-- Step 1: `R_P` has exactly the elements `0` and `1`, and they are different. -/
theorem two_elements : (∀ z : Localization.AtPrime P, z = 0 ∨ z = 1) ∧
    (0 : Localization.AtPrime P) ≠ 1 := by
  refine ⟨fun z => ?_, zero_ne_one⟩
  obtain ⟨x, s, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl z
  have e : IsLocalization.mk' (Localization.AtPrime P) x s = algebraMap Seq _ x := by
    rw [IsLocalization.mk'_eq_iff_eq_mul, denominator P s, mul_one]
  rw [e]
  exact numerator P x

/-- Step 1: `R_P` is a field. -/
theorem isField : IsField (Localization.AtPrime P) where
  exists_pair_ne := ⟨0, 1, (two_elements P).2⟩
  mul_comm := mul_comm
  mul_inv_cancel {z} hz := ⟨1, by rw [((two_elements P).1 z).resolve_left hz, mul_one]⟩

/-- Step 1: the ideals of `R_P` are `0` and `R_P`. -/
theorem ideals (I : Ideal (Localization.AtPrime P)) : I = ⊥ ∨ I = ⊤ := by
  by_cases h : (1 : Localization.AtPrime P) ∈ I
  · exact Or.inr ((Ideal.eq_top_iff_one I).mpr h)
  · refine Or.inl ((Submodule.eq_bot_iff I).mpr fun z hz => ?_)
    exact ((two_elements P).1 z).resolve_right fun e => h (e ▸ hz)

theorem ideals_fg (I : Ideal (Localization.AtPrime P)) : I.FG := by
  rcases ideals P I with rfl | rfl
  · exact Submodule.fg_bot
  · exact ⟨{1}, by simp⟩

end Near

/-- The ideal `S` of the sequences with only finitely many entries `1`. -/
def finiteOnes : Ideal Seq where
  carrier := {x | {n | x n = 1}.Finite}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    refine (Set.Finite.union hx hy).subset fun n hn => ?_
    have : ∀ a b : ZMod 2, a + b = 1 → a = 1 ∨ b = 1 := by decide
    exact this _ _ hn
  smul_mem' r x hx := by
    refine Set.Finite.subset hx fun n hn => ?_
    have : ∀ a b : ZMod 2, a * b = 1 → b = 1 := by decide
    exact this _ _ hn

theorem mem_finiteOnes {x : Seq} : x ∈ finiteOnes ↔ {n | x n = 1}.Finite := Iff.rfl

/-- An element of `S` is `0` from some place on. -/
theorem ends {x : Seq} (hx : x ∈ finiteOnes) : ∃ n, ∀ m, n ≤ m → x m = 0 := by
  obtain ⟨n, hn⟩ := (mem_finiteOnes.mp hx).bddAbove
  refine ⟨n + 1, fun m hm => ?_⟩
  have two : ∀ a : ZMod 2, a ≠ 1 → a = 0 := by decide
  exact two _ fun h => by have := hn (show m ∈ {n | x n = 1} from h); omega

/-- The sequences that are `0` from the place `n` on. -/
def zeroFrom (n : ℕ) : Ideal Seq where
  carrier := {x | ∀ m, n ≤ m → x m = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' hx hy m hm := by simp [hx m hm, hy m hm]
  smul_mem' r x hx m hm := by simp [hx m hm]

/-- The sequence with a single `1` at the place `n` lies in `S`. -/
theorem single_mem (n : ℕ) : (Pi.single n 1 : Seq) ∈ finiteOnes := by
  refine (Set.finite_singleton n).subset fun m hm => ?_
  by_contra h
  have : (Pi.single n 1 : Seq) m = 0 := Pi.single_eq_of_ne h _
  rw [Set.mem_ofPred_eq, this] at hm
  exact absurd hm (by decide)

/-- Step 2: `S` is not finitely generated. -/
theorem not_fg : ¬ finiteOnes.FG := by
  rintro ⟨F, hF⟩
  have inS (x : Seq) (hx : x ∈ F) : x ∈ finiteOnes := hF ▸ Submodule.subset_span hx
  -- the generators are all `0` from some place `n` on
  obtain ⟨n, hn⟩ : ∃ n, ∀ x ∈ F, x ∈ zeroFrom n := by
    choose! k hk using fun x hx => ends (inS x hx)
    exact ⟨F.sup k, fun x hx m hm => hk x hx m ((Finset.le_sup hx).trans hm)⟩
  -- so all elements of `S` are
  have all : finiteOnes ≤ zeroFrom n := hF ▸ Submodule.span_le.mpr hn
  have := all (single_mem n) n le_rfl
  rw [Pi.single_eq_same] at this
  exact absurd this (by decide)

/-- Certifies `ring.near.false-noetherian.witness`. For the ring `R` of sequences: `x² = x`; for
every prime ideal `P` the ring `R_P` consists of `0 ≠ 1`, is a field, has only the ideals `0` and
`R_P`, and these are finitely generated; `S` is not finitely generated. So the claim is false. -/
theorem witness :
    (∀ x : Seq, x ^ 2 = x) ∧
    (∀ (P : Ideal Seq) [P.IsPrime],
      ((∀ z : Localization.AtPrime P, z = 0 ∨ z = 1) ∧ (0 : Localization.AtPrime P) ≠ 1) ∧
      IsField (Localization.AtPrime P) ∧
      ∀ I : Ideal (Localization.AtPrime P), (I = ⊥ ∨ I = ⊤) ∧ I.FG) ∧
    (∀ x : Seq, x ∈ finiteOnes ↔ {n | x n = 1}.Finite) ∧ ¬ finiteOnes.FG ∧
    ¬ ∀ (R : Type) [CommRing R],
      (∀ (P : Ideal R) [P.IsMaximal] (I : Ideal (Localization.AtPrime P)), I.FG) →
      ∀ I : Ideal R, I.FG :=
  ⟨square, fun P _ => ⟨two_elements P, isField P, fun I => ⟨ideals P I, ideals_fg P I⟩⟩,
    fun _ => mem_finiteOnes, not_fg, fun h => not_fg (h Seq (fun P _ I => ideals_fg P I) _)⟩

end Arche.Lessons.Next.N1Near.Sequences
