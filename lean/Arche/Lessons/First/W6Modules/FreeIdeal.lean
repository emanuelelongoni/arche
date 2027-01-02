import Arche.Lessons.First.W6Modules.AllFree
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Prod
import Mathlib.RingTheory.PrincipalIdealDomain

/-! Ideals of a commutative ring that have a basis as modules. -/

set_option autoImplicit false

namespace Arche.Lessons.First.W6Modules.FreeIdeal

open Module Submodule

universe u

variable {R : Type u} [CommRing R]

/-- Step 1. Over a commutative ring with `1 ≠ 0` a basis of an ideal has at most one index: the members `a` and
`b` at two different indices satisfy `b · a + (-a) · b = 0`. -/
theorem atMostOne [Nontrivial R] {I : Ideal R} {ι : Type*} (basis : Basis ι R I) :
    Subsingleton ι := by
  classical
  refine ⟨fun i j => ?_⟩
  by_contra places
  let a : R := (basis i).val
  let b : R := (basis j).val
  let c : ι →₀ R := Finsupp.single i b + Finsupp.single j (-a)
  have relation : Finsupp.linearCombination R basis c = 0 := by
    rw [map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single]
    apply Subtype.ext
    change b * a + -a * b = 0
    ring
  have trivial : c = 0 := linearIndependent_iff.mp basis.linearIndependent c relation
  -- The coefficient at j is -a, so a = 0.
  have coefficient : c j = -a := by simp [c, places]
  have a0 : a = 0 := by
    rw [trivial] at coefficient
    exact neg_eq_zero.mp coefficient.symm
  -- But then 1 · a = 0 is a relation with the coefficient 1.
  have one : (1 : R) • basis i = 0 := by
    apply Subtype.ext
    change 1 * a = 0
    rw [a0, mul_zero]
  exact one_ne_zero (AllFree.basisElement basis i one)

/-- Step 2, from the element to the basis. -/
theorem freeOfGenerator (a : R) (h : ∀ r : R, r * a = 0 → r = 0) :
    Module.Free R (Ideal.span {a} : Ideal R) := by
  let v : Unit → (Ideal.span {a} : Ideal R) := fun _ => ⟨a, Ideal.mem_span_singleton_self a⟩
  have independent : LinearIndependent R v := by
    rw [linearIndependent_iff]
    intro c zero
    rw [Finsupp.linearCombination_unique] at zero
    have product : c default * a = 0 := congrArg Subtype.val zero
    exact Finsupp.unique_ext (h _ product)
  have generates : ⊤ ≤ span R (Set.range v) := by
    rintro ⟨x, hx⟩ _
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hx
    have : (⟨x, hx⟩ : (Ideal.span {a} : Ideal R)) = r • v () := Subtype.ext hr.symm
    rw [this]
    exact smul_mem _ _ (subset_span ⟨(), rfl⟩)
  exact Module.Free.of_basis (Basis.mk independent generates)

/-- Step 2, which is part (a). -/
theorem partA [Nontrivial R] {I : Ideal R} (hI : I ≠ ⊥) :
    Module.Free R I ↔ ∃ a : R, I = Ideal.span {a} ∧ ∀ r : R, r * a = 0 → r = 0 := by
  constructor
  · intro free
    have : Nontrivial I := Submodule.nontrivial_iff_ne_bot.mpr hI
    obtain ⟨⟨ι, b⟩⟩ := Module.Free.exists_basis (R := R) (M := I)
    -- The basis has exactly one element a.
    obtain ⟨i⟩ := AllFree.basisNonempty b
    have only := atMostOne b
    refine ⟨(b i).val, le_antisymm (fun x hx => ?_) ?_, fun r hr => ?_⟩
    · have : (⟨x, hx⟩ : I) ∈ span R (Set.range b) := b.span_eq ▸ mem_top
      have range : Set.range b = {b i} := by
        ext y
        constructor
        · rintro ⟨j, rfl⟩
          exact congrArg b (Subsingleton.elim j i)
        · rintro rfl
          exact ⟨i, rfl⟩
      rw [range] at this
      obtain ⟨r, hr⟩ := mem_span_singleton.mp this
      exact Ideal.mem_span_singleton'.mpr ⟨r, congrArg Subtype.val hr⟩
    · exact (Ideal.span_singleton_le_iff_mem I).mpr (b i).property
    · exact AllFree.basisElement b i (Subtype.ext hr)
  · rintro ⟨a, rfl, h⟩
    exact freeOfGenerator a h

/-- The zero ideal is free with the empty basis. -/
theorem zeroFree : Module.Free R (⊥ : Ideal R) :=
  Module.Free.of_basis (Basis.empty (⊥ : Ideal R) (ι := Empty))

/-- The whole ring has the basis 1. -/
theorem wholeFree : Module.Free R (⊤ : Ideal R) := by
  rw [← Ideal.span_singleton_one]
  exact freeOfGenerator 1 fun r hr => by rwa [mul_one] at hr

/-- Step 3 for `ℤ`. -/
theorem integers (I : Ideal ℤ) : Module.Free ℤ I := by
  obtain ⟨a, rfl⟩ : ∃ a : ℤ, I = Ideal.span {a} := (IsPrincipalIdealRing.principal I).principal
  by_cases h : a = 0
  · subst h
    rw [Ideal.span_singleton_eq_bot.mpr rfl]
    exact zeroFree
  · exact freeOfGenerator a fun r hr => (mul_eq_zero.mp hr).resolve_right h

/-- Step 3 for `ℤ/6`. -/
theorem moduloSix (I : Ideal (ZMod 6)) : Module.Free (ZMod 6) I ↔ I = ⊥ ∨ I = ⊤ := by
  have : Nontrivial (ZMod 6) := ⟨0, 1, by decide⟩
  constructor
  · intro free
    by_cases h : I = ⊥
    · exact Or.inl h
    right
    have : Nontrivial I := Submodule.nontrivial_iff_ne_bot.mpr h
    obtain ⟨⟨ι, b⟩⟩ := Module.Free.exists_basis (R := ZMod 6) (M := I)
    obtain ⟨i⟩ := AllFree.basisNonempty b
    -- The six multiples of one basis element are different elements of I, so I is the whole ring.
    have different : Function.Injective fun r : ZMod 6 => (r • b i).val := by
      intro r s hrs
      have equal : r • b i = s • b i := Subtype.ext hrs
      refine sub_eq_zero.mp (AllFree.basisElement b i ?_)
      rw [sub_smul, equal, sub_self]
    have all : Function.Surjective fun r : ZMod 6 => (r • b i).val :=
      Finite.surjective_of_injective different
    refine eq_top_iff'.mpr fun x => ?_
    obtain ⟨r, rfl⟩ := all x
    exact (r • b i).property
  · rintro (rfl | rfl)
    · exact zeroFree
    · exact wholeFree

/-- The ideal `mℤ × nℤ` is generated by `(m, n)`. -/
theorem pairGenerates {I : Ideal (ℤ × ℤ)} {m n : ℕ}
    (members : ∀ x : ℤ × ℤ, x ∈ I ↔ (m : ℤ) ∣ x.1 ∧ (n : ℤ) ∣ x.2) :
    I = Ideal.span {((m : ℤ), (n : ℤ))} := by
  ext x
  rw [members, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨⟨r, hr⟩, ⟨s, hs⟩⟩
    exact ⟨(r, s), Prod.ext ((mul_comm r _).trans hr.symm) ((mul_comm s _).trans hs.symm)⟩
  · rintro ⟨r, rfl⟩
    exact ⟨dvd_mul_left _ _, dvd_mul_left _ _⟩

/-- Each ideal of `ℤ × ℤ` is `mℤ × nℤ` with `m, n ≥ 0`, and it is generated by `(m, n)`. -/
theorem idealsOfProduct (I : Ideal (ℤ × ℤ)) : ∃ m n : ℕ,
    (∀ x : ℤ × ℤ, x ∈ I ↔ (m : ℤ) ∣ x.1 ∧ (n : ℤ) ∣ x.2) ∧
    I = Ideal.span {((m : ℤ), (n : ℤ))} := by
  have generator (J : Ideal ℤ) : ∃ m : ℕ, ∀ x, x ∈ J ↔ (m : ℤ) ∣ x := by
    obtain ⟨a, rfl⟩ : ∃ a : ℤ, J = Ideal.span {a} :=
      (IsPrincipalIdealRing.principal J).principal
    exact ⟨a.natAbs, fun x => Ideal.mem_span_singleton.trans Int.natAbs_dvd.symm⟩
  obtain ⟨m, hm⟩ := generator (I.map (RingHom.fst ℤ ℤ))
  obtain ⟨n, hn⟩ := generator (I.map (RingHom.snd ℤ ℤ))
  have members (x : ℤ × ℤ) : x ∈ I ↔ (m : ℤ) ∣ x.1 ∧ (n : ℤ) ∣ x.2 := by
    rw [← hm, ← hn]
    conv_lhs => rw [Ideal.ideal_prod_eq I]
    exact Ideal.mem_prod (I := I.map (RingHom.fst ℤ ℤ)) (J := I.map (RingHom.snd ℤ ℤ))
  exact ⟨m, n, members, pairGenerates members⟩

/-- Step 3 for `ℤ × ℤ`. -/
theorem pairs (I : Ideal (ℤ × ℤ)) : Module.Free (ℤ × ℤ) I ↔ I = ⊥ ∨
    ∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧ ∀ x : ℤ × ℤ, x ∈ I ↔ (m : ℤ) ∣ x.1 ∧ (n : ℤ) ∣ x.2 := by
  constructor
  · intro free
    by_cases h : I = ⊥
    · exact Or.inl h
    right
    have : Nontrivial I := Submodule.nontrivial_iff_ne_bot.mpr h
    obtain ⟨m, n, members, _⟩ := idealsOfProduct I
    refine ⟨m, n, Nat.one_le_iff_ne_zero.mpr ?_, Nat.one_le_iff_ne_zero.mpr ?_, members⟩
    · -- If m = 0, then (1, 0) kills I.
      rintro rfl
      have zero : ((1, 0) : ℤ × ℤ) = 0 := AllFree.notKilled I fun x => by
        have first : x.val.1 = 0 := by simpa using ((members x.val).mp x.property).1
        apply Subtype.ext
        change (1 * x.val.1, 0 * x.val.2) = (0, 0)
        rw [first, mul_zero, zero_mul]
      exact one_ne_zero (congrArg Prod.fst zero)
    · -- If n = 0, then (0, 1) kills I.
      rintro rfl
      have zero : ((0, 1) : ℤ × ℤ) = 0 := AllFree.notKilled I fun x => by
        have second : x.val.2 = 0 := by simpa using ((members x.val).mp x.property).2
        apply Subtype.ext
        change (0 * x.val.1, 1 * x.val.2) = (0, 0)
        rw [second, mul_zero, zero_mul]
      exact one_ne_zero (congrArg Prod.snd zero)
  · rintro (rfl | ⟨m, n, hm, hn, members⟩)
    · exact zeroFree
    · -- (m, n) is a basis.
      rw [pairGenerates members]
      refine freeOfGenerator _ ?_
      rintro ⟨r, s⟩ h
      have hr : r * (m : ℤ) = 0 := congrArg Prod.fst h
      have hs : s * (n : ℤ) = 0 := congrArg Prod.snd h
      exact Prod.ext ((mul_eq_zero.mp hr).resolve_right (by omega))
        ((mul_eq_zero.mp hs).resolve_right (by omega))

/-- `x.mod.first.free-ideal.solution`: part (a), and the three lists of part (b), with the zero
ideal included in each. -/
theorem freeIdeal :
    (∀ (R : Type u) [CommRing R] [Nontrivial R] (I : Ideal R), I ≠ ⊥ →
      (Module.Free R I ↔ ∃ a : R, I = Ideal.span {a} ∧ ∀ r : R, r * a = 0 → r = 0)) ∧
    (∀ I : Ideal ℤ, Module.Free ℤ I) ∧
    (∀ I : Ideal (ZMod 6), Module.Free (ZMod 6) I ↔ I = ⊥ ∨ I = ⊤) ∧
    (∀ I : Ideal (ℤ × ℤ), Module.Free (ℤ × ℤ) I ↔ I = ⊥ ∨
      ∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧ ∀ x : ℤ × ℤ, x ∈ I ↔ (m : ℤ) ∣ x.1 ∧ (n : ℤ) ∣ x.2) :=
  ⟨fun _ _ _ _ hI => partA hI, integers, moduloSix, pairs⟩

end Arche.Lessons.First.W6Modules.FreeIdeal
