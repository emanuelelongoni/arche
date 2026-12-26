import Arche.Lessons.Next.N9Scalars.SomeModules
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Module.ZMod
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic

/-!
# Multiplying by the sum of all factorials

Certificate for `mod.scalars.eg-factorials`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N9Scalars.Factorials

open Nat SomeModules

/-- `t_A(a) = 0! a + 1! a + 2! a + ⋯`, a sum with finitely many terms different from `0`. -/
noncomputable def t {A : Type*} [AddCommGroup A] (a : A) : A := ∑ᶠ k : ℕ, k ! • a

/-- `s_m = 0! + 1! + ⋯ + (m - 1)!`. -/
def s (m : ℕ) : ℕ := ∑ k ∈ Finset.range m, k !

theorem s_succ (m : ℕ) : s (m + 1) = s m + m ! := Finset.sum_range_succ _ _

section rule

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- If `n a = 0` with `n ≥ 1`, then `k! a = 0` for `k ≥ n`, as `n` divides `k!`. -/
theorem term_zero {a : A} {n k : ℕ} (hn : 1 ≤ n) (ha : n • a = 0) (hk : n ≤ k) : k ! • a = 0 := by
  obtain ⟨c, hc⟩ := Nat.dvd_factorial hn hk
  rw [hc, mul_comm, mul_smul, ha, smul_zero]

/-- If all terms from `n` on are `0`, then `t(a) = s_n a`. -/
theorem t_of_terms {a : A} {n : ℕ} (h : ∀ k, n ≤ k → k ! • a = 0) : t a = s n • a := by
  rw [t, s, Finset.sum_smul]
  refine finsum_eq_sum_of_support_subset _ fun k hk => ?_
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra hlt
  exact hk (h k (not_lt.1 hlt))

theorem t_eq {a : A} {n : ℕ} (hn : 1 ≤ n) (ha : n • a = 0) : t a = s n • a :=
  t_of_terms fun _ hk => term_zero hn ha hk

/-- An element of a finite group is killed by some `n ≥ 1`. -/
theorem exists_killer [Finite A] (a : A) : ∃ n, 1 ≤ n ∧ n • a = 0 :=
  ⟨Nat.card A, Nat.card_pos, card_nsmul_eq_zero'⟩

theorem finite_terms [Finite A] (a : A) : {k : ℕ | k ! • a ≠ 0}.Finite := by
  obtain ⟨n, hn, ha⟩ := exists_killer a
  exact (Set.finite_lt_nat n).subset fun k hk => not_le.1 fun h => hk (term_zero hn ha h)

/-- A homomorphism respects each multiple, so it respects the sum. -/
theorem t_map [Finite A] (f : A →+ B) (a : A) : f (t a) = t (f a) := by
  obtain ⟨n, hn, ha⟩ := exists_killer a
  rw [t_eq hn ha, t_of_terms (n := n) fun k hk => by rw [← map_nsmul, term_zero hn ha hk, map_zero],
    map_nsmul]

end rule

/-! ### The residues, by `mod.scalars.some-modules` -/

/-- The ideals `nℤ` with `n ≥ 1`. -/
def F : Set (Ideal ℤ) := {I | ∃ n : ℕ, 1 ≤ n ∧ I = Ideal.span {(n : ℤ)}}

/-- The class of the finite abelian groups. -/
def C (A : ModuleCat.{0} ℤ) : Prop := Finite A

theorem kills_iff {A : Type*} [AddCommGroup A] [inst : Module ℤ A] (n : ℕ) (a : A) :
    Kills (Ideal.span {(n : ℤ)}) a ↔ n • a = 0 := by
  obtain rfl : inst = AddCommGroup.toIntModule A := Subsingleton.elim _ _
  constructor
  · intro h
    have := h n (Ideal.mem_span_singleton_self _)
    rwa [natCast_zsmul] at this
  · intro h x hx
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hx
    rw [mul_comm, SemigroupAction.mul_smul, natCast_zsmul, h, smul_zero]

/-- The two hypotheses of `mod.scalars.some-modules` hold. -/
theorem admissible : Admissible F C where
  nonempty := ⟨_, 1, le_rfl, rfl⟩
  inter := by
    rintro _ ⟨m, hm, rfl⟩ _ ⟨n, hn, rfl⟩
    refine ⟨Nat.lcm m n, Nat.lcm_pos hm hn, ?_⟩
    ext x
    rw [Submodule.mem_inf, Ideal.mem_span_singleton, Ideal.mem_span_singleton,
      Ideal.mem_span_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      rw [Int.natCast_dvd] at *
      exact Nat.lcm_dvd h1 h2
    · intro h
      exact ⟨(Int.natCast_dvd_natCast.2 (Nat.dvd_lcm_left m n)).trans h,
        (Int.natCast_dvd_natCast.2 (Nat.dvd_lcm_right m n)).trans h⟩
  quotient := by
    rintro _ ⟨n, hn, rfl⟩
    have : NeZero n := ⟨by omega⟩
    exact Finite.of_equiv (ZMod n) (Int.quotientSpanNatEquivZMod n).symm.toEquiv
  killed := by
    intro A hA a
    have : Finite A := hA
    obtain ⟨n, hn, ha⟩ := exists_killer (A := A) a
    exact ⟨_, ⟨n, hn, rfl⟩, (kills_iff n a).2 ha⟩

/-- The rule `t` on the class of finite abelian groups. -/
noncomputable def T : Maps C := fun _ _ a => t a

theorem natural : Natural T := by
  intro A B hA _ f a
  have : Finite A := hA
  exact t_map f.toAddMonoidHom a

/-- The one family that belongs to the rule has the residue `s_n = 0! + ⋯ + (n - 1)!` modulo `n`. -/
theorem residue {r : ∀ I : F, ℤ ⧸ (I : Ideal ℤ)} (h : Given T r) (n : ℕ) (hn : 1 ≤ n) :
    r ⟨Ideal.span {(n : ℤ)}, n, hn, rfl⟩ = Submodule.Quotient.mk (s n : ℤ) := by
  rw [eq_value admissible h]
  have hk : n • (Submodule.Quotient.mk 1 : ℤ ⧸ Ideal.span {(n : ℤ)}) = 0 :=
    (kills_iff n _).1 (kills_one _)
  refine (t_eq hn hk).trans ?_
  rw [← natCast_zsmul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]

/-! ### No integer does this -/

/-- `m!` divides all later factorials, so `ℤ/m!` gives `N ≡ s_m` modulo `m!`. -/
theorem congruent {N : ℤ} (h : ∀ (A : Type) [AddCommGroup A] [Finite A] (a : A), t a = N • a)
    (m : ℕ) : ((m ! : ℕ) : ℤ) ∣ s m - N := by
  have : NeZero (m !) := ⟨Nat.factorial_ne_zero m⟩
  have h1 : t (1 : ZMod (m !)) = s m • (1 : ZMod (m !)) := t_of_terms fun k hk => by
    rw [nsmul_one]
    exact (ZMod.natCast_eq_zero_iff _ _).2 (Nat.factorial_dvd_factorial hk)
  have h2 := h (ZMod (m !)) 1
  rw [h1, nsmul_one, zsmul_one] at h2
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [h2, sub_self]

/-- `s_m ≤ m!/2` for `m ≥ 4`. -/
theorem s_le {m : ℕ} (hm : 4 ≤ m) : 2 * s m ≤ m ! := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [s_succ, Nat.factorial_succ]
    calc 2 * (s m + m !) ≤ 3 * m ! := by omega
      _ ≤ (m + 1) * m ! := Nat.mul_le_mul_right _ (by omega)

/-- If `m ≥ 4` and `|N| < m!/2`, then `N = s_m`. -/
theorem eq_s {N : ℤ} (h : ∀ (A : Type) [AddCommGroup A] [Finite A] (a : A), t a = N • a)
    {m : ℕ} (hm : 4 ≤ m) (hN : 2 * |N| < (m ! : ℕ)) : N = s m := by
  have h1 : 2 * (s m : ℤ) ≤ (m ! : ℕ) := by exact_mod_cast s_le hm
  have h2 : |(s m : ℤ) - N| < (m ! : ℕ) := by
    have := abs_sub (s m : ℤ) N
    rw [Nat.abs_cast] at this
    omega
  have := Int.eq_zero_of_abs_lt_dvd (congruent h m) h2
  omega

theorem no_integer :
    ¬ ∃ N : ℤ, ∀ (A : Type) [AddCommGroup A] [Finite A] (a : A), t a = N • a := by
  rintro ⟨N, h⟩
  -- `m` so large that `|N| < m!/2`
  obtain ⟨m, hm, hN⟩ : ∃ m, 4 ≤ m ∧ 2 * |N| < (m ! : ℕ) := by
    refine ⟨2 * N.natAbs + 4, by omega, ?_⟩
    have := Nat.self_le_factorial (2 * N.natAbs + 4)
    rw [Int.abs_eq_natAbs]
    omega
  have hN' : 2 * |N| < ((m + 1)! : ℕ) := by
    have : m ! ≤ (m + 1)! := Nat.factorial_le (Nat.le_succ m)
    omega
  have h1 := eq_s h hm hN
  have h2 := eq_s h (Nat.le_succ_of_le hm) hN'
  rw [s_succ] at h2
  have := Nat.factorial_pos m
  omega

/-- **`mod.scalars.eg-factorials`.**  The sum has finitely many terms different from `0` and is
respected by homomorphisms.  The family that `mod.scalars.some-modules` attaches to it has the
residue `s_n = 0! + ⋯ + (n - 1)!` modulo `n`, that is, `t(a) = s_n a` if `n a = 0`.  Modulo `12`, `7`
and `5` it is `10`, `6` and `4`, and `r₁₂` gives `r₃ = 1` modulo `3`.  No integer `N` has
`t_A(a) = N a` for all finite abelian groups `A`. -/
theorem factorials :
    (∀ (A : Type) [AddCommGroup A] (a : A) (n k : ℕ), 1 ≤ n → n • a = 0 → n ≤ k → k ! • a = 0) ∧
    (∀ (A : Type) [AddCommGroup A] [Finite A] (a : A), {k : ℕ | k ! • a ≠ 0}.Finite) ∧
    (∀ (A B : Type) [AddCommGroup A] [AddCommGroup B] [Finite A] [Finite B] (f : A →+ B) (a : A),
      f (t a) = t (f a)) ∧
    (∃! r : ∀ I : F, ℤ ⧸ (I : Ideal ℤ), Given T r) ∧
    (∀ r : ∀ I : F, ℤ ⧸ (I : Ideal ℤ), Given T r → Fits r ∧ ∀ (n : ℕ) (hn : 1 ≤ n),
      r ⟨Ideal.span {(n : ℤ)}, n, hn, rfl⟩ = Submodule.Quotient.mk (s n : ℤ)) ∧
    (∀ (A : Type) [AddCommGroup A] (a : A) (n : ℕ), 1 ≤ n → n • a = 0 → t a = s n • a) ∧
    (0 ! + 1 ! + 2 ! + 3 ! = 10 ∧ s 12 ≡ 10 [MOD 12] ∧ ∀ k ≥ 4, 12 ∣ k !) ∧
    (s 7 = 874 ∧ s 7 ≡ 6 [MOD 7]) ∧
    (s 5 = 34 ∧ s 5 ≡ 4 [MOD 5]) ∧
    (10 ≡ 1 [MOD 3] ∧ s 3 = 4 ∧ s 3 ≡ 1 [MOD 3]) ∧
    ¬ ∃ N : ℤ, ∀ (A : Type) [AddCommGroup A] [Finite A] (a : A), t a = N • a := by
  have key := (some_modules F C admissible).1 T natural
  refine ⟨fun A _ a n k => term_zero, fun A _ _ a => finite_terms a, fun A B _ _ _ _ f a => t_map f a,
    key.1, fun r h => ⟨key.2.1 r h, residue h⟩, fun A _ a n => t_eq, ⟨by decide, by decide, ?_⟩,
    by decide, by decide, by decide, no_integer⟩
  intro k hk
  exact (by decide : 12 ∣ 4 !).trans (Nat.factorial_dvd_factorial hk)

end Arche.Lessons.Next.N9Scalars.Factorials
