import Arche.Lessons.Next.N9Corners.Roots
import Arche.Lessons.Next.N9Corners.Sizes
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.PNat.Basic

/-! # Name it, or lead out -/

namespace Arche.Lessons.Next.N9Corners.Names
open Arche.Lessons.UniversalAlgebra.Free Arche.Lessons.UniversalAlgebra.Birkhoff SharedA Roots Sizes

/-! ## (a) -/

/-- Step 1, odd: with `2k - 1` elements `x ^ k` is the only square root of `x`. -/
lemma root_of_odd {G : Type*} [Group G] {k : ℕ} (h : Nat.card G + 1 = 2 * k) (x : G) :
    ∃! y, y * y = x := by
  have p (y : G) : y ^ (2 * k) = y := by rw [← h, pow_succ, pow_card_eq_one', one_mul]
  refine ⟨x ^ k, ?_, fun y hy => ?_⟩
  · change x ^ k * x ^ k = x
    rw [← pow_add, ← two_mul, p]
  · rw [← hy, ← pow_two, ← pow_mul, p]

/-- Step 1, even: pair `x` with `x⁻¹`. The elements with `x = x⁻¹` are even in number, and `e` is
one of them, so there is another one. -/
lemma two_roots {G : Type*} [Group G] [Finite G] (h : Even (Nat.card G)) :
    ∃ y : G, y ≠ 1 ∧ y * y = 1 := by
  classical
  have := Fintype.ofFinite G
  let f : Equiv.Perm G := Equiv.inv G
  have m : Fintype.card G ≡ Fintype.card (Function.fixedPoints f) [MOD 2] :=
    Equiv.Perm.card_fixedPoints_modEq (n := 1) (by ext x; simp [f])
  have even : Even (Fintype.card (Function.fixedPoints f)) := by
    rw [Nat.card_eq_fintype_card] at h
    rw [Nat.even_iff] at h ⊢
    exact (show _ % 2 = _ % 2 from m).symm.trans h
  let e : Function.fixedPoints f := ⟨1, inv_one⟩
  have big : 1 < Fintype.card (Function.fixedPoints f) := by
    have : 0 < Fintype.card (Function.fixedPoints f) := Fintype.card_pos_iff.mpr ⟨e⟩
    obtain ⟨c, hc⟩ := even
    omega
  obtain ⟨y, hy⟩ := Fintype.exists_ne_of_one_lt_card big e
  refine ⟨y.1, fun h => hy (Subtype.ext h), ?_⟩
  have inv : (y.1)⁻¹ = y.1 := y.2
  nth_rw 1 [← inv]
  exact inv_mul_cancel _

lemma part_a (G : Type*) [Group G] [Finite G] : (∀ x : G, ∃! y, y * y = x) ↔ Odd (Nat.card G) := by
  constructor
  · intro one
    by_contra h
    obtain ⟨y, hy, e⟩ := two_roots (Nat.not_odd_iff_even.mp h)
    exact hy ((one 1).unique e (one_mul 1))
  · rintro ⟨k, hk⟩
    exact root_of_odd (k := k + 1) (by omega)

/-! ## (b) -/

/-- The commutative groups in which, written with powers, for each `n ≥ 1` and each `x` there is
exactly one `y` with `yⁿ = x`. Additively this is `n y = x`. -/
def Divisible (A : Alg.{0,0} (gSig Empty)) : Prop :=
  ∃ (G : Type) (_ : CommGroup G), A = grp G ∧ ∀ (n : ℕ+) (x : G), ∃! y, y ^ (n : ℕ) = x

lemma q_pow (y : Multiplicative ℚ) (n : ℕ) : (y ^ n).toAdd = n * y.toAdd := by
  rw [toAdd_pow, nsmul_eq_mul]

lemma q_divisible (n : ℕ+) (x : Multiplicative ℚ) : ∃! y, y ^ (n : ℕ) = x := by
  have hn : ((n : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
  refine ⟨.ofAdd (x.toAdd / (n : ℕ)), ?_, fun y hy => ?_⟩
  · apply Multiplicative.toAdd.injective
    rw [q_pow]
    exact mul_div_cancel₀ _ hn
  · apply Multiplicative.toAdd.injective
    have : y.toAdd = x.toAdd / (n : ℕ) := by
      rw [← hy, q_pow, mul_div_cancel_left₀ _ hn]
    exact this

lemma int_not_divisible : ¬ Divisible intSub.alg := by
  rintro ⟨G, _, e, h⟩
  -- `1` has no half in `ℤ`
  have k : OneRoot (grp G) := fun x => by
    have := h 2 x
    simp only [PNat.val_ofNat, pow_two] at this
    exact this
  rw [← e] at k
  obtain ⟨⟨_, n, rfl⟩, hy, -⟩ := k ⟨(1 : ℚ), 1, Int.cast_one⟩
  exact no_half n (congrArg Subtype.val hy)

/-- The laws of commutative groups, and `n dₙ(x) ≈ x` and `dₙ(n x) ≈ x` for all `n ≥ 1`. -/
def divLaws : Set (Term (gSig ℕ+) ℕ × Term (gSig ℕ+) ℕ) :=
  Set.range (law ℕ+) ∪ {(mulT (.var 0) (.var 1), mulT (.var 1) (.var 0))} ∪
    ({p | ∃ n : ℕ+, p = (powT (symT n (.var 0)) n, .var 0)} ∪
      {p | ∃ n : ℕ+, p = (symT n (powT (.var 0) n), .var 0)})

/-- The groups of the class, where `d n x` is the solution `y` of `n y = x`. -/
def WithDiv (A : Alg.{0,0} (gSig ℕ+)) : Prop :=
  ∃ (G : Type) (_ : CommGroup G) (d : ℕ+ → G → G), A = gAlg G d ∧
    (∀ (n : ℕ+) (x : G), ∃! y, y ^ (n : ℕ) = x) ∧ ∀ (n : ℕ+) (x : G), d n x ^ (n : ℕ) = x

lemma sym_pow {G : Type} [Group G] (d : ℕ+ → G → G) (n : ℕ+) (a : ℕ → gAlg G d) :
    value a (powT (symT n (.var 0)) n) = (d n (a 0) ^ (n : ℕ) : G) := value_powT G d a _ _

lemma pow_sym {G : Type} [Group G] (d : ℕ+ → G → G) (n : ℕ+) (a : ℕ → gAlg G d) :
    value a (symT n (powT (.var 0) n)) = (d n ((a 0 : G) ^ (n : ℕ)) : G) :=
  congrArg (d n) (value_powT G d a (.var 0) n)

/-- Step 2, the class with the symbols `dₙ` is described by the identities. -/
lemma div_defined : DefinedBy WithDiv divLaws := by
  intro A
  constructor
  · rintro ⟨G, _, d, rfl, one, h⟩ p ((⟨i, rfl⟩ | rfl) | ⟨n, rfl⟩ | ⟨n, rfl⟩)
    · exact (laws_iff _).mpr ⟨G, _, d, rfl⟩ i
    · exact fun a => mul_comm (G := G) (a 0) (a 1)
    · exact fun a => (sym_pow d n a).trans (h n _)
    · exact fun a => (pow_sym d n a).trans ((one n _).unique (h n _) rfl)
  · intro h
    obtain ⟨G, g, d, rfl⟩ := (laws_iff A).mp fun i => h _ (.inl (.inl ⟨i, rfl⟩))
    have comm (x y : G) : x * y = y * x := h _ (.inl (.inr rfl)) fun i => if i = 0 then x else y
    have h1 (n : ℕ+) (x : G) : d n x ^ (n : ℕ) = x :=
      (sym_pow d n fun _ => x).symm.trans (h _ (.inr (.inl ⟨n, rfl⟩)) fun _ => x)
    have h2 (n : ℕ+) (x : G) : d n (x ^ (n : ℕ)) = x :=
      (pow_sym d n fun _ => x).symm.trans (h _ (.inr (.inr ⟨n, rfl⟩)) fun _ => x)
    refine ⟨G, { g with mul_comm := comm }, d, rfl,
      fun n x => ⟨d n x, h1 n x, fun y hy => ?_⟩, h1⟩
    -- if `n y = n z`, then `y = dₙ(n y) = dₙ(n z) = z`
    exact (h2 n y).symm.trans ((congrArg (d n) (hy.trans (h1 n x).symm)).trans (h2 n _))

/-! ## (c) -/

/-- The commutative groups with `6 x ≈ 0`. -/
def Six (A : Alg.{0,0} (gSig Empty)) : Prop :=
  ∃ (G : Type) (_ : CommGroup G), A = grp G ∧ ∀ x : G, x ^ 6 = 1

lemma six_variety : IsVariety Six := by
  refine ⟨Set.range (law Empty) ∪ {(mulT (.var 0) (.var 1), mulT (.var 1) (.var 0)),
    (powT (.var 0) 6, oneT)}, fun A => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨G, _, rfl, h⟩ p (⟨i, rfl⟩ | rfl | rfl)
    · exact (laws_iff_grp _).mpr ⟨G, _, rfl⟩ i
    · exact fun a => mul_comm (G := G) (a 0) (a 1)
    · exact fun a => (value_powT G _ a _ 6).trans (h (a 0))
  · obtain ⟨G, g, rfl⟩ := (laws_iff_grp A).mp fun i => h _ (.inl ⟨i, rfl⟩)
    have comm (x y : G) : x * y = y * x := h _ (.inr (.inl rfl)) fun i => if i = 0 then x else y
    exact ⟨G, { g with mul_comm := comm }, rfl, fun x =>
      (value_powT G (fun i : Empty => i.elim) (fun _ => x) (.var 0) 6).symm.trans
        (h _ (.inr (.inr rfl)) fun _ => x)⟩

lemma six_mem (n : ℕ) [NeZero n] (h : n ∣ 6) : n ∈ sizes Six := by
  have c : Nat.card (Multiplicative (ZMod n)) = n := by simp
  refine ⟨NeZero.one_le, grp (Multiplicative (ZMod n)), ⟨_, _, rfl, fun x => ?_⟩, c⟩
  obtain ⟨k, hk⟩ := h
  have p : x ^ Nat.card (Multiplicative (ZMod n)) = 1 := pow_card_eq_one'
  rw [c] at p
  rw [hk, pow_mul, p, one_pow]

/-- `5 x = 0` and `6 x = 0` give `x = 0`. -/
lemma five_not : 5 ∉ sizes Six := by
  rintro ⟨-, _, ⟨G, _, rfl, h⟩, c⟩
  have c' : Nat.card G = 5 := c
  have one (x : G) : x = 1 := by
    have h5 : x ^ 5 = 1 := c' ▸ pow_card_eq_one'
    have h6 := h x
    rwa [pow_succ, h5, one_mul] at h6
  have : Subsingleton G := ⟨fun x y => (one x).trans (one y).symm⟩
  have := Nat.card_of_subsingleton (1 : G)
  omega

/-- `x.alg.corners.names.solution`. (a) The finite groups with exactly one square root of each
element are those of odd order. (b) The class contains `ℚ` and not its subgroup `ℤ`, so it is no
variety with the symbols of groups; with the symbols `dₙ` it is one. (c) `4`, `6` and `12` must
occur, `5` need not. -/
theorem names :
    (∀ (G : Type) [Group G] [Finite G], (∀ x : G, ∃! y, y * y = x) ↔ Odd (Nat.card G)) ∧
    ((Divisible Q ∧ ¬ Divisible intSub.alg ∧ ¬ IsVariety Divisible) ∧
      DefinedBy WithDiv divLaws ∧ IsVariety WithDiv ∧
      ∀ (G : Type) [CommGroup G], (∀ (n : ℕ+) (x : G), ∃! y, y ^ (n : ℕ) = x) →
        ∃ d : ℕ+ → G → G, WithDiv (gAlg G d)) ∧
    ((∀ (σ : Signature.{0}) (V : Alg.{0,0} σ → Prop), IsVariety V → 2 ∈ sizes V → 3 ∈ sizes V →
        4 ∈ sizes V ∧ 6 ∈ sizes V ∧ 12 ∈ sizes V) ∧
      ∃ (σ : Signature.{0}) (V : Alg.{0,0} σ → Prop), IsVariety V ∧ 2 ∈ sizes V ∧ 3 ∈ sizes V ∧
        5 ∉ sizes V) := by
  have q : Divisible Q := ⟨_, _, rfl, q_divisible⟩
  refine ⟨fun G _ _ => part_a G, ⟨⟨q, int_not_divisible, not_variety q int_not_divisible⟩,
    div_defined, ⟨_, div_defined⟩, fun G _ one => ?_⟩, fun σ V hV h2 h3 => ?_,
    _, Six, six_variety, six_mem 2 (by decide), six_mem 3 (by decide), five_not⟩
  · choose d hd using fun n x => (one n x).exists
    exact ⟨d, G, _, d, rfl, one, hd⟩
  · have h4 : 2 * 2 ∈ sizes V := mul_mem hV h2 h2
    exact ⟨h4, mul_mem hV h2 h3, mul_mem hV h4 h3⟩

end Arche.Lessons.Next.N9Corners.Names
