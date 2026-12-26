import Arche.Lessons.Next.N9Corners.SharedA
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.Cast.Order

/-! # Groups with square roots -/

namespace Arche.Lessons.Next.N9Corners.Roots
open Arche.Lessons.UniversalAlgebra.Free Arche.Lessons.UniversalAlgebra.Birkhoff SharedA

/-! ## With the symbols of groups -/

/-- Every element of `A` has exactly one square root. -/
def OneRoot {I : Type} (A : Alg.{0,0} (gSig I)) : Prop := ∀ x : A, ∃! y, mulA A y y = x

/-- The groups in which every element has exactly one square root. -/
def RootGroups (A : Alg.{0,0} (gSig Empty)) : Prop :=
  (∃ (G : Type) (_ : Group G), A = grp G) ∧ OneRoot A

/-- The additive group `ℚ`, with the symbols of groups. -/
abbrev Q : Alg.{0,0} (gSig Empty) := grp (Multiplicative ℚ)

/-- The operations of `ℚ`, written additively. -/
lemma q_mul (x y : ℚ) : mulA Q x y = (x + y : ℚ) := rfl

/-- The integers, as a subset of `ℚ`. -/
def ints : Set ℚ := Set.range fun n : ℤ => (n : ℚ)

/-- The subgroup `ℤ` of `ℚ`. -/
def intSub : Subalg Q where
  set := ints
  closed c a h := by
    match c, a, h with
    | .inl .mul, a, h =>
      obtain ⟨m, hm⟩ := h (0 : Fin 2)
      obtain ⟨n, hn⟩ := h (1 : Fin 2)
      exact ⟨m + n, (Int.cast_add m n).trans (congrArg₂ (fun x y : ℚ => x + y) hm hn)⟩
    | .inl .inv, a, h =>
      obtain ⟨m, hm⟩ := h (0 : Fin 1)
      exact ⟨-m, (Int.cast_neg m).trans (congrArg (fun x : ℚ => -x) hm)⟩
    | .inl .one, a, h => exact ⟨0, Int.cast_zero⟩

/-- The difference of `x` and `y` is an integer. -/
def IntDiff (x y : ℚ) : Prop := ∃ n : ℤ, x - y = n

lemma intDiff_equivalence : Equivalence IntDiff :=
  ⟨fun x => ⟨0, by simp⟩, fun {x y} ⟨n, h⟩ => ⟨-n, by push_cast; linarith⟩,
    fun {x y z} ⟨n, h⟩ ⟨m, k⟩ => ⟨n + m, by push_cast; linarith⟩⟩

/-- To have an integer difference is a congruence for the symbols of groups. -/
def intCong : Cong Q where
  rel := IntDiff
  equiv := intDiff_equivalence
  respects c a b h := by
    match c, a, b, h with
    | .inl .mul, a, b, h =>
      obtain ⟨m, hm⟩ := h (0 : Fin 2)
      obtain ⟨n, hn⟩ := h (1 : Fin 2)
      refine ⟨m + n, ?_⟩
      have : ∀ x y z w : ℚ, x - z = m → y - w = n → (x + y) - (z + w) = ((m + n : ℤ) : ℚ) := by
        intros; push_cast; linarith
      exact this _ _ _ _ hm hn
    | .inl .inv, a, b, h =>
      obtain ⟨m, hm⟩ := h (0 : Fin 1)
      have : ∀ x z : ℚ, x - z = m → -x - -z = ((-m : ℤ) : ℚ) := by intros; push_cast; linarith
      exact ⟨-m, this _ _ hm⟩
    | .inl .one, _, _, h => exact intDiff_equivalence.refl (0 : ℚ)

lemma no_half (n : ℤ) : (n : ℚ) + n ≠ 1 := fun h => by
  have : n + n = 1 := by exact_mod_cast h
  omega

lemma one_half (x : ℚ) : ∃! y : ℚ, y + y = x :=
  ⟨x / 2, add_halves x, fun y (h : y + y = x) => by linarith⟩

/-- Each number has exactly one half. -/
lemma q_mem : RootGroups Q := by
  exact ⟨⟨_, _, rfl⟩, one_half⟩

/-- `1` has no half in `ℤ`. -/
lemma int_not : ¬ RootGroups intSub.alg := by
  intro h
  obtain ⟨⟨_, n, rfl⟩, hy, -⟩ := h.2 ⟨(1 : ℚ), 1, Int.cast_one⟩
  exact no_half n (congrArg Subtype.val hy)

lemma half_not_int : ¬ IntDiff 0 (1 / 2) := by
  rintro ⟨n, h⟩
  exact no_half (-n) (by push_cast; linarith)

/-- The classes of `0` and of `1/2` are different and have the same double. -/
lemma quotient_double : intCong.proj (0 : ℚ) ≠ intCong.proj (1 / 2 : ℚ) ∧
    mulA intCong.quotient (intCong.proj (0 : ℚ)) (intCong.proj (0 : ℚ)) =
      mulA intCong.quotient (intCong.proj (1 / 2 : ℚ)) (intCong.proj (1 / 2 : ℚ)) := by
  have dbl (x : ℚ) : mulA intCong.quotient (intCong.proj x) (intCong.proj x) =
      intCong.proj (x + x : ℚ) := by
    refine Eq.trans ?_ (intCong.proj.map_op (.inl .mul) ![x, x]).symm
    exact congrArg (intCong.quotient.op (.inl .mul)) (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩))
  refine ⟨fun h => half_not_int ((intCong.proj_eq _ _).mp h), ?_⟩
  rw [dbl, dbl]
  exact (intCong.proj_eq _ _).mpr ⟨-1, by norm_num⟩

lemma quotient_not : ¬ RootGroups intCong.quotient := fun h =>
  quotient_double.1 ((h.2 _).unique quotient_double.2 rfl)

/-- A class of groups that contains `ℚ` and not its subgroup `ℤ` is no variety. -/
lemma not_variety {V : Alg.{0,0} (gSig Empty) → Prop} (h : V Q) (k : ¬ V intSub.alg) :
    ¬ IsVariety V := fun ⟨_, hE⟩ => k ((closed_of_defined hE).sub Q intSub h)

/-! ## With one more symbol -/

/-- The laws of groups with `r(x) r(x) ≈ x` and `r(x x) ≈ x`. -/
def rootLaws : Set (Term (gSig Unit) ℕ × Term (gSig Unit) ℕ) :=
  Set.range (law Unit) ∪
    {(mulT (symT () (.var 0)) (symT () (.var 0)), .var 0), (symT () (mulT (.var 0) (.var 0)), .var 0)}

/-- The groups with exactly one square root of each element, where `r x` is this root. -/
def WithRoot (A : Alg.{0,0} (gSig Unit)) : Prop :=
  ∃ (G : Type) (_ : Group G) (r : Unit → G → G), A = gAlg G r ∧
    (∀ x : G, ∃! y, y * y = x) ∧ ∀ x : G, r () x * r () x = x

lemma laws_of_root {G : Type} [Group G] (r : Unit → G → G) (one : ∀ x : G, ∃! y, y * y = x)
    (h : ∀ x : G, r () x * r () x = x) (x : G) : r () (x * x) = x :=
  (one (x * x)).unique (h _) rfl

/-- The class with the further symbol is described by identities. -/
lemma root_defined : DefinedBy WithRoot rootLaws := by
  intro A
  constructor
  · rintro ⟨G, _, r, rfl, one, h⟩ p (⟨i, rfl⟩ | rfl | rfl)
    · exact (laws_iff _).mpr ⟨G, _, r, rfl⟩ i
    · exact fun a => h (a 0)
    · exact fun a => laws_of_root r one h (a 0)
  · intro h
    obtain ⟨G, _, r, rfl⟩ := (laws_iff A).mp fun i => h _ (.inl ⟨i, rfl⟩)
    have h1 (x : G) : r () x * r () x = x := h _ (.inr (.inl rfl)) fun _ => x
    have h2 (x : G) : r () (x * x) = x := h _ (.inr (.inr rfl)) fun _ => x
    refine ⟨G, _, r, rfl, fun x => ⟨r () x, h1 x, fun y hy => ?_⟩, h1⟩
    -- if `yy = zz`, then `y = r(yy) = r(zz) = z`
    exact (h2 y).symm.trans ((congrArg (r ()) (hy.trans (h1 x).symm)).trans (h2 _))

def half (x : ℚ) : ℚ := x / 2

/-- `ℚ` with the half as further operation. -/
def Qr : Alg.{0,0} (gSig Unit) := gAlg (Multiplicative ℚ) fun _ => half

lemma qr_mem : WithRoot Qr := ⟨_, _, _, rfl, q_mem.2, fun x : ℚ => add_halves x⟩

/-- `ℤ` is not closed under `r`. -/
lemma int_no_sub : ¬ ∃ S : Subalg Qr, S.set = ints := by
  rintro ⟨S, h⟩
  have : (1 / 2 : ℚ) ∈ ints := by
    rw [← h]
    change half 1 ∈ S.set
    exact S.closed (.inr ()) (fun _ => (1 : ℚ)) fun _ => h ▸ (⟨1, Int.cast_one⟩ : (1 : ℚ) ∈ ints)
  obtain ⟨n, hn⟩ := this
  exact no_half n (by simp only at hn; linarith)

/-- `0` and `1` are related and their halves are not. -/
lemma no_cong : ¬ ∃ α : Cong Qr, α.rel = IntDiff := by
  rintro ⟨α, h⟩
  have k : α.rel (half 0) (half 1) :=
    α.respects (.inr ()) (fun _ => (0 : ℚ)) (fun _ => (1 : ℚ)) fun _ => h ▸ ⟨-1, by norm_num⟩
  rw [h, half, half, zero_div] at k
  exact half_not_int k

/-- `alg.corners.eg-square-roots`. The groups with exactly one square root of each element, first
with the symbols of groups, then with one more symbol `r`. -/
theorem square_roots :
    -- with the symbols of groups they are no variety
    (RootGroups Q ∧ (intSub.set = ints ∧ ¬ RootGroups intSub.alg) ∧
      (intCong.rel = IntDiff ∧ ¬ RootGroups intCong.quotient ∧
        intCong.proj (0 : ℚ) ≠ intCong.proj (1 / 2 : ℚ) ∧
        mulA intCong.quotient (intCong.proj (0 : ℚ)) (intCong.proj (0 : ℚ)) =
          mulA intCong.quotient (intCong.proj (1 / 2 : ℚ)) (intCong.proj (1 / 2 : ℚ))) ∧
      ¬ IsVariety RootGroups) ∧
    -- with `r` they are the variety of the two further identities
    (DefinedBy WithRoot rootLaws ∧ IsVariety WithRoot ∧
      ∀ (G : Type) [Group G], (∀ x : G, ∃! y, y * y = x) → ∃! r : Unit → G → G, WithRoot (gAlg G r) ∧
        ∀ x, r () x * r () x = x) ∧
    -- what has changed
    WithRoot Qr ∧ (¬ ∃ S : Subalg Qr, S.set = ints) ∧ ¬ ∃ α : Cong Qr, α.rel = IntDiff := by
  refine ⟨⟨q_mem, ⟨rfl, int_not⟩, ⟨rfl, quotient_not, quotient_double⟩, not_variety q_mem int_not⟩,
    ⟨root_defined, ⟨_, root_defined⟩, fun G _ one => ?_⟩, qr_mem, int_no_sub, no_cong⟩
  choose r hr using fun x => (one x).exists
  refine ⟨fun _ => r, ⟨⟨G, _, _, rfl, one, hr⟩, hr⟩, fun r' h => ?_⟩
  funext _ x
  exact (one x).unique (h.2 x) (hr x)

end Arche.Lessons.Next.N9Corners.Roots
