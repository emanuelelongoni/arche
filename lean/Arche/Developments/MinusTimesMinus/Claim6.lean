import Arche.Lessons.First.W1Numbers.Rationals
import Arche.Lessons.Approximation.Roots

set_option autoImplicit false

namespace Arche.Developments.MinusTimesMinus.Claim6

open Arche.Lessons.First.W1Numbers.Rationals

/-!
Certificate for the claim `m6` of `dev.set.numbers.pairs.minus-times-minus`: the added sentences and
margin notes in "The same once more" and "It does not matter what they are".
-/

universe u

/-- The pairs of integers without `(0, 0)`. -/
abbrev Pair' : Type := {x : ℤ × ℤ // x ≠ (0, 0)}

/-- The relation `a d = c b` for the pairs `(a, b)` and `(c, d)`. -/
def Rel' (x y : Pair') : Prop := x.1.1 * y.1.2 = y.1.1 * x.1.2

/-- If the pair in the middle is `(a', 0)`, both others have `0` below too. Otherwise `b'` can be
cancelled. -/
theorem rel_trans {x y z : Pair'} (h : Rel' x y) (k : Rel' y z) : Rel' x z := by
  obtain ⟨⟨a, b⟩, hx⟩ := x
  obtain ⟨⟨a', b'⟩, hy⟩ := y
  obtain ⟨⟨a'', b''⟩, hz⟩ := z
  simp only [Rel'] at h k ⊢
  by_cases e : b' = 0
  · subst e
    have a0 : a' ≠ 0 := fun h => hy (by rw [h])
    have b0 : b = 0 := by simpa [a0] using h
    have b2 : b'' = 0 := by simpa [a0] using k
    rw [b0, b2, mul_zero, mul_zero]
  · refine mul_right_cancel₀ e ?_
    calc (a * b'') * b' = (a * b') * b'' := mul_right_comm _ _ _
      _ = (a' * b) * b'' := by rw [h]
      _ = (a' * b'') * b := mul_right_comm _ _ _
      _ = (a'' * b') * b := by rw [k]
      _ = (a'' * b) * b' := mul_right_comm _ _ _

/-- A map that respects `1`, sums and products. -/
def Respects {A B : Type u} [Field A] [Field B] (j : A → B) : Prop :=
  j 1 = 1 ∧ (∀ x y, j (x + y) = j x + j y) ∧ ∀ x y, j (x * y) = j x * j y

/-- The property of the rational numbers: to every ordered field there is exactly one such map. -/
def Smallest (A : Type u) [Field A] : Prop :=
  ∀ (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K], ∃! j : A → K, Respects j

theorem respects_id {A : Type u} [Field A] : Respects (id : A → A) :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Respects.comp {A B C : Type u} [Field A] [Field B] [Field C] {g : B → C} {f : A → B}
    (hg : Respects g) (hf : Respects f) : Respects (g ∘ f) :=
  ⟨by simp only [Function.comp, hf.1, hg.1], fun x y => by simp only [Function.comp, hf.2.1, hg.2.1],
    fun x y => by simp only [Function.comp, hf.2.2, hg.2.2]⟩

/-- No fraction has the square `2`, from the certified `nt.approx.root-two`. -/
theorem no_root (x : ℚ) : x ^ 2 ≠ 2 := by
  intro h
  refine Arche.Lessons.Approximation.Roots.parity x.num x.den (by exact_mod_cast x.pos) ?_
  have e : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
  have : (x.num : ℚ) ^ 2 = 2 * (x.den : ℚ) ^ 2 := by rw [e, mul_pow, h]
  exact_mod_cast this

/-- A pair `(a, b)` of fractions, to be thought of as `a + b √2`. -/
@[ext] structure RootPair where
  /-- the first entry -/
  a : ℚ
  /-- the second entry -/
  b : ℚ

namespace RootPair

instance : Add RootPair := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Mul RootPair := ⟨fun x y => ⟨x.a * y.a + 2 * x.b * y.b, x.a * y.b + x.b * y.a⟩⟩
instance : Neg RootPair := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Zero RootPair := ⟨⟨0, 0⟩⟩
instance : One RootPair := ⟨⟨1, 0⟩⟩

theorem add_def (x y : RootPair) : x + y = ⟨x.a + y.a, x.b + y.b⟩ := rfl
theorem mul_def (x y : RootPair) :
    x * y = ⟨x.a * y.a + 2 * x.b * y.b, x.a * y.b + x.b * y.a⟩ := rfl
theorem neg_def (x : RootPair) : -x = ⟨-x.a, -x.b⟩ := rfl
theorem zero_def : (0 : RootPair) = ⟨0, 0⟩ := rfl
theorem one_def : (1 : RootPair) = ⟨1, 0⟩ := rfl

instance : CommRing RootPair := CommRing.ofMinimalAxioms
  (fun x y z => by simp only [add_def, add_assoc])
  (fun x => by simp only [add_def, zero_def, zero_add])
  (fun x => by simp only [add_def, neg_def, zero_def, neg_add_cancel])
  (fun x y z => by simp only [mul_def, RootPair.mk.injEq]; constructor <;> ring)
  (fun x y => by simp only [mul_def, RootPair.mk.injEq]; constructor <;> ring)
  (fun x => by simp only [mul_def, one_def]; ext <;> simp)
  (fun x y z => by simp only [mul_def, add_def, RootPair.mk.injEq]; constructor <;> ring)

/-- `a² - 2 b²` is `0` only for the pair `(0, 0)`, since `2` has no root among the fractions. -/
theorem norm_ne_zero {x : RootPair} (hx : x ≠ 0) : x.a ^ 2 - 2 * x.b ^ 2 ≠ 0 := by
  intro h
  by_cases hb : x.b = 0
  · rw [hb] at h
    have ha : x.a = 0 := by simpa using h
    exact hx (RootPair.ext ha hb)
  · refine no_root (x.a / x.b) ?_
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hb)]
    linarith

theorem isField : IsField RootPair where
  exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg RootPair.a h)⟩
  mul_comm := mul_comm
  mul_inv_cancel {x} hx := by
    have n := norm_ne_zero hx
    refine ⟨⟨x.a / (x.a ^ 2 - 2 * x.b ^ 2), -x.b / (x.a ^ 2 - 2 * x.b ^ 2)⟩, ?_⟩
    rw [mul_def, one_def, RootPair.mk.injEq]
    constructor <;> field_simp <;> ring

end RootPair

/-- The claim `m6`. -/
theorem certificate :
    -- pairs of integers without `(0, 0)`: an equivalence relation
    (∀ x y : Pair', Rel' x y ↔ x.1.1 * y.1.2 = y.1.1 * x.1.2) ∧ Equivalence Rel' ∧
    -- the pairs `(a, 0)` with `a` not `0` form one class
    (∀ (a : ℤ) (ha : a ≠ 0) (y : Pair'), Rel' ⟨(a, 0), fun h => ha (congrArg Prod.fst h)⟩ y ↔
      ∃ c : ℤ, c ≠ 0 ∧ y.1 = (c, 0)) ∧
    -- the rule `(a d + c b, b d)` for sums gives `(0, 0)` for `(1, 0)` and `(1, 0)`
    (∀ a b c d : ℤ, a = 1 → b = 0 → c = 1 → d = 0 → (a * d + c * b, b * d) = (0, 0)) ∧
    -- `0 < 1` from the laws for the order: `1 < 0` would give `0 < (-1)(-1) = 1`
    (∀ (K : Type u) [Field K] [LinearOrder K], (∀ x y z : K, x < y → x + z < y + z) →
      (∀ x y z : K, 0 < z → x < y → x * z < y * z) →
      ((1 : K) < 0 → (0 : K) < -1 ∧ (0 : K) < -1 * -1) ∧ (0 : K) < 1) ∧
    -- two ordered fields with the property of the rational numbers: there is exactly one map each
    -- way, and the two are inverse to each other
    (∀ (A B : Type u) [Field A] [LinearOrder A] [IsStrictOrderedRing A] [Field B] [LinearOrder B]
      [IsStrictOrderedRing B], Smallest A → Smallest B →
      (∃! f : A → B, Respects f) ∧ (∃! g : B → A, Respects g) ∧
      ∀ (f : A → B) (g : B → A), Respects f → Respects g →
        (∀ x, g (f x) = x) ∧ ∀ y, f (g y) = y) ∧
    -- pairs of fractions with the rules of the margin note: a field with a root of `2`
    ((∀ a b c d : ℚ, (⟨a, b⟩ + ⟨c, d⟩ : RootPair) = ⟨a + c, b + d⟩ ∧
        (⟨a, b⟩ * ⟨c, d⟩ : RootPair) = ⟨a * c + 2 * b * d, a * d + b * c⟩) ∧
      (0 : RootPair) = ⟨0, 0⟩ ∧ (1 : RootPair) = ⟨1, 0⟩ ∧ IsField RootPair ∧
      (⟨0, 1⟩ * ⟨0, 1⟩ : RootPair) = ⟨2, 0⟩ ∧ (⟨2, 0⟩ : RootPair) = 1 + 1) := by
  refine ⟨fun _ _ => Iff.rfl, ⟨fun _ => rfl, fun h => h.symm, rel_trans⟩, ?_, ?_, ?_, ?_,
    fun _ _ _ _ => ⟨rfl, rfl⟩, rfl, rfl, RootPair.isField, ?_, ?_⟩
  · rintro a ha ⟨⟨c, d⟩, hy⟩
    simp only [Rel', mul_zero, mul_eq_zero, ha, false_or, Prod.mk.injEq]
    constructor
    · rintro rfl
      exact ⟨c, fun h => hy (by rw [h]), rfl, rfl⟩
    · rintro ⟨_, _, _, h⟩
      exact h
  · rintro _ _ _ _ rfl rfl rfl rfl
    rfl
  · intro K _ _ add mul
    have key : (1 : K) < 0 → (0 : K) < -1 ∧ (0 : K) < -1 * -1 := fun h => by
      have h1 : (0 : K) < -1 := by simpa using add 1 0 (-1) h
      exact ⟨h1, by simpa using mul 0 (-1) (-1) h1 h1⟩
    refine ⟨key, ?_⟩
    rcases lt_trichotomy (0 : K) 1 with h | h | h
    · exact h
    · exact absurd h zero_ne_one
    · simpa using (key h).2
  · intro A B _ _ _ _ _ _ hA hB
    refine ⟨hA B, hB A, fun f g hf hg => ⟨fun x => ?_, fun y => ?_⟩⟩
    · exact congrFun ((hA A).unique (hg.comp hf) respects_id) x
    · exact congrFun ((hB B).unique (hf.comp hg) respects_id) y
  · rw [RootPair.mul_def]; norm_num
  · rw [RootPair.one_def, RootPair.add_def]; norm_num

end Arche.Developments.MinusTimesMinus.Claim6
