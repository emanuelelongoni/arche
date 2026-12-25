import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.Pi
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic

/-!
# The `g`-adic integers for every base `g ≥ 2`

The definition `nt.digits.system`. An element is a compatible system of classes modulo the powers
of `g`; its remainder modulo `g ^ n` is the representative from `0` to `g ^ n - 1`. The theorem
`systems` says that this is the same as a sequence of integers with the two properties of the
prose. Mathlib's `PadicInt` is for prime bases only and is not used.
-/

namespace Arche.Lessons.First.W8Digits.System

/-- Reduction from the classes modulo `g ^ (n + 1)` to the classes modulo `g ^ n`. -/
def reduce (g n : ℕ) : ZMod (g ^ (n + 1)) →+* ZMod (g ^ n) :=
  ZMod.castHom (pow_dvd_pow g n.le_succ) (ZMod (g ^ n))

/-- The ring of `g`-adic integers: the systems of classes, each fitting the next. Sums and
products are formed modulo each power of `g`. -/
def Adic (g : ℕ) : Subring (∀ n, ZMod (g ^ n)) where
  carrier := {x | ∀ n, reduce g n (x (n + 1)) = x n}
  mul_mem' hx hy n := by simp only [Pi.mul_apply, map_mul, hx n, hy n]
  one_mem' n := by simp only [Pi.one_apply, map_one]
  add_mem' hx hy n := by simp only [Pi.add_apply, map_add, hx n, hy n]
  zero_mem' n := by simp only [Pi.zero_apply, map_zero]
  neg_mem' hx n := by simp only [Pi.neg_apply, map_neg, hx n]

variable {g : ℕ}

/-- The class of `x` modulo `g ^ n`. -/
def cls (n : ℕ) : Adic g →+* ZMod (g ^ n) := (Pi.evalRingHom _ n).comp (Adic g).subtype

theorem reduce_cls (x : Adic g) (n : ℕ) : reduce g n (cls (n + 1) x) = cls n x := x.2 n

theorem ext_cls {x y : Adic g} (h : ∀ n, cls n x = cls n y) : x = y := Subtype.ext (funext h)

/-- Integers `r n` that fit together give a `g`-adic integer. -/
def mk (r : ℕ → ℤ) (h : ∀ n, r (n + 1) ≡ r n [ZMOD (g : ℤ) ^ n]) : Adic g :=
  ⟨fun n => (r n : ZMod (g ^ n)), fun n => by
    rw [map_intCast]
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr (by exact_mod_cast h n)⟩

@[simp] theorem cls_mk (r : ℕ → ℤ) (h) (n : ℕ) : cls n (mk (g := g) r h) = (r n : ZMod (g ^ n)) :=
  rfl

theorem cast_eq_iff {a b : ℤ} {n : ℕ} :
    (a : ZMod (g ^ n)) = (b : ZMod (g ^ n)) ↔ a ≡ b [ZMOD (g : ℤ) ^ n] := by
  rw [ZMod.intCast_eq_intCast_iff]
  push_cast
  rfl

/-- The remainder of `x` modulo `g ^ n`. -/
def rem (x : Adic g) (n : ℕ) : ℤ := ((cls n x).val : ℤ)

variable [hg : g.AtLeastTwo]

theorem pos_pow (n : ℕ) : (0 : ℤ) < (g : ℤ) ^ n := by
  have : 2 ≤ g := Nat.AtLeastTwo.prop
  positivity

instance : NeZero g := ⟨by have : 2 ≤ g := hg.prop; omega⟩

theorem two_le : (2 : ℤ) ≤ g := by exact_mod_cast hg.prop

@[simp] theorem cast_rem (x : Adic g) (n : ℕ) : ((rem x n : ℤ) : ZMod (g ^ n)) = cls n x := by
  rw [rem, Int.cast_natCast, ZMod.natCast_zmod_val]

omit hg in
theorem rem_nonneg (x : Adic g) (n : ℕ) : 0 ≤ rem x n := Int.natCast_nonneg _

theorem rem_lt (x : Adic g) (n : ℕ) : rem x n < (g : ℤ) ^ n := by
  rw [rem]
  exact_mod_cast ZMod.val_lt (cls n x)

theorem rem_succ (x : Adic g) (n : ℕ) : rem x (n + 1) ≡ rem x n [ZMOD (g : ℤ) ^ n] := by
  rw [← cast_eq_iff, cast_rem, ← reduce_cls, ← cast_rem x (n + 1), map_intCast]

@[simp] theorem rem_zero (x : Adic g) : rem x 0 = 0 := by
  have h := rem_lt x 0
  have h' := rem_nonneg x 0
  rw [pow_zero] at h
  omega

/-- A number from `0` to `g ^ n - 1` in the class of `x` is the remainder of `x`. -/
theorem rem_eq {x : Adic g} {n : ℕ} {r : ℤ} (h : cls n x = (r : ZMod (g ^ n))) (h0 : 0 ≤ r)
    (h1 : r < (g : ℤ) ^ n) : rem x n = r := by
  rw [← cast_rem, cast_eq_iff] at h
  rwa [Int.ModEq, Int.emod_eq_of_lt (rem_nonneg x n) (rem_lt x n), Int.emod_eq_of_lt h0 h1] at h

theorem rem_eq_emod {x : Adic g} {n : ℕ} {r : ℤ} (h : cls n x = (r : ZMod (g ^ n))) :
    rem x n = r % (g : ℤ) ^ n :=
  rem_eq (h.trans (cast_eq_iff.mpr (Int.mod_modEq _ _).symm)) (Int.emod_nonneg _ (pos_pow n).ne')
    (Int.emod_lt_of_pos _ (pos_pow n))

theorem cls_eq_iff {x y : Adic g} {n : ℕ} : cls n x = cls n y ↔ rem x n = rem y n :=
  ⟨fun h => by rw [rem, h, rem], fun h => by rw [← cast_rem, h, cast_rem]⟩

theorem rem_mk {r : ℕ → ℤ} {h} {n : ℕ} (h0 : 0 ≤ r n) (h1 : r n < (g : ℤ) ^ n) :
    rem (mk (g := g) r h) n = r n := rem_eq (cls_mk r h n) h0 h1

theorem ext_rem {x y : Adic g} (h : ∀ n, rem x n = rem y n) : x = y :=
  ext_cls fun n => cls_eq_iff.mpr (h n)

omit hg in
/-- Remainders modulo a power of `g` settle those modulo all smaller powers. -/
theorem cls_of_le {x y : Adic g} {m n : ℕ} (hmn : m ≤ n) (h : cls n x = cls n y) :
    cls m x = cls m y := by
  induction n, hmn using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact ih (by rw [← reduce_cls, h, reduce_cls])

/-- `rem x m ≡ rem x n` modulo `g ^ n` for `n ≤ m`. -/
theorem rem_of_le (x : Adic g) {n m : ℕ} (h : n ≤ m) : rem x m ≡ rem x n [ZMOD (g : ℤ) ^ n] := by
  induction m, h using Nat.le_induction with
  | base => exact Int.ModEq.refl _
  | succ m hm ih => exact ((rem_succ x m).of_dvd (pow_dvd_pow _ hm)).trans ih

/-- The definition of the prose: the `g`-adic integers are the sequences of integers with
`0 ≤ r n < g ^ n` and `r (n + 1) ≡ r n` modulo `g ^ n`, by `x ↦ (rem x n)`. -/
theorem systems : Function.Injective (fun x : Adic g => rem x) ∧
    Set.range (fun x : Adic g => rem x) =
      {r | ∀ n, (0 ≤ r n ∧ r n < (g : ℤ) ^ n) ∧ r (n + 1) ≡ r n [ZMOD (g : ℤ) ^ n]} := by
  refine ⟨fun x y h => ext_rem fun n => congrFun h n, Set.ext fun r => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨x, rfl⟩ n
    exact ⟨⟨rem_nonneg x n, rem_lt x n⟩, rem_succ x n⟩
  · exact ⟨mk r fun n => (h n).2, funext fun n => rem_mk (h n).1.1 (h n).1.2⟩

/-- The remainders of a sum, of a product, and of an integer. -/
theorem calculation (x y : Adic g) (c : ℤ) (n : ℕ) :
    rem (x + y) n = (rem x n + rem y n) % (g : ℤ) ^ n ∧
    rem (x * y) n = (rem x n * rem y n) % (g : ℤ) ^ n ∧
    rem (c : Adic g) n = c % (g : ℤ) ^ n :=
  ⟨rem_eq_emod (by simp), rem_eq_emod (by simp), rem_eq_emod (by simp)⟩

/-- Different integers give different systems: one takes `n` with `g ^ n > |c - d|`. -/
theorem integers : Function.Injective (fun c : ℤ => (c : Adic g)) := by
  intro c d h
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt |c - d| (by have := two_le (g := g); omega : (1 : ℤ) < g)
  have h' : (c : ZMod (g ^ n)) = d := by simpa using congrArg (cls n) h
  have := Int.eq_zero_of_abs_lt_dvd (Int.modEq_iff_dvd.mp (cast_eq_iff.mp h').symm) hn
  omega

/-- The claims of the definition `nt.digits.system`, for every base `g ≥ 2`: the elements are the
sequences of remainders, sums and products are formed from the remainders, and the integers are a
part of the ring. That the laws of a commutative ring hold is the instance on `Adic g`. -/
theorem system (g : ℕ) [g.AtLeastTwo] :
    (Function.Injective (fun x : Adic g => rem x) ∧ Set.range (fun x : Adic g => rem x) =
      {r | ∀ n, (0 ≤ r n ∧ r n < (g : ℤ) ^ n) ∧ r (n + 1) ≡ r n [ZMOD (g : ℤ) ^ n]}) ∧
    (∀ (x y : Adic g) (n : ℕ), rem (x + y) n = (rem x n + rem y n) % (g : ℤ) ^ n ∧
      rem (x * y) n = (rem x n * rem y n) % (g : ℤ) ^ n) ∧
    (∀ (c : ℤ) (n : ℕ), rem (c : Adic g) n = c % (g : ℤ) ^ n) ∧
    Function.Injective (Int.castRingHom (Adic g)) :=
  ⟨systems, fun x y n => ⟨(calculation x y 0 n).1, (calculation x y 0 n).2.1⟩,
    fun c n => (calculation 0 0 c n).2.2, integers⟩

end Arche.Lessons.First.W8Digits.System
