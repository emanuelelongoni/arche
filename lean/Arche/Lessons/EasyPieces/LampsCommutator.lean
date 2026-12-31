import Mathlib

/-! Certificate of `lamps-commutator`. Written by DeepSeek V4.1 Flash, read against the text by two Opus 5.6 readers. -/

open scoped commutatorElement

namespace Arche.Lessons.EasyPieces.LampsCommutator

abbrev Pattern (n : ℕ) := ZMod n → ZMod 2

def shift {n : ℕ} (a : ZMod n) : Pattern n →+ Pattern n where
  toFun f x := f (x + a)
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma shift_apply {n : ℕ} (a : ZMod n) (f : Pattern n) (x : ZMod n) :
    shift a f x = f (x + a) := rfl

lemma shift_zero_apply {n : ℕ} (f : Pattern n) :
    shift (0 : ZMod n) f = f := by
  ext x
  simp [shift_apply]

lemma shift_comp_apply {n : ℕ} (a b : ZMod n) (f : Pattern n) :
    shift a (shift b f) = shift (a + b) f := by
  ext x
  simp [shift_apply, add_assoc]

lemma pattern_neg_eq {n : ℕ} (f : Pattern n) : -f = f := by
  ext x
  exact CharTwo.neg_eq (f x)

lemma pattern_add_self {n : ℕ} (f : Pattern n) : f + f = 0 := by
  ext x
  exact CharTwo.add_self_eq_zero (f x)

def delta {n : ℕ} (a : ZMod n) : Pattern n →+ Pattern n where
  toFun f := f + shift a f
  map_zero' := by simp
  map_add' f g := by
    ext x
    simp [shift_apply, Pi.add_apply]
    abel

lemma delta_apply {n : ℕ} (a : ZMod n) (f : Pattern n) :
    delta a f = f + shift a f := rfl

lemma delta_nat_mem_range {n : ℕ} (k : ℕ) (f : Pattern n) :
    ∃ p, delta (1 : ZMod n) p = delta ((k : ℕ) : ZMod n) f := by
  induction k with
  | zero =>
      refine ⟨0, ?_⟩
      simp [delta_apply, shift_zero_apply, pattern_add_self]
  | succ k ih =>
      rcases ih with ⟨p, hp⟩
      refine ⟨p + shift ((k : ℕ) : ZMod n) f, ?_⟩
      rw [map_add, hp, delta_apply, delta_apply, delta_apply]
      have hw : shift ((k : ℕ) : ZMod n) f +
          (shift ((k : ℕ) : ZMod n) f + shift 1 (shift ((k : ℕ) : ZMod n) f))
          = shift 1 (shift ((k : ℕ) : ZMod n) f) := by
        rw [← add_assoc, pattern_add_self, zero_add]
      rw [add_assoc, hw]
      have hcast : (1 : ZMod n) + ((k : ℕ) : ZMod n) = ((k + 1 : ℕ) : ZMod n) := by
        push_cast
        abel
      rw [shift_comp_apply, hcast]

lemma delta_mem_range {n : ℕ} [NeZero n] (a : ZMod n) (f : Pattern n) :
    ∃ p, delta (1 : ZMod n) p = delta a f := by
  have ha : ((a.val : ℕ) : ZMod n) = a := ZMod.natCast_zmod_val a
  rw [← ha]
  exact delta_nat_mem_range a.val f

lemma delta_comm {n : ℕ} (a c : ZMod n) (f : Pattern n) :
    delta a (delta c f) = delta c (delta a f) := by
  simp only [delta_apply, map_add, shift_comp_apply]
  rw [add_comm a c]
  abel

lemma delta_iterate_comm {n : ℕ} (b : ZMod n) (m : ℕ) (p : Pattern n) :
    delta b ((delta (1 : ZMod n))^[m] p)
      = (delta (1 : ZMod n))^[m] (delta b p) := by
  induction m with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rw [delta_comm b 1, ih]

structure LampGroup (n : ℕ) where
  f : Pattern n
  a : ZMod n

namespace LampGroup

variable {n : ℕ}

@[ext] theorem ext {x y : LampGroup n} (hf : x.f = y.f) (ha : x.a = y.a) : x = y := by
  cases x
  cases y
  simp_all

instance : One (LampGroup n) := ⟨⟨0, 0⟩⟩
instance : Mul (LampGroup n) :=
  ⟨fun x y => ⟨x.f + shift x.a y.f, x.a + y.a⟩⟩
instance : Inv (LampGroup n) :=
  ⟨fun x => ⟨-shift (-x.a) x.f, -x.a⟩⟩

lemma one_f : (1 : LampGroup n).f = 0 := rfl
lemma one_a : (1 : LampGroup n).a = 0 := rfl

lemma mul_f (x y : LampGroup n) : (x * y).f = x.f + shift x.a y.f := rfl
lemma mul_a (x y : LampGroup n) : (x * y).a = x.a + y.a := rfl
lemma inv_f (x : LampGroup n) : x⁻¹.f = -shift (-x.a) x.f := rfl
lemma inv_a (x : LampGroup n) : x⁻¹.a = -x.a := rfl

instance : Group (LampGroup n) where
  mul_assoc x y z := by
    apply LampGroup.ext
    · simp only [mul_f, mul_a, map_add]
      rw [shift_comp_apply]
      abel
    · simp only [mul_a]
      exact add_assoc _ _ _
  one_mul x := by
    apply LampGroup.ext
    · simp only [mul_f, one_f, one_a, shift_zero_apply, zero_add]
    · simp only [mul_a, one_a, zero_add]
  mul_one x := by
    apply LampGroup.ext
    · simp only [mul_f, one_f, map_zero, add_zero]
    · simp only [mul_a, one_a, add_zero]
  inv_mul_cancel x := by
    apply LampGroup.ext
    · simp only [mul_f, inv_f, inv_a]
      exact neg_add_cancel _
    · simp only [mul_a, inv_a]
      exact neg_add_cancel _

lemma commutator_eq (f g : Pattern n) (a b : ZMod n) :
    ⁅(⟨f, a⟩ : LampGroup n), (⟨g, b⟩ : LampGroup n)⁆ =
      (⟨(f + shift b f) + (g + shift a g), 0⟩ : LampGroup n) := by
  rw [commutatorElement_def]
  apply LampGroup.ext
  · simp only [mul_f, mul_a, inv_f, inv_a, pattern_neg_eq, shift_comp_apply]
    have h1 : (a + b) + -a = b := by abel
    rw [h1]
    have h2 : b + -b = (0 : ZMod n) := by abel
    rw [h2, shift_zero_apply]
    abel
  · simp only [mul_a, inv_a]
    abel

def lamp (f : Pattern n) : LampGroup n := ⟨f, 0⟩
def turn (a : ZMod n) : LampGroup n := ⟨0, a⟩

lemma turn_one_conj (f : Pattern n) :
    turn (1 : ZMod n) * lamp f * (turn (1 : ZMod n))⁻¹ = lamp (shift 1 f) := by
  apply LampGroup.ext
  · simp only [turn, lamp, mul_f, mul_a, inv_f, pattern_neg_eq]
    simp [map_zero]
  · simp only [turn, lamp, mul_a, inv_a]
    abel

lemma commutator_lamp_eq (h g : Pattern n) (b : ZMod n) :
    ⁅(⟨h, 0⟩ : LampGroup n), (⟨g, b⟩ : LampGroup n)⁆ =
      (⟨delta b h, 0⟩ : LampGroup n) := by
  rw [commutator_eq]
  simp [delta_apply, shift_zero_apply, pattern_add_self]

lemma commutator_good_one {n : ℕ} [NeZero n] (x y : LampGroup n) :
    (⁅x, y⁆).a = 0 ∧
      ∃ p : Pattern n, (delta (1 : ZMod n))^[1] p = ⁅x, y⁆.f := by
  rcases x with ⟨f, a⟩
  rcases y with ⟨g, b⟩
  rw [LampGroup.commutator_eq]
  constructor
  · rfl
  · rcases delta_mem_range (n := n) b f with ⟨p, hp⟩
    rcases delta_mem_range (n := n) a g with ⟨q, hq⟩
    refine ⟨p + q, ?_⟩
    change delta (1 : ZMod n) (p + q) = (f + shift b f) + (g + shift a g)
    rw [← delta_apply b f, ← delta_apply a g, ← hp, ← hq, map_add]

lemma commutator_good_of_good {n : ℕ} [NeZero n] {m : ℕ}
    {acc y : LampGroup n}
    (hacc : acc.a = 0 ∧
      ∃ p : Pattern n, (delta (1 : ZMod n))^[m] p = acc.f) :
    (⁅acc, y⁆).a = 0 ∧
      ∃ q : Pattern n, (delta (1 : ZMod n))^[m + 1] q = ⁅acc, y⁆.f := by
  rcases hacc with ⟨ha, p, hp⟩
  rcases acc with ⟨h, a⟩
  simp only at ha
  subst a
  change (delta (1 : ZMod n))^[m] p = h at hp
  rcases y with ⟨g, b⟩
  rw [LampGroup.commutator_lamp_eq]
  constructor
  · rfl
  · rcases delta_mem_range (n := n) b p with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    rw [← hp, delta_iterate_comm b m p, ← hq]
    rfl

def nestedAux {n : ℕ} (acc : LampGroup n) : List (LampGroup n) → LampGroup n
  | [] => acc
  | y :: ys => nestedAux ⁅acc, y⁆ ys

lemma nestedAux_good {n : ℕ} [NeZero n] :
    ∀ (rest : List (LampGroup n)) (m : ℕ) (acc : LampGroup n),
      1 ≤ m →
      (acc.a = 0 ∧
        ∃ p : Pattern n, (delta (1 : ZMod n))^[m] p = acc.f) →
      (nestedAux acc rest).a = 0 ∧
        ∃ p : Pattern n,
          (delta (1 : ZMod n))^[m + rest.length] p = (nestedAux acc rest).f
  | [], m, acc, _, hacc => by
      change acc.a = 0 ∧
        ∃ p : Pattern n, (delta (1 : ZMod n))^[m] p = acc.f
      exact hacc
  | y :: ys, m, acc, hm, hacc => by
      have hstep := commutator_good_of_good (m := m) (acc := acc) (y := y) hacc
      have hrec := nestedAux_good ys (m + 1) ⁅acc, y⁆ (by omega) hstep
      simp only [nestedAux, List.length_cons]
      have hidx : m + (ys.length + 1) = (m + 1) + ys.length := by omega
      rw [hidx]
      exact hrec

lemma nested_good {n : ℕ} [NeZero n] (x0 : LampGroup n)
    (rest : List (LampGroup n)) (hpos : 0 < rest.length) :
    (nestedAux x0 rest).a = 0 ∧
      ∃ p : Pattern n,
        (delta (1 : ZMod n))^[rest.length] p = (nestedAux x0 rest).f := by
  cases rest with
  | nil => simp at hpos
  | cons y ys =>
      have hstep := commutator_good_one x0 y
      have hrec := nestedAux_good ys 1 ⁅x0, y⁆ (by omega) hstep
      change (nestedAux ⁅x0, y⁆ ys).a = 0 ∧
        ∃ p : Pattern n,
          (delta (1 : ZMod n))^[(y :: ys).length] p = (nestedAux ⁅x0, y⁆ ys).f
      have hidx : (y :: ys).length = 1 + ys.length := by
        simp only [List.length_cons]
        omega
      rw [hidx]
      exact hrec

end LampGroup

theorem main (n : ℕ) [NeZero n] :
    (∀ (f g : Pattern n) (a b : ZMod n),
      ⁅(⟨f, a⟩ : LampGroup n), (⟨g, b⟩ : LampGroup n)⁆ =
        (⟨(f + shift b f) + (g + shift a g), 0⟩ : LampGroup n)) ∧
    (∀ f : Pattern n,
      LampGroup.turn (1 : ZMod n) * LampGroup.lamp f *
          (LampGroup.turn (1 : ZMod n))⁻¹ = LampGroup.lamp (shift 1 f)) ∧
    (∀ (m : ℕ), 1 ≤ m → ∀ (x0 : LampGroup n) (rest : List (LampGroup n)),
      rest.length = m →
      (LampGroup.nestedAux x0 rest).a = 0 ∧
        ∃ p : Pattern n,
          (delta (1 : ZMod n))^[m] p = (LampGroup.nestedAux x0 rest).f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f g a b
    exact LampGroup.commutator_eq f g a b
  · intro f
    exact LampGroup.turn_one_conj f
  · intro m hm x0 rest hlen
    have h := LampGroup.nested_good x0 rest (by omega)
    simpa [hlen] using h

end Arche.Lessons.EasyPieces.LampsCommutator
