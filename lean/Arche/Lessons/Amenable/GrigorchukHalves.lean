import Mathlib.GroupTheory.Index
import Mathlib.Tactic

namespace Arche.Lessons.Amenable.GrigorchukHalves

/-! The infinite sequences of digits; the digit 1 is `true`. -/
abbrev Om := ℕ → Bool

def cons (x : Bool) (w : Om) : Om
  | 0 => x
  | n+1 => w n

def tail (w : Om) : Om := fun n => w (n+1)

lemma cons_tail (w : Om) : cons (w 0) (tail w) = w := by
  funext n; cases n <;> rfl

@[simp] lemma cons_zero (x w) : cons x w 0 = x := rfl
@[simp] lemma cons_succ (x w n) : cons x w (n+1) = w n := rfl
@[simp] lemma tail_cons (x w) : tail (cons x w) = w := rfl

lemma digits (P : Om → Prop) (h : ∀ x w, P (cons x w)) (w : Om) : P w :=
  cons_tail w ▸ h _ _

/-- The four letters. -/
inductive L | a | b | c | d
  deriving DecidableEq, Fintype

/-- The four motions, digit by digit: the recursion in the definition of `b`, `c`, `d`. -/
def act : L → Om → ℕ → Bool
  | .a, w, 0 => !(w 0)
  | .a, w, n+1 => w (n+1)
  | .b, w, 0 => w 0
  | .b, w, n+1 => if w 0 then act .c (tail w) n else act .a (tail w) n
  | .c, w, 0 => w 0
  | .c, w, n+1 => if w 0 then act .d (tail w) n else act .a (tail w) n
  | .d, w, 0 => w 0
  | .d, w, n+1 => if w 0 then act .b (tail w) n else w (n+1)

lemma act_a (x w) : act .a (cons x w) = cons (!x) w := by
  funext n; cases n <;> simp [act]
lemma act_b0 (w) : act .b (cons false w) = cons false (act .a w) := by
  funext n; cases n <;> simp [act]
lemma act_b1 (w) : act .b (cons true w) = cons true (act .c w) := by
  funext n; cases n <;> simp [act]
lemma act_c0 (w) : act .c (cons false w) = cons false (act .a w) := by
  funext n; cases n <;> simp [act]
lemma act_c1 (w) : act .c (cons true w) = cons true (act .d w) := by
  funext n; cases n <;> simp [act]
lemma act_d0 (w) : act .d (cons false w) = cons false w := by
  funext n; cases n <;> simp [act]
lemma act_d1 (w) : act .d (cons true w) = cons true (act .b w) := by
  funext n; cases n <;> simp [act]

lemma act_aa (w) : act .a (act .a w) = w := by
  revert w; apply digits; intro x w; rw [act_a, act_a, Bool.not_not]

/-- Step 1: all relations together, by induction on the number of digits. -/
lemma relations (n : ℕ) : ∀ w,
    act .b (act .b w) n = w n ∧ act .c (act .c w) n = w n ∧ act .d (act .d w) n = w n ∧
    act .b (act .c w) n = act .d w n ∧ act .c (act .b w) n = act .d w n ∧
    act .c (act .d w) n = act .b w n ∧ act .d (act .c w) n = act .b w n ∧
    act .d (act .b w) n = act .c w n ∧ act .b (act .d w) n = act .c w n := by
  induction n with
  | zero => intro w; simp [act]
  | succ n ih =>
    apply digits
    intro x w
    cases x
    · simp only [act_b0, act_c0, act_d0, cons_succ, act_aa, and_self]
    · simp only [act_b1, act_c1, act_d1, cons_succ]
      have := ih w
      tauto

lemma act_act (l : L) (w : Om) : act l (act l w) = w := by
  cases l
  · exact act_aa w
  all_goals funext n; have := relations n w; tauto

def gen (l : L) : Equiv.Perm Om := ⟨act l, act l, act_act l, act_act l⟩

lemma gen_apply (l w) : gen l w = act l w := rfl

lemma sq (l : L) : gen l * gen l = 1 := Equiv.ext (act_act l)

lemma inv (l : L) : (gen l)⁻¹ = gen l := inv_eq_of_mul_eq_one_left (sq l)

lemma bc : gen .b * gen .c = gen .d := by ext w n; exact (relations n w).2.2.2.1
lemma cb : gen .c * gen .b = gen .d := by ext w n; exact (relations n w).2.2.2.2.1
lemma cd : gen .c * gen .d = gen .b := by ext w n; exact (relations n w).2.2.2.2.2.1
lemma dc : gen .d * gen .c = gen .b := by ext w n; exact (relations n w).2.2.2.2.2.2.1
lemma db : gen .d * gen .b = gen .c := by ext w n; exact (relations n w).2.2.2.2.2.2.2.1
lemma bd : gen .b * gen .d = gen .c := by ext w n; exact (relations n w).2.2.2.2.2.2.2.2

/-- Grigorchuk's group. -/
def Gam : Subgroup (Equiv.Perm Om) := Subgroup.closure {gen .a, gen .b, gen .c, gen .d}

/-- The value of a word. -/
def ev (w : List L) : Equiv.Perm Om := (w.map gen).prod

@[simp] lemma ev_nil : ev [] = 1 := rfl
@[simp] lemma ev_cons (l w) : ev (l :: w) = gen l * ev w := by simp [ev]
@[simp] lemma ev_append (v w) : ev (v ++ w) = ev v * ev w := by simp [ev]

lemma gen_mem (l : L) : gen l ∈ Gam := by
  apply Subgroup.subset_closure; cases l <;> simp

lemma ev_mem (w : List L) : ev w ∈ Gam := by
  induction w with
  | nil => exact one_mem _
  | cons l w ih => rw [ev_cons]; exact mul_mem (gen_mem l) ih

lemma ev_reverse (w : List L) : ev w.reverse = (ev w)⁻¹ := by
  induction w with
  | nil => simp
  | cons l w ih => simp [ih, inv]

lemma mem_iff (g : Equiv.Perm Om) : g ∈ Gam ↔ ∃ w, ev w = g := by
  refine ⟨fun h => ?_, fun ⟨w, h⟩ => h ▸ ev_mem w⟩
  induction h using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl | rfl
    exacts [⟨[.a], by simp⟩, ⟨[.b], by simp⟩, ⟨[.c], by simp⟩, ⟨[.d], by simp⟩]
  | one => exact ⟨[], rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨v, rfl⟩ := hx; obtain ⟨w, rfl⟩ := hy; exact ⟨v ++ w, ev_append v w⟩
  | inv x _ hx => obtain ⟨v, rfl⟩ := hx; exact ⟨v.reverse, ev_reverse v⟩

/-- The motion `(x, y)` that keeps the first digit and acts by `x` and `y` on the two halves. -/
def pair (p : Equiv.Perm Om × Equiv.Perm Om) : Equiv.Perm Om where
  toFun w := cons (w 0) (if w 0 then p.2 (tail w) else p.1 (tail w))
  invFun w := cons (w 0) (if w 0 then p.2.symm (tail w) else p.1.symm (tail w))
  left_inv := by apply digits; intro x w; cases x <;> simp
  right_inv := by apply digits; intro x w; cases x <;> simp

lemma pair0 (p w) : pair p (cons false w) = cons false (p.1 w) := rfl
lemma pair1 (p w) : pair p (cons true w) = cons true (p.2 w) := rfl
lemma pair_digit (p w) : pair p w 0 = w 0 := rfl

lemma ext2 {g h : Equiv.Perm Om} (h0 : ∀ w, g (cons false w) = h (cons false w))
    (h1 : ∀ w, g (cons true w) = h (cons true w)) : g = h := by
  apply Equiv.ext; apply digits; intro x w; cases x
  exacts [h0 w, h1 w]

/-- The splitting preserves products. -/
lemma pair_mul (p q) : pair (p * q) = pair p * pair q :=
  ext2 (fun w => by simp [pair0]) (fun w => by simp [pair1])

lemma pair_one : pair 1 = 1 := ext2 (fun w => by simp [pair0]) (fun w => by simp [pair1])

/-- The splitting is injective. -/
lemma pair_inj : Function.Injective pair := by
  intro p q h
  apply Prod.ext <;> apply Equiv.ext <;> intro w
  · simpa [pair0] using congrArg tail (DFunLike.congr_fun h (cons false w))
  · simpa [pair1] using congrArg tail (DFunLike.congr_fun h (cons true w))

def pairHom : Equiv.Perm Om × Equiv.Perm Om →* Equiv.Perm Om := ⟨⟨pair, pair_one⟩, pair_mul⟩

lemma pair_pow (p) (n : ℕ) : pair (p ^ n) = pair p ^ n := map_pow pairHom p n

lemma b_pair : gen .b = pair (gen .a, gen .c) := ext2 act_b0 act_b1
lemma c_pair : gen .c = pair (gen .a, gen .d) := ext2 act_c0 act_c1
lemma d_pair : gen .d = pair (1, gen .b) := ext2 act_d0 act_d1

/-- Conjugation by `a` exchanges the two halves. -/
lemma a_pair (p) : gen .a * pair p = pair p.swap * gen .a :=
  ext2 (fun w => by simp [pair0, pair1, gen_apply, act_a])
    (fun w => by simp [pair0, pair1, gen_apply, act_a])

lemma conj_a (p) : gen .a * pair p * gen .a = pair p.swap := by
  rw [a_pair, mul_assoc, sq, mul_one]

/-- The words for the two halves: each letter other than `a` gives its two factors. -/
def halves : List L → List L × List L
  | [] => ([], [])
  | .a :: w => (halves w).swap
  | .b :: w => (.a :: (halves w).1, .c :: (halves w).2)
  | .c :: w => (.a :: (halves w).1, .d :: (halves w).2)
  | .d :: w => ((halves w).1, .b :: (halves w).2)

def two (w : List L) := (ev (halves w).1, ev (halves w).2)

/-- Step 2 (and 4): a word is the pair of its halves times a power of `a`. -/
lemma ev_halves (w : List L) : ev w = pair (two w) * gen .a ^ w.count .a := by
  induction w with
  | nil => simp [two, halves, show ((1, 1) : Equiv.Perm Om × Equiv.Perm Om) = 1 from rfl, pair_one]
  | cons l w ih =>
    rw [ev_cons, ih, ← mul_assoc]
    cases l
    · rw [a_pair, mul_assoc, ← pow_succ']; simp [two, halves]
    · rw [b_pair, ← pair_mul]; simp [two, halves]
    · rw [c_pair, ← pair_mul]; simp [two, halves]
    · rw [d_pair, ← pair_mul]; simp [two, halves]

lemma a_even {n : ℕ} (h : Even n) : gen .a ^ n = 1 := by
  obtain ⟨k, rfl⟩ := h; rw [← two_mul, pow_mul, pow_two, sq, one_pow]

lemma ev_even {w : List L} (h : Even (w.count .a)) : ev w = pair (two w) := by
  rw [ev_halves, a_even h, mul_one]

/-- The elements that keep the first digit. -/
def H : Subgroup (Equiv.Perm Om) where
  carrier := {g | g ∈ Gam ∧ ∀ w, g w 0 = w 0}
  one_mem' := ⟨one_mem _, fun _ => rfl⟩
  mul_mem' := fun ⟨h, h'⟩ ⟨k, k'⟩ => ⟨mul_mem h k, fun w => (h' _).trans (k' w)⟩
  inv_mem' := fun {g} ⟨h, h'⟩ => ⟨inv_mem h, fun w => by
    have := h' (g⁻¹ w); simpa using this.symm⟩

lemma mem_H (g) : g ∈ H ↔ g ∈ Gam ∧ ∀ w, g w 0 = w 0 := Iff.rfl

lemma digit_odd {w : List L} (h : ¬ Even (w.count .a)) (x) : ev w x 0 = !(x 0) := by
  obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp h
  rw [ev_halves, hk, pow_succ, a_even ⟨k, by ring⟩, one_mul, Equiv.Perm.mul_apply, pair_digit]
  rfl

/-- Step 2: `H` consists of the values of the words with an even number of letters `a`. -/
lemma H_even (w : List L) : ev w ∈ H ↔ Even (w.count .a) := by
  constructor
  · intro h
    by_contra ho
    have := (h.2 (fun _ => true)).symm.trans (digit_odd ho _)
    simp at this
  · intro h
    exact ⟨ev_mem w, fun x => by rw [ev_even h]; rfl⟩

/-- Step 2: both halves of an element of `H` belong to the group. -/
lemma H_halves {g} (h : g ∈ H) : ∃ x ∈ Gam, ∃ y ∈ Gam, g = pair (x, y) := by
  obtain ⟨w, rfl⟩ := (mem_iff g).mp h.1
  exact ⟨_, ev_mem _, _, ev_mem _, ev_even ((H_even w).mp h)⟩

lemma aba : gen .a * gen .b * gen .a = pair (gen .c, gen .a) := by rw [b_pair, conj_a]; rfl
lemma aca : gen .a * gen .c * gen .a = pair (gen .d, gen .a) := by rw [c_pair, conj_a]; rfl
lemma ada : gen .a * gen .d * gen .a = pair (gen .b, 1) := by rw [d_pair, conj_a]; rfl

/-- Step 2: the six generators of `H`. -/
lemma H_generated : H = Subgroup.closure {gen .b, gen .c, gen .d,
    gen .a * gen .b * gen .a, gen .a * gen .c * gen .a, gen .a * gen .d * gen .a} := by
  set K := Subgroup.closure {gen .b, gen .c, gen .d,
    gen .a * gen .b * gen .a, gen .a * gen .c * gen .a, gen .a * gen .d * gen .a} with hK
  have mb : ∀ l, l ≠ .a → gen l ∈ K ∧ gen .a * gen l * gen .a ∈ K := by
    intro l hl
    constructor <;> apply Subgroup.subset_closure <;> cases l <;> simp at hl ⊢
  have conj : ∀ x ∈ K, gen .a * x * gen .a ∈ K := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      have back (y) : gen .a * (gen .a * y * gen .a) * gen .a = y := by
        rw [show gen .a * (gen .a * y * gen .a) * gen .a = (gen .a * gen .a) * y *
          (gen .a * gen .a) by group, sq]; simp
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (mb .b (by simp)).2
      · exact (mb .c (by simp)).2
      · exact (mb .d (by simp)).2
      · rw [back]; exact (mb .b (by simp)).1
      · rw [back]; exact (mb .c (by simp)).1
      · rw [back]; exact (mb .d (by simp)).1
    | one => simp [sq]
    | mul x y _ _ hx hy =>
      rw [show gen .a * (x * y) * gen .a = gen .a * x * 1 * y * gen .a by group, ← sq .a,
        show gen .a * x * (gen .a * gen .a) * y * gen .a =
          (gen .a * x * gen .a) * (gen .a * y * gen .a) by group]
      exact mul_mem hx hy
    | inv x _ hx =>
      have := inv_mem hx
      rw [mul_inv_rev, mul_inv_rev, inv] at this
      rwa [mul_assoc]
  have word (w : List L) : ∃ x ∈ K, ev w = x * gen .a ^ w.count .a := by
    induction w with
    | nil => exact ⟨1, one_mem _, by simp⟩
    | cons l w ih =>
      obtain ⟨x, hx, e⟩ := ih
      by_cases hl : l = .a
      · subst hl
        refine ⟨_, conj x hx, ?_⟩
        rw [ev_cons, e, List.count_cons_self, pow_succ', mul_assoc _ (gen .a) (gen .a * _),
          ← mul_assoc (gen .a) (gen .a), sq, one_mul, mul_assoc]
      · exact ⟨_, mul_mem (mb l hl).1 hx, by
          rw [ev_cons, e, List.count_cons_of_ne hl, mul_assoc]⟩
  apply le_antisymm
  · intro g hg
    obtain ⟨w, rfl⟩ := (mem_iff g).mp hg.1
    obtain ⟨x, hx, e⟩ := word w
    rwa [e, a_even ((H_even w).mp hg), mul_one]
  · rw [hK, Subgroup.closure_le]
    have (w : List L) (h : Even (w.count .a)) := (H_even w).mpr h
    rintro x (rfl | rfl | rfl | rfl | rfl | rfl)
    · simpa using this [.b] (by decide)
    · simpa using this [.c] (by decide)
    · simpa using this [.d] (by decide)
    · simpa [mul_assoc] using this [.a, .b, .a] (by decide)
    · simpa [mul_assoc] using this [.a, .c, .a] (by decide)
    · simpa [mul_assoc] using this [.a, .d, .a] (by decide)

/-- Step 3: every element is the first half of an element of `H`. -/
lemma H_onto {g} (h : g ∈ Gam) : ∃ y ∈ Gam, pair (g, y) ∈ H := by
  obtain ⟨w, rfl⟩ := (mem_iff g).mp h
  clear h
  have one (v : List L) (hv : Even (v.count .a)) {p} (e : ev v = pair p) : pair p ∈ H :=
    e ▸ (H_even v).mpr hv
  induction w with
  | nil => exact ⟨1, one_mem _, by
      rw [ev_nil, show ((1, 1) : Equiv.Perm Om × Equiv.Perm Om) = 1 from rfl, pair_one]
      exact one_mem _⟩
  | cons l w ih =>
    obtain ⟨y, hy, hp⟩ := ih
    have : ∃ z ∈ Gam, pair (gen l, z) ∈ H := by
      cases l
      · exact ⟨_, gen_mem .c, one [.b] (by decide) (by simp [b_pair])⟩
      · exact ⟨1, one_mem _, one [.a, .d, .a] (by decide) (by simpa [mul_assoc] using ada)⟩
      · exact ⟨_, gen_mem .a, one [.a, .b, .a] (by decide) (by simpa [mul_assoc] using aba)⟩
      · exact ⟨_, gen_mem .a, one [.a, .c, .a] (by decide) (by simpa [mul_assoc] using aca)⟩
    obtain ⟨z, hz, hq⟩ := this
    exact ⟨z * y, mul_mem hz hy, by
      rw [ev_cons, show (gen l * ev w, z * y) = (gen l, z) * (ev w, y) from rfl, pair_mul]
      exact mul_mem hq hp⟩

/-- Step 3: `H` has index 2, because `a` is not in it. -/
lemma H_index : (H.subgroupOf Gam).index = 2 := by
  rw [Subgroup.index_eq_two_iff]
  refine ⟨⟨gen .a, gen_mem .a⟩, ?_⟩
  rintro ⟨g, hg⟩
  obtain ⟨w, rfl⟩ := (mem_iff g).mp hg
  have e : ev w * gen .a = ev (w ++ [.a]) := by simp
  simp only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, e, H_even, List.count_append]
  simp only [List.count_singleton_self, Nat.even_add_one]
  by_cases h : Even (w.count .a) <;> simp [h]

/-- Step 3, part (b). -/
lemma infinite : Infinite Gam := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  have half (h : H.subgroupOf Gam) : ∃ x : Gam, ∃ y, (h : Gam).1 = pair (x.1, y) := by
    obtain ⟨x, hx, y, _, e⟩ := H_halves (Subgroup.mem_subgroupOf.mp h.2)
    exact ⟨⟨x, hx⟩, y, e⟩
  choose f z hf using half
  have onto : Function.Surjective f := by
    rintro ⟨g, hg⟩
    obtain ⟨y, _, hy⟩ := H_onto hg
    refine ⟨⟨⟨_, hy.1⟩, Subgroup.mem_subgroupOf.mpr hy⟩, ?_⟩
    have := pair_inj (hf ⟨⟨_, hy.1⟩, Subgroup.mem_subgroupOf.mpr hy⟩)
    exact Subtype.ext (congrArg Prod.fst this).symm
  have small := Nat.card_le_card_of_surjective f onto
  have count := (H.subgroupOf Gam).card_mul_index
  rw [H_index] at count
  have : 0 < Nat.card Gam := Nat.card_pos
  omega

end Arche.Lessons.Amenable.GrigorchukHalves
