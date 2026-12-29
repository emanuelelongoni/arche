import Mathlib
import Arche.Lessons.GroupProofs.Order.ChainsOfSubgroups
import Arche.Lessons.GroupProofs.Order.CyclicSubgroupsAsDivisors
import Arche.Lessons.GroupProofs.Order.FiniteIndexSubgroups

/-!
# Worked solutions: the subgroup lattice (exercises 10 to 17)

Subgroups of the small groups are listed by a computed table: each subgroup is a bitmask over an
enumeration of the group, and the kernel checks that the list is closed under adjoining an element.
-/

set_option maxRecDepth 100000

namespace Arche.Lessons.Sol.L2.B32

open Subgroup
open scoped Pointwise

universe u v

/-! ## The subgroup table -/

section Model

variable (n : ℕ) (T : List (List ℕ)) (hn : 0 < n)

def mu (i j : Fin n) : Fin n :=
  ⟨(T.getD i.val []).getD j.val 0 % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def step (gs : List (Fin n)) (m : ℕ) : ℕ :=
  (List.finRange n).foldl (fun acc a =>
    if m.testBit a.val then gs.foldl (fun acc g => acc ||| (1 <<< (mu n T a g).val)) acc else acc) m

def iter (gs : List (Fin n)) : ℕ → ℕ → ℕ
  | 0, m => m
  | k + 1, m =>
    let m' := step n T gs m
    if m' = m then m else iter gs k m'

def clo (gs : List (Fin n)) : ℕ := iter n T gs n 1

def good (hn : 0 < n) (L : List (ℕ × List (Fin n))) : Bool :=
  decide ((1, []) ∈ L) && decide ((L.map Prod.fst).Nodup) &&
  L.all (fun c =>
    decide (clo n T c.2 = c.1) && decide (c.1 < 2 ^ n) && c.2.all (fun g => c.1.testBit g.val) &&
    c.1.testBit 0 &&
    (List.finRange n).all (fun x =>
      let D := clo n T (x :: c.2)
      L.any (fun d => d.1 == D) && (c.1 &&& D == c.1) && D.testBit x.val) &&
    (List.finRange n).all (fun i => !c.1.testBit i.val ||
      ((List.finRange n).all (fun j => !c.1.testBit j.val || c.1.testBit (mu n T i j).val) &&
       (List.finRange n).any (fun j => c.1.testBit j.val && (mu n T i j == ⟨0, hn⟩)))))

variable {n T}

structure Model (G : Type*) [Group G] (n : ℕ) (T : List (List ℕ)) where
  hn : 0 < n
  f : Fin n → G
  bij : Function.Bijective f
  one : f ⟨0, hn⟩ = 1
  mul : ∀ i j, f (mu n T i j) = f i * f j
  L : List (ℕ × List (Fin n))
  ok : good n T hn L = true

namespace Model

variable {G : Type*} [Group G] (M : Model G n T)

abbrev len : ℕ := M.L.length

/-- Bit `i` of the `k`-th subgroup of the table. -/
abbrev bit (k : Fin M.len) (i : Fin n) : Bool := (M.L.get k).1.testBit i.val

theorem facts : (1, []) ∈ M.L ∧ (M.L.map Prod.fst).Nodup ∧ ∀ c ∈ M.L,
    clo n T c.2 = c.1 ∧ c.1 < 2 ^ n ∧ (∀ g ∈ c.2, c.1.testBit g.val = true) ∧
    c.1.testBit 0 = true ∧
    (∀ x : Fin n, (∃ d ∈ M.L, d.1 = clo n T (x :: c.2)) ∧ c.1 &&& clo n T (x :: c.2) = c.1 ∧
      (clo n T (x :: c.2)).testBit x.val = true) ∧
    (∀ i : Fin n, c.1.testBit i.val = true →
      (∀ j : Fin n, c.1.testBit j.val = true → c.1.testBit (mu n T i j).val = true) ∧
      ∃ j : Fin n, c.1.testBit j.val = true ∧ mu n T i j = ⟨0, M.hn⟩) := by
  have h := M.ok
  simp only [good, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, h2, fun c hc => ?_⟩
  have h4 := List.all_eq_true.mp h3 c hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
  obtain ⟨⟨⟨⟨⟨a, b⟩, d⟩, e⟩, g⟩, k⟩ := h4
  refine ⟨a, b, List.all_eq_true.mp d, e, fun x => ?_, fun i hi => ?_⟩
  · have := List.all_eq_true.mp g x (List.mem_finRange x)
    simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  · have := List.all_eq_true.mp k i (List.mem_finRange i)
    rw [hi] at this
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
    refine ⟨fun j hj => ?_, ?_⟩
    · have q := List.all_eq_true.mp this.1 j (List.mem_finRange j)
      rw [hj] at q
      simpa using q
    · obtain ⟨j, _, hj⟩ := List.any_eq_true.mp this.2
      simp only [Bool.and_eq_true, beq_iff_eq] at hj
      exact ⟨j, hj.1, hj.2⟩

def E (k : Fin M.len) : Subgroup G where
  carrier := {g | ∃ i, M.f i = g ∧ M.bit k i = true}
  one_mem' := ⟨⟨0, M.hn⟩, M.one, (M.facts.2.2 _ (List.get_mem _ k)).2.2.2.1⟩
  mul_mem' := by
    rintro _ _ ⟨i, rfl, hi⟩ ⟨j, rfl, hj⟩
    exact ⟨mu n T i j, M.mul i j,
      (((M.facts.2.2 _ (List.get_mem _ k)).2.2.2.2.2 i hi).1 j hj)⟩
  inv_mem' := by
    rintro _ ⟨i, rfl, hi⟩
    obtain ⟨j, hj, h0⟩ := ((M.facts.2.2 _ (List.get_mem _ k)).2.2.2.2.2 i hi).2
    refine ⟨j, ?_, hj⟩
    have := M.mul i j
    rw [h0, M.one] at this
    exact (inv_eq_of_mul_eq_one_right this.symm).symm

theorem mem_E (k : Fin M.len) (i : Fin n) : M.f i ∈ M.E k ↔ M.bit k i = true := by
  constructor
  · rintro ⟨j, hj, h⟩
    rwa [← M.bij.1 hj]
  · exact fun h => ⟨i, rfl, h⟩

theorem iter_sound (H : Subgroup G) (gs : List (Fin n)) (hg : ∀ g ∈ gs, M.f g ∈ H) :
    ∀ k m, (∀ i : Fin n, m.testBit i.val = true → M.f i ∈ H) →
      ∀ i : Fin n, (iter n T gs k m).testBit i.val = true → M.f i ∈ H := by
  have inner : ∀ (a : Fin n), M.f a ∈ H → ∀ (l : List (Fin n)), (∀ g ∈ l, M.f g ∈ H) →
      ∀ acc : ℕ, (∀ i : Fin n, acc.testBit i.val = true → M.f i ∈ H) →
      ∀ i : Fin n, (l.foldl (fun acc g => acc ||| (1 <<< (mu n T a g).val)) acc).testBit i.val
        = true → M.f i ∈ H := by
    intro a ha l
    induction l with
    | nil => exact fun _ _ h => h
    | cons g l ih =>
      intro hl acc hacc
      refine ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) _ (fun i hi => ?_)
      rw [Nat.testBit_or, Bool.or_eq_true] at hi
      rcases hi with hi | hi
      · exact hacc i hi
      · rw [Nat.one_shiftLeft, Nat.testBit_two_pow] at hi
        have : mu n T a g = i := Fin.ext (of_decide_eq_true hi)
        rw [← this, M.mul]
        exact H.mul_mem ha (hl g List.mem_cons_self)
  have hstep : ∀ m, (∀ i : Fin n, m.testBit i.val = true → M.f i ∈ H) →
      ∀ i : Fin n, (step n T gs m).testBit i.val = true → M.f i ∈ H := by
    intro m hm
    unfold step
    have : ∀ (l : List (Fin n)) (acc : ℕ),
        (∀ i : Fin n, acc.testBit i.val = true → M.f i ∈ H) →
        ∀ i : Fin n, (l.foldl (fun acc a => if m.testBit a.val then
          gs.foldl (fun acc g => acc ||| (1 <<< (mu n T a g).val)) acc else acc) acc).testBit i.val
          = true → M.f i ∈ H := by
      intro l
      induction l with
      | nil => exact fun _ h => h
      | cons a l ih =>
        intro acc hacc
        rw [List.foldl_cons]
        refine ih _ ?_
        split
        · exact inner a (hm a ‹_›) gs hg acc hacc
        · exact hacc
    exact this _ m hm
  intro k
  induction k with
  | zero => exact fun _ h => h
  | succ k ih =>
    intro m hm i
    simp only [iter]
    split
    · exact hm i
    · exact ih _ (hstep m hm) i

theorem exists_eq (H : Subgroup G) : ∃ k, M.E k = H := by
  classical
  have key : ∀ l : List (Fin n), (∀ x ∈ l, M.f x ∈ H) → ∃ c ∈ M.L,
      (∀ x ∈ l, c.1.testBit x.val = true) ∧ ∀ i : Fin n, c.1.testBit i.val = true → M.f i ∈ H := by
    intro l
    induction l with
    | nil =>
      intro _
      refine ⟨(1, []), M.facts.1, by simp, fun i hi => ?_⟩
      have h1 : 1 = 2 ^ 0 := rfl
      rw [h1, Nat.testBit_two_pow] at hi
      have : i = ⟨0, M.hn⟩ := Fin.ext (of_decide_eq_true hi).symm
      rw [this, M.one]
      exact H.one_mem
    | cons x l ih =>
      intro hl
      obtain ⟨c, hc, h1, h2⟩ := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
      obtain ⟨_, _, hg, _, hx, _⟩ := M.facts.2.2 c hc
      obtain ⟨⟨d, hd, e⟩, hsub, hbit⟩ := hx x
      refine ⟨d, hd, fun y hy => ?_, fun i hi => ?_⟩
      · rcases List.mem_cons.mp hy with rfl | hy
        · rwa [e]
        · have := congrArg (fun m => Nat.testBit m y.val) hsub
          simp only [Nat.testBit_and, h1 y hy, Bool.true_and] at this
          rwa [e]
      · rw [e] at hi
        refine M.iter_sound H (x :: c.2) (fun g hg' => ?_) n 1 (fun j hj => ?_) i hi
        · rcases List.mem_cons.mp hg' with rfl | hg'
          · exact hl _ List.mem_cons_self
          · exact h2 g (hg g hg')
        · have h1' : 1 = 2 ^ 0 := rfl
          rw [h1', Nat.testBit_two_pow] at hj
          have : j = ⟨0, M.hn⟩ := Fin.ext (of_decide_eq_true hj).symm
          rw [this, M.one]
          exact H.one_mem
  obtain ⟨c, hc, h1, h2⟩ := key ((List.finRange n).filter fun i => decide (M.f i ∈ H))
    (fun x hx => by simpa using (List.mem_filter.mp hx).2)
  obtain ⟨k, hk⟩ := List.mem_iff_get.mp hc
  refine ⟨k, ?_⟩
  ext g
  obtain ⟨i, rfl⟩ := M.bij.2 g
  rw [mem_E, bit, hk]
  exact ⟨h2 i, fun h => h1 i (List.mem_filter.mpr ⟨List.mem_finRange i, by simpa using h⟩)⟩

theorem E_inj : Function.Injective M.E := by
  intro a b h
  have hm : (M.L.get a).1 = (M.L.get b).1 := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < n
    · have : M.bit a ⟨i, hi⟩ = M.bit b ⟨i, hi⟩ := by
        rw [Bool.eq_iff_iff, ← mem_E, ← mem_E, h]
      exact this
    · have small : ∀ k : Fin M.len, (M.L.get k).1.testBit i = false := fun k =>
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (M.facts.2.2 _ (List.get_mem _ k)).2.1
          (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [small, small]
  have nd := M.facts.2.1
  have := nd.injective_get (a₁ := ⟨a.val, by simp⟩) (a₂ := ⟨b.val, by simp⟩) (by simpa using hm)
  exact Fin.ext (by simpa using congrArg Fin.val this)

noncomputable def equiv : Fin M.len ≃ Subgroup G :=
  Equiv.ofBijective M.E ⟨M.E_inj, M.exists_eq⟩

theorem card_subgroups : Nat.card (Subgroup G) = M.len := by
  rw [← Nat.card_congr M.equiv, Nat.card_fin]

theorem card_E (k : Fin M.len) :
    Nat.card (M.E k) = (Finset.univ.filter fun i => M.bit k i = true).card := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine (Nat.card_congr (Equiv.ofBijective
    (fun i : {i // M.bit k i = true} => (⟨M.f i.1, (M.mem_E k i.1).2 i.2⟩ : M.E k)) ⟨?_, ?_⟩)).symm
  · intro a b h
    exact Subtype.ext (M.bij.1 (congrArg Subtype.val h))
  · rintro ⟨g, hg⟩
    obtain ⟨i, rfl⟩ := M.bij.2 g
    exact ⟨⟨i, (M.mem_E k i).1 hg⟩, rfl⟩

theorem le_iff (a b : Fin M.len) : M.E a ≤ M.E b ↔ ∀ i, M.bit a i = true → M.bit b i = true := by
  constructor
  · exact fun h i hi => (M.mem_E b i).1 (h ((M.mem_E a i).2 hi))
  · intro h g hg
    obtain ⟨i, rfl⟩ := M.bij.2 g
    exact (M.mem_E b i).2 (h i ((M.mem_E a i).1 hg))

/-- The index of `g i g⁻¹`, given a table `iv` of inverses. -/
abbrev cj (iv : Fin n → Fin n) (g i : Fin n) : Fin n := mu n T (mu n T g i) (iv g)

variable (iv : Fin n → Fin n) (hiv : ∀ g, mu n T g (iv g) = ⟨0, M.hn⟩)
include hiv

theorem f_cj (g i : Fin n) : M.f (cj (T := T) iv g i) = M.f g * M.f i * (M.f g)⁻¹ := by
  have h := M.mul g (iv g)
  rw [hiv, M.one] at h
  rw [cj, M.mul, M.mul, inv_eq_of_mul_eq_one_right h.symm]

theorem normal_iff (k : Fin M.len) :
    (M.E k).Normal ↔ ∀ g i, M.bit k i = true → M.bit k (cj (T := T) iv g i) = true := by
  constructor
  · intro h g i hi
    rw [← mem_E, M.f_cj iv hiv]
    exact h.conj_mem _ ((M.mem_E k i).2 hi) _
  · intro h
    refine ⟨fun x hx y => ?_⟩
    obtain ⟨i, rfl⟩ := M.bij.2 x
    obtain ⟨g, rfl⟩ := M.bij.2 y
    rw [← M.f_cj iv hiv, mem_E]
    exact h g i ((M.mem_E k i).1 hx)

theorem conj_iff (a b : Fin M.len) (g : Fin n) :
    M.E b = (M.E a).map (MulAut.conj (M.f g)).toMonoidHom ↔
      ∀ i, M.bit a i = true ↔ M.bit b (cj (T := T) iv g i) = true := by
  have key : ∀ i, M.f (cj (T := T) iv g i) ∈ (M.E a).map (MulAut.conj (M.f g)).toMonoidHom ↔
      M.bit a i = true := by
    intro i
    rw [M.f_cj iv hiv, ← mem_E]
    exact Subgroup.mem_map_iff_mem (MulAut.conj (M.f g)).injective (x := M.f i)
  constructor
  · intro h i
    rw [← mem_E M b, h, key]
  · intro h
    have le : (M.E a).map (MulAut.conj (M.f g)).toMonoidHom ≤ M.E b := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨i, rfl⟩ := M.bij.2 x
      have := (h i).1 ((M.mem_E a i).1 hx)
      rw [← mem_E, M.f_cj iv hiv] at this
      exact this
    refine le_antisymm (fun y hy => ?_) le
    obtain ⟨x, rfl⟩ := (MulAut.conj (M.f g)).surjective y
    obtain ⟨i, rfl⟩ := M.bij.2 x
    have : M.bit b (cj (T := T) iv g i) = true := by
      rw [← mem_E, M.f_cj iv hiv]; exact hy
    exact Subgroup.mem_map_of_mem _ ((M.mem_E a i).2 ((h i).2 this))

end Model

end Model
/-! ## The groups -/

/-- The Heisenberg group over the field with three elements. -/
structure Heis where
  a : ZMod 3
  b : ZMod 3
  c : ZMod 3
  deriving DecidableEq, Fintype

instance : Group Heis where
  mul x y := ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩
  one := ⟨0, 0, 0⟩
  inv x := ⟨-x.a, -x.b, -x.c + x.a * x.b⟩
  mul_assoc := by decide +kernel
  one_mul := by decide +kernel
  mul_one := by decide +kernel
  inv_mul_cancel := by decide +kernel

def d4T : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 5, 6, 7], [1, 2, 3, 0, 7, 4, 5, 6], [2, 3, 0, 1, 6, 7, 4, 5], [3, 0, 1, 2, 5, 6, 7, 4], [4, 5, 6, 7, 0, 1, 2, 3], [5, 6, 7, 4, 3, 0, 1, 2], [6, 7, 4, 5, 2, 3, 0, 1], [7, 4, 5, 6, 1, 2, 3, 0]]

def d4L : List (ℕ × List (Fin 8)) :=
  [(1, []),
   (5, [2]),
   (17, [4]),
   (33, [5]),
   (65, [6]),
   (129, [7]),
   (15, [1]),
   (85, [4, 2]),
   (165, [5, 2]),
   (255, [4, 1])]

def d4iv : Fin 8 → Fin 8 := ![0, 3, 2, 1, 4, 5, 6, 7]

def q8T : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 5, 6, 7], [1, 2, 3, 0, 7, 4, 5, 6], [2, 3, 0, 1, 6, 7, 4, 5], [3, 0, 1, 2, 5, 6, 7, 4], [4, 5, 6, 7, 2, 3, 0, 1], [5, 6, 7, 4, 1, 2, 3, 0], [6, 7, 4, 5, 0, 1, 2, 3], [7, 4, 5, 6, 3, 0, 1, 2]]

def q8L : List (ℕ × List (Fin 8)) :=
  [(1, []),
   (5, [2]),
   (15, [1]),
   (85, [4]),
   (165, [5]),
   (255, [4, 1])]

def q8iv : Fin 8 → Fin 8 := ![0, 3, 2, 1, 6, 7, 4, 5]

def d9T : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [1, 2, 3, 4, 5, 6, 7, 8, 0, 17, 9, 10, 11, 12, 13, 14, 15, 16], [2, 3, 4, 5, 6, 7, 8, 0, 1, 16, 17, 9, 10, 11, 12, 13, 14, 15], [3, 4, 5, 6, 7, 8, 0, 1, 2, 15, 16, 17, 9, 10, 11, 12, 13, 14], [4, 5, 6, 7, 8, 0, 1, 2, 3, 14, 15, 16, 17, 9, 10, 11, 12, 13], [5, 6, 7, 8, 0, 1, 2, 3, 4, 13, 14, 15, 16, 17, 9, 10, 11, 12], [6, 7, 8, 0, 1, 2, 3, 4, 5, 12, 13, 14, 15, 16, 17, 9, 10, 11], [7, 8, 0, 1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16, 17, 9, 10], [8, 0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 9], [9, 10, 11, 12, 13, 14, 15, 16, 17, 0, 1, 2, 3, 4, 5, 6, 7, 8], [10, 11, 12, 13, 14, 15, 16, 17, 9, 8, 0, 1, 2, 3, 4, 5, 6, 7], [11, 12, 13, 14, 15, 16, 17, 9, 10, 7, 8, 0, 1, 2, 3, 4, 5, 6], [12, 13, 14, 15, 16, 17, 9, 10, 11, 6, 7, 8, 0, 1, 2, 3, 4, 5], [13, 14, 15, 16, 17, 9, 10, 11, 12, 5, 6, 7, 8, 0, 1, 2, 3, 4], [14, 15, 16, 17, 9, 10, 11, 12, 13, 4, 5, 6, 7, 8, 0, 1, 2, 3], [15, 16, 17, 9, 10, 11, 12, 13, 14, 3, 4, 5, 6, 7, 8, 0, 1, 2], [16, 17, 9, 10, 11, 12, 13, 14, 15, 2, 3, 4, 5, 6, 7, 8, 0, 1], [17, 9, 10, 11, 12, 13, 14, 15, 16, 1, 2, 3, 4, 5, 6, 7, 8, 0]]

def d9L : List (ℕ × List (Fin 18)) :=
  [(1, []),
   (513, [9]),
   (1025, [10]),
   (2049, [11]),
   (4097, [12]),
   (8193, [13]),
   (16385, [14]),
   (32769, [15]),
   (65537, [16]),
   (131073, [17]),
   (73, [3]),
   (37449, [9, 3]),
   (74825, [10, 3]),
   (149577, [11, 3]),
   (511, [1]),
   (262143, [9, 1])]

def d9iv : Fin 18 → Fin 18 := ![0, 8, 7, 6, 5, 4, 3, 2, 1, 9, 10, 11, 12, 13, 14, 15, 16, 17]

def v4T : List (List ℕ) :=
  [[0, 1, 2, 3], [1, 0, 3, 2], [2, 3, 0, 1], [3, 2, 1, 0]]

def v4L : List (ℕ × List (Fin 4)) :=
  [(1, []),
   (3, [1]),
   (5, [2]),
   (9, [3]),
   (15, [2, 1])]

def v4iv : Fin 4 → Fin 4 := ![0, 1, 2, 3]

def c33T : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 5, 6, 7, 8], [1, 2, 0, 4, 5, 3, 7, 8, 6], [2, 0, 1, 5, 3, 4, 8, 6, 7], [3, 4, 5, 6, 7, 8, 0, 1, 2], [4, 5, 3, 7, 8, 6, 1, 2, 0], [5, 3, 4, 8, 6, 7, 2, 0, 1], [6, 7, 8, 0, 1, 2, 3, 4, 5], [7, 8, 6, 1, 2, 0, 4, 5, 3], [8, 6, 7, 2, 0, 1, 5, 3, 4]]

def c33L : List (ℕ × List (Fin 9)) :=
  [(1, []),
   (7, [1]),
   (73, [3]),
   (161, [5]),
   (273, [4]),
   (511, [3, 1])]

def c33iv : Fin 9 → Fin 9 := ![0, 2, 1, 6, 8, 7, 3, 5, 4]

def heT : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9, 13, 14, 12, 16, 17, 15, 19, 20, 18, 22, 23, 21, 25, 26, 24], [2, 0, 1, 5, 3, 4, 8, 6, 7, 11, 9, 10, 14, 12, 13, 17, 15, 16, 20, 18, 19, 23, 21, 22, 26, 24, 25], [3, 4, 5, 6, 7, 8, 0, 1, 2, 12, 13, 14, 15, 16, 17, 9, 10, 11, 21, 22, 23, 24, 25, 26, 18, 19, 20], [4, 5, 3, 7, 8, 6, 1, 2, 0, 13, 14, 12, 16, 17, 15, 10, 11, 9, 22, 23, 21, 25, 26, 24, 19, 20, 18], [5, 3, 4, 8, 6, 7, 2, 0, 1, 14, 12, 13, 17, 15, 16, 11, 9, 10, 23, 21, 22, 26, 24, 25, 20, 18, 19], [6, 7, 8, 0, 1, 2, 3, 4, 5, 15, 16, 17, 9, 10, 11, 12, 13, 14, 24, 25, 26, 18, 19, 20, 21, 22, 23], [7, 8, 6, 1, 2, 0, 4, 5, 3, 16, 17, 15, 10, 11, 9, 13, 14, 12, 25, 26, 24, 19, 20, 18, 22, 23, 21], [8, 6, 7, 2, 0, 1, 5, 3, 4, 17, 15, 16, 11, 9, 10, 14, 12, 13, 26, 24, 25, 20, 18, 19, 23, 21, 22], [9, 10, 11, 13, 14, 12, 17, 15, 16, 18, 19, 20, 22, 23, 21, 26, 24, 25, 0, 1, 2, 4, 5, 3, 8, 6, 7], [10, 11, 9, 14, 12, 13, 15, 16, 17, 19, 20, 18, 23, 21, 22, 24, 25, 26, 1, 2, 0, 5, 3, 4, 6, 7, 8], [11, 9, 10, 12, 13, 14, 16, 17, 15, 20, 18, 19, 21, 22, 23, 25, 26, 24, 2, 0, 1, 3, 4, 5, 7, 8, 6], [12, 13, 14, 16, 17, 15, 11, 9, 10, 21, 22, 23, 25, 26, 24, 20, 18, 19, 3, 4, 5, 7, 8, 6, 2, 0, 1], [13, 14, 12, 17, 15, 16, 9, 10, 11, 22, 23, 21, 26, 24, 25, 18, 19, 20, 4, 5, 3, 8, 6, 7, 0, 1, 2], [14, 12, 13, 15, 16, 17, 10, 11, 9, 23, 21, 22, 24, 25, 26, 19, 20, 18, 5, 3, 4, 6, 7, 8, 1, 2, 0], [15, 16, 17, 10, 11, 9, 14, 12, 13, 24, 25, 26, 19, 20, 18, 23, 21, 22, 6, 7, 8, 1, 2, 0, 5, 3, 4], [16, 17, 15, 11, 9, 10, 12, 13, 14, 25, 26, 24, 20, 18, 19, 21, 22, 23, 7, 8, 6, 2, 0, 1, 3, 4, 5], [17, 15, 16, 9, 10, 11, 13, 14, 12, 26, 24, 25, 18, 19, 20, 22, 23, 21, 8, 6, 7, 0, 1, 2, 4, 5, 3], [18, 19, 20, 23, 21, 22, 25, 26, 24, 0, 1, 2, 5, 3, 4, 7, 8, 6, 9, 10, 11, 14, 12, 13, 16, 17, 15], [19, 20, 18, 21, 22, 23, 26, 24, 25, 1, 2, 0, 3, 4, 5, 8, 6, 7, 10, 11, 9, 12, 13, 14, 17, 15, 16], [20, 18, 19, 22, 23, 21, 24, 25, 26, 2, 0, 1, 4, 5, 3, 6, 7, 8, 11, 9, 10, 13, 14, 12, 15, 16, 17], [21, 22, 23, 26, 24, 25, 19, 20, 18, 3, 4, 5, 8, 6, 7, 1, 2, 0, 12, 13, 14, 17, 15, 16, 10, 11, 9], [22, 23, 21, 24, 25, 26, 20, 18, 19, 4, 5, 3, 6, 7, 8, 2, 0, 1, 13, 14, 12, 15, 16, 17, 11, 9, 10], [23, 21, 22, 25, 26, 24, 18, 19, 20, 5, 3, 4, 7, 8, 6, 0, 1, 2, 14, 12, 13, 16, 17, 15, 9, 10, 11], [24, 25, 26, 20, 18, 19, 22, 23, 21, 6, 7, 8, 2, 0, 1, 4, 5, 3, 15, 16, 17, 11, 9, 10, 13, 14, 12], [25, 26, 24, 18, 19, 20, 23, 21, 22, 7, 8, 6, 0, 1, 2, 5, 3, 4, 16, 17, 15, 9, 10, 11, 14, 12, 13], [26, 24, 25, 19, 20, 18, 21, 22, 23, 8, 6, 7, 1, 2, 0, 3, 4, 5, 17, 15, 16, 10, 11, 9, 12, 13, 14]]

def heL : List (ℕ × List (Fin 27)) :=
  [(1, []),
   (7, [1]),
   (73, [3]),
   (161, [5]),
   (273, [4]),
   (262657, [9]),
   (526337, [11]),
   (1049601, [10]),
   (2228225, [17]),
   (4259841, [16]),
   (8421377, [15]),
   (16785409, [13]),
   (33558529, [12]),
   (67125249, [14]),
   (511, [3, 1]),
   (1838599, [9, 1]),
   (14909447, [15, 1]),
   (117469191, [12, 1]),
   (134217727, [9, 3])]

def heiv : Fin 27 → Fin 27 := ![0, 2, 1, 6, 8, 7, 3, 5, 4, 18, 20, 19, 25, 24, 26, 23, 22, 21, 9, 11, 10, 17, 16, 15, 13, 12, 14]

def sfT : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [1, 0, 4, 5, 2, 3, 7, 6, 10, 11, 8, 9, 18, 19, 20, 21, 22, 23, 12, 13, 14, 15, 16, 17], [2, 3, 0, 1, 5, 4, 12, 13, 14, 15, 16, 17, 6, 7, 8, 9, 10, 11, 19, 18, 22, 23, 20, 21], [3, 2, 5, 4, 0, 1, 13, 12, 16, 17, 14, 15, 19, 18, 22, 23, 20, 21, 6, 7, 8, 9, 10, 11], [4, 5, 1, 0, 3, 2, 18, 19, 20, 21, 22, 23, 7, 6, 10, 11, 8, 9, 13, 12, 16, 17, 14, 15], [5, 4, 3, 2, 1, 0, 19, 18, 22, 23, 20, 21, 13, 12, 16, 17, 14, 15, 7, 6, 10, 11, 8, 9], [6, 7, 8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 14, 15, 12, 13, 17, 16, 20, 21, 18, 19, 23, 22], [7, 6, 10, 11, 8, 9, 1, 0, 4, 5, 2, 3, 20, 21, 18, 19, 23, 22, 14, 15, 12, 13, 17, 16], [8, 9, 6, 7, 11, 10, 14, 15, 12, 13, 17, 16, 0, 1, 2, 3, 4, 5, 21, 20, 23, 22, 18, 19], [9, 8, 11, 10, 6, 7, 15, 14, 17, 16, 12, 13, 21, 20, 23, 22, 18, 19, 0, 1, 2, 3, 4, 5], [10, 11, 7, 6, 9, 8, 20, 21, 18, 19, 23, 22, 1, 0, 4, 5, 2, 3, 15, 14, 17, 16, 12, 13], [11, 10, 9, 8, 7, 6, 21, 20, 23, 22, 18, 19, 15, 14, 17, 16, 12, 13, 1, 0, 4, 5, 2, 3], [12, 13, 14, 15, 16, 17, 2, 3, 0, 1, 5, 4, 8, 9, 6, 7, 11, 10, 22, 23, 19, 18, 21, 20], [13, 12, 16, 17, 14, 15, 3, 2, 5, 4, 0, 1, 22, 23, 19, 18, 21, 20, 8, 9, 6, 7, 11, 10], [14, 15, 12, 13, 17, 16, 8, 9, 6, 7, 11, 10, 2, 3, 0, 1, 5, 4, 23, 22, 21, 20, 19, 18], [15, 14, 17, 16, 12, 13, 9, 8, 11, 10, 6, 7, 23, 22, 21, 20, 19, 18, 2, 3, 0, 1, 5, 4], [16, 17, 13, 12, 15, 14, 22, 23, 19, 18, 21, 20, 3, 2, 5, 4, 0, 1, 9, 8, 11, 10, 6, 7], [17, 16, 15, 14, 13, 12, 23, 22, 21, 20, 19, 18, 9, 8, 11, 10, 6, 7, 3, 2, 5, 4, 0, 1], [18, 19, 20, 21, 22, 23, 4, 5, 1, 0, 3, 2, 10, 11, 7, 6, 9, 8, 16, 17, 13, 12, 15, 14], [19, 18, 22, 23, 20, 21, 5, 4, 3, 2, 1, 0, 16, 17, 13, 12, 15, 14, 10, 11, 7, 6, 9, 8], [20, 21, 18, 19, 23, 22, 10, 11, 7, 6, 9, 8, 4, 5, 1, 0, 3, 2, 17, 16, 15, 14, 13, 12], [21, 20, 23, 22, 18, 19, 11, 10, 9, 8, 7, 6, 17, 16, 15, 14, 13, 12, 4, 5, 1, 0, 3, 2], [22, 23, 19, 18, 21, 20, 16, 17, 13, 12, 15, 14, 5, 4, 3, 2, 1, 0, 11, 10, 9, 8, 7, 6], [23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]]

def sfL : List (ℕ × List (Fin 24)) :=
  [(1, []),
   (3, [1]),
   (5, [2]),
   (33, [5]),
   (65, [6]),
   (129, [7]),
   (16385, [14]),
   (65537, [16]),
   (2097153, [21]),
   (8388609, [23]),
   (25, [3]),
   (4353, [8]),
   (526337, [11]),
   (1081345, [15]),
   (195, [6, 1]),
   (81953, [14, 5]),
   (328193, [9]),
   (4325505, [17]),
   (8397825, [10]),
   (8454273, [16, 7]),
   (10485765, [21, 2]),
   (63, [2, 1]),
   (20805, [6, 2]),
   (2623585, [6, 5]),
   (3194883, [14, 1]),
   (8733345, [7, 5]),
   (10560645, [7, 2]),
   (12779715, [16, 1]),
   (10066329, [7, 3]),
   (16777215, [8, 1])]

def sfiv : Fin 24 → Fin 24 := ![0, 1, 2, 4, 3, 5, 6, 7, 12, 18, 13, 19, 8, 10, 14, 20, 16, 22, 9, 11, 15, 21, 17, 23]

def s3T : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 5], [1, 0, 4, 5, 2, 3], [2, 3, 0, 1, 5, 4], [3, 2, 5, 4, 0, 1], [4, 5, 1, 0, 3, 2], [5, 4, 3, 2, 1, 0]]

def s3L : List (ℕ × List (Fin 6)) :=
  [(1, []),
   (3, [1]),
   (5, [2]),
   (33, [5]),
   (25, [3]),
   (63, [2, 1])]

def s3iv : Fin 6 → Fin 6 := ![0, 1, 2, 4, 3, 5]

@[reducible] def d4M : Model (DihedralGroup 4) 8 d4T where
  hn := by decide
  f := ![.r 0, .r 1, .r 2, .r 3, .sr 0, .sr 1, .sr 2, .sr 3]
  bij := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨by decide +kernel, by rw [Fintype.card_fin]; decide +kernel⟩
  one := by decide +kernel
  mul := by decide +kernel
  L := d4L
  ok := by decide +kernel

instance : NeZero d4M.len := ⟨by decide +kernel⟩

theorem d4iv_ok : ∀ g, mu 8 d4T g (d4iv g) = ⟨0, d4M.hn⟩ := by decide +kernel

@[reducible] def q8M : Model (QuaternionGroup 2) 8 q8T where
  hn := by decide
  f := ![.a 0, .a 1, .a 2, .a 3, .xa 0, .xa 1, .xa 2, .xa 3]
  bij := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨by decide +kernel, by rw [Fintype.card_fin]; decide +kernel⟩
  one := by decide +kernel
  mul := by decide +kernel
  L := q8L
  ok := by decide +kernel

instance : NeZero q8M.len := ⟨by decide +kernel⟩

theorem q8iv_ok : ∀ g, mu 8 q8T g (q8iv g) = ⟨0, q8M.hn⟩ := by decide +kernel

@[reducible] def d9M : Model (DihedralGroup 9) 18 d9T where
  hn := by decide
  f := ![.r 0, .r 1, .r 2, .r 3, .r 4, .r 5, .r 6, .r 7, .r 8, .sr 0, .sr 1, .sr 2, .sr 3, .sr 4, .sr 5, .sr 6, .sr 7, .sr 8]
  bij := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨by decide +kernel, by rw [Fintype.card_fin]; decide +kernel⟩
  one := by decide +kernel
  mul := by decide +kernel
  L := d9L
  ok := by decide +kernel

instance : NeZero d9M.len := ⟨by decide +kernel⟩

theorem d9iv_ok : ∀ g, mu 18 d9T g (d9iv g) = ⟨0, d9M.hn⟩ := by decide +kernel

@[reducible] def v4M : Model (Multiplicative (ZMod 2 × ZMod 2)) 4 v4T where
  hn := by decide
  f := ![Multiplicative.ofAdd (0, 0), Multiplicative.ofAdd (0, 1), Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (1, 1)]
  bij := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨by decide +kernel, by rw [Fintype.card_fin]; decide +kernel⟩
  one := by decide +kernel
  mul := by decide +kernel
  L := v4L
  ok := by decide +kernel

instance : NeZero v4M.len := ⟨by decide +kernel⟩

theorem v4iv_ok : ∀ g, mu 4 v4T g (v4iv g) = ⟨0, v4M.hn⟩ := by decide +kernel

@[reducible] def c33M : Model (Multiplicative (ZMod 3 × ZMod 3)) 9 c33T where
  hn := by decide
  f := ![Multiplicative.ofAdd (0, 0), Multiplicative.ofAdd (0, 1), Multiplicative.ofAdd (0, 2), Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (1, 1), Multiplicative.ofAdd (1, 2), Multiplicative.ofAdd (2, 0), Multiplicative.ofAdd (2, 1), Multiplicative.ofAdd (2, 2)]
  bij := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨by decide +kernel, by rw [Fintype.card_fin]; decide +kernel⟩
  one := by decide +kernel
  mul := by decide +kernel
  L := c33L
  ok := by decide +kernel

instance : NeZero c33M.len := ⟨by decide +kernel⟩

theorem c33iv_ok : ∀ g, mu 9 c33T g (c33iv g) = ⟨0, c33M.hn⟩ := by decide +kernel

@[reducible] def heM : Model (Heis) 27 heT where
  hn := by decide
  f := ![⟨0, 0, 0⟩, ⟨0, 0, 1⟩, ⟨0, 0, 2⟩, ⟨0, 1, 0⟩, ⟨0, 1, 1⟩, ⟨0, 1, 2⟩, ⟨0, 2, 0⟩, ⟨0, 2, 1⟩, ⟨0, 2, 2⟩, ⟨1, 0, 0⟩, ⟨1, 0, 1⟩, ⟨1, 0, 2⟩, ⟨1, 1, 0⟩, ⟨1, 1, 1⟩, ⟨1, 1, 2⟩, ⟨1, 2, 0⟩, ⟨1, 2, 1⟩, ⟨1, 2, 2⟩, ⟨2, 0, 0⟩, ⟨2, 0, 1⟩, ⟨2, 0, 2⟩, ⟨2, 1, 0⟩, ⟨2, 1, 1⟩, ⟨2, 1, 2⟩, ⟨2, 2, 0⟩, ⟨2, 2, 1⟩, ⟨2, 2, 2⟩]
  bij := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨by decide +kernel, by rw [Fintype.card_fin]; decide +kernel⟩
  one := by decide +kernel
  mul := by decide +kernel
  L := heL
  ok := by decide +kernel

instance : NeZero heM.len := ⟨by decide +kernel⟩

theorem heiv_ok : ∀ g, mu 27 heT g (heiv g) = ⟨0, heM.hn⟩ := by decide +kernel

@[reducible] def s3M : Model (Equiv.Perm (Fin 3)) 6 s3T where
  hn := by decide
  f := ![1, Equiv.swap 1 2, Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 0 2, Equiv.swap 0 2]
  bij := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨by decide +kernel, by rw [Fintype.card_fin]; decide +kernel⟩
  one := by decide +kernel
  mul := by decide +kernel
  L := s3L
  ok := by decide +kernel

instance : NeZero s3M.len := ⟨by decide +kernel⟩

theorem s3iv_ok : ∀ g, mu 6 s3T g (s3iv g) = ⟨0, s3M.hn⟩ := by decide +kernel

@[reducible] def sfM : Model (Equiv.Perm (Fin 4)) 24 sfT where
  hn := by decide
  f := ![1, Equiv.swap 2 3, Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 1 2 * Equiv.swap 1 3, Equiv.swap 1 3, Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 1 3, Equiv.swap 0 1 * Equiv.swap 1 3, Equiv.swap 0 1 * Equiv.swap 0 2, Equiv.swap 0 1 * Equiv.swap 0 2 * Equiv.swap 2 3, Equiv.swap 0 2, Equiv.swap 0 2 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.swap 0 1 * Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.swap 0 1 * Equiv.swap 0 2 * Equiv.swap 0 3, Equiv.swap 0 1 * Equiv.swap 0 3, Equiv.swap 0 2 * Equiv.swap 0 3, Equiv.swap 0 3, Equiv.swap 0 1 * Equiv.swap 0 3 * Equiv.swap 1 2, Equiv.swap 0 3 * Equiv.swap 1 2]
  bij := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨by decide +kernel, by rw [Fintype.card_fin]; decide +kernel⟩
  one := by decide +kernel
  mul := by decide +kernel
  L := sfL
  ok := by decide +kernel

instance : NeZero sfM.len := ⟨by decide +kernel⟩

theorem sfiv_ok : ∀ g, mu 24 sfT g (sfiv g) = ⟨0, sfM.hn⟩ := by decide +kernel

/-! ## Shared small facts -/

theorem zpowers_two {G : Type*} [Group G] {x : G} (h : x * x = 1) :
    (zpowers x : Set G) = {1, x} := by
  ext y
  simp only [SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨k, rfl⟩
    have h2 : x ^ (2 : ℤ) = 1 := by rw [zpow_two, h]
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left
      show x ^ (m + m) = 1
      rw [← two_mul, zpow_mul, h2, one_zpow]
    · right
      show x ^ (2 * m + 1) = x
      rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact mem_zpowers _

/-! ## Exercise 10 -/

/-- A finite group of order less than `8` all of whose subgroups are normal is abelian. -/
theorem comm_of_card_lt_eight (G : Type u) [Group G] [Finite G] (h8 : Nat.card G < 8)
    (hN : ∀ H : Subgroup G, H.Normal) (a b : G) : a * b = b * a := by
  have hpos : 0 < Nat.card G := Nat.card_pos
  have cyc : IsCyclic G → a * b = b * a := fun h => by
    letI := IsCyclic.commGroup (α := G)
    exact mul_comm a b
  have prime : ∀ p, p.Prime → Nat.card G = p → a * b = b * a := fun p hp h => by
    haveI := Fact.mk hp
    exact cyc (isCyclic_of_prime_card h)
  have : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 ∨ Nat.card G = 4 ∨
      Nat.card G = 5 ∨ Nat.card G = 6 ∨ Nat.card G = 7 := by omega
  rcases this with h | h | h | h | h | h | h
  · have := (Nat.card_eq_one_iff_unique.mp h).1
    exact Subsingleton.elim _ _
  · exact prime 2 Nat.prime_two h
  · exact prime 3 Nat.prime_three h
  · haveI := Fact.mk Nat.prime_two
    haveI := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (G := G) (by rw [h]; norm_num)
    exact mul_comm' a b
  · exact prime 5 Nat.prime_five h
  · haveI := Fact.mk Nat.prime_two
    haveI := Fact.mk Nat.prime_three
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (by rw [h]; norm_num)
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := G) 3 (by rw [h]; norm_num)
    have dis : Disjoint (zpowers x) (zpowers y) := by
      rw [disjoint_iff]
      refine (eq_bot_iff_forall _).2 fun z hz => ?_
      have a := orderOf_dvd_of_mem_zpowers hz.1
      have b := orderOf_dvd_of_mem_zpowers hz.2
      rw [hx] at a
      rw [hy] at b
      exact orderOf_eq_one_iff.1 (Nat.dvd_one.1 (by simpa using Nat.dvd_gcd a b))
    have com : Commute x y := Subgroup.commute_of_normal_of_disjoint _ _ (hN _) (hN _) dis x y
      (mem_zpowers _) (mem_zpowers _)
    have : orderOf (x * y) = Nat.card G := by
      rw [com.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hx, hy]; decide), hx, hy, h]
    exact cyc (isCyclic_of_orderOf_eq_card _ this)
  · haveI := Fact.mk (show Nat.Prime 7 by norm_num)
    exact cyc (isCyclic_of_prime_card h)

/-- x.grp.order.subgroup-lattice.10.solution -/
theorem examples :
    -- (a) `Q₈`
    (Nat.card (QuaternionGroup 2) = 8 ∧ (∀ H : Subgroup (QuaternionGroup 2), H.Normal) ∧
      ¬ (∀ a b : QuaternionGroup 2, a * b = b * a)) ∧
    -- (a) no smaller group
    (∀ (G : Type u) [Group G] [Finite G], Nat.card G < 8 → (∀ H : Subgroup G, H.Normal) →
      ∀ a b : G, a * b = b * a) ∧
    -- (b) `S₄`
    (¬ IsCyclic (Equiv.Perm (Fin 4)) ∧ (∀ σ : Equiv.Perm (Fin 4), orderOf σ ≠ 24) ∧
      ∃ V : Subgroup (Equiv.Perm (Fin 4)),
        Nat.card V = 4 ∧ ⊥ < V ∧ V < alternatingGroup (Fin 4) ∧ alternatingGroup (Fin 4) < ⊤ ∧
        (∀ N : Subgroup (Equiv.Perm (Fin 4)),
          N.Normal ↔ N = ⊥ ∨ N = V ∨ N = alternatingGroup (Fin 4) ∨ N = ⊤)) ∧
    -- (b) the smaller example `D₉`
    (Nat.card (DihedralGroup 9) = 18 ∧ ¬ IsCyclic (DihedralGroup 9) ∧
      (∀ N : Subgroup (DihedralGroup 9), N.Normal ↔
        N = ⊥ ∨ N = zpowers (.r 3) ∨ N = zpowers (.r 1) ∨ N = ⊤) ∧
      ⊥ < zpowers (DihedralGroup.r 3 : DihedralGroup 9) ∧
      zpowers (DihedralGroup.r 3 : DihedralGroup 9) < zpowers (.r 1) ∧
      zpowers (DihedralGroup.r 1 : DihedralGroup 9) < ⊤) ∧
    -- (c)
    (∃ (N H K : Subgroup (Multiplicative (ZMod 2 × ZMod 2))), N.Normal ∧ H ≠ K ∧
      N = zpowers (Multiplicative.ofAdd (1, 1)) ∧ H = zpowers (Multiplicative.ofAdd (1, 0)) ∧
      K = zpowers (Multiplicative.ofAdd (0, 1)) ∧ H ⊓ N = ⊥ ∧ K ⊓ N = ⊥ ∧
      (H : Set (Multiplicative (ZMod 2 × ZMod 2))) * (N : Set (Multiplicative (ZMod 2 × ZMod 2))) = Set.univ ∧
      (K : Set (Multiplicative (ZMod 2 × ZMod 2))) * (N : Set (Multiplicative (ZMod 2 × ZMod 2))) = Set.univ) := by
  refine ⟨⟨?_, ?_, ?_⟩, fun G _ _ => comm_of_card_lt_eight G, ?_, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  · intro H
    have key : ∀ g h : QuaternionGroup 2, g * h * g⁻¹ = h ∨ g * h * g⁻¹ = h⁻¹ := by
      decide +kernel
    refine ⟨fun h hh g => ?_⟩
    rcases key g h with e | e
    · rwa [e]
    · rw [e]; exact inv_mem hh
  · decide +kernel
  · have nc : ¬ IsCyclic (Equiv.Perm (Fin 4)) := fun h => by
      letI := IsCyclic.commGroup (α := Equiv.Perm (Fin 4))
      have : ¬ ∀ a b : Equiv.Perm (Fin 4), a * b = b * a := by decide +kernel
      exact this mul_comm
    refine ⟨nc, fun σ h => ?_, ?_⟩
    · have h12 : ∀ τ : Equiv.Perm (Fin 4), τ ^ 12 = 1 := by decide +kernel
      have := orderOf_dvd_of_pow_eq_one (h12 σ)
      rw [h] at this
      omega
    · have hA : sfM.E 28 = alternatingGroup (Fin 4) := by
        ext g
        obtain ⟨i, rfl⟩ := sfM.bij.2 g
        rw [sfM.mem_E, Equiv.Perm.mem_alternatingGroup]
        revert i
        decide +kernel
      have h0 : sfM.E 0 = ⊥ := by
        refine (eq_bot_iff_forall _).2 fun g hg => ?_
        obtain ⟨i, rfl⟩ := sfM.bij.2 g
        rw [sfM.mem_E] at hg
        have : ∀ i, sfM.bit 0 i = true → sfM.f i = 1 := by decide +kernel
        exact this i hg
      have h29 : sfM.E 29 = ⊤ := by
        refine (eq_top_iff' _).2 fun g => ?_
        obtain ⟨i, rfl⟩ := sfM.bij.2 g
        rw [sfM.mem_E]
        revert i
        decide +kernel
      have lt : ∀ a b : Fin sfM.len, (∀ i, sfM.bit a i = true → sfM.bit b i = true) →
          ¬ (∀ i, sfM.bit b i = true → sfM.bit a i = true) → sfM.E a < sfM.E b :=
        fun a b h h' => lt_of_le_not_ge ((sfM.le_iff a b).2 h) (fun c => h' ((sfM.le_iff b a).1 c))
      refine ⟨sfM.E 19, ?_, ?_, ?_, ?_, ?_⟩
      · rw [sfM.card_E]; decide +kernel
      · rw [← h0]; exact lt 0 19 (by decide +kernel) (by decide +kernel)
      · rw [← hA]; exact lt 19 28 (by decide +kernel) (by decide +kernel)
      · rw [← hA, ← h29]; exact lt 28 29 (by decide +kernel) (by decide +kernel)
      · intro N
        obtain ⟨k, rfl⟩ := sfM.exists_eq N
        rw [← h0, ← hA, ← h29, sfM.normal_iff _ sfiv_ok]
        simp only [sfM.E_inj.eq_iff]
        revert k
        decide +kernel
  · have h0 : d9M.E 0 = ⊥ := by
      refine (eq_bot_iff_forall _).2 fun g hg => ?_
      obtain ⟨i, rfl⟩ := d9M.bij.2 g
      rw [d9M.mem_E] at hg
      have : ∀ i, d9M.bit 0 i = true → d9M.f i = 1 := by decide +kernel
      exact this i hg
    have h15 : d9M.E 15 = ⊤ := by
      refine (eq_top_iff' _).2 fun g => ?_
      obtain ⟨i, rfl⟩ := d9M.bij.2 g
      rw [d9M.mem_E]
      revert i
      decide +kernel
    have zp : ∀ (k : Fin d9M.len) (x : DihedralGroup 9), (∃ i, d9M.f i = x ∧ d9M.bit k i = true) →
        (∀ i, d9M.bit k i = true → ∃ m : Fin 9, d9M.f i = x ^ m.val) → zpowers x = d9M.E k := by
      intro k x hx h
      refine le_antisymm (zpowers_le.2 hx) fun g hg => ?_
      obtain ⟨i, rfl⟩ := d9M.bij.2 g
      obtain ⟨m, hm⟩ := h i ((d9M.mem_E k i).1 hg)
      rw [hm]
      exact pow_mem (mem_zpowers _) _
    obtain ⟨a, ha⟩ : ∃ a : Fin d9M.len, zpowers (DihedralGroup.r 3 : DihedralGroup 9) = d9M.E a :=
      (d9M.exists_eq _).imp fun _ h => h.symm
    obtain ⟨b, hb⟩ : ∃ b : Fin d9M.len, zpowers (DihedralGroup.r 1 : DihedralGroup 9) = d9M.E b :=
      (d9M.exists_eq _).imp fun _ h => h.symm
    have h3 : zpowers (DihedralGroup.r 3 : DihedralGroup 9) = d9M.E 10 :=
      zp 10 (.r 3) (by decide +kernel) (by decide +kernel)
    have h9 : zpowers (DihedralGroup.r 1 : DihedralGroup 9) = d9M.E 14 :=
      zp 14 (.r 1) (by decide +kernel) (by decide +kernel)
    have lt : ∀ a b : Fin d9M.len, (∀ i, d9M.bit a i = true → d9M.bit b i = true) →
        ¬ (∀ i, d9M.bit b i = true → d9M.bit a i = true) → d9M.E a < d9M.E b :=
      fun a b h h' => lt_of_le_not_ge ((d9M.le_iff a b).2 h) (fun c => h' ((d9M.le_iff b a).1 c))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Nat.card_eq_fintype_card, DihedralGroup.card]
    · intro h
      letI := IsCyclic.commGroup (α := DihedralGroup 9)
      have : ¬ ∀ a b : DihedralGroup 9, a * b = b * a := by decide +kernel
      exact this mul_comm
    · intro N
      obtain ⟨k, rfl⟩ := d9M.exists_eq N
      rw [h3, h9, ← h0, ← h15, d9M.normal_iff _ d9iv_ok]
      simp only [d9M.E_inj.eq_iff]
      revert k
      decide +kernel
    · rw [h3, ← h0]; exact lt 0 10 (by decide +kernel) (by decide +kernel)
    · rw [h3, h9]; exact lt 10 14 (by decide +kernel) (by decide +kernel)
    · rw [h9, ← h15]; exact lt 14 15 (by decide +kernel) (by decide +kernel)
  · have two : ∀ x : Multiplicative (ZMod 2 × ZMod 2), x * x = 1 := by decide +kernel
    have mem : ∀ x y : Multiplicative (ZMod 2 × ZMod 2), y ∈ zpowers x ↔ y = 1 ∨ y = x := by
      intro x y
      rw [← SetLike.mem_coe, zpowers_two (two x)]
      simp
    refine ⟨_, _, _, inferInstance, ?_, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · intro h
      have : (Multiplicative.ofAdd (1, 0) : Multiplicative (ZMod 2 × ZMod 2)) ∈
          zpowers (Multiplicative.ofAdd (0, 1)) := h ▸ mem_zpowers _
      rw [mem] at this
      revert this
      decide +kernel
    · refine (eq_bot_iff_forall _).2 fun x hx => ?_
      rw [mem_inf, mem, mem] at hx
      revert x
      decide +kernel
    · refine (eq_bot_iff_forall _).2 fun x hx => ?_
      rw [mem_inf, mem, mem] at hx
      revert x
      decide +kernel
    · rw [zpowers_two (two _), zpowers_two (two _)]
      refine Set.eq_univ_of_forall fun x => ?_
      simp only [Set.mem_mul, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
        exists_eq_left]
      revert x
      decide +kernel
    · rw [zpowers_two (two _), zpowers_two (two _)]
      refine Set.eq_univ_of_forall fun x => ?_
      simp only [Set.mem_mul, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
        exists_eq_left]
      revert x
      decide +kernel

/-! ## Exercise 11 -/

/-- x.grp.order.subgroup-lattice.11.solution -/
theorem wrong_step :
    -- the set products of step 4 in `S₃`
    ((zpowers (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) : Set (Equiv.Perm (Fin 3))) * (zpowers (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) : Set (Equiv.Perm (Fin 3))) =
        {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 0 1 * Equiv.swap 0 2} ∧
      (zpowers (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) : Set (Equiv.Perm (Fin 3))) * (zpowers (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) : Set (Equiv.Perm (Fin 3))) =
        {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 0 2 * Equiv.swap 0 1} ∧
      -- `(1 3 2)` and `(1 2 3)`
      (Equiv.swap 0 1 * Equiv.swap 0 2 : Equiv.Perm (Fin 3)) = c[0, 2, 1] ∧
      (Equiv.swap 0 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) = c[0, 1, 2] ∧
      (zpowers (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) : Set (Equiv.Perm (Fin 3))) * (zpowers (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) : Set (Equiv.Perm (Fin 3))) ≠
        (zpowers (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) : Set (Equiv.Perm (Fin 3))) * (zpowers (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) : Set (Equiv.Perm (Fin 3)))) ∧
    -- the claim is false
    ((¬ ∃ U : Subgroup (Equiv.Perm (Fin 3)), (U : Set (Equiv.Perm (Fin 3))) =
        (zpowers (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) : Set (Equiv.Perm (Fin 3))) * (zpowers (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) : Set (Equiv.Perm (Fin 3)))) ∧
      ((zpowers (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) ⊔ zpowers (Equiv.swap 0 2) : Subgroup (Equiv.Perm (Fin 3))) :
          Set (Equiv.Perm (Fin 3))) ≠
        (zpowers (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) : Set (Equiv.Perm (Fin 3))) * (zpowers (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) : Set (Equiv.Perm (Fin 3)))) ∧
    -- with `HK = KH` as a hypothesis the argument works
    (∀ (G : Type u) [Group G] (H K : Subgroup G), (H : Set G) * K = (K : Set G) * H →
      ((H ⊔ K : Subgroup G) : Set G) = (H : Set G) * K) := by
  have two : ∀ i j : Fin 3, Equiv.swap i j * Equiv.swap i j = 1 := fun i j => Equiv.swap_mul_self i j
  have prod : ∀ a b : Equiv.Perm (Fin 3), a * a = 1 → b * b = 1 →
      (zpowers a : Set (Equiv.Perm (Fin 3))) * zpowers b = {1, a, b, a * b} := by
    intro a b ha hb
    rw [zpowers_two ha, zpowers_two hb]
    ext x
    simp only [Set.mem_mul, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
      exists_eq_left, one_mul, mul_one]
    constructor
    · rintro ((h | h) | (h | h)) <;> simp [← h]
    · rintro (rfl | rfl | rfl | rfl) <;> simp
  have p1 := prod _ _ (two 0 1) (two 0 2)
  have p2 : (zpowers (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) : Set (Equiv.Perm (Fin 3))) * (zpowers (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) : Set (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 0 2 * Equiv.swap 0 1} := by
    rw [prod _ _ (two 0 2) (two 0 1), Set.insert_comm (Equiv.swap (0 : Fin 3) 2)]
  have notclosed : ¬ ∃ U : Subgroup (Equiv.Perm (Fin 3)), (U : Set (Equiv.Perm (Fin 3))) =
      (zpowers (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) : Set (Equiv.Perm (Fin 3))) * (zpowers (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) : Set (Equiv.Perm (Fin 3))) := by
    rintro ⟨U, hU⟩
    rw [p1] at hU
    have a : (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) ∈ (U : Set (Equiv.Perm (Fin 3))) := by
      rw [hU]; simp
    have b : (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) ∈ (U : Set (Equiv.Perm (Fin 3))) := by
      rw [hU]; simp
    have c : Equiv.swap 0 2 * Equiv.swap 0 1 ∈ (U : Set (Equiv.Perm (Fin 3))) := U.mul_mem b a
    rw [hU] at c
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at c
    revert c
    decide +kernel
  refine ⟨⟨p1, p2, by decide +kernel, by decide +kernel, ?_⟩, ⟨notclosed, fun h => notclosed ⟨_, h⟩⟩, ?_⟩
  · intro h
    rw [p1, p2] at h
    have : Equiv.swap 0 1 * Equiv.swap 0 2 ∈ ({1, Equiv.swap 0 1, Equiv.swap 0 2,
        Equiv.swap 0 2 * Equiv.swap 0 1} : Set (Equiv.Perm (Fin 3))) := by
      rw [← h]; simp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    revert this
    decide +kernel
  · intro G _ H K hc
    let U : Subgroup G :=
      { carrier := (H : Set G) * K
        one_mem' := ⟨1, H.one_mem, 1, K.one_mem, one_mul 1⟩
        mul_mem' := by
          rintro _ _ ⟨h, hh, k, hk, rfl⟩ ⟨h', hh', k', hk', rfl⟩
          have : k * h' ∈ (H : Set G) * K := by
            rw [hc]; exact Set.mul_mem_mul hk hh'
          obtain ⟨h'', hh'', k'', hk'', e⟩ := this
          refine ⟨h * h'', H.mul_mem hh hh'', k'' * k', K.mul_mem hk'' hk', ?_⟩
          simp only [mul_assoc] at e ⊢
          rw [← mul_assoc h'', e, mul_assoc]
        inv_mem' := by
          rintro _ ⟨h, hh, k, hk, rfl⟩
          rw [hc, mul_inv_rev]
          exact Set.mul_mem_mul (K.inv_mem hk) (H.inv_mem hh) }
    have hU : H ⊔ K = U := by
      refine le_antisymm (sup_le (fun h hh => ?_) (fun k hk => ?_)) ?_
      · exact ⟨h, hh, 1, K.one_mem, mul_one h⟩
      · exact ⟨1, H.one_mem, k, hk, one_mul k⟩
      · rintro _ ⟨h, hh, k, hk, rfl⟩
        exact mul_mem (le_sup_left (a := H) hh) (le_sup_right (b := K) hk)
    rw [hU]
    rfl

/-! ## Exercise 12 -/

theorem fixed_count (p : ℕ) [Fact p.Prime] (G : Type u) [Group G] [Finite G] (hp : IsPGroup p G)
    (P : Subgroup G → Prop) (hP : ∀ (g : ConjAct G) (H : Subgroup G), P H → P (g • H)) :
    Nat.card {H : Subgroup G // P H} ≡ Nat.card {H : Subgroup G // H.Normal ∧ P H} [MOD p] := by
  let S : SubMulAction (ConjAct G) (Subgroup G) :=
    { carrier := {H | P H}, smul_mem' := fun g H h => hP g H h }
  have hp' : IsPGroup p (ConjAct G) := hp.of_equiv ConjAct.toConjAct
  have h := hp'.card_modEq_card_fixedPoints S
  have fix : ∀ x : S, x ∈ MulAction.fixedPoints (ConjAct G) S ↔ (x.1).Normal := by
    intro x
    constructor
    · intro hx
      refine ⟨fun n hn g => ?_⟩
      have e : ConjAct.toConjAct g • x.1 = x.1 := congrArg Subtype.val (hx (ConjAct.toConjAct g))
      rw [← e]
      exact Subgroup.smul_mem_pointwise_smul n (ConjAct.toConjAct g) x.1 hn
    · intro hx g
      exact Subtype.ext (Subgroup.Normal.conjAct hx g)
  have e : MulAction.fixedPoints (ConjAct G) S ≃ {H : Subgroup G // H.Normal ∧ P H} :=
    { toFun := fun x => ⟨x.1.1, (fix x.1).1 x.2, x.1.2⟩
      invFun := fun H => ⟨⟨H.1, H.2.2⟩, (fix _).2 H.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e] at h
  exact h

/-- The non-normal subgroups of `D₄` fall into two classes of two. -/
def D4Orbits : Prop :=
  (∀ H : Subgroup (DihedralGroup 4), ¬ H.Normal ↔
    H = zpowers (.sr 0) ∨ H = zpowers (.sr 2) ∨ H = zpowers (.sr 3) ∨ H = zpowers (.sr 1)) ∧
  (∀ H : Subgroup (DihedralGroup 4),
    (∃ g : DihedralGroup 4, H = (zpowers (.sr 0)).map (MulAut.conj g).toMonoidHom) ↔
      H = zpowers (.sr 0) ∨ H = zpowers (.sr 2)) ∧
  (∀ H : Subgroup (DihedralGroup 4),
    (∃ g : DihedralGroup 4, H = (zpowers (.sr 3)).map (MulAut.conj g).toMonoidHom) ↔
      H = zpowers (.sr 3) ∨ H = zpowers (.sr 1)) ∧
  Nat.card (zpowers (DihedralGroup.sr 0 : DihedralGroup 4)) = 2 ∧
  zpowers (DihedralGroup.sr 0 : DihedralGroup 4) ≠ zpowers (.sr 2) ∧
  zpowers (DihedralGroup.sr 3 : DihedralGroup 4) ≠ zpowers (.sr 1)

theorem normal_count {G : Type*} [Group G] {n : ℕ} {T : List (List ℕ)} (M : Model G n T)
    (iv : Fin n → Fin n) (hiv : ∀ g, mu n T g (iv g) = ⟨0, M.hn⟩) :
    Nat.card {H : Subgroup G // H.Normal} = (Finset.univ.filter fun k : Fin M.len =>
      ∀ g i, M.bit k i = true → M.bit k (Model.cj (T := T) iv g i) = true).card := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact (Nat.card_congr (M.equiv.subtypeEquiv fun k => (M.normal_iff iv hiv k).symm)).symm

theorem d4_orbits : D4Orbits := by
  have zp : ∀ (k : Fin d4M.len) (x : DihedralGroup 4), (∃ i, d4M.f i = x ∧ d4M.bit k i = true) →
      (∀ i, d4M.bit k i = true → ∃ m : Fin 4, d4M.f i = x ^ m.val) → zpowers x = d4M.E k := by
    intro k x hx h
    refine le_antisymm (zpowers_le.2 hx) fun g hg => ?_
    obtain ⟨i, rfl⟩ := d4M.bij.2 g
    obtain ⟨m, hm⟩ := h i ((d4M.mem_E k i).1 hg)
    rw [hm]
    exact pow_mem (mem_zpowers _) _
  have find : ∀ x : DihedralGroup 4, ∃ k : Fin d4M.len, zpowers x = d4M.E k := fun x =>
    (d4M.exists_eq _).imp fun _ h => h.symm
  obtain ⟨a, ha, ha'⟩ : ∃ a : Fin d4M.len, zpowers (DihedralGroup.sr 0 : DihedralGroup 4) = d4M.E a ∧
      a = 2 := ⟨2, zp 2 _ (by decide +kernel) (by decide +kernel), rfl⟩
  have h0 : zpowers (DihedralGroup.sr 0 : DihedralGroup 4) = d4M.E 2 := ha' ▸ ha
  have h2 : zpowers (DihedralGroup.sr 2 : DihedralGroup 4) = d4M.E 4 :=
    zp 4 _ (by decide +kernel) (by decide +kernel)
  have h3 : zpowers (DihedralGroup.sr 3 : DihedralGroup 4) = d4M.E 5 :=
    zp 5 _ (by decide +kernel) (by decide +kernel)
  have h1 : zpowers (DihedralGroup.sr 1 : DihedralGroup 4) = d4M.E 3 :=
    zp 3 _ (by decide +kernel) (by decide +kernel)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro H
    obtain ⟨k, rfl⟩ := d4M.exists_eq H
    rw [h0, h1, h2, h3, d4M.normal_iff _ d4iv_ok]
    simp only [d4M.E_inj.eq_iff]
    revert k
    decide +kernel
  · intro H
    obtain ⟨k, rfl⟩ := d4M.exists_eq H
    rw [h0, h2, d4M.bij.2.exists]
    simp only [d4M.conj_iff _ d4iv_ok, d4M.E_inj.eq_iff]
    revert k
    decide +kernel
  · intro H
    obtain ⟨k, rfl⟩ := d4M.exists_eq H
    rw [h1, h3, d4M.bij.2.exists]
    simp only [d4M.conj_iff _ d4iv_ok, d4M.E_inj.eq_iff]
    revert k
    decide +kernel
  · rw [h0, d4M.card_E]; decide +kernel
  · rw [h0, h2, Ne, d4M.E_inj.eq_iff]; decide +kernel
  · rw [h1, h3, Ne, d4M.E_inj.eq_iff]; decide +kernel

/-- x.grp.order.subgroup-lattice.12.solution -/
theorem count_mod_p :
    (∀ (p : ℕ) [Fact p.Prime] (G : Type u) [Group G] [Finite G], IsPGroup p G →
      Nat.card (Subgroup G) ≡ Nat.card {H : Subgroup G // H.Normal} [MOD p] ∧
      ∀ n : ℕ, Nat.card {H : Subgroup G // Nat.card H = n} ≡
        Nat.card {H : Subgroup G // H.Normal ∧ Nat.card H = n} [MOD p]) ∧
    (Nat.card (Subgroup (DihedralGroup 4)) = 10 ∧
      Nat.card {H : Subgroup (DihedralGroup 4) // H.Normal} = 6 ∧ D4Orbits) ∧
    (Nat.card (Subgroup (QuaternionGroup 2)) = 6 ∧
      ∀ H : Subgroup (QuaternionGroup 2), H.Normal) ∧
    (Nat.card Heis = 27 ∧ Nat.card (Subgroup Heis) = 19 ∧
      Nat.card {H : Subgroup Heis // H.Normal} = 7) := by
  refine ⟨?_, ⟨d4M.card_subgroups.trans (by decide +kernel), ?_, d4_orbits⟩,
    ⟨q8M.card_subgroups.trans (by decide +kernel), ?_⟩,
    ?_, heM.card_subgroups.trans (by decide +kernel), ?_⟩
  · intro p _ G _ _ hp
    refine ⟨?_, fun n => ?_⟩
    · have h := fixed_count p G hp (fun _ => True) (fun _ _ _ => trivial)
      rwa [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial),
        Nat.card_congr (Equiv.subtypeEquivRight (p := fun H : Subgroup G => H.Normal ∧ True)
          (q := fun H : Subgroup G => H.Normal) fun H => by simp)] at h
    · refine fixed_count p G hp (fun H => Nat.card H = n) (fun g H h => ?_)
      rw [← h]
      exact (Nat.card_congr (Subgroup.equivSMul g H).toEquiv).symm
  · rw [normal_count d4M _ d4iv_ok]; decide +kernel
  · exact (examples.{0}).1.2.1
  · have e : Fintype.card Heis = 27 := by decide +kernel
    rw [Nat.card_eq_fintype_card, e]
  · rw [normal_count heM _ heiv_ok]; decide +kernel

/-! ## Exercise 13 -/

/-- x.grp.order.subgroup-lattice.13.solution -/
theorem frattini_socle_characteristic (G : Type u) [Group G] :
    (sInf {M : Subgroup G | IsCoatom M}).Characteristic ∧
    (sSup {N : Subgroup G | N.Normal ∧ N ≠ ⊥ ∧
      ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N}).Characteristic := by
  have preserve : ∀ (S : Set (Subgroup G)),
      (∀ (φ : G ≃* G), ∀ H ∈ S, φ.mapSubgroup H ∈ S) →
      ∀ φ : G ≃* G, φ.mapSubgroup '' S = S := by
    intro S h φ
    refine Set.Subset.antisymm (Set.image_subset_iff.2 (h φ)) fun H hH => ?_
    refine ⟨φ.symm.mapSubgroup H, h φ.symm H hH, ?_⟩
    ext x
    simp [MulEquiv.mapSubgroup]
  constructor
  · rw [characteristic_iff_map_eq]
    intro φ
    change φ.mapSubgroup (sInf _) = sInf _
    have h := preserve {M | IsCoatom M} (fun ψ H hH => (ψ.mapSubgroup.isCoatom_iff H).2 hH) φ
    rw [OrderIso.map_sInf, ← sInf_image, h]
  · rw [characteristic_iff_map_eq]
    intro φ
    change φ.mapSubgroup (sSup _) = sSup _
    have h := preserve {N : Subgroup G | N.Normal ∧ N ≠ ⊥ ∧
        ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N} (fun ψ N hN => by
      obtain ⟨n, ne, mn⟩ := hN
      have nm : ∀ (χ : G ≃* G) (K : Subgroup G), K.Normal → (χ.mapSubgroup K).Normal :=
        fun χ K hK => hK.map χ.toMonoidHom χ.surjective
      refine ⟨nm ψ N n, fun h => ne (ψ.mapSubgroup.injective ?_), fun M hM hle => ?_⟩
      · rw [h, ψ.mapSubgroup.map_bot]
      · have hle' : ψ.mapSubgroup.symm M ≤ N := ψ.mapSubgroup.symm_apply_le.2 hle
        have hM' : (ψ.mapSubgroup.symm M).Normal := nm ψ.symm M hM
        rcases mn _ hM' hle' with h | h
        · left
          have := congrArg ψ.mapSubgroup h
          rwa [OrderIso.apply_symm_apply, ψ.mapSubgroup.map_bot] at this
        · right
          have := congrArg ψ.mapSubgroup h
          rwa [OrderIso.apply_symm_apply] at this) φ
    rw [OrderIso.map_sSup, ← sSup_image, h]

/-! ## Exercise 14 -/

open Arche.Lessons.GroupProofs.Order.ChainsOfSubgroups in
/-- x.grp.order.subgroup-lattice.14.solution -/
theorem meets_and_joins :
    -- (a)
    ((⨅ k : ℕ, AddSubgroup.zmultiples ((3 : ℤ) ^ k)) = ⊥ ∧
      (⨆ q : Nat.Primes, AddSubgroup.zmultiples ((q : ℕ) : ℤ)) = ⊤) ∧
    -- (b)
    ((∀ (a : ℤ) (b : ℕ), 1 ≤ b → addOrderOf (((a : ℚ) / b : ℚ) : QmodZ) ∣ b) ∧
      (∀ H : AddSubgroup QmodZ, Finite H → H ≠ ⊤) ∧
      sSup {H : AddSubgroup QmodZ | Finite H} = ⊤) ∧
    -- (c)
    (∀ p : Nat.Primes, (∀ H : AddSubgroup (prufer p), ¬ IsCoatom H) ∧
      (∀ H : AddSubgroup (prufer p), IsAtom H ↔ H = P p 1) ∧
      (∀ H : AddSubgroup (prufer p), Nat.card H = (p : ℕ) ↔ H = P p 1) ∧
      Nat.card (P p 1) = (p : ℕ)) ∧
    -- (d)
    ((⨆ n : ℕ+, AddSubgroup.zmultiples (1 / ((n : ℕ) : ℚ))) = ⊤) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · refine (AddSubgroup.eq_bot_iff_forall _).2 fun x hx => ?_
    rw [AddSubgroup.mem_iInf] at hx
    have h := Int.mem_zmultiples_iff.1 (hx x.natAbs)
    refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h ?_
    rw [Int.natAbs_pow]
    exact Nat.lt_pow_self (by decide)
  · refine (AddSubgroup.eq_top_iff' _).2 fun x => ?_
    have h2 : (2 : ℤ) ∈ ⨆ q : Nat.Primes, AddSubgroup.zmultiples ((q : ℕ) : ℤ) :=
      AddSubgroup.mem_iSup_of_mem ⟨2, Nat.prime_two⟩ (AddSubgroup.mem_zmultiples _)
    have h3 : (3 : ℤ) ∈ ⨆ q : Nat.Primes, AddSubgroup.zmultiples ((q : ℕ) : ℤ) :=
      AddSubgroup.mem_iSup_of_mem ⟨3, Nat.prime_three⟩ (AddSubgroup.mem_zmultiples _)
    have h1 := AddSubgroup.sub_mem _ h3 h2
    have := AddSubgroup.zsmul_mem _ h1 x
    simpa using this
  · intro a b hb
    refine addOrderOf_dvd_of_nsmul_eq_zero ?_
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    refine ⟨a, ?_⟩
    have : (b : ℚ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
    simp only [zsmul_eq_mul, mul_one, nsmul_eq_mul]
    field_simp
  · intro H hH h
    subst h
    have : Finite QmodZ := Finite.of_equiv _ AddSubgroup.topEquiv.toEquiv
    let p : Nat.Primes := ⟨2, Nat.prime_two⟩
    have : Finite (prufer p) := inferInstance
    have : Finite (AddSubgroup (prufer p)) :=
      Finite.of_injective (fun H => (H : Set (prufer p))) SetLike.coe_injective
    exact (Finite.of_injective (P p) (P_strictMono (p := p)).injective).false
  · refine (AddSubgroup.eq_top_iff' _).2 fun x => ?_
    induction x using QuotientAddGroup.induction_on with
    | H q =>
      have fin : IsOfFinAddOrder (q : QmodZ) := by
        refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨q.den, q.den_pos, ?_⟩
        rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
        exact ⟨q.num, by simp [mul_comm]⟩
      have : Finite (AddSubgroup.zmultiples (q : QmodZ)) := fin.finite_zmultiples
      exact le_sSup (a := AddSubgroup.zmultiples (q : QmodZ)) this (AddSubgroup.mem_zmultiples _)
  · intro p
    have P0 : P p 0 = ⊥ := by
      rw [P, frac_zero, AddSubgroup.zmultiples_zero_eq_bot]
    have ne_top : ∀ m, P p m ≠ ⊤ := fun m h => by
      have := P_strictMono (p := p) (Nat.lt_succ_self m)
      rw [h] at this
      exact not_top_lt this
    have atom : ∀ H : AddSubgroup (prufer p), IsAtom H ↔ H = P p 1 := by
      intro H
      have lt01 : ⊥ < P p 1 := P0 ▸ P_strictMono (p := p) Nat.zero_lt_one
      have a1 : IsAtom (P p 1) := by
        refine ⟨lt01.ne', fun K hK => ?_⟩
        obtain ⟨m, rfl⟩ := proper_eq_P K (ne_of_lt (lt_of_lt_of_le hK le_top))
        have : m < 1 := (P_strictMono (p := p)).lt_iff_lt.1 hK
        rw [Nat.lt_one_iff.1 this, P0]
      refine ⟨fun h => ?_, fun h => h ▸ a1⟩
      by_cases ht : H = ⊤
      · have := h.2 (P p 1) (ht ▸ lt_top_iff_ne_top.2 (ne_top 1))
        exact absurd this lt01.ne'
      · obtain ⟨m, rfl⟩ := proper_eq_P H ht
        rcases Nat.lt_trichotomy m 1 with hm | rfl | hm
        · rw [Nat.lt_one_iff.1 hm, P0] at h
          exact absurd rfl h.1
        · rfl
        · exact absurd (h.2 _ (P_strictMono (p := p) hm)) lt01.ne'
    refine ⟨fun H h => ?_, atom, fun H => ⟨fun h => ?_, fun h => h ▸ by rw [card_P, pow_one]⟩,
      by rw [card_P, pow_one]⟩
    · obtain ⟨m, rfl⟩ := proper_eq_P H h.1
      exact ne_top (m + 1) (h.2 _ (P_strictMono (p := p) (Nat.lt_succ_self m)))
    · by_cases ht : H = ⊤
      · have : Finite H := Nat.finite_of_card_ne_zero (by rw [h]; exact p.2.ne_zero)
        subst ht
        have : Finite (prufer p) := Finite.of_equiv _ AddSubgroup.topEquiv.toEquiv
        have : Finite (AddSubgroup (prufer p)) :=
          Finite.of_injective (fun H => (H : Set (prufer p))) SetLike.coe_injective
        exact (Finite.of_injective (P p) (P_strictMono (p := p)).injective).false.elim
      · obtain ⟨m, rfl⟩ := proper_eq_P H ht
        rw [card_P] at h
        have : m = 1 := Nat.pow_right_injective p.2.two_le (by simpa using h)
        rw [this]
  · refine (AddSubgroup.eq_top_iff' _).2 fun q => ?_
    refine AddSubgroup.mem_iSup_of_mem ⟨q.den, q.den_pos⟩ ?_
    refine ⟨q.num, ?_⟩
    simp only [zsmul_eq_mul, PNat.mk_coe, mul_one_div]
    exact Rat.num_div_den q

/-! ## Exercise 15 -/

theorem prod_shape (s : Finset ℕ) (e : ℕ → ℕ) (he : ∀ p ∈ s, e p ≠ 0) (k : ℕ)
    (hk : ∏ p ∈ s, (e p + 1) = k) (h5 : k ≤ 5) :
    (k = 1 ∧ s = ∅) ∨ (∃ p, s = {p} ∧ e p + 1 = k) ∨
    (k = 4 ∧ ∃ p q, p ≠ q ∧ s = {p, q} ∧ e p = 1 ∧ e q = 1) := by
  have h2 : ∀ p ∈ s, 2 ≤ e p + 1 := fun p hp => by
    have := he p hp
    omega
  have low : 2 ^ s.card ≤ k := by
    rw [← hk, ← Finset.prod_const]
    exact Finset.prod_le_prod' h2
  have : s.card ≤ 2 := by
    by_contra h
    have : 2 ^ 3 ≤ 2 ^ s.card := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  rcases (show s.card = 0 ∨ s.card = 1 ∨ s.card = 2 by omega) with h | h | h
  · rw [Finset.card_eq_zero] at h
    subst h
    exact Or.inl ⟨by simpa using hk.symm, rfl⟩
  · obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 h
    exact Or.inr (Or.inl ⟨p, rfl, by simpa using hk⟩)
  · obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 h
    rw [Finset.prod_pair hpq] at hk
    have a := h2 p (by simp)
    have b := h2 q (by simp)
    have c : e p + 1 ≤ 2 := by
      by_contra c
      have := Nat.mul_le_mul (show 3 ≤ e p + 1 by omega) b
      omega
    have d : e q + 1 ≤ 2 := by
      by_contra d
      have := Nat.mul_le_mul a (show 3 ≤ e q + 1 by omega)
      omega
    have c' : e p = 1 := by omega
    have d' : e q = 1 := by omega
    rw [c', d'] at hk
    exact Or.inr (Or.inr ⟨hk.symm, p, q, hpq, rfl, c', d'⟩)

theorem divisor_shape (n k : ℕ) (hn : n ≠ 0) (h : n.divisors.card = k) (h5 : k ≤ 5) :
    (k = 1 ∧ n = 1) ∨ (∃ p, p.Prime ∧ n = p ^ (k - 1)) ∨
    (k = 4 ∧ ∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p * q) := by
  have prodn : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
    Nat.prod_factorization_pow_eq_self hn
  rw [Nat.card_divisors hn] at h
  have he : ∀ p ∈ n.primeFactors, n.factorization p ≠ 0 := fun p hp => by
    have := Nat.mem_primeFactors.1 hp
    exact (this.1.factorization_pos_of_dvd hn this.2.1).ne'
  rcases prod_shape _ _ he k h h5 with ⟨hk, hs⟩ | ⟨p, hs, hk⟩ | ⟨hk, p, q, hpq, hs, hp, hq⟩
  · rw [hs] at prodn
    exact Or.inl ⟨hk, by simpa using prodn.symm⟩
  · have pp : p.Prime := Nat.prime_of_mem_primeFactors (n := n) (by rw [hs]; simp)
    rw [hs, Finset.prod_singleton] at prodn
    refine Or.inr (Or.inl ⟨p, pp, ?_⟩)
    rw [← hk, Nat.add_sub_cancel, prodn]
  · have pp : p.Prime := Nat.prime_of_mem_primeFactors (n := n) (by rw [hs]; simp)
    have qp : q.Prime := Nat.prime_of_mem_primeFactors (n := n) (by rw [hs]; simp)
    rw [hs, Finset.prod_pair hpq, hp, hq, pow_one, pow_one] at prodn
    exact Or.inr (Or.inr ⟨hk, p, q, pp, qp, hpq, prodn.symm⟩)

open Arche.Lessons.GroupProofs.Order.CyclicSubgroupsAsDivisors in
theorem card_subgroups_cyclic (G : Type u) [Group G] [Finite G] [IsCyclic G] :
    Nat.card (Subgroup G) = (Nat.card G).divisors.card := by
  have hpos : 1 ≤ Nat.card G := Nat.card_pos
  obtain ⟨φ, -⟩ := subgroups_as_divisors.{u, 0, 0}.1 G (Nat.card G) hpos rfl
  rw [← Nat.card_congr φ.toEquiv, ← Nat.card_eq_finsetCard]
  exact Nat.card_congr
    { toFun := fun d => ⟨d.val, Nat.mem_divisors.2 ⟨d.dvd, Nat.card_pos.ne'⟩⟩
      invFun := fun x => ⟨x.1, (Nat.mem_divisors.1 x.2).1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem arithmetic (p q r n : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≤ q) (hqr : q ≤ r) (dr : r ∣ n) (dq : q ∣ n) (hn : n + 2 = p + q + r)
    (hqrn : q * r ≤ n) : n = 4 ∧ p = 2 ∧ q = 2 ∧ r = 2 := by
  have p2 := hp.two_le
  obtain ⟨c, hc⟩ := dr
  have c2 : c = 2 := by
    have h1 : 1 < c := by
      by_contra h
      have := Nat.mul_le_mul_left r (show c ≤ 1 by omega)
      omega
    have h3 : c < 3 := by
      by_contra h
      have := Nat.mul_le_mul_left r (show 3 ≤ c by omega)
      omega
    omega
  subst c2
  have q2 : q = 2 := by
    have : q ≤ 2 := by
      have h := hqrn
      rw [hc, mul_comm q] at h
      exact Nat.le_of_mul_le_mul_left h hr.pos
    have := hq.two_le
    omega
  omega

theorem noncyclic (G : Type u) [Group G] [Finite G] (hc : ¬ IsCyclic G) :
    5 ≤ Nat.card (Subgroup G) ∧
    (Nat.card (Subgroup G) = 5 → Nonempty (G ≃* Multiplicative (ZMod 2 × ZMod 2))) := by
  classical
  have : Finite (Subgroup G) := Finite.of_injective (fun H => (H : Set G)) SetLike.coe_injective
  have := Fintype.ofFinite (Subgroup G)
  have : Nontrivial G := by
    rcases subsingleton_or_nontrivial G with h | h
    · exact absurd ⟨⟨1, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩⟩ hc
    · exact h
  have bt : (⊥ : Subgroup G) ≠ ⊤ := bot_ne_top
  let S : Finset (Subgroup G) := Finset.univ \ {⊥, ⊤}
  have mS : ∀ H, H ∈ S ↔ H ≠ ⊥ ∧ H ≠ ⊤ := fun H => by simp [S]
  have cnt : Nat.card (Subgroup G) = S.card + 2 := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ,
      ← Finset.card_sdiff_add_card_eq_card (Finset.subset_univ {(⊥ : Subgroup G), ⊤}),
      Finset.card_pair bt]
  have cover : ∀ g : G, g ≠ 1 → zpowers g ∈ S := fun g hg => by
    rw [mS]
    exact ⟨by simpa using hg, fun h => hc ⟨⟨g, fun x => by
      show x ∈ zpowers g
      rw [h]; trivial⟩⟩⟩
  have two : ∀ H K : Subgroup G, H ≠ ⊤ → K ≠ ⊤ → ¬ ∀ g : G, g ∈ H ∨ g ∈ K := by
    intro H K hH hK h
    obtain ⟨a, ha⟩ : ∃ a, a ∉ H := by
      by_contra hn
      exact hH ((eq_top_iff' _).2 fun x => by_contra fun hx => hn ⟨x, hx⟩)
    obtain ⟨b, hb⟩ : ∃ b, b ∉ K := by
      by_contra hn
      exact hK ((eq_top_iff' _).2 fun x => by_contra fun hx => hn ⟨x, hx⟩)
    have aK := (h a).resolve_left ha
    have bH := (h b).resolve_right hb
    rcases h (a * b) with m | m
    · exact ha ((H.mul_mem_cancel_right bH).1 m)
    · exact hb ((K.mul_mem_cancel_left aK).1 m)
  obtain ⟨g0, hg0⟩ := exists_ne (1 : G)
  have three : 3 ≤ S.card := by
    by_contra h
    have h0 : 0 < S.card := Finset.card_pos.2 ⟨_, cover g0 hg0⟩
    have cv : ∀ H K : Subgroup G, H ≠ ⊤ → K ≠ ⊤ → (∀ L ∈ S, L = H ∨ L = K) → False := by
      intro H K hH hK hS
      refine two H K hH hK fun g => ?_
      by_cases hg : g = 1
      · exact Or.inl (hg ▸ one_mem _)
      · rcases hS _ (cover g hg) with e | e
        · exact Or.inl (e ▸ mem_zpowers g)
        · exact Or.inr (e ▸ mem_zpowers g)
    rcases (show S.card = 1 ∨ S.card = 2 by omega) with h1 | h2
    · obtain ⟨A, hA⟩ := Finset.card_eq_one.1 h1
      have a := (mS A).1 (by rw [hA]; simp)
      exact cv A A a.2 a.2 fun L hL => by rw [hA] at hL; simp at hL; exact Or.inl hL
    · obtain ⟨A, B, _, hA⟩ := Finset.card_eq_two.1 h2
      have a := (mS A).1 (by rw [hA]; simp)
      have b := (mS B).1 (by rw [hA]; simp)
      exact cv A B a.2 b.2 fun L hL => by rw [hA] at hL; simpa using hL
  refine ⟨by omega, fun h5 => ?_⟩
  obtain ⟨A, B, C, hAB, hAC, hBC, hS⟩ := Finset.card_eq_three.1 (show S.card = 3 by omega)
  have mA := (mS A).1 (by rw [hS]; simp)
  have mB := (mS B).1 (by rw [hS]; simp)
  have mC := (mS C).1 (by rw [hS]; simp)
  have union : ∀ g : G, g ∈ A ∨ g ∈ B ∨ g ∈ C := by
    intro g
    by_cases hg : g = 1
    · exact Or.inl (hg ▸ one_mem _)
    · have := cover g hg
      rw [hS] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with e | e | e
      · exact Or.inl (e ▸ mem_zpowers g)
      · exact Or.inr (Or.inl (e ▸ mem_zpowers g))
      · exact Or.inr (Or.inr (e ▸ mem_zpowers g))
  have minimal : ∀ X ∈ S, ∀ D : Subgroup G, D ≤ X → D = ⊥ ∨ D = X := by
    intro X hX D hD
    by_contra hn
    obtain ⟨n1, n2⟩ := not_or.1 hn
    have mX := (mS X).1 hX
    have mD : D ∈ S := (mS D).2 ⟨n1, fun h => mX.2 (top_le_iff.1 (h ▸ hD))⟩
    -- the two members of `S` other than `D` already cover `G`
    have key : ∃ Y ∈ S, ∃ Z ∈ S, ∀ g : G, g ∈ Y ∨ g ∈ Z := by
      rw [hS] at hX mD
      simp only [Finset.mem_insert, Finset.mem_singleton] at hX mD
      have inA : A ∈ S := by rw [hS]; simp
      have inB : B ∈ S := by rw [hS]; simp
      have inC : C ∈ S := by rw [hS]; simp
      rcases mD with e | e | e
      · refine ⟨B, inB, C, inC, fun g => ?_⟩
        rcases union g with h | h
        · have hX' : g ∈ X := hD (e ▸ h)
          rcases hX with x | x | x
          · exact absurd (e.trans x.symm) n2
          · exact Or.inl (x ▸ hX')
          · exact Or.inr (x ▸ hX')
        · exact h
      · refine ⟨A, inA, C, inC, fun g => ?_⟩
        rcases union g with h | h | h
        · exact Or.inl h
        · have hX' : g ∈ X := hD (e ▸ h)
          rcases hX with x | x | x
          · exact Or.inl (x ▸ hX')
          · exact absurd (e.trans x.symm) n2
          · exact Or.inr (x ▸ hX')
        · exact Or.inr h
      · refine ⟨A, inA, B, inB, fun g => ?_⟩
        rcases union g with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · have hX' : g ∈ X := hD (e ▸ h)
          rcases hX with x | x | x
          · exact Or.inl (x ▸ hX')
          · exact Or.inr (x ▸ hX')
          · exact absurd (e.trans x.symm) n2
    obtain ⟨Y, hY, Z, hZ, h⟩ := key
    exact two Y Z ((mS Y).1 hY).2 ((mS Z).1 hZ).2 h
  have prime : ∀ X ∈ S, (Nat.card X).Prime := by
    intro X hX
    have mX := (mS X).1 hX
    have h1 : Nat.card X ≠ 1 := fun h => mX.1 (Subgroup.card_eq_one.1 h)
    have qp := Nat.minFac_prime h1
    have := Fact.mk qp
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := X) _ (Nat.minFac_dvd _)
    have le : zpowers (x : G) ≤ X := zpowers_le.2 x.2
    have ox : orderOf (x : G) = (Nat.card X).minFac := by rw [Subgroup.orderOf_coe, hx]
    rcases minimal X hX _ le with h | h
    · rw [zpowers_eq_bot, ← orderOf_eq_one_iff, ox] at h
      exact absurd h qp.ne_one
    · rw [← h, Nat.card_zpowers, ox]
      exact qp
  have inA : A ∈ S := by rw [hS]; simp
  have inB : B ∈ S := by rw [hS]; simp
  have inC : C ∈ S := by rw [hS]; simp
  have meet : ∀ X ∈ S, ∀ Y ∈ S, X ≠ Y → X ⊓ Y = ⊥ := by
    intro X hX Y hY ne
    rcases minimal X hX _ inf_le_left with h | h
    · exact h
    rcases minimal Y hY _ (inf_le_right : X ⊓ Y ≤ Y) with h' | h'
    · exact h'
    exact absurd (h.symm.trans h') ne
  have big : ∀ X ∈ S, ∀ Y ∈ S, X ≠ Y → Nat.card X * Nat.card Y ≤ Nat.card G := by
    intro X hX Y hY ne
    rw [← Nat.card_prod]
    refine Nat.card_le_card_of_injective (fun z : X × Y => (z.1 : G) * z.2) fun a b h => ?_
    exact Subgroup.mul_injective_of_disjoint (disjoint_iff.2 (meet X hX Y hY ne)) h
  have count : Nat.card G + 2 = Nat.card A + Nat.card B + Nat.card C := by
    have := Fintype.ofFinite G
    let s : Subgroup G → Finset G := fun X => Finset.univ.filter (· ∈ X)
    have cs : ∀ X : Subgroup G, (s X).card = Nat.card X := fun X => by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have int : ∀ X ∈ S, ∀ Y ∈ S, X ≠ Y → s X ∩ s Y = {1} := by
      intro X hX Y hY ne
      ext g
      simp only [s, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      rw [← Subgroup.mem_inf, meet X hX Y hY ne, Subgroup.mem_bot]
    have u : s A ∪ s B ∪ s C = Finset.univ := by
      refine Finset.eq_univ_of_forall fun g => ?_
      simp only [s, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, or_assoc]
      exact union g
    have h1 := Finset.card_union_add_card_inter (s A) (s B)
    have h2 := Finset.card_union_add_card_inter (s A ∪ s B) (s C)
    have h3 : (s A ∪ s B) ∩ s C = {1} := by
      rw [Finset.union_inter_distrib_right, int A inA C inC hAC, int B inB C inC hBC,
        Finset.union_self]
    rw [int A inA B inB hAB, Finset.card_singleton] at h1
    rw [u, h3, Finset.card_singleton, Finset.card_univ, ← Nat.card_eq_fintype_card] at h2
    rw [← cs, ← cs, ← cs]
    omega
  have dvd : ∀ X : Subgroup G, Nat.card X ∣ Nat.card G := fun X => Subgroup.card_subgroup_dvd_card X
  have final : Nat.card G = 4 ∧ Nat.card A = 2 ∧ Nat.card B = 2 ∧ Nat.card C = 2 := by
    have ord : ∀ X ∈ S, ∀ Y ∈ S, ∀ Z ∈ S, Y ≠ Z → Nat.card X ≤ Nat.card Y →
        Nat.card Y ≤ Nat.card Z → Nat.card G + 2 = Nat.card X + Nat.card Y + Nat.card Z →
        Nat.card G = 4 ∧ Nat.card X = 2 ∧ Nat.card Y = 2 ∧ Nat.card Z = 2 :=
      fun X hX Y hY Z hZ ne h1 h2 h3 => arithmetic _ _ _ _ (prime X hX) (prime Y hY) (prime Z hZ)
        h1 h2 (dvd Z) (dvd Y) h3 (big Y hY Z hZ ne)
    rcases le_total (Nat.card A) (Nat.card B) with ab | ab <;>
      rcases le_total (Nat.card B) (Nat.card C) with bc | bc <;>
      rcases le_total (Nat.card A) (Nat.card C) with ac | ac
    all_goals first
      | (have h := ord A inA B inB C inC hBC (by omega) (by omega) (by omega); omega)
      | (have h := ord A inA C inC B inB hBC.symm (by omega) (by omega) (by omega); omega)
      | (have h := ord B inB A inA C inC hAC (by omega) (by omega) (by omega); omega)
      | (have h := ord B inB C inC A inA hAC.symm (by omega) (by omega) (by omega); omega)
      | (have h := ord C inC A inA B inB hAB (by omega) (by omega) (by omega); omega)
      | (have h := ord C inC B inB A inA hAB.symm (by omega) (by omega) (by omega); omega)
  obtain ⟨g4, a2, b2, c2⟩ := final
  have sq : ∀ g : G, g ^ 2 = 1 := by
    intro g
    have : ∀ X : Subgroup G, Nat.card X = 2 → g ∈ X → g ^ 2 = 1 := by
      intro X hX hg
      have h := pow_card_eq_one' (G := X) (x := ⟨g, hg⟩)
      rw [hX] at h
      simpa using congrArg Subtype.val h
    rcases union g with h | h | h
    · exact this A a2 h
    · exact this B b2 h
    · exact this C c2 h
  have : IsKleinFour G :=
    { card_four := g4
      exponent_two := by
        have d : Monoid.exponent G ∣ 2 := Monoid.exponent_dvd_of_forall_pow_eq_one sq
        rcases (Nat.dvd_prime Nat.prime_two).1 d with h | h
        · rw [Monoid.exp_eq_one_iff] at h
          exact absurd h (not_subsingleton G)
        · exact h }
  have : IsKleinFour (Multiplicative (ZMod 2 × ZMod 2)) :=
    { card_four := by simp
      exponent_two := by
        rw [Monoid.exponent_multiplicative, AddMonoid.exponent_prod, ZMod.exponent]
        rfl }
  exact IsKleinFour.nonempty_mulEquiv

/-- x.grp.order.subgroup-lattice.15.solution -/
theorem exactly_n_subgroups (G : Type u) [Group G] :
    (Nat.card (Subgroup G) = 1 ↔ Nat.card G = 1) ∧
    (Nat.card (Subgroup G) = 2 ↔ ∃ p : ℕ, p.Prime ∧ Nat.card G = p) ∧
    (Nat.card (Subgroup G) = 3 ↔ IsCyclic G ∧ ∃ p : ℕ, p.Prime ∧ Nat.card G = p ^ 2) ∧
    (Nat.card (Subgroup G) = 4 ↔ IsCyclic G ∧ ((∃ p : ℕ, p.Prime ∧ Nat.card G = p ^ 3) ∨
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ Nat.card G = p * q)) ∧
    (Nat.card (Subgroup G) = 5 ↔ (IsCyclic G ∧ ∃ p : ℕ, p.Prime ∧ Nat.card G = p ^ 4) ∨
      Nonempty (G ≃* Multiplicative (ZMod 2 × ZMod 2))) := by
  have fin : ∀ k, k ≠ 0 → Nat.card (Subgroup G) = k → Finite G := by
    intro k hk h
    have : Finite (Subgroup G) := Nat.finite_of_card_ne_zero (h ▸ hk)
    exact Arche.Lessons.GroupProofs.Order.FiniteIndexSubgroups.finite_of_finitely_many_subgroups.1 this
  have cyc : ∀ m, m ≠ 0 → IsCyclic G → Nat.card G = m → Nat.card (Subgroup G) = m.divisors.card := by
    intro m hm hc h
    have : Finite G := Nat.finite_of_card_ne_zero (h ▸ hm)
    rw [card_subgroups_cyclic, h]
  have pp : ∀ p k : ℕ, p.Prime → (p ^ k).divisors.card = k + 1 := by
    intro p k hp
    rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
  have shape : ∀ k, k ≠ 0 → k ≤ 5 → Nat.card (Subgroup G) = k → IsCyclic G →
      (k = 1 ∧ Nat.card G = 1) ∨ (∃ p, p.Prime ∧ Nat.card G = p ^ (k - 1)) ∨
      (k = 4 ∧ ∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ Nat.card G = p * q) := by
    intro k hk h5 h hc
    have := fin k hk h
    exact divisor_shape _ k Nat.card_pos.ne' ((card_subgroups_cyclic G).symm.trans h) h5
  have cy : ∀ k, k ≠ 0 → k ≤ 4 → Nat.card (Subgroup G) = k → IsCyclic G := by
    intro k hk h4 h
    have := fin k hk h
    by_contra hc
    have := (noncyclic G hc).1
    omega
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, ?_⟩, ⟨fun h => ?_, ?_⟩, ⟨fun h => ?_, ?_⟩,
    ⟨fun h => ?_, ?_⟩⟩
  · rcases shape 1 (by omega) (by omega) h (cy 1 (by omega) (by omega) h) with
      ⟨_, e⟩ | ⟨p, _, e⟩ | ⟨e, _⟩
    · exact e
    · simpa using e
    · omega
  · have : Subsingleton G := (Nat.card_eq_one_iff_unique.1 h).1
    rw [cyc 1 one_ne_zero ⟨⟨1, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩⟩ h, Nat.divisors_one, Finset.card_singleton]
  · rcases shape 2 (by omega) (by omega) h (cy 2 (by omega) (by omega) h) with
      ⟨e, _⟩ | ⟨p, hp, e⟩ | ⟨e, _⟩
    · omega
    · exact ⟨p, hp, by simpa using e⟩
    · omega
  · rintro ⟨p, hp, e⟩
    have := Fact.mk hp
    rw [cyc p hp.ne_zero (isCyclic_of_prime_card e) e]
    simpa using pp p 1 hp
  · have hc := cy 3 (by omega) (by omega) h
    rcases shape 3 (by omega) (by omega) h hc with ⟨e, _⟩ | ⟨p, hp, e⟩ | ⟨e, _⟩
    · omega
    · exact ⟨hc, p, hp, e⟩
    · omega
  · rintro ⟨hc, p, hp, e⟩
    rw [cyc _ (pow_ne_zero _ hp.ne_zero) hc e, pp p 2 hp]
  · have hc := cy 4 (by omega) (by omega) h
    rcases shape 4 (by omega) (by omega) h hc with ⟨e, _⟩ | ⟨p, hp, e⟩ | ⟨_, e⟩
    · omega
    · exact ⟨hc, Or.inl ⟨p, hp, e⟩⟩
    · exact ⟨hc, Or.inr e⟩
  · rintro ⟨hc, ⟨p, hp, e⟩ | ⟨p, q, hp, hq, hpq, e⟩⟩
    · rw [cyc _ (pow_ne_zero _ hp.ne_zero) hc e, pp p 3 hp]
    · rw [cyc _ (mul_ne_zero hp.ne_zero hq.ne_zero) hc e,
        Nat.Coprime.card_divisors_mul ((Nat.coprime_primes hp hq).2 hpq), hp.divisors,
        hq.divisors, Finset.card_pair hp.one_lt.ne, Finset.card_pair hq.one_lt.ne]
  · have := fin 5 (by omega) h
    by_cases hc : IsCyclic G
    · left
      rcases shape 5 (by omega) (by omega) h hc with ⟨e, _⟩ | ⟨p, hp, e⟩ | ⟨e, _⟩
      · omega
      · exact ⟨hc, p, hp, e⟩
      · omega
    · exact Or.inr ((noncyclic G hc).2 h)
  · rintro (⟨hc, p, hp, e⟩ | ⟨⟨φ⟩⟩)
    · rw [cyc _ (pow_ne_zero _ hp.ne_zero) hc e, pp p 4 hp]
    · rw [Nat.card_congr φ.mapSubgroup.toEquiv, v4M.card_subgroups]
      decide +kernel

/-- Remark of x.grp.order.subgroup-lattice.15.solution: three groups with six subgroups. -/
theorem six_subgroups :
    Nat.card (Subgroup (Equiv.Perm (Fin 3))) = 6 ∧ Nat.card (Subgroup (QuaternionGroup 2)) = 6 ∧
    Nat.card (Subgroup (Multiplicative (ZMod 3 × ZMod 3))) = 6 :=
  ⟨s3M.card_subgroups.trans (by decide +kernel), q8M.card_subgroups.trans (by decide +kernel),
    c33M.card_subgroups.trans (by decide +kernel)⟩

/-! ## Exercise 16 -/

/-- x.grp.order.subgroup-lattice.16.solution -/
theorem product_subgroups :
    (∀ (G : Type u) (H : Type v) [Group G] [Group H] [Finite G] [Finite H],
      (∀ L : Subgroup (G × H), ∃ (A : Subgroup G) (B : Subgroup H), L = A.prod B) ↔
        Nat.Coprime (Nat.card G) (Nat.card H)) ∧
    -- the graph of a transposition in `S₃ × C₂`
    (∀ c : Multiplicative (ZMod 2), c ≠ 1 →
      ∃ L : Subgroup (Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)),
        (L : Set (Equiv.Perm (Fin 3) × Multiplicative (ZMod 2))) =
          {(1, 1), (Equiv.swap 0 1, c)} ∧ ¬ ∃ (A : Subgroup (Equiv.Perm (Fin 3))) (B : Subgroup (Multiplicative (ZMod 2))),
            L = A.prod B) := by
  constructor
  · intro G H _ _ _ _
    constructor
    · intro h
      by_contra hc
      obtain ⟨p, hp, hG, hH⟩ := Nat.Prime.not_coprime_iff_dvd.1 hc
      have := Fact.mk hp
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) p hG
      obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := H) p hH
      obtain ⟨A, B, e⟩ := h (zpowers (x, y))
      have mem : ((x, y) : G × H) ∈ A.prod B := e ▸ mem_zpowers _
      rw [Subgroup.mem_prod] at mem
      have : ((x, 1) : G × H) ∈ zpowers (x, y) := by
        rw [e, Subgroup.mem_prod]
        exact ⟨mem.1, one_mem _⟩
      obtain ⟨k, hk⟩ := mem_zpowers_iff.1 this
      have k1 : x ^ k = x := congrArg Prod.fst hk
      have k2 : y ^ k = 1 := congrArg Prod.snd hk
      rw [← orderOf_dvd_iff_zpow_eq_one, hy] at k2
      rw [← hx, orderOf_dvd_iff_zpow_eq_one] at k2
      rw [k1] at k2
      rw [k2, orderOf_one] at hx
      exact hp.ne_one hx.symm
    · intro hc L
      refine ⟨L.map (MonoidHom.fst G H), L.map (MonoidHom.snd G H), le_antisymm
        (fun z hz => ⟨⟨z, hz, rfl⟩, ⟨z, hz, rfl⟩⟩) ?_⟩
      rintro ⟨g, h⟩ ⟨⟨⟨a, b⟩, ha, ea⟩, ⟨⟨c, d⟩, hd, ed⟩⟩
      change a = g at ea
      change d = h at ed
      subst a d
      have left : ((g, 1) : G × H) ∈ L := by
        obtain ⟨k, hk0, hk1⟩ := Nat.chineseRemainder hc 1 0
        have e1 : g ^ k = g := by
          have := (pow_eq_pow_iff_modEq (x := g)).2
            (Nat.ModEq.of_dvd (orderOf_dvd_natCard g) hk0)
          rwa [pow_one] at this
        have e2 : b ^ k = 1 := by
          rw [← orderOf_dvd_iff_pow_eq_one]
          exact (orderOf_dvd_natCard b).trans (Nat.modEq_zero_iff_dvd.1 hk1)
        have := L.pow_mem ha k
        rwa [Prod.pow_mk, e1, e2] at this
      have right : ((1, h) : G × H) ∈ L := by
        obtain ⟨k, hk0, hk1⟩ := Nat.chineseRemainder hc 0 1
        have e1 : h ^ k = h := by
          have := (pow_eq_pow_iff_modEq (x := h)).2
            (Nat.ModEq.of_dvd (orderOf_dvd_natCard h) hk1)
          rwa [pow_one] at this
        have e2 : c ^ k = 1 := by
          rw [← orderOf_dvd_iff_pow_eq_one]
          exact (orderOf_dvd_natCard c).trans (Nat.modEq_zero_iff_dvd.1 hk0)
        have := L.pow_mem hd k
        rwa [Prod.pow_mk, e1, e2] at this
      have := L.mul_mem left right
      rwa [Prod.mk_mul_mk, mul_one, one_mul] at this
  · intro c hc
    have two : ∀ z : Multiplicative (ZMod 2), z * z = 1 := by decide +kernel
    have h2 : ((Equiv.swap 0 1, c) : Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)) *
        (Equiv.swap 0 1, c) = 1 := by
      rw [Prod.mk_mul_mk, Equiv.swap_mul_self, two]
      rfl
    refine ⟨zpowers ((Equiv.swap 0 1 : Equiv.Perm (Fin 3)), c), zpowers_two h2, ?_⟩
    rintro ⟨A, B, e⟩
    have mem : ((Equiv.swap 0 1, c) : Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)) ∈ A.prod B :=
      e ▸ mem_zpowers _
    rw [Subgroup.mem_prod] at mem
    have : ((Equiv.swap 0 1, 1) : Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)) ∈
        (zpowers ((Equiv.swap 0 1 : Equiv.Perm (Fin 3)), c) : Set _) := by
      rw [SetLike.mem_coe, e, Subgroup.mem_prod]
      exact ⟨mem.1, one_mem _⟩
    rw [zpowers_two h2] at this
    rcases this with h | h
    · have := congrArg Prod.fst h
      revert this
      show Equiv.swap (0 : Fin 3) 1 ≠ 1
      decide +kernel
    · exact hc (congrArg Prod.snd h).symm

/-! ## Exercise 17 -/

open Equiv Equiv.Perm

/-- The class of `zpowers σ` consists of the groups generated by the permutations of its cycle
type. -/
theorem cyclic_class (σ : Perm (Fin 4)) (H : Subgroup (Perm (Fin 4))) :
    (∃ g, H = (zpowers σ).map (MulAut.conj g).toMonoidHom) ↔
      ∃ τ : Perm (Fin 4), τ.cycleType = σ.cycleType ∧ H = zpowers τ := by
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨g * σ * g⁻¹, cycleType_conj, ?_⟩
    rw [MonoidHom.map_zpowers]
    rfl
  · rintro ⟨τ, h, rfl⟩
    obtain ⟨g, hg⟩ := isConj_iff.1 (isConj_iff_cycleType_eq.2 h.symm)
    refine ⟨g, ?_⟩
    rw [MonoidHom.map_zpowers, ← hg]
    rfl

theorem conj_swap (g : Perm (Fin 4)) (a b : Fin 4) :
    MulAut.conj g (swap a b) = swap (g a) (g b) := by
  rw [MulAut.conj_apply, swap_apply_apply]

/-- The class of `⟨(1 2), (3 4)⟩`. -/
theorem klein_class (H : Subgroup (Perm (Fin 4))) :
    (∃ g, H = (closure {swap 0 1, swap 2 3}).map (MulAut.conj g).toMonoidHom) ↔
      ∃ a b c d : Fin 4, [a, b, c, d].Nodup ∧ H = closure {swap a b, swap c d} := by
  have img : ∀ g : Perm (Fin 4), (closure {swap 0 1, swap 2 3}).map (MulAut.conj g).toMonoidHom =
      closure {swap (g 0) (g 1), swap (g 2) (g 3)} := by
    intro g
    rw [MonoidHom.map_closure, Set.image_pair]
    congr 2
    · exact conj_swap g 0 1
    · rw [Set.singleton_eq_singleton_iff]
      exact conj_swap g 2 3
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨g 0, g 1, g 2, g 3, ?_, img g⟩
    exact (show [(0 : Fin 4), 1, 2, 3].Nodup by decide).map g.injective
  · rintro ⟨a, b, c, d, h, rfl⟩
    have ex : ∀ a b c d : Fin 4, [a, b, c, d].Nodup →
        ∃ g : Perm (Fin 4), g 0 = a ∧ g 1 = b ∧ g 2 = c ∧ g 3 = d := by
      decide +kernel
    obtain ⟨g, rfl, rfl, rfl, rfl⟩ := ex a b c d h
    exact ⟨g, (img g).symm⟩

theorem stabilizer_class (H : Subgroup (Perm (Fin 4))) :
    (∃ g, H = (MulAction.stabilizer (Perm (Fin 4)) (3 : Fin 4)).map (MulAut.conj g).toMonoidHom) ↔
      ∃ x : Fin 4, H = MulAction.stabilizer (Perm (Fin 4)) x := by
  have img : ∀ g : Perm (Fin 4),
      (MulAction.stabilizer (Perm (Fin 4)) (3 : Fin 4)).map (MulAut.conj g).toMonoidHom =
      MulAction.stabilizer (Perm (Fin 4)) (g 3) :=
    fun g => (MulAction.stabilizer_smul_eq_stabilizer_map_conj g (3 : Fin 4)).symm
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g 3, img g⟩
  · rintro ⟨x, rfl⟩
    refine ⟨swap 3 x, ?_⟩
    rw [img, swap_apply_left]

/-- The class of the group of the square `0 1 2 3`: the groups generated by a 4-cycle
`a b c d` and the diagonal transposition `(a c)`. -/
theorem square_class (H : Subgroup (Perm (Fin 4))) :
    (∃ g, H = (closure {[(0 : Fin 4), 1, 2, 3].formPerm, swap 0 2}).map
        (MulAut.conj g).toMonoidHom) ↔
      ∃ a b c d : Fin 4, [a, b, c, d].Nodup ∧ H = closure {[a, b, c, d].formPerm, swap a c} := by
  have img : ∀ g : Perm (Fin 4),
      (closure {[(0 : Fin 4), 1, 2, 3].formPerm, swap 0 2}).map (MulAut.conj g).toMonoidHom =
      closure {[g 0, g 1, g 2, g 3].formPerm, swap (g 0) (g 2)} := by
    intro g
    have e : MulAut.conj g [(0 : Fin 4), 1, 2, 3].formPerm = [g 0, g 1, g 2, g 3].formPerm := by
      have h : ∀ g : Perm (Fin 4),
          g * [(0 : Fin 4), 1, 2, 3].formPerm * g⁻¹ = [g 0, g 1, g 2, g 3].formPerm := by
        decide +kernel
      exact h g
    have e2 : MulAut.conj g (swap 0 2) = swap (g 0) (g 2) := conj_swap g 0 2
    rw [MonoidHom.map_closure, Set.image_pair]
    exact congrArg₂ (fun x y : Perm (Fin 4) => closure {x, y}) e e2
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨g 0, g 1, g 2, g 3, ?_, img g⟩
    exact (show [(0 : Fin 4), 1, 2, 3].Nodup by decide).map g.injective
  · rintro ⟨a, b, c, d, h, rfl⟩
    have ex : ∀ a b c d : Fin 4, [a, b, c, d].Nodup →
        ∃ g : Perm (Fin 4), g 0 = a ∧ g 1 = b ∧ g 2 = c ∧ g 3 = d := by
      decide +kernel
    obtain ⟨g, rfl, rfl, rfl, rfl⟩ := ex a b c d h
    exact ⟨g, (img g).symm⟩

/-- The eleven representatives, in the order of the table of the solution. -/
def rk : Fin 11 → Fin sfM.len := ![0, 4, 5, 11, 16, 19, 14, 22, 25, 28, 29]

theorem E_closure (k : Fin sfM.len) (s : Set (Perm (Fin 4))) (gs : List (Fin 24))
    (h1 : ∀ x ∈ s, x ∈ sfM.E k) (h2 : ∀ g ∈ gs, sfM.f g ∈ s) (h3 : (sfM.L.get k).1 = clo 24 sfT gs) :
    closure s = sfM.E k := by
  refine le_antisymm ((closure_le _).2 h1) fun g hg => ?_
  obtain ⟨i, rfl⟩ := sfM.bij.2 g
  rw [sfM.mem_E, Model.bit, h3] at hg
  refine sfM.iter_sound _ gs (fun g hg => subset_closure (h2 g hg)) 24 1 (fun j hj => ?_) i hg
  have h1' : 1 = 2 ^ 0 := rfl
  rw [h1', Nat.testBit_two_pow] at hj
  have : j = ⟨0, sfM.hn⟩ := Fin.ext (of_decide_eq_true hj).symm
  rw [this, sfM.one]
  exact one_mem _

theorem E_zpowers (k : Fin sfM.len) (x : Perm (Fin 4)) (g : Fin 24) (h1 : x ∈ sfM.E k)
    (h2 : sfM.f g = x) (h3 : (sfM.L.get k).1 = clo 24 sfT [g]) : zpowers x = sfM.E k := by
  rw [zpowers_eq_closure]
  exact E_closure k _ [g] (by simpa using h1) (by simpa using h2) h3

theorem mem_of (k : Fin sfM.len) (x : Perm (Fin 4))
    (h : ∃ i, sfM.f i = x ∧ sfM.bit k i = true) : x ∈ sfM.E k := h

set_option maxHeartbeats 4000000 in
/-- x.grp.order.subgroup-lattice.17.solution -/
theorem subgroups_of_S4 :
    Nat.card (Subgroup (Perm (Fin 4))) = 30 ∧
    ∃ R : Fin 11 → Subgroup (Perm (Fin 4)),
      -- every subgroup is conjugate to exactly one representative
      (∀ H, ∃! i, ∃ g, H = (R i).map (MulAut.conj g).toMonoidHom) ∧
      -- class sizes and orders
      (∀ i, Nat.card {H : Subgroup (Perm (Fin 4)) // ∃ g, H = (R i).map (MulAut.conj g).toMonoidHom}
        = ![1, 6, 3, 4, 3, 1, 3, 4, 3, 1, 1] i) ∧
      (∀ i, Nat.card (R i) = ![1, 2, 2, 3, 4, 4, 4, 6, 8, 12, 24] i) ∧
      -- the representatives
      (R 0 = ⊥ ∧ R 1 = zpowers (swap 0 1) ∧ R 2 = zpowers (swap 0 1 * swap 2 3) ∧
        R 3 = zpowers c[0, 1, 2] ∧ R 4 = zpowers c[0, 1, 2, 3] ∧
        (R 5 : Set (Perm (Fin 4))) =
          {1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2} ∧
        (R 6 = closure {swap 0 1, swap 2 3} ∧
          (R 6 : Set (Perm (Fin 4))) = {1, swap 0 1, swap 2 3, swap 0 1 * swap 2 3}) ∧
        R 7 = MulAction.stabilizer (Perm (Fin 4)) (3 : Fin 4) ∧
        R 9 = alternatingGroup (Fin 4) ∧ R 10 = ⊤) ∧
      -- isomorphism types
      (IsCyclic (R 1) ∧ IsCyclic (R 2) ∧ IsCyclic (R 3) ∧ IsCyclic (R 4) ∧
        Nonempty (Multiplicative (ZMod 2 × ZMod 2) ≃* R 5) ∧
        Nonempty (Multiplicative (ZMod 2 × ZMod 2) ≃* R 6) ∧
        Nonempty (Perm (Fin 3) ≃* R 7) ∧ Nonempty (DihedralGroup 4 ≃* R 8)) ∧
      -- the normal subgroups
      (∀ H : Subgroup (Perm (Fin 4)), H.Normal ↔ H = R 0 ∨ H = R 5 ∨ H = R 9 ∨ H = R 10) ∧
      -- the chain of normal subgroups {e} < V < A4 < S4
      (R 0 < R 5 ∧ R 5 < R 9 ∧ R 9 < R 10) ∧
      -- the order-8 class: the symmetry groups of the squares on the four points
      (R 8 = closure {[(0 : Fin 4), 1, 2, 3].formPerm, swap 0 2} ∧
        ∀ H : Subgroup (Perm (Fin 4)), (∃ g, H = (R 8).map (MulAut.conj g).toMonoidHom) ↔
          ∃ a b c d : Fin 4, [a, b, c, d].Nodup ∧ H = closure {[a, b, c, d].formPerm, swap a c}) := by
  have sq : closure {[(0 : Fin 4), 1, 2, 3].formPerm, swap 0 2} = sfM.E (rk 8) := by
    have e : ∃ g h : Fin 24, sfM.f g = [(0 : Fin 4), 1, 2, 3].formPerm ∧ sfM.f h = swap 0 2 ∧
        sfM.bit (rk 8) g = true ∧ sfM.bit (rk 8) h = true ∧
        (sfM.L.get (rk 8)).1 = clo 24 sfT [g, h] := by
      decide +kernel
    obtain ⟨g, h, h1, h2, m1, m2, h3⟩ := e
    refine E_closure (rk 8) _ [g, h] ?_ ?_ h3
    · rintro x (rfl | rfl)
      · exact h1 ▸ (sfM.mem_E _ g).2 m1
      · exact h2 ▸ (sfM.mem_E _ h).2 m2
    · intro x hx
      rcases Finset.mem_insert.1 (show x ∈ ({g, h} : Finset (Fin 24)) by simpa using hx) with rfl | hx
      · exact Set.mem_insert_iff.2 (Or.inl h1)
      · rw [Finset.mem_singleton.1 hx]
        exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.2 h2)
  have lt : ∀ a b : Fin sfM.len, (∀ i, sfM.bit a i = true → sfM.bit b i = true) →
      (∃ i, sfM.bit b i = true ∧ ¬ sfM.bit a i = true) → sfM.E a < sfM.E b := by
    intro a b h h'
    refine lt_of_le_of_ne (fun g hg => ?_) fun e => ?_
    · obtain ⟨i, rfl⟩ := sfM.bij.2 g
      rw [sfM.mem_E] at hg ⊢
      exact h i hg
    · obtain ⟨i, hb, ha⟩ := h'
      rw [← sfM.mem_E, ← e, sfM.mem_E] at hb
      exact ha hb
  refine ⟨sfM.card_subgroups.trans (by decide +kernel), fun i => sfM.E (rk i), ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨lt _ _ (by decide +kernel) (by decide +kernel), lt _ _ (by decide +kernel) (by decide +kernel),
      lt _ _ (by decide +kernel) (by decide +kernel)⟩,
    sq.symm, fun H => by
      show (∃ g, H = (sfM.E (rk 8)).map (MulAut.conj g).toMonoidHom) ↔ _
      rw [← sq]; exact square_class H⟩
  · intro H
    obtain ⟨k, rfl⟩ := sfM.exists_eq H
    simp only [sfM.bij.2.exists, sfM.conj_iff _ sfiv_ok, ExistsUnique]
    revert k
    decide +kernel
  · intro i
    have e : {k : Fin sfM.len // ∃ g : Fin 24, ∀ j, sfM.bit (rk i) j = true ↔
          sfM.bit k (Model.cj (T := sfT) sfiv g j) = true} ≃
        {H : Subgroup (Perm (Fin 4)) // ∃ g, H = (sfM.E (rk i)).map (MulAut.conj g).toMonoidHom} :=
      sfM.equiv.subtypeEquiv fun k => by
        rw [sfM.bij.2.exists]
        exact (exists_congr fun g => (sfM.conj_iff _ sfiv_ok (rk i) k g).symm)
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
    clear e
    revert i
    decide +kernel
  · intro i
    rw [sfM.card_E]
    revert i
    decide +kernel
  · have set : ∀ (k : Fin sfM.len) (s : Set (Perm (Fin 4))),
        (∀ i, sfM.bit k i = true ↔ sfM.f i ∈ s) → (sfM.E k : Set (Perm (Fin 4))) = s := by
      intro k s h
      ext g
      obtain ⟨i, rfl⟩ := sfM.bij.2 g
      rw [SetLike.mem_coe, sfM.mem_E]
      exact h i
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · refine (eq_bot_iff_forall _).2 fun g hg => ?_
      obtain ⟨i, rfl⟩ := sfM.bij.2 g
      rw [sfM.mem_E] at hg
      have : ∀ i, sfM.bit (rk 0) i = true → sfM.f i = 1 := by decide +kernel
      exact this i hg
    · exact (E_zpowers (rk 1) _ 6 (mem_of _ _ (by decide +kernel)) (by decide +kernel)
        (by decide +kernel)).symm
    · exact (E_zpowers (rk 2) _ 7 (mem_of _ _ (by decide +kernel)) (by decide +kernel)
        (by decide +kernel)).symm
    · have e : ∃ g : Fin 24, sfM.f g = c[0, 1, 2] ∧ (sfM.L.get (rk 3)).1 = clo 24 sfT [g] := by
        decide +kernel
      obtain ⟨g, h2, h3⟩ := e
      exact (E_zpowers (rk 3) _ g (mem_of _ _ (by decide +kernel)) h2 h3).symm
    · have e : ∃ g : Fin 24, sfM.f g = c[0, 1, 2, 3] ∧ (sfM.L.get (rk 4)).1 = clo 24 sfT [g] := by
        decide +kernel
      obtain ⟨g, h2, h3⟩ := e
      exact (E_zpowers (rk 4) _ g (mem_of _ _ (by decide +kernel)) h2 h3).symm
    · refine set _ _ ?_
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      decide +kernel
    · refine (E_closure (rk 6) _ [6, 1] ?_ ?_ (by decide +kernel)).symm
      · rintro x (rfl | rfl)
        · exact mem_of _ _ (by decide +kernel)
        · exact mem_of _ _ (by decide +kernel)
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        decide +kernel
    · refine set _ _ ?_
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      decide +kernel
    · ext g
      obtain ⟨i, rfl⟩ := sfM.bij.2 g
      rw [sfM.mem_E, MulAction.mem_stabilizer_iff, Perm.smul_def]
      revert i
      decide +kernel
    · ext g
      obtain ⟨i, rfl⟩ := sfM.bij.2 g
      rw [sfM.mem_E, mem_alternatingGroup]
      revert i
      decide +kernel
    · refine (eq_top_iff' _).2 fun g => ?_
      obtain ⟨i, rfl⟩ := sfM.bij.2 g
      rw [sfM.mem_E]
      revert i
      decide +kernel
  · have cyc : ∀ (k : Fin sfM.len) (g : Fin 24), sfM.bit k g = true →
        (sfM.L.get k).1 = clo 24 sfT [g] → IsCyclic (sfM.E k) := by
      intro k g h1 h2
      rw [← E_zpowers k (sfM.f g) g ((sfM.mem_E k g).2 h1) rfl h2]
      infer_instance
    have iso : ∀ (A : Type) [Group A] [Fintype A] (k : Fin sfM.len) (φ : A →* Perm (Fin 4)),
        Function.Injective φ → (∀ a, φ a ∈ sfM.E k) → Nat.card A = Nat.card (sfM.E k) →
        Nonempty (A ≃* sfM.E k) := by
      intro A _ _ k φ inj mem card
      refine ⟨MulEquiv.ofBijective (φ.codRestrict (sfM.E k) mem) ?_⟩
      exact (Nat.bijective_iff_injective_and_card _).2
        ⟨fun a b h => inj (congrArg Subtype.val h), card⟩
    have mem : ∀ (A : Type) [Group A] (k : Fin sfM.len) (φ : A →* Perm (Fin 4)),
        (∀ a, ∃ i, sfM.f i = φ a ∧ sfM.bit k i = true) → ∀ a, φ a ∈ sfM.E k :=
      fun A _ k φ h a => h a
    let klein : ∀ (a b : Perm (Fin 4)),
        (∀ x y : Multiplicative (ZMod 2 × ZMod 2),
          a ^ (x * y).toAdd.1.val * b ^ (x * y).toAdd.2.val =
          a ^ x.toAdd.1.val * b ^ x.toAdd.2.val * (a ^ y.toAdd.1.val * b ^ y.toAdd.2.val)) →
        Multiplicative (ZMod 2 × ZMod 2) →* Perm (Fin 4) := fun a b h =>
      MonoidHom.mk' (fun x => a ^ x.toAdd.1.val * b ^ x.toAdd.2.val) h
    have card4 : Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 := by simp
    refine ⟨cyc _ 6 (by decide +kernel) (by decide +kernel),
      cyc _ 7 (by decide +kernel) (by decide +kernel), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have e : ∃ g : Fin 24, sfM.bit (rk 3) g = true ∧ (sfM.L.get (rk 3)).1 = clo 24 sfT [g] := by
        decide +kernel
      obtain ⟨g, h1, h2⟩ := e
      exact cyc _ g h1 h2
    · have e : ∃ g : Fin 24, sfM.bit (rk 4) g = true ∧ (sfM.L.get (rk 4)).1 = clo 24 sfT [g] := by
        decide +kernel
      obtain ⟨g, h1, h2⟩ := e
      exact cyc _ g h1 h2
    · refine iso _ (rk 5) (klein (swap 0 1 * swap 2 3) (swap 0 2 * swap 1 3) (by decide +kernel))
        ?_ (mem _ _ _ ?_) ?_
      · unfold Function.Injective klein; decide +kernel
      · unfold klein; decide +kernel
      · rw [card4, sfM.card_E]; decide +kernel
    · refine iso _ (rk 6) (klein (swap 0 1) (swap 2 3) (by decide +kernel)) ?_ (mem _ _ _ ?_) ?_
      · unfold Function.Injective klein; decide +kernel
      · unfold klein; decide +kernel
      · rw [card4, sfM.card_E]; decide +kernel
    · let φ : Perm (Fin 3) →* Perm (Fin 4) := Perm.extendDomainHom (finSuccAboveEquiv (3 : Fin 4))
      refine iso _ (rk 7) φ (Perm.extendDomainHom_injective _) (mem _ _ _ ?_) ?_
      · have : ∀ a : Perm (Fin 3), φ a 3 = 3 := fun a =>
          Perm.extendDomain_apply_not_subtype _ _ (by simp)
        intro a
        obtain ⟨i, hi⟩ := sfM.bij.2 (φ a)
        refine ⟨i, hi, ?_⟩
        have key : ∀ i, sfM.f i 3 = 3 → sfM.bit (rk 7) i = true := by decide +kernel
        exact key i (by rw [hi]; exact this a)
      · rw [Nat.card_perm, Nat.card_fin, sfM.card_E]; decide +kernel
    · have e : (fun r s : Fin 24 => (∀ i j : ZMod 4,
          sfM.f r ^ (i + j).val = sfM.f r ^ i.val * sfM.f r ^ j.val ∧
          sfM.f s * sfM.f r ^ (j - i).val = sfM.f r ^ i.val * (sfM.f s * sfM.f r ^ j.val) ∧
          sfM.f s * sfM.f r ^ (i + j).val = sfM.f s * sfM.f r ^ i.val * sfM.f r ^ j.val ∧
          sfM.f r ^ (j - i).val = sfM.f s * sfM.f r ^ i.val * (sfM.f s * sfM.f r ^ j.val)) ∧
          (∀ i j : ZMod 4, (sfM.f r ^ i.val = sfM.f r ^ j.val → i = j) ∧
            sfM.f r ^ i.val ≠ sfM.f s * sfM.f r ^ j.val) ∧
          (∀ i : ZMod 4, (∃ k, sfM.f k = sfM.f r ^ i.val ∧ sfM.bit (rk 8) k = true) ∧
            (∃ k, sfM.f k = sfM.f s * sfM.f r ^ i.val ∧ sfM.bit (rk 8) k = true))) 9 5 := by
        refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
      obtain ⟨hom, inj, hm⟩ := e
      let r : Fin 24 := 9
      let s : Fin 24 := 5
      replace hom : ∀ i j : ZMod 4,
          sfM.f r ^ (i + j).val = sfM.f r ^ i.val * sfM.f r ^ j.val ∧
          sfM.f s * sfM.f r ^ (j - i).val = sfM.f r ^ i.val * (sfM.f s * sfM.f r ^ j.val) ∧
          sfM.f s * sfM.f r ^ (i + j).val = sfM.f s * sfM.f r ^ i.val * sfM.f r ^ j.val ∧
          sfM.f r ^ (j - i).val = sfM.f s * sfM.f r ^ i.val * (sfM.f s * sfM.f r ^ j.val) := hom
      replace inj : ∀ i j : ZMod 4, (sfM.f r ^ i.val = sfM.f r ^ j.val → i = j) ∧
          sfM.f r ^ i.val ≠ sfM.f s * sfM.f r ^ j.val := inj
      replace hm : ∀ i : ZMod 4,
          (∃ k, sfM.f k = sfM.f r ^ i.val ∧ sfM.bit (rk 8) k = true) ∧
          (∃ k, sfM.f k = sfM.f s * sfM.f r ^ i.val ∧ sfM.bit (rk 8) k = true) := hm
      let F : DihedralGroup 4 → Perm (Fin 4) := fun
        | .r i => sfM.f r ^ (i : ZMod 4).val
        | .sr i => sfM.f s * sfM.f r ^ (i : ZMod 4).val
      let φ : DihedralGroup 4 →* Perm (Fin 4) := MonoidHom.mk' F (by
        rintro (i | i) (j | j)
        · exact (hom i j).1
        · exact (hom i j).2.1
        · exact (hom i j).2.2.1
        · exact (hom i j).2.2.2)
      refine iso _ (rk 8) φ ?_ (mem _ _ _ ?_) ?_
      · rintro (i | i) (j | j) h
        · exact congrArg _ ((inj i j).1 h)
        · exact absurd h (inj i j).2
        · exact absurd h.symm (inj j i).2
        · exact congrArg _ ((inj i j).1 (mul_left_cancel (show sfM.f s * sfM.f r ^ (i : ZMod 4).val =
            sfM.f s * sfM.f r ^ (j : ZMod 4).val from h)))
      · rintro (i | i)
        · exact (hm i).1
        · exact (hm i).2
      · rw [Nat.card_eq_fintype_card, DihedralGroup.card, sfM.card_E]; decide +kernel
  · intro H
    obtain ⟨k, rfl⟩ := sfM.exists_eq H
    rw [sfM.normal_iff _ sfiv_ok]
    simp only [sfM.E_inj.eq_iff]
    revert k
    decide +kernel

/-- x.grp.order.subgroup-lattice.17.solution: the members of each class, and the element counts. -/
theorem members_of_classes :
    (∀ (σ : Perm (Fin 4)) (H : Subgroup (Perm (Fin 4))),
      (∃ g, H = (zpowers σ).map (MulAut.conj g).toMonoidHom) ↔
        ∃ τ : Perm (Fin 4), τ.cycleType = σ.cycleType ∧ H = zpowers τ) ∧
    ((swap 0 1 : Perm (Fin 4)).cycleType = {2} ∧
      (swap 0 1 * swap 2 3 : Perm (Fin 4)).cycleType = {2, 2} ∧
      (c[0, 1, 2] : Perm (Fin 4)).cycleType = {3} ∧
      (c[0, 1, 2, 3] : Perm (Fin 4)).cycleType = {4}) ∧
    (∀ H : Subgroup (Perm (Fin 4)),
      (∃ g, H = (closure {swap 0 1, swap 2 3}).map (MulAut.conj g).toMonoidHom) ↔
        ∃ a b c d : Fin 4, [a, b, c, d].Nodup ∧ H = closure {swap a b, swap c d}) ∧
    (∀ H : Subgroup (Perm (Fin 4)),
      (∃ g, H = (MulAction.stabilizer (Perm (Fin 4)) (3 : Fin 4)).map
        (MulAut.conj g).toMonoidHom) ↔ ∃ x : Fin 4, H = MulAction.stabilizer (Perm (Fin 4)) x) := by
  have t : ∀ a b : Fin 4, a ≠ b → (swap a b : Perm (Fin 4)).cycleType = {2} := fun a b h =>
    (isCycle_swap h).cycleType.trans (by rw [card_supportFinset_swap h])
  have three : (c[0, 1, 2] : Perm (Fin 4)).cycleType = {3} :=
    (card_supportFinset_eq_three_iff.1 (by decide +kernel)).cycleType
  have four : (c[0, 1, 2, 3] : Perm (Fin 4)).cycleType = {4} := by
    have h : (c[0, 1, 2, 3] : Perm (Fin 4)).IsCycle := by
      have nd : [(0 : Fin 4), 1, 2, 3].Nodup := by decide
      exact List.isCycle_formPerm nd (by decide)
    rw [h.cycleType]
    have : (c[0, 1, 2, 3] : Perm (Fin 4)).supportFinset.card = 4 := by decide +kernel
    rw [this]
  refine ⟨cyclic_class, ⟨t 0 1 (by decide), ?_, three, four⟩, klein_class, stabilizer_class⟩
  have d : Disjoint (swap 0 1 : Perm (Fin 4)) (swap 2 3) := by
    unfold Perm.Disjoint; decide +kernel
  rw [d.cycleType_mul, t 0 1 (by decide), t 2 3 (by decide)]
  rfl

end Arche.Lessons.Sol.L2.B32
