import Arche.Lessons.Next.N13Memory.DivisibleByThree

namespace Arche.Lessons.Next.N13Memory.DigitGroup

open Arche.Lessons.Automata.Divisible (Word value digit represent)
open DivisibleByThree (remainders)

variable {m : ℕ}

/-- The map `x ↦ x·u` of a word on the remainders modulo `m`, where
`x·0 = 2x` and `x·1 = 2x+1`. -/
def act (m : ℕ) (u : Word) (x : ZMod m) : ZMod m := (remainders m).evalFrom x u

lemma act_digit (u : Word) (a : Fin 2) (x : ZMod m) :
    act m (u ++ [a]) x = 2 * act m u x + (a.val : ZMod m) := by
  simp [act, remainders]

lemma act_append (u v : Word) (x : ZMod m) : act m (u ++ v) x = act m v (act m u x) :=
  DFA.evalFrom_of_append _ _ _ _

/-- Step 1. -/
lemma formula (u : Word) (x : ZMod m) :
    act m u x = 2 ^ u.length * x + (value u : ZMod m) := by
  induction u using List.reverseRecOn with
  | nil => simp [act, value]
  | append_singleton u a ih =>
    rw [act_digit, ih, digit, List.length_append, List.length_singleton, pow_succ]
    push_cast
    ring

/-- The number `k` of the text. -/
def Least (m k : ℕ) : Prop := IsLeast {k | 1 ≤ k ∧ 2 ^ k ≡ 1 [MOD m]} k

lemma exists_least (odd : Odd m) : ∃ k, Least m k := by
  have h : ∃ k, 1 ≤ k ∧ 2 ^ k ≡ 1 [MOD m] :=
    ⟨m.totient, Nat.totient_pos.mpr odd.pos,
      Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr odd)⟩
  classical
  exact ⟨Nat.find h, Nat.find_spec h, fun _ hk => Nat.find_min' h hk⟩

lemma Least.pow {k : ℕ} (h : Least m k) : (2 : ZMod m) ^ k = 1 := by
  have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h.1.2
  simpa using this

lemma Least.mod {k : ℕ} (h : Least m k) (n : ℕ) : (2 : ZMod m) ^ (n % k) = 2 ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n k, pow_add, pow_mul, h.pow, one_pow, mul_one]

/-- Step 2: which maps occur. -/
lemma occur (odd : Odd m) {k : ℕ} (h : Least m k) :
    Set.range (act m) = {f | ∃ j < k, ∃ c < m, f = fun x => 2 ^ j * x + (c : ZMod m)} := by
  have kpos : 0 < k := h.1.1
  ext f
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨u.length % k, Nat.mod_lt _ kpos, value u % m, Nat.mod_lt _ odd.pos, ?_⟩
    funext x
    rw [formula, h.mod, ZMod.natCast_mod]
  · rintro ⟨j, -, c, hc, rfl⟩
    -- a length `n` with the remainder `j` and `2 ^ n > c`
    have big : c < 2 ^ (j + k * m) :=
      hc.trans (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by norm_num)
        ((Nat.le_mul_of_pos_left m kpos).trans (Nat.le_add_left _ _))))
    obtain ⟨w, hw, e⟩ := represent _ c big
    refine ⟨w, ?_⟩
    funext x
    rw [formula, hw, e, pow_add, pow_mul, h.pow, one_pow, mul_one]

lemma unit (odd : Odd m) : IsUnit (2 : ZMod m) := by
  have := (ZMod.isUnit_iff_coprime 2 m).mpr (Nat.coprime_two_left.mpr odd)
  simpa using this

/-- Step 3: the pair `(j,c)` is determined by the map. -/
lemma determined (odd : Odd m) {k : ℕ} (h : Least m k) {i j : ℕ} (hi : i < k) (hj : j < k)
    {c d : ZMod m} (e : ∀ x : ZMod m, 2 ^ i * x + c = 2 ^ j * x + d) : i = j ∧ c = d := by
  have cd : c = d := by simpa using e 0
  have p : (2 : ZMod m) ^ i = 2 ^ j := by simpa [cd] using e 1
  refine ⟨?_, cd⟩
  -- distinct powers, since `2` has an inverse and `k` is smallest
  have key : ∀ {i j : ℕ}, i < j → j < k → (2 : ZMod m) ^ i = 2 ^ j → False := by
    intro i j lt hj p
    have one : (2 : ZMod m) ^ (j - i) = 1 := by
      apply ((unit odd).pow i).mul_left_cancel
      rw [← pow_add, Nat.add_sub_cancel' lt.le, mul_one, p]
    have cong : 2 ^ (j - i) ≡ 1 [MOD m] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      simpa using one
    have := h.2 ⟨by omega, cong⟩
    omega
  rcases lt_trichotomy i j with l | l | l
  · exact (key l hj p).elim
  · exact l
  · exact (key l hi p.symm).elim

lemma bijective (odd : Odd m) (u : Word) : Function.Bijective (act m u) := by
  have : NeZero m := ⟨odd.pos.ne'⟩
  refine Finite.injective_iff_bijective.mp fun x y e => ?_
  rw [formula, formula] at e
  exact ((unit odd).pow _).mul_left_cancel (add_right_cancel e)

/-- The maps of words as a group of permutations of the remainders: closed since words
can be put one after the other, and with inverses that are powers. -/
def digitGroup (odd : Odd m) : Subgroup (Equiv.Perm (ZMod m)) where
  carrier := {f | (f : ZMod m → ZMod m) ∈ Set.range (act m)}
  one_mem' := ⟨[], rfl⟩
  mul_mem' := by
    rintro f g ⟨u, hu⟩ ⟨v, hv⟩
    refine ⟨v ++ u, ?_⟩
    funext x
    rw [act_append, hu, hv]
    rfl
  inv_mem' := by
    intro f hf
    have : NeZero m := ⟨odd.pos.ne'⟩
    have powers : ∀ n : ℕ, ((f ^ n : Equiv.Perm (ZMod m)) : ZMod m → ZMod m) ∈
        Set.range (act m) := by
      intro n
      induction n with
      | zero => exact ⟨[], rfl⟩
      | succ n ih =>
        obtain ⟨u, hu⟩ := hf
        obtain ⟨v, hv⟩ := ih
        refine ⟨u ++ v, ?_⟩
        funext x
        rw [act_append, hu, hv, pow_succ]
        rfl
    have inv : f⁻¹ = f ^ (orderOf f - 1) := by
      refine inv_eq_of_mul_eq_one_left ?_
      rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos f), pow_orderOf_eq_one]
    change ((f⁻¹ : Equiv.Perm (ZMod m)) : ZMod m → ZMod m) ∈ Set.range (act m)
    rw [inv]
    exact powers _

lemma mem (odd : Odd m) (f : Equiv.Perm (ZMod m)) :
    f ∈ digitGroup odd ↔ ∃ u, act m u = f := Iff.rfl

/-- The elements of the group are the maps of the words, all of them. -/
lemma elements (odd : Odd m) :
    (fun f : Equiv.Perm (ZMod m) => (f : ZMod m → ZMod m)) '' (digitGroup odd) =
      Set.range (act m) := by
  ext g
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact hf
  · rintro ⟨u, rfl⟩
    exact ⟨Equiv.ofBijective _ (bijective odd u), ⟨u, rfl⟩, rfl⟩

/-- Step 3: the order. -/
lemma order (odd : Odd m) {k : ℕ} (h : Least m k) : Nat.card (digitGroup odd) = k * m := by
  have : NeZero m := ⟨odd.pos.ne'⟩
  have all (p : Fin k × Fin m) : ∃ f : digitGroup odd,
      ∀ x, f.val x = 2 ^ p.1.val * x + (p.2.val : ZMod m) := by
    have : (fun x : ZMod m => 2 ^ p.1.val * x + (p.2.val : ZMod m)) ∈ Set.range (act m) := by
      rw [occur odd h]
      exact ⟨_, p.1.isLt, _, p.2.isLt, rfl⟩
    rw [← elements odd] at this
    obtain ⟨f, hf, e⟩ := this
    exact ⟨⟨f, hf⟩, congrFun e⟩
  choose F hF using all
  have bij : Function.Bijective F := by
    constructor
    · rintro ⟨i, c⟩ ⟨j, d⟩ e
      obtain ⟨a, b⟩ := determined odd h i.isLt j.isLt
        (fun x => (hF (i, c) x).symm.trans ((congrArg (fun f => f.val x) e).trans (hF (j, d) x)))
      rw [ZMod.natCast_eq_natCast_iff'] at b
      rw [Nat.mod_eq_of_lt c.isLt, Nat.mod_eq_of_lt d.isLt] at b
      exact Prod.ext (Fin.ext a) (Fin.ext b)
    · rintro ⟨f, hf⟩
      have g : (f : ZMod m → ZMod m) ∈ Set.range (act m) := hf
      rw [occur odd h] at g
      obtain ⟨j, hj, c, hc, e⟩ := g
      refine ⟨(⟨j, hj⟩, ⟨c, hc⟩), Subtype.ext (Equiv.ext fun x => ?_)⟩
      rw [hF, e]
  rw [← Nat.card_congr (Equiv.ofBijective F bij)]
  simp

/-- Step 4: `01` and `10` give `4x+1` and `4x+2`. -/
lemma two_words (x : ZMod m) :
    act m [0, 1] x = 4 * x + 1 ∧ act m [1, 0] x = 4 * x + 2 := by
  constructor
  · rw [formula]; norm_num [value]
  · rw [formula]; norm_num [value]

lemma commuting (odd : Odd m) :
    (∀ f ∈ digitGroup odd, ∀ g ∈ digitGroup odd, f * g = g * f) ↔ m = 1 := by
  constructor
  · intro h
    let f (a : Fin 2) := Equiv.ofBijective _ (bijective odd [a])
    have e := h (f 1) ⟨[1], rfl⟩ (f 0) ⟨[0], rfl⟩
    have e0 : act m [0, 1] 0 = act m [1, 0] 0 := by
      rw [show ([0, 1] : Word) = [0] ++ [1] from rfl, show ([1, 0] : Word) = [1] ++ [0] from rfl,
        act_append, act_append]
      exact congrArg (fun p : Equiv.Perm (ZMod m) => p 0) e
    rw [(two_words 0).1, (two_words 0).2] at e0
    have z : ((1 : ℕ) : ZMod m) = 0 := by
      push_cast
      linear_combination -e0
    exact Nat.dvd_one.mp ((ZMod.natCast_eq_zero_iff _ _).mp z)
  · rintro rfl f - g -
    exact Equiv.ext fun x => Subsingleton.elim _ _

lemma least_seven : Least 7 3 := by
  refine ⟨⟨by norm_num, by decide⟩, ?_⟩
  rintro n ⟨h, e⟩
  by_contra lt
  have : n = 1 ∨ n = 2 := by omega
  rcases this with rfl | rfl <;> exact absurd e (by decide)

/-- x.logic.finite.digit-group.solution -/
theorem cert :
    (∀ (m : ℕ) (u : Word) (x : ZMod m), act m u x = 2 ^ u.length * x + (value u : ZMod m)) ∧
    (∀ (m : ℕ) (odd : Odd m),
      (∃ k, Least m k) ∧
      -- the group consists of the maps of all words
      (fun f : Equiv.Perm (ZMod m) => (f : ZMod m → ZMod m)) '' (digitGroup odd) =
        Set.range (act m) ∧
      (∀ k, Least m k →
        Set.range (act m) =
          {f | ∃ j < k, ∃ c < m, f = fun x => 2 ^ j * x + (c : ZMod m)} ∧
        Nat.card (digitGroup odd) = k * m) ∧
      ((∀ f ∈ digitGroup odd, ∀ g ∈ digitGroup odd, f * g = g * f) ↔ m = 1)) ∧
    Least 7 3 ∧ Nat.card (digitGroup (m := 7) (by decide)) = 21 :=
  ⟨fun _ => formula, fun _ odd => ⟨exists_least odd, elements odd,
    fun _ h => ⟨occur odd h, order odd h⟩, commuting odd⟩, least_seven, order _ least_seven⟩

end Arche.Lessons.Next.N13Memory.DigitGroup
