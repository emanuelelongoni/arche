import Arche.Developments.ActionsLucasCongruenceRingsOfBeads.Check03
import Arche.Drills.Items.Colourings
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.NumberTheory.Wilson
import Mathlib.Tactic

/-! Certificates for the fixed drills of `dev.grp.actions.lucas-congruence.rings-of-beads`.

An arrangement of beads on a ring with `n` places is a map from `ZMod n` to the set of colours, and
`Same (Turns n)` says that a turn carries the one arrangement to the other; both are from the drills on
colourings. A tour of `n` points is a permutation of `ZMod n` that is one cycle and leaves no point in
its place; it sends each point to the next one on the tour, so it does not say where the tour starts.
This and the turn of the circle by one place are from the third check of the reading. -/

set_option autoImplicit false

namespace Arche.Drills.Items.RingsOfBeads

open Colourings
open Arche.Developments.ActionsLucasCongruenceRingsOfBeads.Check03 (IsTour isTour_iff)

/-! ### How many rings? -/

/-- The number of different rings with `n` beads and colours from `C`, if a ring may be turned but not
turned over. -/
noncomputable def rings (n : ℕ) (C : Type*) : ℕ :=
  kinds (Turns n) (fun _ : ZMod n → C => True)

/-- The family of an arrangement: everything that the turns make of it. -/
def family {n : ℕ} {C : Type*} (c : ZMod n → C) : Set (ZMod n → C) := {d | Same (Turns n) c d}

/-- All beads have one colour. -/
def OneColour {n : ℕ} {C : Type*} (c : ZMod n → C) : Prop := ∀ x y, c x = c y

theorem family_eq {n : ℕ} {C : Type*} (c : ZMod n → C) :
    family c = Set.range fun (j x : ZMod n) => c (x - j) := by
  ext d
  constructor
  · rintro ⟨g, h⟩
    refine ⟨g.toAdd, funext fun x => ?_⟩
    refine (h _).symm.trans (congrArg d ?_)
    exact add_sub_cancel g.toAdd x
  · rintro ⟨j, rfl⟩
    exact ⟨turn j, fun x => congrArg c (add_sub_cancel_left j x)⟩

/-- An arrangement of one colour is alone in its family. -/
theorem family_one {n : ℕ} {C : Type*} (c : ZMod n → C) (h : OneColour c) : family c = {c} := by
  rw [family_eq]
  ext d
  constructor
  · rintro ⟨j, rfl⟩
    exact funext fun x => h _ _
  · rintro rfl
    exact ⟨0, funext fun x => h _ _⟩

/-- With a prime number of beads every other arrangement belongs to a family of `p`. -/
theorem family_prime {p : ℕ} (hp : p.Prime) {C : Type*} (c : ZMod p → C) (h : ¬ OneColour c) :
    (family c).ncard = p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [family_eq, ← Set.image_univ, Set.ncard_image_of_injective, Set.ncard_univ, Nat.card_zmod]
  intro j k e
  by_contra ne
  have d0 : k - j ≠ 0 := sub_ne_zero.2 (Ne.symm ne)
  have step : ∀ x, c (x + (k - j)) = c x := by
    intro x
    have := congrFun e (x + k)
    simp only [add_sub_cancel_right] at this
    rw [← this, add_sub_assoc]
  have walk : ∀ (m : ℕ) (x : ZMod p), c (x + m * (k - j)) = c x := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ m ih => intro x; rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, step, ih]
  refine h fun x y => ?_
  have := walk ((y - x) / (k - j)).val x
  rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ d0, add_sub_cancel] at this
  exact this.symm

/-- The rings with a prime number of beads: the arrangements that are not of one colour are divided by
`p`, and those of one colour are added. -/
theorem rings_prime {p : ℕ} (hp : p.Prime) (C : Type*) [Finite C] :
    p ∣ Nat.card C ^ p - Nat.card C ∧
      rings p C = (Nat.card C ^ p - Nat.card C) / p + Nat.card C := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have key : p * rings p C + Nat.card C = Nat.card C ^ p + p * Nat.card C := by
    have h := necklace_count p C
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.succ_pred_prime hp).symm⟩
    rw [Finset.sum_range_succ', Nat.gcd_zero_right, Finset.sum_congr rfl
      (g := fun _ => Nat.card C) fun j hj => by
        have h1 : (q + 1).gcd (j + 1) = 1 := (Nat.coprime_of_lt_prime (Nat.succ_ne_zero j)
          (Nat.succ_lt_succ (Finset.mem_range.1 hj)) hp)
        rw [h1, pow_one]] at h
    rw [rings, h]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    ring
  have le : Nat.card C ≤ Nat.card C ^ p := Nat.le_self_pow hp.ne_zero _
  have le' : Nat.card C ≤ rings p C := by
    refine Nat.le_of_mul_le_mul_left ?_ hp.pos
    omega
  have e : Nat.card C ^ p - Nat.card C = p * (rings p C - Nat.card C) := by
    rw [Nat.mul_sub]; omega
  refine ⟨⟨_, e⟩, ?_⟩
  rw [e, Nat.mul_div_cancel_left _ hp.pos, Nat.sub_add_cancel le']

/-- Drill `dev.grp.actions.lucas-congruence.rings-of-beads/three-rings`, for every set `C` of two and
every set `D` of four colours. Then the general rule behind the explanation, for every prime number `p`
of beads and every finite set of `a` colours: there are `a ^ p` arrangements and `a` of them are of one
colour, each of these is alone, every other one belongs to a family of `p`, and there are
`(a ^ p - a) / p + a` rings, where the division comes out even. The last part is the sums. -/
theorem three_rings :
    (∀ C D : Type*, Nat.card C = 2 → Nat.card D = 4 →
      rings 7 C = 20 ∧ rings 5 C = 8 ∧ rings 3 D = 24) ∧
    (∀ (p : ℕ) (C : Type*) [Finite C], p.Prime →
      Nat.card (ZMod p → C) = Nat.card C ^ p ∧
      Nat.card {c : ZMod p → C // OneColour c} = Nat.card C ∧
      (∀ c : ZMod p → C, OneColour c → family c = {c}) ∧
      (∀ c : ZMod p → C, ¬ OneColour c → (family c).ncard = p) ∧
      p ∣ Nat.card C ^ p - Nat.card C ∧
      rings p C = (Nat.card C ^ p - Nat.card C) / p + Nat.card C) ∧
    ((2 ^ 7 = 128 ∧ (128 - 2) / 7 + 2 = 20) ∧ (2 ^ 5 = 32 ∧ (32 - 2) / 5 + 2 = 8) ∧
      (4 ^ 3 = 64 ∧ (64 - 4) / 3 + 4 = 24)) := by
  refine ⟨fun C D two four => ?_, fun p C _ hp => ?_, by decide⟩
  · have : Finite C := Nat.finite_of_card_ne_zero (by omega)
    have : Finite D := Nat.finite_of_card_ne_zero (by omega)
    rw [(rings_prime (by decide : Nat.Prime 7) C).2, (rings_prime (by decide : Nat.Prime 5) C).2,
      (rings_prime (by decide : Nat.Prime 3) D).2, two, four]
    decide
  · have : NeZero p := ⟨hp.ne_zero⟩
    refine ⟨by rw [Nat.card_fun, Nat.card_zmod], ?_, family_one, family_prime hp, rings_prime hp C⟩
    exact Nat.card_congr
      { toFun := fun c => c.1 0
        invFun := fun a => ⟨fun _ => a, fun _ _ => rfl⟩
        left_inv := fun c => Subtype.ext (funext fun x => c.2 0 x)
        right_inv := fun _ => rfl }

/-! ### Remainders of powers -/

/-- Fermat's congruence for every whole number, negative ones included. -/
theorem fermat {p : ℕ} (hp : p.Prime) (a : ℤ) : a ^ p ≡ a [ZMOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  exact ZMod.pow_card _

theorem fermat_nat {p : ℕ} (hp : p.Prime) (a : ℕ) : a ^ p ≡ a [MOD p] := by
  rw [← Int.natCast_modEq_iff]
  exact mod_cast fermat hp a

/-- Drill `dev.grp.actions.lucas-congruence.rings-of-beads/remainder-of-a-power`. The remainders are
found with Fermat's congruence, which is the second part, for every prime `p` and every whole number `a`.
The third part is the step from `3 ^ 10` to `3 ^ 2`. The last part refutes that `a ^ p` is always a
multiple of `p`: this is so exactly when `a` is a multiple of `p`. -/
theorem remainder_of_a_power :
    (2 ^ 7 % 7 = 2 ∧ 10 ^ 11 % 11 = 10 ∧ 5 ^ 3 % 3 = 2 ∧ 3 ^ 10 % 5 = 4) ∧
    (∀ (p : ℕ) (a : ℤ), p.Prime → a ^ p ≡ a [ZMOD p]) ∧
    (3 ^ 10 = (3 ^ 5) ^ 2 ∧ (3 ^ 5) ^ 2 ≡ 3 ^ 2 [MOD 5] ∧ 3 ^ 2 = 9 ∧ 9 % 5 = 4 ∧ 5 % 3 = 2) ∧
    (∀ (p : ℕ) (a : ℤ), p.Prime → ((p : ℤ) ∣ a ^ p ↔ (p : ℤ) ∣ a)) := by
  have h5 : (3 ^ 5) ^ 2 ≡ 3 ^ 2 [MOD 5] := (fermat_nat (by decide : Nat.Prime 5) 3).pow 2
  refine ⟨⟨fermat_nat (by decide : Nat.Prime 7) 2, fermat_nat (by decide : Nat.Prime 11) 10,
    fermat_nat (by decide : Nat.Prime 3) 5, ?_⟩, fun p a hp => fermat hp a,
    ⟨by rw [← pow_mul], h5, by decide, by decide, by decide⟩,
    fun p a hp => (fermat hp a).dvd_iff⟩
  rw [show 10 = 5 * 2 from rfl, pow_mul]
  exact h5

/-! ### Whole columns -/

/-- Things in a table with `n` rows and `a` columns. -/
abbrev Table (n a : ℕ) := ZMod n × Fin a

/-- Every column turns: each thing moves down one place, and the last one goes to the top. -/
def turnColumns (n a : ℕ) : Equiv.Perm (Table n a) := (Equiv.addRight 1).prodCongr (Equiv.refl _)

/-- The choice `S` does not change when the columns turn. -/
def Stays {n a : ℕ} (S : Finset (Table n a)) : Prop := S.map (turnColumns n a).toEmbedding = S

/-- The choices that do not change are those that consist of whole columns. -/
theorem stays_iff {n a : ℕ} [NeZero n] (S : Finset (Table n a)) :
    Stays S ↔ ∃ T : Finset (Fin a), S = Finset.univ ×ˢ T := by
  constructor
  · intro h
    have step : ∀ (r : ZMod n) (c : Fin a), (r, c) ∈ S → (r + 1, c) ∈ S := by
      intro r c hr
      have := Finset.mem_map_of_mem (turnColumns n a).toEmbedding hr
      rw [h] at this
      exact this
    have walk : ∀ (m : ℕ) (r : ZMod n) (c : Fin a), (r, c) ∈ S → (r + m, c) ∈ S := by
      intro m r c hr
      induction m with
      | zero => simpa using hr
      | succ m ih => rw [Nat.cast_succ, ← add_assoc]; exact step _ _ ih
    refine ⟨Finset.univ.filter fun c => (0, c) ∈ S, ?_⟩
    ext ⟨r, c⟩
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · intro hr
      simpa using walk (-r).val r c hr
    · intro h0
      simpa using walk r.val 0 c h0
  · rintro ⟨T, rfl⟩
    ext ⟨r, c⟩
    simp [turnColumns, Finset.mem_map_equiv, Equiv.prodCongr_symm]

/-- The number of unchanged choices of `n * b` things is the number of ways to choose `b` columns. -/
theorem card_stays (n a b : ℕ) [NeZero n] :
    Nat.card {S : Finset (Table n a) // S.card = n * b ∧ Stays S} = a.choose b := by
  have size : ∀ T : Finset (Fin a), ((Finset.univ : Finset (ZMod n)) ×ˢ T).card = n * T.card := by
    intro T; rw [Finset.card_product, Finset.card_univ, ZMod.card]
  have : Nat.card {T : Finset (Fin a) // T.card = b} = a.choose b := by
    rw [Nat.card_eq_fintype_card, Fintype.card_finset_len, Fintype.card_fin]
  rw [← this]
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (fun T => ⟨Finset.univ ×ˢ T.1, by rw [size, T.2], (stays_iff _).2 ⟨T.1, rfl⟩⟩) ⟨?_, ?_⟩)
  · intro T U e
    have e := congrArg (fun S => S.1) e
    apply Subtype.ext
    ext c
    simpa using Finset.ext_iff.1 e (0, c)
  · rintro ⟨S, h, h'⟩
    obtain ⟨T, rfl⟩ := (stays_iff S).1 h'
    rw [size] at h
    exact ⟨⟨T, Nat.eq_of_mul_eq_mul_left (NeZero.pos n) h⟩, rfl⟩

/-- If `p` does not divide the number of chosen things, the coefficient is a multiple of `p`. -/
theorem dvd_choose {p : ℕ} (hp : p.Prime) (a k : ℕ) (h : ¬ p ∣ k) : p ∣ (p * a).choose k := by
  have : Fact p.Prime := ⟨hp⟩
  have := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := p * a) (k := k) (p := p)
  rw [Nat.mul_mod_right, Nat.choose_eq_zero_of_lt
    (Nat.pos_of_ne_zero fun e => h (Nat.dvd_of_mod_eq_zero e)), zero_mul] at this
  exact (Nat.modEq_zero_iff_dvd).1 this

/-- Drill `dev.grp.actions.lucas-congruence.rings-of-beads/multiples-of-five`. The first, the third and
the fifth coefficient are multiples of `5`, the second and the fourth are not. Then the reasons, for a
table with any number `n ≥ 1` of rows: a choice does not change when the columns turn exactly when it
consists of whole columns, and there are `a.choose b` such choices of `n * b` things and none of a number
of things that is not a multiple of `n`. For a prime `p` this gives the general rule. The last part is
the remainders of the two coefficients that are not multiples of `5`. -/
theorem multiples_of_five :
    (5 ∣ Nat.choose 10 3 ∧ ¬ 5 ∣ Nat.choose 10 5 ∧ 5 ∣ Nat.choose 25 7 ∧ ¬ 5 ∣ Nat.choose 15 10 ∧
      5 ∣ Nat.choose 20 12) ∧
    (∀ (n a : ℕ) [NeZero n],
      (∀ S : Finset (Table n a), Stays S ↔ ∃ T : Finset (Fin a), S = Finset.univ ×ˢ T) ∧
      (∀ S : Finset (Table n a), ¬ n ∣ S.card → ¬ Stays S) ∧
      ∀ b, Nat.card {S : Finset (Table n a) // S.card = n * b ∧ Stays S} = a.choose b) ∧
    (∀ p a : ℕ, p.Prime → (∀ k, ¬ p ∣ k → p ∣ (p * a).choose k) ∧
      ∀ b, (p * a).choose (p * b) ≡ a.choose b [MOD p]) ∧
    (Nat.choose 10 5 ≡ Nat.choose 2 1 [MOD 5] ∧ Nat.choose 2 1 = 2 ∧
      Nat.choose 15 10 ≡ Nat.choose 3 2 [MOD 5] ∧ Nat.choose 3 2 = 3) := by
  have h5 : Nat.Prime 5 := by decide
  have strike : ∀ p a b : ℕ, p.Prime → (p * a).choose (p * b) ≡ a.choose b [MOD p] :=
    fun p a b hp => have : Fact p.Prime := ⟨hp⟩; Choose.choose_mul_mul_modEq_choose_nat
  have s1 : Nat.choose 10 5 ≡ Nat.choose 2 1 [MOD 5] := strike 5 2 1 h5
  have s2 : Nat.choose 15 10 ≡ Nat.choose 3 2 [MOD 5] := strike 5 3 2 h5
  refine ⟨⟨dvd_choose h5 2 3 (by decide), ?_, dvd_choose h5 5 7 (by decide), ?_,
    dvd_choose h5 4 12 (by decide)⟩, fun n a _ => ⟨stays_iff, ?_, fun b => card_stays n a b⟩,
    fun p a hp => ⟨dvd_choose hp a, fun b => strike p a b hp⟩, s1, by decide, s2, by decide⟩
  · rw [s1.dvd_iff dvd_rfl]; decide
  · rw [s2.dvd_iff dvd_rfl]; decide
  · rintro S h h'
    obtain ⟨T, rfl⟩ := (stays_iff S).1 h'
    rw [Finset.card_product, Finset.card_univ, ZMod.card] at h
    exact h (dvd_mul_right _ _)

/-! ### Tours -/

/-- The map that goes `k` places round, on a circle with `n` points. -/
abbrev go (n k : ℕ) : Equiv.Perm (ZMod n) := Equiv.addRight (k : ZMod n)

/-- Steps of `k` places give a tour exactly when `k` and `n` have no common factor except `1`. -/
theorem tour_go (n k : ℕ) (hn : 2 ≤ n) : IsTour n (go n k) ↔ n.Coprime k := by
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨hn⟩
  have pow : ∀ (i : ℤ) (x : ZMod n), (go n k ^ i) x = x + i • (k : ZMod n) := by
    intro i x
    have h (a : ZMod n) : Equiv.addRight a ^ i = Equiv.addRight (i • a) := by simp
    rw [go, h]; rfl
  have all : n.Coprime k ↔ AddSubgroup.zmultiples (k : ZMod n) = ⊤ := by
    rw [← AddSubgroup.card_eq_iff_eq_top, Nat.card_zmultiples, ZMod.addOrderOf_coe k (by omega),
      Nat.card_zmod, Nat.div_eq_self, Nat.coprime_iff_gcd_eq_one]
    omega
  rw [all]
  constructor
  · rintro ⟨⟨x, -, h⟩, mv⟩
    refine (AddSubgroup.eq_top_iff' _).2 fun z => ?_
    obtain ⟨i, hi⟩ := h (mv (x + z))
    rw [pow] at hi
    exact ⟨i, add_left_cancel hi⟩
  · intro h
    have mv : ∀ x, go n k x ≠ x := by
      intro x e
      have k0 : (k : ZMod n) = 0 := add_eq_left.1 e
      have : (1 : ZMod n) ∈ AddSubgroup.zmultiples (k : ZMod n) := h ▸ AddSubgroup.mem_top _
      rw [k0, AddSubgroup.zmultiples_zero_eq_bot, AddSubgroup.mem_bot] at this
      exact one_ne_zero this
    refine ⟨⟨0, mv 0, fun y _ => ?_⟩, mv⟩
    obtain ⟨i, hi⟩ : y ∈ AddSubgroup.zmultiples (k : ZMod n) := h ▸ AddSubgroup.mem_top _
    exact ⟨i, by rw [pow, zero_add]; exact hi⟩

/-- The tour `s` always goes the same number of places round, and this number is less than `n`. -/
def EqualSteps (n : ℕ) (s : Equiv.Perm (ZMod n)) : Prop := ∃ k < n, ∀ x, s x = x + (k : ZMod n)

/-- The tours with equal steps are counted by the numbers below `n` that have no common factor with `n`
except `1`. -/
theorem card_equal (n : ℕ) (hn : 2 ≤ n) :
    Nat.card {s // IsTour n s ∧ EqualSteps n s} = n.totient := by
  have : NeZero n := ⟨by omega⟩
  have : Nat.card {k // k ∈ (Finset.range n).filter n.Coprime} = n.totient := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]; rfl
  rw [← this]
  symm
  have mem : ∀ k, k ∈ (Finset.range n).filter n.Coprime ↔ k < n ∧ n.Coprime k := by simp
  refine Nat.card_congr (Equiv.ofBijective (fun k => ⟨go n k.1,
    (tour_go n k.1 hn).2 ((mem _).1 k.2).2, k.1, ((mem _).1 k.2).1, fun _ => rfl⟩) ⟨?_, ?_⟩)
  · rintro ⟨k, hk⟩ ⟨l, hl⟩ e
    have e : go n k = go n l := congrArg (fun s => s.1) e
    have e : (0 : ZMod n) + k = 0 + l := congrArg (fun s => s 0) e
    rw [zero_add, zero_add, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ((mem _).1 hk).1,
      Nat.mod_eq_of_lt ((mem _).1 hl).1] at e
    exact Subtype.ext e
  · rintro ⟨s, h, k, hk, e⟩
    obtain rfl : s = go n k := Equiv.ext e
    exact ⟨⟨k, (mem _).2 ⟨hk, (tour_go n k hn).1 h⟩⟩, rfl⟩

/-- A tour of six points whose steps are in turn of one and of three places: `0, 1, 4, 5, 2, 3`. -/
def uneven : Equiv.Perm (ZMod 6) where
  toFun := ![1, 4, 3, 0, 5, 2]
  invFun := ![3, 0, 5, 2, 1, 4]
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

/-- Drill `dev.grp.actions.lucas-congruence.rings-of-beads/equal-steps`. First the four numbers, then the
steps in the explanation. Third the general rule, for every `n ≥ 2`: steps of `k` places give a tour
exactly when `k` and `n` have no common factor except `1`, and the number of tours with equal steps is
the number of such `k` below `n`. A tour with steps of `k` places run backwards has steps of `n - k`
places, and for `n ≥ 3` it is another tour. Last, the tours with equal steps are those that do not
change when the circle is turned by one place; a turn by two places can leave a tour of six points
unchanged that has different steps. -/
theorem equal_steps :
    (Nat.card {s // IsTour 8 s ∧ EqualSteps 8 s} = 4 ∧
      Nat.card {s // IsTour 9 s ∧ EqualSteps 9 s} = 6 ∧
      Nat.card {s // IsTour 10 s ∧ EqualSteps 10 s} = 4 ∧
      Nat.card {s // IsTour 11 s ∧ EqualSteps 11 s} = 10) ∧
    ((∀ k < 8, IsTour 8 (go 8 k) ↔ k ∈ [1, 3, 5, 7]) ∧
      (∀ k < 9, IsTour 9 (go 9 k) ↔ k ∈ [1, 2, 4, 5, 7, 8]) ∧
      (∀ k < 10, IsTour 10 (go 10 k) ↔ k ∈ [1, 3, 7, 9]) ∧
      ∀ k < 11, IsTour 11 (go 11 k) ↔ 1 ≤ k ∧ k ≤ 10) ∧
    (∀ n k : ℕ, 2 ≤ n → (IsTour n (go n k) ↔ n.Coprime k) ∧
      Nat.card {s // IsTour n s ∧ EqualSteps n s} = ((Finset.range n).filter n.Coprime).card ∧
      (k ≤ n → (go n k)⁻¹ = go n (n - k)) ∧
      (3 ≤ n → IsTour n (go n k) → (go n k)⁻¹ ≠ go n k)) ∧
    (∀ (n : ℕ) [NeZero n] (s : Equiv.Perm (ZMod n)),
      go n 1 * s * (go n 1)⁻¹ = s ↔ EqualSteps n s) ∧
    (IsTour 6 uneven ∧ go 6 2 * uneven * (go 6 2)⁻¹ = uneven ∧ ¬ EqualSteps 6 uneven) := by
  refine ⟨?_, ?_, fun n k hn => ⟨tour_go n k hn, card_equal n hn, fun h => ?_, fun h3 h e => ?_⟩,
    fun n _ s => ?_, ?_, by decide, ?_⟩
  · rw [card_equal 8 (by decide), card_equal 9 (by decide), card_equal 10 (by decide),
      card_equal 11 (by decide)]
    decide
  · simp only [tour_go 8 _ (by decide : 2 ≤ 8), tour_go 9 _ (by decide : 2 ≤ 9),
      tour_go 10 _ (by decide : 2 ≤ 10), tour_go 11 _ (by decide : 2 ≤ 11)]
    decide
  · ext x
    simp [go, Nat.cast_sub h]
  · have e : go n k * go n k = 1 := by nth_rw 1 [← e]; exact inv_mul_cancel _
    have e : (0 : ZMod n) + k + k = 0 := congrArg (fun s => s 0) e
    have e : ((k + k : ℕ) : ZMod n) = 0 := by push_cast; rwa [zero_add] at e
    rw [ZMod.natCast_eq_zero_iff, ← two_mul] at e
    have := Nat.le_of_dvd (by decide) (((tour_go n k hn).1 h).dvd_of_dvd_mul_right e)
    omega
  · have one : go n 1 = Arche.Developments.ActionsLucasCongruenceRingsOfBeads.Check03.turn n := by
      simp [go, Arche.Developments.ActionsLucasCongruenceRingsOfBeads.Check03.turn]
    rw [one, Arche.Developments.ActionsLucasCongruenceRingsOfBeads.Check03.equal_steps]
    constructor
    · intro h
      refine ⟨(s 0).val, ZMod.val_lt _, fun x => ?_⟩
      rw [ZMod.natCast_zmod_val]
      exact congrArg (fun t => t x) h
    · rintro ⟨k, -, h⟩
      ext x
      rw [h 0, zero_add, h x]; rfl
  · rw [isTour_iff]; decide +kernel
  · unfold EqualSteps; decide

/-! ### Remainders of factorials -/

/-- Wilson's theorem as a remainder. -/
theorem wilson_mod {p : ℕ} (hp : p.Prime) : (p - 1).factorial % p = p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h : (((p - 1).factorial : ℕ) : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
    rw [ZMod.wilsons_lemma, Nat.cast_sub hp.one_le]; simp
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rw [h, Nat.mod_eq_of_lt (Nat.sub_lt hp.pos one_pos)]

/-- One factor less: `(p - 2)!` leaves `1` modulo a prime `p`. -/
theorem wilson_less {p : ℕ} (hp : p.Prime) : (p - 2).factorial % p = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h2 := hp.two_le
  have h := ZMod.wilsons_lemma p
  rw [show p - 1 = (p - 2) + 1 by omega, Nat.factorial_succ, show p - 2 + 1 = p - 1 by omega,
    Nat.cast_mul, Nat.cast_sub hp.one_le, ZMod.natCast_self, Nat.cast_one, zero_sub, neg_one_mul,
    neg_inj, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega : 1 < p)] at h
  exact h

/-- Drill `dev.grp.actions.lucas-congruence.rings-of-beads/remainder-of-a-factorial`. The first three
remainders are found with Wilson's theorem, which is the second part. The third part is the step from
`10!` to `9!`, and the general rule for `(p - 2)!`. The last part: `5!` contains the factors `2` and `3`,
and for a number `n ≥ 2` the congruence of Wilson holds exactly when `n` is a prime, so not for `6`. -/
theorem remainder_of_a_factorial :
    (Nat.factorial 6 % 7 = 6 ∧ Nat.factorial 12 % 13 = 12 ∧ Nat.factorial 9 % 11 = 1 ∧
      Nat.factorial 5 % 6 = 0) ∧
    (∀ p : ℕ, p.Prime → (p - 1).factorial % p = p - 1 ∧ ((p - 1).factorial : ZMod p) = -1) ∧
    (Nat.factorial 10 = 10 * Nat.factorial 9 ∧ (Nat.factorial 10 : ZMod 11) = -1 ∧
      (10 : ZMod 11) = -1 ∧ ∀ p : ℕ, p.Prime → (p - 2).factorial % p = 1) ∧
    (Nat.factorial 5 = 2 * 3 * (4 * 5) ∧ ¬ Nat.Prime 6 ∧
      (∀ n : ℕ, 2 ≤ n → (((n - 1).factorial : ZMod n) = -1 ↔ n.Prime)) ∧
      (Nat.factorial 5 : ZMod 6) ≠ -1) := by
  have w : ∀ p : ℕ, p.Prime → ((p - 1).factorial : ZMod p) = -1 :=
    fun p hp => have : Fact p.Prime := ⟨hp⟩; ZMod.wilsons_lemma p
  have iff : ∀ n : ℕ, 2 ≤ n → (((n - 1).factorial : ZMod n) = -1 ↔ n.Prime) :=
    fun n hn => (Nat.prime_iff_fac_equiv_neg_one (by omega)).symm
  have six : ¬ Nat.Prime 6 := by decide
  exact ⟨⟨wilson_mod (by decide : Nat.Prime 7), wilson_mod (by decide : Nat.Prime 13),
      wilson_less (by decide : Nat.Prime 11), by decide⟩,
    fun p hp => ⟨wilson_mod hp, w p hp⟩,
    ⟨rfl, w 11 (by decide), by decide, fun p hp => wilson_less hp⟩,
    ⟨by decide, six, iff, fun h => six ((iff 6 (by decide)).1 h)⟩⟩

end Arche.Drills.Items.RingsOfBeads
