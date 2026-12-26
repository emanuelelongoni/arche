import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Tactic

/-!
Certificates for the treatise "Every order once" (permutations and bell ringing), second part: the
leads, the rooms of five, Rankin's theorem and Thompson's theorem.

A row is a permutation of seven things: it sends a place to the bell that strikes there. Places and
bells are numbered from 0, so bell 1 of the text is `0` and its place in front is `0`. A change moves
places, so it is multiplied on the right: after the change `c` the bell at the place `i` is `g (c i)`.
-/

namespace Arche.Developments.Treatises.Bells2
open Equiv Equiv.Perm

/-- The number of circles in the picture of a permutation. A point that stays is a circle alone. -/
noncomputable def circles {X : Type*} (s : Perm X) : ℕ := Nat.card (Quotient (SameCycle.setoid s))

/-- The circles are the cycles of Mathlib's cycle type together with the points that stay. -/
theorem circles_eq {X : Type*} [Fintype X] [DecidableEq X] (s : Perm X) :
    circles s = Multiset.card s.cycleType + (Fintype.card X - s.cycleType.sum) := by
  classical
  let F : X → Perm X ⊕ X := fun x => if s x = x then Sum.inr x else Sum.inl (s.cycleOf x)
  have hF : ∀ x y, F x = F y ↔ s.SameCycle x y := by
    intro x y
    constructor
    · intro h
      by_cases hx : s x = x <;> by_cases hy : s y = y
      · simp only [F, hx, hy, ite_true, Sum.inr.injEq] at h
        exact h ▸ SameCycle.refl s x
      · simp [F, hx, hy] at h
      · simp [F, hx, hy] at h
      · simp only [F, hx, hy, ite_false, Sum.inl.injEq] at h
        have h1 : s.cycleOf y x ≠ x := by rw [← h, cycleOf_apply_self]; exact hx
        by_contra hn
        exact h1 (cycleOf_apply_of_not_sameCycle fun h => hn h.symm)
    · intro h
      by_cases hx : s x = x
      · have hy : x = y := h.eq_of_left hx
        rw [hy]
      · have hy : s y ≠ y := fun hy => hx (h.apply_eq_self_iff.2 hy)
        simp only [F, hx, hy, ite_false, h.cycleOf_eq]
  let q : Quotient (SameCycle.setoid s) → Perm X ⊕ X := Quotient.lift F fun x y h => (hF x y).2 h
  have hq : Function.Injective q := by
    rintro ⟨x⟩ ⟨y⟩ h
    exact Quotient.sound ((hF x y).1 h)
  have hr : Set.range q
      = ((s.cycleFactorsFinset.disjSum (Finset.univ.filter fun x => s x = x) : Finset _) : Set _) := by
    ext z
    constructor
    · rintro ⟨⟨x⟩, rfl⟩
      change F x ∈ _
      by_cases hx : s x = x
      · simp [F, hx]
      · simp only [F, hx, ite_false, Finset.mem_coe, Finset.inl_mem_disjSum]
        exact cycleOf_mem_cycleFactorsFinset_iff.2 (mem_supportFinset_iff.2 hx)
    · intro h
      rcases z with c | x
      · simp only [Finset.mem_coe, Finset.inl_mem_disjSum] at h
        obtain ⟨x, hx⟩ := (mem_cycleFactorsFinset_iff.1 h).1.nonempty_supportFinset
        have hc := cycle_is_cycleOf hx h
        have hx' : s x ≠ x := by
          have := (mem_cycleFactorsFinset_iff.1 h).2 x hx
          rw [← this]; exact mem_supportFinset_iff.1 hx
        refine ⟨Quotient.mk _ x, ?_⟩
        change F x = _
        simp only [F, hx', ite_false, ← hc]
      · simp only [Finset.mem_coe, Finset.inr_mem_disjSum, Finset.mem_filter, Finset.mem_univ,
          true_and] at h
        refine ⟨Quotient.mk _ x, ?_⟩
        change F x = _
        simp [F, h]
  have h1 := Nat.card_range_of_injective hq
  rw [circles, ← h1, hr, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_disjSum, cycleType_def,
    Multiset.card_map, ← cycleType_def, ← card_fixedPoints]
  congr 1
  rw [Fintype.card_ofFinset]
  congr 1

/-- "A permutation of n points with c circles is even exactly if n - c is even", with the sum for the
difference, which has the same parity. -/
theorem sign_circles {X : Type*} [Fintype X] [DecidableEq X] (s : Perm X) :
    sign s = (-1) ^ (Fintype.card X + circles s) := by
  have h := s.sum_cycleType_le
  rw [sign_of_cycleType, circles_eq, neg_one_pow_congr]
  grind

/-! ### Rankin's theorem -/

section rankin
variable {G : Type*} [Group G]

theorem sameCycle_mulRight (x g h : G) :
    (Equiv.mulRight x).SameCycle g h ↔ g⁻¹ * h ∈ Subgroup.zpowers x := by
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rw [Equiv.zpow_mulRight] at hi
    rw [← hi]; simp
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rw [Equiv.zpow_mulRight]
    simp only at hi
    simp [hi]

/-- Multiplication on the right by `x` has `|G| / ord x` circles. -/
theorem circles_mulRight [Finite G] (x : G) :
    circles (Equiv.mulRight x) = Nat.card G / orderOf x := by
  have : circles (Equiv.mulRight x) = Nat.card (G ⧸ Subgroup.zpowers x) := by
    refine Nat.card_congr (Quotient.congr (Equiv.refl G) fun g h => ?_)
    change (Equiv.mulRight x).SameCycle g h ↔ (QuotientGroup.leftRel _) g h
    rw [sameCycle_mulRight, QuotientGroup.leftRel_apply]
  rw [this, Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.zpowers x), Nat.card_zpowers,
    Nat.mul_div_cancel _ (orderOf_pos x)]

variable [Finite G] {x y : G} (h : Odd (orderOf (x * y⁻¹))) (s : Perm G)
  (hs : ∀ g, s g = g * x ∨ s g = g * y)
include h hs

/-- The stronger form of Rankin's theorem. If every step is a multiplication by `x` or by `y` and the
steps are a permutation of the group, then the number of its circles has the parity of `|G| / ord x`. -/
theorem circles_parity : circles s % 2 = (Nat.card G / orderOf x) % 2 := by
  classical
  have := Fintype.ofFinite G
  set a := x * y⁻¹ with ha
  let t : Perm G := (Equiv.mulRight x)⁻¹ * s
  have ht : ∀ g, t g = s g * x⁻¹ := fun g => rfl
  have h1 : ∀ g, t g = g ∨ t g = g * a⁻¹ := fun g => by
    rcases hs g with e | e
    · left; rw [ht, e]; group
    · right; rw [ht, e, ha]; group
  have h2 : ∀ g, t g ≠ g → ∀ n : ℕ, (t ^ n) g = g * a⁻¹ ^ n := by
    intro g hg n
    induction n with
    | zero => simp
    | succ n ih =>
      have hne : t (g * a⁻¹ ^ n) ≠ g * a⁻¹ ^ n := by
        rw [← ih]
        intro e
        apply hg
        apply (t ^ n).injective
        rw [← Perm.mul_apply, ← pow_succ, pow_succ', Perm.mul_apply, e]
      rw [pow_succ', Perm.mul_apply, ih, (h1 _).resolve_left hne, pow_succ, mul_assoc]
  have h3 : t ^ orderOf a = 1 := by
    ext g
    by_cases hg : t g = g
    · exact pow_apply_eq_self_of_apply_eq_self hg _
    · rw [h2 g hg, inv_pow, pow_orderOf_eq_one]; simp
  have h4 : sign t = 1 := by
    have := congrArg sign h3
    rw [map_pow, map_one] at this
    rcases Int.units_eq_one_or (sign t) with e | e
    · exact e
    · rw [e, h.neg_one_pow] at this; exact absurd this (by decide)
  have h5 : sign s = sign (Equiv.mulRight x) := by
    have : s = Equiv.mulRight x * t := (mul_inv_cancel_left _ _).symm
    rw [this, map_mul, h4, mul_one]
  rw [sign_circles, sign_circles, circles_mulRight, pow_add, pow_add, mul_right_inj] at h5
  rcases Nat.even_or_odd (circles s) with a1 | a1 <;>
    rcases Nat.even_or_odd (Nat.card G / orderOf x) with a2 | a2
  · rw [Nat.even_iff.1 a1, Nat.even_iff.1 a2]
  · rw [a1.neg_one_pow, a2.neg_one_pow] at h5; exact absurd h5 (by decide)
  · rw [a1.neg_one_pow, a2.neg_one_pow] at h5; exact absurd h5 (by decide)
  · rw [Nat.odd_iff.1 a1, Nat.odd_iff.1 a2]

/-- "Let `xy⁻¹` have odd order, and suppose that one can go through all its elements once and return, each
step being a multiplication on the right by `x` or by `y`. Then `|G|/ord x` and `|G|/ord y` are odd."
The text also asks that `x` and `y` generate the group. That is not needed: it follows from `one`. -/
theorem rankin (one : ∀ g k, s.SameCycle g k) :
    Odd (Nat.card G / orderOf x) ∧ Odd (Nat.card G / orderOf y) := by
  have h1 : circles s = 1 := by
    rw [circles, Nat.card_eq_one_iff_unique]
    exact ⟨⟨by rintro ⟨g⟩ ⟨k⟩; exact Quotient.sound (one g k)⟩, ⟨Quotient.mk _ 1⟩⟩
  have h' : Odd (orderOf (y * x⁻¹)) := by
    rw [← orderOf_inv]; simpa using h
  have a := circles_parity h s hs
  have b := circles_parity h' s fun g => (hs g).symm
  rw [h1] at a b
  exact ⟨Nat.odd_iff.2 a.symm, Nat.odd_iff.2 b.symm⟩

end rankin

/-! ### Rows, changes and leads -/

/-- A row: the bell that strikes at each place. -/
abbrev Row := Perm (Fin 7)
/-- The change in which place 3 stays and the other neighbours are exchanged in pairs. -/
def change3 : Row := swap 0 1 * swap 3 4 * swap 5 6
/-- The change in which place 1 stays. -/
def change1 : Row := swap 1 2 * swap 3 4 * swap 5 6
/-- The change in which place 7 stays. -/
def change7 : Row := swap 0 1 * swap 2 3 * swap 4 5
/-- The change in which the places 1, 2, 3 stay, so that only two pairs are exchanged. -/
def change123 : Row := swap 3 4 * swap 5 6


/-- What the conductor decides at the end of a lead. -/
inductive Call | plain | bob | single
  deriving DecidableEq, Fintype

/-- The 14 changes of a lead. -/
def lead : Call → List Row
  | .plain => [change3, change1, change7, change1, change7, change1, change7, change1, change7,
      change1, change7, change1, change7, change1]
  | .bob => [change3, change1, change7, change1, change7, change1, change7, change1, change7,
      change1, change7, change1, change3, change1]
  | .single => [change3, change1, change7, change1, change7, change1, change7, change1, change7,
      change1, change7, change1, change3, change123]

/-- The row after `k` changes of a lead that begins with the row `g`. The lead has the rows for
`k = 0, …, 13`; after 14 changes the next lead begins. -/
def leadRow (c : Call) (g : Row) (k : ℕ) : Row := g * ((lead c).take k).prod
/-- What a whole lead does: it carries the first row of a lead to the first row of the next one. -/
def leadEnd (c : Call) : Row := (lead c).prod

/-- From 1234567 a plain lead ends at 1253746. -/
theorem plain_end : List.ofFn (fun i => ((leadEnd .plain i : ℕ) + 1)) = [1, 2, 5, 3, 7, 4, 6] := by
  decide +kernel
/-- From 1234567 a bob lead ends at 1752634. -/
theorem bob_end : List.ofFn (fun i => ((leadEnd .bob i : ℕ) + 1)) = [1, 7, 5, 2, 6, 3, 4] := by
  decide +kernel

/-- The even rows with bell 1 in front. With them the leads begin. -/
def Heads : Subgroup Row where
  carrier := {g | sign g = 1 ∧ g 0 = 0}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => by
    refine ⟨by rw [map_mul, ha.1, hb.1, one_mul], ?_⟩
    rw [Perm.mul_apply, hb.2, ha.2]
  inv_mem' := fun {a} ha => by
    refine ⟨by rw [map_inv, ha.1, inv_one], ?_⟩
    rw [Perm.inv_eq_iff_eq, ha.2]

instance : DecidablePred (· ∈ Heads) := fun g => inferInstanceAs (Decidable (sign g = 1 ∧ g 0 = 0))

/-- A plain lead, as an element of the group of the first rows. -/
def P : Heads := ⟨leadEnd .plain, by decide +kernel⟩
/-- A bob lead, as an element of the group of the first rows. -/
def B : Heads := ⟨leadEnd .bob, by decide +kernel⟩

/-- The first row of the lead that follows `g`, if `bob` says for each lead whether a bob is called. -/
def next (bob : Heads → Bool) (g : Heads) : Heads := g * if bob g then B else P

/-- The call that `bob` stands for. -/
def callOf (b : Bool) : Call := if b then .bob else .plain

theorem next_coe (bob : Heads → Bool) (g : Heads) :
    (next bob g : Row) = leadRow (callOf (bob g)) g 13 * change1 := by
  have h : ∀ b : Bool, ((if b then B else P : Heads) : Row)
      = ((lead (callOf b)).take 13).prod * change1 := by decide +kernel
  rw [next, Subgroup.coe_mul, h, leadRow, mul_assoc]

/-- Place of bell 1 and parity of the row tell how far a lead has gone. -/
theorem place_unique : ∀ (b b' : Bool) (k k' : Fin 14),
    (((lead (callOf b)).take k).prod)⁻¹ 0 = (((lead (callOf b')).take k').prod)⁻¹ 0 →
    sign ((lead (callOf b)).take k).prod = sign ((lead (callOf b')).take k').prod → k = k' := by
  decide +kernel

theorem place_exists : ∀ (b : Bool) (i : Fin 7) (u : ℤˣ), ∃ k : Fin 14,
    (((lead (callOf b)).take k).prod)⁻¹ 0 = i ∧ sign ((lead (callOf b)).take k).prod = u := by
  decide +kernel

theorem same_start : ∀ (b b' : Bool) (k : Fin 14), k ≠ 13 →
    ((lead (callOf b)).take k).prod = ((lead (callOf b')).take k).prod := by
  decide +kernel

/-- "It stands in each place twice, once in an even row and once in an odd one": for every place `i` and
every parity `u` there is exactly one row of the lead in which bell 1 is at `i` and the parity is `u`. -/
theorem bell_one (bob : Bool) (g : Heads) (i : Fin 7) (u : ℤˣ) :
    ∃! k : Fin 14, leadRow (callOf bob) g k i = 0 ∧ sign (leadRow (callOf bob) g k) = u := by
  have e : ∀ k : Fin 14, (leadRow (callOf bob) g k i = 0 ∧ sign (leadRow (callOf bob) g k) = u) ↔
      ((((lead (callOf bob)).take k).prod)⁻¹ 0 = i ∧
        sign ((lead (callOf bob)).take k).prod = u) := by
    intro k
    have h0 : (g : Row) 0 = 0 := g.2.2
    rw [leadRow, map_mul, g.2.1, one_mul, Perm.mul_apply, Perm.inv_eq_iff_eq]
    refine and_congr_left fun _ => ⟨fun h => ?_, fun h => by rw [← h, h0]⟩
    exact (g : Row).injective (h0.trans h.symm)
  obtain ⟨k, hk⟩ := place_exists bob i u
  refine ⟨k, (e k).2 hk, fun k' hk' => ?_⟩
  have h' := (e k').1 hk'
  exact place_unique bob bob k' k (h'.1.trans hk.1.symm) (h'.2.trans hk.2.symm)

/-- "If the leads begin with the even rows that have bell 1 in front, every one of the 5040 rows is in
exactly one lead." Here plain or bob is chosen freely for each lead, as long as no lead is reached
twice. -/
theorem lead_any (bob : Heads → Bool) (hb : Function.Injective (next bob)) (r : Row) :
    ∃! p : Heads × Fin 14, leadRow (callOf (bob p.1)) p.1 p.2 = r := by
  have : Finite Heads := inferInstance
  have hs := Finite.surjective_of_injective hb
  have inv0 : ∀ (g : Heads) (w : Row), ((g : Row) * w)⁻¹ 0 = w⁻¹ 0 := fun g w => by
    have : (g : Row)⁻¹ 0 = 0 := (Heads.inv_mem g.2).2
    rw [mul_inv_rev, Perm.mul_apply, this]
  have sg : ∀ (g : Heads) (w : Row), sign ((g : Row) * w) = sign w := fun g w => by
    rw [map_mul, g.2.1, one_mul]
  have ex : ∃ p : Heads × Fin 14, leadRow (callOf (bob p.1)) p.1 p.2 = r := by
    obtain ⟨k, h1, h2⟩ := place_exists false (r⁻¹ 0) (sign r)
    set w := ((lead (callOf false)).take k).prod with hw
    by_cases hk : k = 13
    · have hm : r * change1 ∈ Heads := by
        have c1 : ((lead (callOf false)).take (13 : Fin 14)).prod⁻¹ 0 = 0 := by decide +kernel
        have c2 : sign ((lead (callOf false)).take (13 : Fin 14)).prod = -1 := by decide +kernel
        have c3 : sign change1 = -1 := by decide
        have c4 : change1 0 = 0 := by decide
        rw [hw, hk] at h1 h2
        refine ⟨by rw [map_mul, ← h2, c2, c3]; decide, ?_⟩
        rw [Perm.mul_apply, c4, ← Perm.eq_inv_iff_eq, ← h1, c1]
      obtain ⟨g, hg⟩ := hs ⟨_, hm⟩
      refine ⟨(g, 13), ?_⟩
      have := congrArg Subtype.val hg
      rw [next_coe] at this
      exact mul_right_cancel this
    · have hm : r * w⁻¹ ∈ Heads := by
        refine ⟨by rw [map_mul, map_inv, h2, mul_inv_cancel], ?_⟩
        rw [Perm.mul_apply, h1]; simp
      refine ⟨(⟨_, hm⟩, k), ?_⟩
      change r * w⁻¹ * _ = r
      rw [same_start _ false k hk, ← hw, inv_mul_cancel_right]
  obtain ⟨p, hp⟩ := ex
  refine ⟨p, hp, ?_⟩
  rintro ⟨g, k⟩ hq
  obtain ⟨g', k'⟩ := p
  have hpq := hq.trans hp.symm
  simp only [leadRow] at hpq
  have e1 := congrArg (fun r : Row => r⁻¹ 0) hpq
  have e2 := congrArg sign hpq
  simp only [inv0] at e1
  rw [sg, sg] at e2
  obtain rfl := place_unique _ _ _ _ e1 e2
  by_cases hk : k = 13
  · subst hk
    have : next bob g = next bob g' := Subtype.ext (by
      rw [next_coe, next_coe]; exact congrArg (· * change1) hpq)
    rw [hb this]
  · rw [same_start (bob g) (bob g') k hk] at hpq
    rw [Subtype.ext (mul_right_cancel hpq)]

/-- "Every one of the 5040 rows is in exactly one lead": each row is the row number `k < 14` of the plain
lead that begins with `g`, for exactly one pair `(g, k)`. -/
theorem lead_plain (r : Row) : ∃! p : Heads × Fin 14, leadRow .plain p.1 p.2 = r :=
  lead_any (fun _ => false) (mul_left_injective P) r

/-- The same for bob leads. -/
theorem lead_bob (r : Row) : ∃! p : Heads × Fin 14, leadRow .bob p.1 p.2 = r :=
  lead_any (fun _ => true) (mul_left_injective B) r

/-- "There are 360 such rows. So there are 360 leads." -/
theorem card_heads : Nat.card Heads = 360 := by
  have h : Nat.card (Heads × Fin 14) = Nat.card Row :=
    Nat.card_congr (Equiv.ofBijective (fun p => leadRow .plain p.1 p.2)
      ((Function.bijective_iff_existsUnique _).2 lead_plain))
  rw [Nat.card_prod, Nat.card_perm, Nat.card_fin, Nat.card_fin] at h
  have : Nat.factorial 7 = 5040 := rfl
  omega

theorem order_P : orderOf P = 5 := by
  have := Fact.mk (by norm_num : Nat.Prime 5)
  exact orderOf_eq_prime (by decide +kernel) (by decide +kernel)
theorem order_B : orderOf B = 3 := by
  have := Fact.mk (by norm_num : Nat.Prime 3)
  exact orderOf_eq_prime (by decide +kernel) (by decide +kernel)
theorem order_room : orderOf (P * B⁻¹) = 5 := by
  have := Fact.mk (by norm_num : Nat.Prime 5)
  exact orderOf_eq_prime (by decide +kernel) (by decide +kernel)

/-- "If all are plain, they form 72 circles of five. If all are bobs, 120 circles of three." The lengths
are the orders `order_P` and `order_B`. -/
theorem circles_plain_bob : circles (Equiv.mulRight P) = 72 ∧ circles (Equiv.mulRight B) = 120 := by
  rw [circles_mulRight, circles_mulRight, card_heads, order_P, order_B]; norm_num

/-- "A plain lead moves five of the bells round one circle of five." -/
theorem plain_type : cycleType (leadEnd .plain) = {5} := by decide +kernel
/-- "A bob moves six of them round two circles of three." -/
theorem bob_type : cycleType (leadEnd .bob) = {3, 3} := by decide +kernel

/-- The rooms: `g` and `g` followed by "a plain, and a bob backwards" are in one room. -/
abbrev Room := Heads ⧸ Subgroup.zpowers (P * B⁻¹)

/-- "So the 360 leads fall into 72 rooms of five." -/
theorem card_rooms : Nat.card Room = 72 ∧
    ∀ R : Room, Nat.card {g : Heads // (QuotientGroup.mk g : Room) = R} = 5 := by
  constructor
  · have := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.zpowers (P * B⁻¹))
    rw [Nat.card_zpowers, order_room, card_heads] at this
    change 360 = Nat.card Room * 5 at this
    omega
  · intro R
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective R
    rw [← order_room, ← Nat.card_zpowers]
    refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.mulLeft g⁻¹) fun x => ?_)
    rw [eq_comm]
    exact QuotientGroup.eq

/-- "All five in a room choose alike." No lead is reached twice, and then every lead is reached, exactly if
the choice depends on the room alone. -/
theorem rooms5 (bob : Heads → Bool) :
    Function.Bijective (next bob) ↔ ∃ f : Room → Bool, ∀ g, bob g = f (QuotientGroup.mk g) := by
  have hne : P * B⁻¹ ≠ 1 := by decide +kernel
  constructor
  · intro h
    have step : ∀ g, bob g = false → bob (g * (P * B⁻¹)) = false := by
      intro g hg
      by_contra hn
      rw [Bool.not_eq_false] at hn
      have : next bob g = next bob (g * (P * B⁻¹)) := by simp [next, hg, hn, mul_assoc]
      exact hne (mul_eq_left.1 (h.1 this).symm)
    have steps : ∀ (n : ℕ) g, bob g = false → bob (g * (P * B⁻¹) ^ n) = false := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => intro g hg; rw [pow_succ, ← mul_assoc]; exact step _ (ih g hg)
    have half : ∀ g g' : Heads, g⁻¹ * g' ∈ Subgroup.zpowers (P * B⁻¹) → bob g = false →
        bob g' = false := by
      intro g g' hm hg
      obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).1 (mem_powers_iff_mem_zpowers.2 hm)
      have := steps n g hg
      rwa [hn, mul_inv_cancel_left] at this
    refine ⟨Quotient.lift bob fun g g' hr => ?_, fun g => rfl⟩
    have h1 := QuotientGroup.leftRel_apply.1 hr
    have h2 : g'⁻¹ * g ∈ Subgroup.zpowers (P * B⁻¹) := by simpa using inv_mem h1
    have a := half _ _ h1
    have b := half _ _ h2
    cases h3 : bob g <;> cases h4 : bob g' <;> simp_all
  · rintro ⟨f, hf⟩
    refine Finite.injective_iff_bijective.1 fun g g' h => ?_
    have key : ∀ g g', bob g = false → bob g' = true → next bob g ≠ next bob g' := by
      intro g g' h1 h2 e
      have e' : g' = g * (P * B⁻¹) := by
        simp only [next, h1, h2, ite_true, Bool.false_eq_true, ite_false] at e
        rw [← mul_assoc, e, mul_inv_cancel_right]
      have : bob g = bob g' := by
        rw [hf, hf, e']
        refine congrArg f (QuotientGroup.eq.2 ?_)
        rw [inv_mul_cancel_left]; exact Subgroup.mem_zpowers _
      rw [h1, h2] at this
      exact Bool.noConfusion this
    cases h1 : bob g <;> cases h2 : bob g'
    · simpa [next, h1, h2] using h
    · exact absurd h (key _ _ h1 h2)
    · exact absurd h.symm (key _ _ h2 h1)
    · simpa [next, h1, h2] using h

/-- "That leaves 72 switches, and 2^72 ways to set them." -/
theorem choices : Nat.card {bob : Heads → Bool // Function.Bijective (next bob)} = 2 ^ 72 := by
  rw [← card_rooms.1, ← Nat.card_congr (Equiv.ofBijective
    (fun f : Room → Bool => (⟨fun g => f (QuotientGroup.mk g), (rooms5 _).2 ⟨f, fun _ => rfl⟩⟩ :
      {bob : Heads → Bool // Function.Bijective (next bob)})) ⟨?_, ?_⟩), Nat.card_fun]
  · simp
  · intro f f' h
    funext R
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective R
    exact congrFun (congrArg Subtype.val h) g
  · rintro ⟨b, hb⟩
    obtain ⟨f, hf⟩ := (rooms5 b).1 hb
    exact ⟨f, Subtype.ext (funext fun g => (hf g).symm)⟩

/-- "The number under the picture is always even." -/
theorem even_circles (s : Perm Heads) (hs : ∀ g, s g = g * P ∨ s g = g * B) : Even (circles s) := by
  have := circles_parity (x := P) (y := B) (by rw [order_room]; decide) s hs
  rw [card_heads, order_P] at this
  exact Nat.even_iff.2 this

/-- "Each circle has at least three leads. With all 360 leads on circles there are at least two of these,
and so none has more than 357." -/
theorem near (s : Perm Heads) (hs : ∀ g, s g = g * P ∨ s g = g * B) :
    2 ≤ circles s ∧ ∀ g, 3 ≤ Nat.card {h // s.SameCycle g h} ∧
      Nat.card {h // s.SameCycle g h} ≤ 357 := by
  classical
  have two : 2 ≤ circles s := by
    have h1 := even_circles s hs
    have h2 : circles s ≠ 0 := by
      have : Nonempty (Quotient (SameCycle.setoid s)) := ⟨Quotient.mk _ 1⟩
      exact Nat.card_pos.ne'
    grind
  have three : ∀ g, 3 ≤ Nat.card {h // s.SameCycle g h} := by
    intro g
    have a1 : s g ≠ g := by
      rcases hs g with e | e <;> rw [e, ne_eq, mul_eq_left] <;> decide +kernel
    have a2 : s (s g) ≠ g := by
      rcases hs g with e | e <;> rcases hs (s g) with e' | e' <;>
        rw [e', e, mul_assoc, ne_eq, mul_eq_left] <;> decide +kernel
    have a3 : s (s g) ≠ s g := fun h => a1 (s.injective h)
    have hc : ({g, s g, s (s g)} : Finset Heads).card = 3 :=
      Finset.card_eq_three.2 ⟨_, _, _, a1.symm, a2.symm, a3.symm, rfl⟩
    rw [← hc, ← Nat.card_eq_finsetCard]
    refine Nat.card_le_card_of_injective (fun u => ⟨u.1, ?_⟩) fun u v h =>
      Subtype.ext (Subtype.mk.inj h)
    have hu := u.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with e | e | e <;> rw [e]
    · exact ⟨1, by simp⟩
    · exact ⟨2, by simp [zpow_ofNat, pow_two]⟩
  refine ⟨two, fun g => ⟨three g, ?_⟩⟩
  have : ∃ h, ¬ s.SameCycle g h := by
    by_contra hn
    push Not at hn
    have : circles s = 1 := by
      rw [circles, Nat.card_eq_one_iff_unique]
      exact ⟨⟨by rintro ⟨a⟩ ⟨b⟩; exact Quotient.sound ((hn a).symm.trans (hn b))⟩,
        ⟨Quotient.mk _ 1⟩⟩
    omega
  obtain ⟨h, hh⟩ := this
  have a := three h
  have b : Nat.card ({k // s.SameCycle g k} ⊕ {k // s.SameCycle h k}) ≤ Nat.card Heads := by
    refine Nat.card_le_card_of_injective (Sum.elim Subtype.val Subtype.val) ?_
    refine Function.Injective.sumElim Subtype.val_injective Subtype.val_injective ?_
    rintro ⟨u, hu⟩ ⟨v, hv⟩ (rfl : u = v)
    exact hh (hu.trans hv.symm)
  rw [Nat.card_sum, card_heads] at b
  omega

/-! ### Touches -/

/-- The rows of the leads `L`, begun at the row `g`, without the row at which they arrive. -/
def rung (L : List Call) (g : Row) : List Row := ((L.flatMap lead).scanl (· * ·) g).dropLast
/-- The row at which the leads `L` arrive, if they begin at `g`. -/
def finish (L : List Call) (g : Row) : Row := (L.flatMap lead).foldl (· * ·) g

/-- The rows that one gets from `g` by the changes one after the other are `rung L g` and then
`finish L g`. -/
theorem scanl_rung (L : List Call) (g : Row) :
    (L.flatMap lead).scanl (· * ·) g = rung L g ++ [finish L g] := by
  rw [rung, finish]
  generalize L.flatMap lead = l
  induction l generalizing g with
  | nil => rfl
  | cons a l ih =>
    rw [List.scanl_cons, List.foldl_cons, List.dropLast_cons_of_ne_nil (by simp), List.cons_append,
      ← ih]

theorem foldl_prod (l : List Row) (g : Row) : l.foldl (· * ·) g = g * l.prod := by
  induction l generalizing g with
  | nil => simp
  | cons a l ih => rw [List.foldl_cons, ih, List.prod_cons, mul_assoc]

theorem finish_eq (L : List Call) (g : Row) : finish L g = g * (L.map leadEnd).prod := by
  rw [finish, foldl_prod]
  congr 1
  induction L with
  | nil => rfl
  | cons c L ih => rw [List.flatMap_cons, List.prod_append, ih]; rfl

theorem dropLast_scanl_append (l l' : List Row) (g : Row) :
    ((l ++ l').scanl (· * ·) g).dropLast
      = (l.scanl (· * ·) g).dropLast ++ (l'.scanl (· * ·) (l.foldl (· * ·) g)).dropLast := by
  induction l generalizing g with
  | nil => simp
  | cons a l ih =>
    rw [List.cons_append, List.scanl_cons, List.scanl_cons, List.dropLast_cons_of_ne_nil (by simp),
      List.dropLast_cons_of_ne_nil (by simp), ih, List.foldl_cons, List.cons_append]

theorem rung_cons (c : Call) (L : List Call) (g : Row) :
    rung (c :: L) g = (List.range 14).map (leadRow c g) ++ rung L (g * leadEnd c) := by
  rw [rung, List.flatMap_cons, dropLast_scanl_append, rung]
  congr 1
  · cases c <;> simp [lead, leadRow, List.range_succ, mul_assoc]
  · rw [leadEnd, ← foldl_prod]

/-- The first row of the lead number `i`. -/
def headAt (L : List Call) (i : ℕ) : Row := ((L.take i).map leadEnd).prod

theorem headAt_succ (c : Call) (L : List Call) (i : ℕ) :
    headAt (c :: L) (i + 1) = leadEnd c * headAt L i := by simp [headAt]

theorem heads_sublist (L : List Call) (g : Row) :
    ((List.range L.length).map fun i => g * headAt L i).Sublist (rung L g) := by
  induction L generalizing g with
  | nil => simp
  | cons c L ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, rung_cons]
    have h0 : g * headAt (c :: L) 0 = leadRow c g 0 := by simp [headAt, leadRow]
    have h1 : ((fun i => g * headAt (c :: L) i) ∘ Nat.succ) = fun i => g * leadEnd c * headAt L i := by
      funext i; simp [headAt_succ, mul_assoc]
    rw [h0, h1, List.range_succ_eq_map, List.map_cons, List.cons_append]
    exact ((ih _).trans (List.sublist_append_right _ _)).cons_cons _

theorem mem_rung (L : List Call) (g r : Row) (h : r ∈ rung L g) :
    ∃ i, ∃ hi : i < L.length, ∃ k < 14, r = leadRow L[i] (g * headAt L i) k := by
  induction L generalizing g with
  | nil => simp [rung] at h
  | cons c L ih =>
    rw [rung_cons, List.mem_append, List.mem_map] at h
    rcases h with ⟨k, hk, rfl⟩ | h
    · exact ⟨0, by simp, k, List.mem_range.1 hk, by simp [headAt]⟩
    · obtain ⟨i, hi, k, hk, e⟩ := ih _ h
      exact ⟨i + 1, by simpa using hi, k, hk, by
        rw [e, headAt_succ, mul_assoc]; rfl⟩

theorem first_only : ∀ (c : Call) (k : Fin 14), ((lead c).take k).prod ∈ Heads → (k : ℕ) = 0 := by
  decide +kernel

/-- A plain lead or a bob in the group of the first rows. -/
def step (c : Call) : Heads := if c = .bob then B else P

theorem step_prod (L : List Call) (h : Call.single ∉ L) :
    ((L.map step).prod : Row) = (L.map leadEnd).prod := by
  induction L with
  | nil => rfl
  | cons c L ih =>
    rw [List.mem_cons, not_or] at h
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, Subgroup.coe_mul, ih h.2]
    congr 1
    cases c
    · rfl
    · rfl
    · exact absurd rfl h.1

theorem thompson_from_rounds (L : List Call) (hL : Call.single ∉ L) (hf : finish L 1 = 1)
    (hn : (rung L 1).Nodup) (ha : ∀ r, r ∈ rung L 1) : False := by
  classical
  let q : ℕ → Heads := fun i => ((L.take i).map step).prod
  have hq : ∀ i, (q i : Row) = headAt L i := fun i =>
    step_prod _ fun h => hL (List.mem_of_mem_take h)
  let H : List Heads := (List.range L.length).map q
  have hH : H.Nodup := by
    refine List.Nodup.of_map Subtype.val ?_
    have := (heads_sublist L 1).nodup hn
    simpa [H, List.map_map, Function.comp_def, hq] using this
  have hlen : H.length = L.length := by simp [H]
  have hall : ∀ g : Heads, g ∈ H := by
    intro g
    obtain ⟨i, hi, k, hk, e⟩ := mem_rung L 1 g (ha g)
    rw [one_mul, ← hq, leadRow] at e
    have hm : ((lead L[i]).take k).prod ∈ Heads := by
      rw [← Heads.mul_mem_cancel_left (q i).2, ← e]; exact g.2
    have h0 : k = 0 := first_only _ ⟨k, hk⟩ hm
    subst h0
    refine List.mem_map.2 ⟨i, List.mem_range.2 hi, Subtype.ext ?_⟩
    simpa using e.symm
  have hend : q L.length = 1 := by
    refine Subtype.ext ?_
    rw [hq, headAt, List.take_length, ← one_mul (List.prod _), ← finish_eq, hf]; rfl
  have hstep : ∀ i (hi : i < L.length), q (i + 1) = q i * step L[i] := by
    intro i hi
    simp only [q]
    rw [List.take_succ_eq_append_getElem hi, List.map_append, List.prod_append]; simp
  have hs : ∀ g, H.formPerm g = g * P ∨ H.formPerm g = g * B := by
    intro g
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hall g)
    have hi' : i < L.length := hlen ▸ hi
    have e : H.formPerm H[i] = H[i] * step L[i] := by
      rw [List.formPerm_apply_getElem _ hH]
      simp only [H, List.getElem_map, List.getElem_range, ← hstep i hi', List.length_map,
        List.length_range]
      rcases Nat.lt_or_ge (i + 1) L.length with h | h
      · rw [Nat.mod_eq_of_lt h]
      · have : i + 1 = L.length := by omega
        rw [this, Nat.mod_self, hend]; rfl
    rw [e, step]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  have one : ∀ g k, H.formPerm.SameCycle g k := fun g k =>
    (List.Nodup.isCycleOn_formPerm hH).2 (hall g) (hall k)
  have := (rankin (x := P) (y := B) (by rw [order_room]; decide) _ hs one).1
  rw [card_heads, order_P] at this
  exact absurd this (by decide)

theorem rung_mul (L : List Call) (a g : Row) : rung L (a * g) = (rung L g).map (a * ·) := by
  induction L generalizing g with
  | nil => rfl
  | cons c L ih => 
    rw [rung_cons, rung_cons, mul_assoc, ih, List.map_append, List.map_map]
    congr 1

/-- "There is no way to ring all 5040 rows with plain leads and bobs alone." From no first row `g` is there
a list of plain leads and bobs, of any length, that comes back to `g` and has every row exactly once. -/
theorem thompson (g : Row) : ¬ ∃ L : List Call, Call.single ∉ L ∧ finish L g = g ∧
    ∀ r, (rung L g).count r = 1 := by
  rintro ⟨L, hL, hf, hc⟩
  have e : rung L g = (rung L 1).map (g * ·) := by rw [← rung_mul, mul_one]
  have hn : (rung L g).Nodup := List.nodup_iff_count_le_one.2 fun r => (hc r).le
  refine thompson_from_rounds L hL ?_ ?_ fun r => ?_
  · rw [finish_eq] at hf ⊢; rw [mul_eq_left.1 hf, one_mul]
  · rw [e] at hn; exact hn.of_map _
  · have : g * r ∈ rung L g := List.count_pos_iff.1 (by rw [hc]; norm_num)
    rw [e, List.mem_map] at this
    obtain ⟨r', h1, h2⟩ := this
    rwa [← mul_left_cancel h2]

end Arche.Developments.Treatises.Bells2
