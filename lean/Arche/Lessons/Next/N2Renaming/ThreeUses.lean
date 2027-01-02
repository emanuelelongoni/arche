import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-! # Three full exchanges never give a 3-cycle

Certificate for `x.grp.renaming.three-uses.solution`. -/

namespace Arche.Lessons.Next.N2Renaming.ThreeUses

open Equiv Equiv.Perm

variable {α : Type*}

/-- A full exchange: it exchanges all points in pairs. -/
def Full (x : Perm α) : Prop := (∀ a, x (x a) = a) ∧ ∀ a, x a ≠ a

/-- The points of the cycle of `u` through `a`; it is `{a}` if `u` fixes `a`. -/
def cycleAt (u : Perm α) (a : α) : Set α := {b | u.SameCycle a b}

/-- The cycles of length `k` of `u`, as sets of points. Fixed points are cycles of length `1`. -/
def cycles (u : Perm α) (k : ℕ) : Set (Set α) := {C | (∃ a, C = cycleAt u a) ∧ C.ncard = k}

theorem cycleAt_eq {u : Perm α} {a b : α} (h : b ∈ cycleAt u a) : cycleAt u a = cycleAt u b :=
  Set.ext fun _ => ⟨fun hc => (SameCycle.symm h).trans hc, fun hc => SameCycle.trans h hc⟩

/-- Step 1: `x u = u⁻¹ x` for `u = x y`. -/
theorem reverse {x y : Perm α} (hx : Full x) (hy : Full y) : x * (x * y) = (x * y)⁻¹ * x := by
  have xx : x * x = 1 := Equiv.ext hx.1
  have yy : y * y = 1 := Equiv.ext hy.1
  rw [mul_inv_rev, inv_eq_of_mul_eq_one_left xx, inv_eq_of_mul_eq_one_left yy, mul_assoc y, xx,
    mul_one, ← mul_assoc, xx, one_mul]

/-- Step 1: `x u^k = u^(-k) x` for all integers `k`. -/
theorem reverse_zpow {x y : Perm α} (hx : Full x) (hy : Full y) (k : ℤ) (a : α) :
    x (((x * y) ^ k) a) = ((x * y) ^ (-k)) (x a) := by
  have semi : SemiconjBy x (x * y) (x * y)⁻¹ := reverse hx hy
  have := congrArg (fun p : Perm α => p a) (semi.zpow_right k)
  rw [inv_zpow, ← zpow_neg] at this
  exact this

/-- Step 1: `x` carries the points of a cycle of `u` to the points of a cycle of `u`. -/
theorem carries {x y : Perm α} (hx : Full x) (hy : Full y) (a : α) :
    x '' cycleAt (x * y) a = cycleAt (x * y) (x a) := by
  ext b
  constructor
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨-k, (reverse_zpow hx hy k a).symm⟩
  · rintro ⟨k, rfl⟩
    exact ⟨((x * y) ^ (-k)) a, ⟨-k, rfl⟩, by rw [reverse_zpow hx hy, neg_neg]⟩

/-- Step 1: `x` carries no cycle of `u` to itself. -/
theorem no_cycle_kept {x y : Perm α} (hx : Full x) (hy : Full y) (a : α) :
    cycleAt (x * y) (x a) ≠ cycleAt (x * y) a := by
  intro same
  obtain ⟨i, hi⟩ : x a ∈ cycleAt (x * y) a := same ▸ SameCycle.refl _ _
  have move (k : ℤ) : x (((x * y) ^ k) a) = ((x * y) ^ (i - k)) a := by
    rw [reverse_zpow hx hy, ← hi, ← Perm.mul_apply, ← zpow_add]
    congr 2; ring
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd' i
  · -- `x` fixes `u^k(a)`
    exact hx.2 _ ((move k).trans (by rw [hk]; congr 2; ring))
  · -- `y = x u` fixes `u^k(a)`
    refine hy.2 (((x * y) ^ k) a) ?_
    have next : ((x * y) ^ (k + 1)) a = x (y (((x * y) ^ k) a)) := by
      rw [add_comm, zpow_add, zpow_one]; rfl
    calc y (((x * y) ^ k) a) = x (((x * y) ^ (k + 1)) a) := by rw [next, hx.1]
      _ = ((x * y) ^ k) a := by rw [move, hk]; congr 2; ring

/-- Part (a): the number of cycles of length `k` of `x y` is even. -/
theorem part_a [Finite α] {x y : Perm α} (hx : Full x) (hy : Full y) (k : ℕ) :
    Even (cycles (x * y) k).ncard := by
  classical
  have fin : (cycles (x * y) k).Finite := Set.toFinite _
  rw [Set.ncard_eq_toFinset_card _ fin, ← ZMod.natCast_eq_zero_iff_even]
  have pairs : ∑ _C ∈ fin.toFinset, (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun C _ => x '' C) (fun _ _ => by decide) ?_ ?_ ?_
    · intro C hC _
      obtain ⟨⟨a, rfl⟩, -⟩ := fin.mem_toFinset.1 hC
      rw [carries hx hy]
      exact no_cycle_kept hx hy a
    · intro C hC
      obtain ⟨⟨a, rfl⟩, size⟩ := fin.mem_toFinset.1 hC
      refine fin.mem_toFinset.2 ⟨⟨x a, carries hx hy a⟩, ?_⟩
      rw [Set.ncard_image_of_injective _ x.injective, size]
    · intro C _
      rw [Set.image_image]
      simp [hx.1]
  simpa using pairs

/-- If `S` is one cycle of `u` with at least three points, and `u` moves the other points in pairs or
not at all, then `S` is the only cycle of its length. -/
theorem only_cycle {u : Perm α} {S : Finset α} {p : α}
    (one : ∀ b ∈ S, u.SameCycle p b) (hp : p ∈ S) (stay : ∀ b ∈ S, u b ∈ S)
    (rest : ∀ b ∉ S, u (u b) = b) (three : 3 ≤ S.card) : (cycles u S.card).ncard = 1 := by
  have whole : cycleAt u p = S := by
    have iff (b : α) : u b ∈ S ↔ b ∈ S :=
      ⟨fun h => by_contra fun hb => hb (rest b hb ▸ stay _ h), stay b⟩
    ext b
    refine ⟨?_, one b⟩
    rintro ⟨k, rfl⟩
    induction k using Int.induction_on with
    | zero => exact hp
    | succ k ih =>
      rw [add_comm, zpow_add, zpow_one]
      exact stay _ ih
    | pred k ih =>
      refine (iff _).1 ?_
      rw [← Perm.mul_apply, ← zpow_one_add, add_sub_cancel]
      exact ih
  rw [Set.ncard_eq_one]
  refine ⟨S, Set.eq_singleton_iff_unique_mem.2
    ⟨⟨⟨p, whole.symm⟩, Set.ncard_coe_finset S⟩, ?_⟩⟩
  rintro C ⟨⟨a, rfl⟩, size⟩
  by_cases ha : a ∈ S
  · rw [← whole]
    exact (cycleAt_eq (one a ha)).symm
  · -- the other cycles have at most two points
    exfalso
    have small : cycleAt u a ⊆ {a, u a} := by
      rintro _ ⟨k, rfl⟩
      have sq : (u ^ (2 : ℤ)) a = a := rest a ha
      have even (j : ℤ) : (u ^ (2 * j)) a = a := by
        rw [zpow_mul]; exact zpow_apply_eq_self_of_apply_eq_self sq j
      obtain ⟨j, rfl | rfl⟩ := Int.even_or_odd' k
      · exact .inl (even j)
      · right
        rw [add_comm, zpow_add, zpow_one, Perm.mul_apply, even]
        rfl
    have := (Set.ncard_le_ncard small (Set.toFinite _)).trans ((Set.ncard_insert_le a {u a}).trans
      (by rw [Set.ncard_singleton] : _ ≤ 2))
    omega

/-- The names of a 3-cycle `c = (p q r)`. -/
theorem names [Fintype α] [DecidableEq α] {c : Perm α} (hc : c.IsThreeCycle) :
    ∃ p q r, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ c p = q ∧ c q = r ∧ c r = p ∧
      ∀ b, b ≠ p → b ≠ q → b ≠ r → c b = b := by
  obtain ⟨p, hp⟩ : ∃ p, c p ≠ p := by
    by_contra h
    exact hc.ne_one (Equiv.ext fun a => not_not.1 fun e => h ⟨a, e⟩)
  have third : c (c (c p)) = p := by
    have : (c ^ 3) p = p := by rw [← hc.orderOf, pow_orderOf_eq_one]; rfl
    exact this
  have hr : c (c p) ≠ p := fun e => hp (by rw [e] at third; exact third)
  refine ⟨p, c p, c (c p), hp.symm, hr.symm, fun e => hp (c.injective e).symm, rfl, rfl, third,
    fun b h1 h2 h3 => ?_⟩
  have supp := hc.supportFinset_eq_iff_mem_supportFinset.2 (mem_supportFinset_iff.2 hp)
  have : b ∉ c.supportFinset := by rw [supp]; simp [h1, h2, h3]
  exact notMem_supportFinset_iff.1 this

/-- A 3-cycle has exactly one cycle of length three. -/
theorem three_cycle_count [Fintype α] [DecidableEq α] {c : Perm α} (hc : c.IsThreeCycle) :
    (cycles c 3).ncard = 1 := by
  obtain ⟨p, q, r, pq, pr, qr, hp, hq, hr, out⟩ := names hc
  have card : ({p, q, r} : Finset α).card = 3 := Finset.card_eq_three.2 ⟨p, q, r, pq, pr, qr, rfl⟩
  rw [← card]
  have s1 : c.SameCycle p q := ⟨1, hp⟩
  have s2 : c.SameCycle q r := ⟨1, hq⟩
  refine only_cycle (p := p) ?_ (by simp) ?_ ?_ card.ge
  · simpa using ⟨SameCycle.refl _ _, s1, s1.trans s2⟩
  · simp [hp, hq, hr]
  · intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    rw [out b hb.1 hb.2.1 hb.2.2, out b hb.1 hb.2.1 hb.2.2]

section StepThree

variable [DecidableEq α] {c z : Perm α} {p q r : α}

/-- Step 3, the second case: if `p` and `q` form a pair of `z`, then `c z` has the cycle `(p r s)`,
fixes `q`, and is `z` on the other points. -/
theorem pair_case (hz : Full z) (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) (hp : c p = q)
    (hq : c q = r) (hr : c r = p) (out : ∀ b, b ≠ p → b ≠ q → b ≠ r → c b = b) (pair : z p = q) :
    (cycles (c * z) 3).ncard = 1 := by
  have turn {a b : α} (e : z a = b) : a = z b := by rw [← e, hz.1]
  have zq : z q = p := by rw [← pair, hz.1]
  have sp : z r ≠ p := fun e => qr (by rw [← pair, ← e, hz.1])
  have sq : z r ≠ q := fun e => pr (by rw [← zq, ← e, hz.1])
  have sr : z r ≠ r := hz.2 r
  have card : ({p, r, z r} : Finset α).card = 3 :=
    Finset.card_eq_three.2 ⟨p, r, z r, pr, sp.symm, sr.symm, rfl⟩
  have v1 : (c * z) p = r := by rw [Perm.mul_apply, pair, hq]
  have v2 : (c * z) r = z r := out _ sp sq sr
  have v3 : (c * z) (z r) = p := by rw [Perm.mul_apply, hz.1, hr]
  have v4 : (c * z) q = q := by rw [Perm.mul_apply, zq, hp]
  have s1 : (c * z).SameCycle p r := ⟨1, v1⟩
  have s2 : (c * z).SameCycle r (z r) := ⟨1, v2⟩
  rw [← card]
  refine only_cycle (p := p) ?_ (by simp) ?_ ?_ card.ge
  · simpa using ⟨SameCycle.refl _ _, s1, s1.trans s2⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro b (rfl | rfl | rfl)
    · exact .inr (.inl v1)
    · exact .inr (.inr v2)
    · exact .inl v3
  · intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    obtain ⟨bp, br, bs⟩ := hb
    by_cases bq : b = q
    · rw [bq, v4, v4]
    · have v : (c * z) b = z b := out _ (fun e => bq ((turn e).trans pair))
        (fun e => bp ((turn e).trans zq)) (fun e => bs (turn e))
      rw [v, Perm.mul_apply, hz.1, out b bp bq br]

/-- Step 3, the first case: if `p, q, r` lie in three different pairs of `z`, then `c z` has the cycle
`(p p' q q' r r')` and is `z` on the other points. -/
theorem separate_case (hz : Full z) (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) (hp : c p = q)
    (hq : c q = r) (hr : c r = p) (out : ∀ b, b ≠ p → b ≠ q → b ≠ r → c b = b)
    (n1 : z p ≠ q) (n2 : z q ≠ r) (n3 : z r ≠ p) : (cycles (c * z) 6).ncard = 1 := by
  have turn {a b : α} (e : z a = b) : a = z b := by rw [← e, hz.1]
  have flip {a b : α} (h : z a ≠ b) : z b ≠ a := fun e => h (by rw [← e, hz.1])
  have nodup : [p, z p, q, z q, r, z r].Nodup := by
    simp [z.injective.eq_iff, pq, pr, qr, n1, n2, n3.symm, (hz.2 _).symm,
      flip n3, (flip n1).symm, (flip n2).symm]
  have card : ({p, z p, q, z q, r, z r} : Finset α).card = 6 := by
    have : _ = 6 := List.toFinset_card_of_nodup nodup
    simpa only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using this
  have v1 : (c * z) p = z p := out _ (hz.2 p) n1 (flip n3)
  have v2 : (c * z) (z p) = q := by rw [Perm.mul_apply, hz.1, hp]
  have v3 : (c * z) q = z q := out _ (flip n1) (hz.2 q) n2
  have v4 : (c * z) (z q) = r := by rw [Perm.mul_apply, hz.1, hq]
  have v5 : (c * z) r = z r := out _ n3 (flip n2) (hz.2 r)
  have v6 : (c * z) (z r) = p := by rw [Perm.mul_apply, hz.1, hr]
  have s1 : (c * z).SameCycle p (z p) := ⟨1, v1⟩
  have s2 : (c * z).SameCycle p q := s1.trans ⟨1, v2⟩
  have s3 : (c * z).SameCycle p (z q) := s2.trans ⟨1, v3⟩
  have s4 : (c * z).SameCycle p r := s3.trans ⟨1, v4⟩
  have s5 : (c * z).SameCycle p (z r) := s4.trans ⟨1, v5⟩
  rw [← card]
  refine only_cycle (p := p) ?_ (by simp) ?_ ?_ (by omega)
  · simpa using ⟨SameCycle.refl _ _, s1, s2, s3, s4, s5⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro b (rfl | rfl | rfl | rfl | rfl | rfl)
    · rw [v1]; simp
    · rw [v2]; simp
    · rw [v3]; simp
    · rw [v4]; simp
    · rw [v5]; simp
    · rw [v6]; simp
  · intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
    have v : (c * z) b = z b := out _ (fun e => b2 (turn e)) (fun e => b4 (turn e)) (fun e => b6 (turn e))
    rw [v, Perm.mul_apply, hz.1, out b b1 b3 b5]

end StepThree

/-- `x.grp.renaming.three-uses.solution`: (a) the product of two full exchanges has, for every
`k ≥ 1`, an even number of cycles of length `k`; (b) a product of one, two or three full exchanges is
never a 3-cycle. -/
theorem three_uses (n : ℕ) :
    (∀ x y : Perm (Fin n), Full x → Full y → ∀ k ≥ 1, Even (cycles (x * y) k).ncard) ∧
    (∀ x : Perm (Fin n), Full x → ¬ x.IsThreeCycle) ∧
    (∀ x y : Perm (Fin n), Full x → Full y → ¬ (x * y).IsThreeCycle) ∧
    ∀ x y z : Perm (Fin n), Full x → Full y → Full z → ¬ (x * y * z).IsThreeCycle := by
  refine ⟨fun x y hx hy k _ => part_a hx hy k, fun x hx three => ?_, fun x y hx hy three => ?_,
    fun x y z hx hy hz three => ?_⟩
  · -- Step 2: one full exchange has the order two
    have := orderOf_dvd_of_pow_eq_one (show x ^ 2 = 1 from Equiv.ext hx.1)
    rw [three.orderOf] at this
    exact absurd this (by decide)
  · -- Step 2: a 3-cycle has exactly one cycle of length three
    have := part_a hx hy 3
    rw [three_cycle_count three] at this
    exact absurd this (by decide)
  · -- Step 3
    obtain ⟨p, q, r, pq, pr, qr, hp, hq, hr, out⟩ := names three
    have move : x * y * z * z = x * y := by
      rw [mul_assoc, show z * z = 1 from Equiv.ext hz.1, mul_one]
    have no (k : ℕ) (one : (cycles (x * y * z * z) k).ncard = 1) : False := by
      have := part_a hx hy k
      rw [← move, one] at this
      exact absurd this (by decide)
    by_cases h1 : z p = q
    · exact no 3 (pair_case hz pq pr qr hp hq hr out h1)
    by_cases h2 : z q = r
    · exact no 3 (pair_case hz qr pq.symm pr.symm hq hr hp (fun b a1 a2 a3 => out b a3 a1 a2) h2)
    by_cases h3 : z r = p
    · exact no 3 (pair_case hz pr.symm qr.symm pq hr hp hq (fun b a1 a2 a3 => out b a2 a3 a1) h3)
    exact no 6 (separate_case hz pq pr qr hp hq hr out h1 h2 h3)

end Arche.Lessons.Next.N2Renaming.ThreeUses
