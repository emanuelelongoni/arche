import Mathlib.Data.List.Rotate
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.List
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Tactic
import TauCeti.GroupTheory.FreeGroup.Conjugacy.Basic

/-! # Rings of letters

Certificate for `x.grp.letters.rings.solution`. A letter is a pair `(x, s)`: `x` names `a` or `b`,
and `s = true` for the letter itself, `s = false` for its inverse. A word closes to a ring if it is
reduced and its last letter is not the inverse of the first: this is Mathlib's
`IsCyclicallyReduced`. -/

namespace Arche.Lessons.Next.N2Letters.Rings
open FreeGroup Finset

abbrev Letter := Bool × Bool
abbrev Word := List Letter

/-- The inverse letter. -/
def bar (y : Letter) : Letter := (y.1, !y.2)

open Classical in
/-- The reduced words of length `n`. -/
noncomputable def red (n : ℕ) : Finset Word :=
  (List.finite_length_eq Letter n).toFinset.filter IsReduced

open Classical in
/-- The words of length `n` that close to a ring. -/
noncomputable def ring (n : ℕ) : Finset Word :=
  (List.finite_length_eq Letter n).toFinset.filter IsCyclicallyReduced

/-- The number of the problem. -/
noncomputable def r (n : ℕ) : ℕ := (ring n).card

lemma mem_red {n : ℕ} {w : Word} : w ∈ red n ↔ w.length = n ∧ IsReduced w := by simp [red]
lemma mem_ring {n : ℕ} {w : Word} : w ∈ ring n ↔ w.length = n ∧ IsCyclicallyReduced w := by
  simp [ring]
lemma ring_sub (n : ℕ) : ring n ⊆ red n := fun _ h =>
  mem_red.2 ⟨(mem_ring.1 h).1, (mem_ring.1 h).2.1⟩

lemma beside (y p : Letter) : (y.1 = p.1 → y.2 = p.2) ↔ y ≠ bar p := by decide +revert
lemma bar_bar (y : Letter) : bar (bar y) = y := by decide +revert

/-- A letter may stand in front of a reduced word unless it is the inverse of the first letter. -/
lemma front (y p : Letter) (t : Word) :
    IsReduced (y :: p :: t) ↔ y ≠ bar p ∧ IsReduced (p :: t) := by
  rw [isReduced_cons_cons, beside]

/-- The same at the other end. -/
lemma back (q z : Letter) (t : Word) :
    IsReduced (t ++ [q] ++ [z]) ↔ IsReduced (t ++ [q]) ∧ z ≠ bar q := by
  constructor
  · intro h
    refine ⟨h.infix ⟨[], [z], by simp⟩, ?_⟩
    have := h.infix (L₁ := [q, z]) ⟨t, [], by simp⟩
    rw [isReduced_cons_cons, beside] at this
    rintro rfl
    exact this.1 (bar_bar q).symm
  · rintro ⟨h, hz⟩
    refine h.append_overlap (L₂ := [q]) ?_ (by simp)
    change IsReduced [q, z]
    rw [isReduced_cons_cons, beside]
    exact ⟨fun e => hz (by rw [e, bar_bar]), .singleton⟩

lemma three (p : Letter) : (univ.filter fun y : Letter => y ≠ bar p).card = 3 := by
  decide +revert
lemma count_ends (p q : Letter) : (univ.filter fun y : Letter => y ≠ bar p ∧ y ≠ q).card =
    if q = bar p then 3 else 2 := by decide +revert

/-- Step 1. There are `4 · 3^(n-1)` reduced words of length `n ≥ 1`. -/
theorem reduced_words (n : ℕ) : (red (n + 1)).card = 4 * 3 ^ n := by
  classical
  have step (n : ℕ) : (red (n + 1)).card =
      ∑ u ∈ red n, (univ.filter fun y : Letter => IsReduced (y :: u)).card := by
    rw [← card_sigma]
    refine (card_nbij' (fun s => s.2 :: s.1) (fun w => ⟨w.tail, w.headI⟩) ?_ ?_ ?_ ?_).symm
    · rintro ⟨u, y⟩ h
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_red, mem_filter, mem_univ,
        true_and] at h ⊢
      exact ⟨by simp [h.1.1], h.2⟩
    · rintro (_ | ⟨y, u⟩) h
      · simp [mem_red] at h
      · simp only [mem_coe, mem_red, List.length_cons, Nat.add_right_cancel_iff] at h
        simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_red, mem_filter, mem_univ, true_and]
        exact ⟨⟨h.1, h.2.infix ⟨[y], [], by simp⟩⟩, h.2⟩
    · rintro ⟨u, y⟩ _; rfl
    · rintro (_ | ⟨y, u⟩) h
      · simp [mem_red] at h
      · rfl
  induction n with
  | zero =>
    have : red 0 = {[]} := by
      ext w; simp only [mem_red, List.length_eq_zero_iff, mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, h ▸ .nil⟩⟩
    rw [step, this]
    simp [IsReduced.singleton]
  | succ n ih =>
    rw [step, sum_congr rfl (g := fun _ => 3), sum_const, ih, smul_eq_mul, pow_succ, mul_assoc]
    rintro (_ | ⟨p, t⟩) h
    · simp [mem_red] at h
    · rw [← three p]
      congr 1
      ext y
      simp only [mem_filter, mem_univ, true_and, front, (mem_red.1 h).2, and_true]

lemma flip_bar (y q : Letter) : bar y ≠ bar q ↔ y ≠ q := by decide +revert

/-- Step 1. A reduced word of length at least three that does not close is `y u y⁻¹`; for a word
`u` with first letter `p` and last letter `q` it is reduced exactly if `y ≠ p⁻¹` and `y ≠ q`. -/
lemma wrapped (y : Letter) {u : Word} (hu : IsReduced u) (ne : u ≠ []) :
    IsReduced (y :: (u ++ [bar y])) ↔ y ≠ bar (u.head ne) ∧ y ≠ u.getLast ne := by
  obtain ⟨p, t, rfl⟩ := List.exists_cons_of_ne_nil ne
  rw [List.cons_append, front, List.head_cons]
  refine and_congr_right fun _ => ?_
  rw [← List.cons_append]
  obtain ⟨s, q, e⟩ := List.eq_nil_or_concat (p :: t) |>.resolve_left ne
  simp only [List.concat_eq_append] at e
  simp only [e] at hu ⊢
  rw [back, List.getLast_append_singleton]
  simp only [hu, true_and]
  exact flip_bar y q

/-- `u` closes exactly if `q ≠ p⁻¹`. -/
lemma closes {u : Word} (hu : IsReduced u) (ne : u ≠ []) :
    IsCyclicallyReduced u ↔ u.getLast ne ≠ bar (u.head ne) := by
  rw [isCyclicallyReduced_iff, List.getLast?_eq_getLast_of_ne_nil ne, List.head?_eq_some_head ne]
  simp [hu, ← beside]

/-- Step 1. The number of words that do not close, counted by the inner word `u`. -/
theorem not_closing (n : ℕ) : (red (n + 3) \ ring (n + 3)).card =
    2 * r (n + 1) + 3 * (red (n + 1) \ ring (n + 1)).card := by
  classical
  have step : (red (n + 3) \ ring (n + 3)).card =
      ∑ u ∈ red (n + 1), (univ.filter fun y : Letter => IsReduced (y :: (u ++ [bar y]))).card := by
    rw [← card_sigma]
    refine (card_nbij' (fun s => s.2 :: (s.1 ++ [bar s.2]))
      (fun w => ⟨w.tail.dropLast, w.headI⟩) ?_ ?_ ?_ ?_).symm
    · rintro ⟨u, y⟩ h
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_red, mem_filter, mem_univ,
        true_and] at h
      simp only [mem_coe, mem_sdiff, mem_red, mem_ring]
      refine ⟨⟨by simp [h.1.1], h.2⟩, fun c => (closes h.2 (by simp)).1 c.2 (by simp)⟩
    · intro w h
      simp only [mem_coe, mem_sdiff, mem_red, mem_ring] at h
      obtain ⟨y, u, z, rfl⟩ : ∃ y u z, w = y :: (u ++ [z]) := by
        obtain _ | ⟨y, t⟩ := w
        · simp at h
        obtain rfl | ⟨u, z, rfl⟩ := List.eq_nil_or_concat t
        · simp at h
        · exact ⟨y, u, z, by simp⟩
      have e : z = bar y := by
        by_contra c
        exact h.2 ⟨h.1.1, (closes h.1.2 (by simp)).2 (by simpa using c)⟩
      subst e
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_red, mem_filter, mem_univ, true_and,
        List.tail_cons, List.dropLast_concat, List.headI_cons]
      refine ⟨⟨by simpa using h.1.1, h.1.2.infix ⟨[y], [bar y], by simp⟩⟩, h.1.2⟩
    · rintro ⟨u, y⟩ _; simp
    · intro w h
      simp only [mem_coe, mem_sdiff, mem_red, mem_ring] at h
      obtain _ | ⟨y, t⟩ := w
      · simp at h
      obtain rfl | ⟨u, z, rfl⟩ := List.eq_nil_or_concat t
      · simp at h
      have e : z = bar y := by
        by_contra c
        exact h.2 ⟨h.1.1, (closes h.1.2 (by simp)).2 (by simpa using c)⟩
      simp [e]
  have val (u) (hu : u ∈ red (n + 1)) :
      (univ.filter fun y : Letter => IsReduced (y :: (u ++ [bar y]))).card =
        if u ∈ ring (n + 1) then 2 else 3 := by
    have h := mem_red.1 hu
    have ne : u ≠ [] := by rintro rfl; simp at h
    have := count_ends (u.head ne) (u.getLast ne)
    simp only [mem_ring, h.1, true_and, closes h.2 ne, ne_eq, ite_not]
    rw [← this]
    congr 1
    ext y
    simp [wrapped y h.2 ne]
  rw [step, sum_congr rfl val, sum_ite, sum_const, sum_const, filter_mem_eq_inter,
    inter_eq_right.2 (ring_sub _), filter_notMem_eq_sdiff, r]
  simp only [smul_eq_mul]
  ring

/-- Step 1. The recursion `r_n = r_{n-2} + 8 · 3^(n-2)` for `n ≥ 3`. -/
theorem recursion {n : ℕ} (hn : 3 ≤ n) : r n = r (n - 2) + 8 * 3 ^ (n - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := not_closing m
  have a := card_sdiff_add_card_eq_card (ring_sub (m + 3))
  have b := card_sdiff_add_card_eq_card (ring_sub (m + 1))
  rw [reduced_words] at a b
  change _ + r (m + 3) = _ at a
  change _ + r (m + 1) = _ at b
  change r (m + 3) = r (m + 1) + 8 * 3 ^ (m + 1)
  rw [pow_succ] at *
  rw [pow_succ] at a
  omega

lemma r_one : r 1 = 4 := by
  rw [← show (red 1).card = 4 by simpa using reduced_words 0, r]
  congr 1
  refine (ring_sub 1).antisymm fun w hw => ?_
  have h := mem_red.1 hw
  obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 h.1
  exact mem_ring.2 ⟨rfl, .singleton⟩

lemma r_two : r 2 = 12 := by
  rw [← show (red 2).card = 12 by simpa using reduced_words 1, r]
  congr 1
  refine (ring_sub 2).antisymm fun w hw => ?_
  have h := mem_red.1 hw
  obtain ⟨y, z, rfl⟩ := List.length_eq_two.1 h.1
  refine mem_ring.2 ⟨rfl, (closes h.2 (by simp)).2 ?_⟩
  have := ((front y z []).1 h.2).1
  simp only [List.getLast_cons_cons, List.getLast_singleton, List.head_cons]
  rintro rfl
  exact this (bar_bar y).symm

/-- Step 2, part (a). -/
theorem formula (n : ℕ) (hn : 1 ≤ n) :
    (Odd n → r n = 3 ^ n + 1) ∧ (Even n → r n = 3 ^ n + 3) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain rfl | rfl | h : n = 1 ∨ n = 2 ∨ 3 ≤ n := by omega
    · exact ⟨fun _ => r_one, fun h => absurd h (by decide)⟩
    · exact ⟨fun h => absurd h (by decide), fun _ => r_two⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
      have step := recursion h
      have := ih m (by omega) (by omega)
      rw [Nat.add_sub_cancel] at step
      rw [step, pow_add]
      refine ⟨fun o => ?_, fun e => ?_⟩
      · rw [this.1 (by simpa [Nat.odd_add] using o)]; ring
      · rw [this.2 (by simpa [Nat.even_add] using e)]; ring

/-! ### Step 3: the words of prime length up to rotation -/

abbrev F := FreeGroup Bool

/-- The conjugacy classes whose shortest elements have length `p`. -/
def shortest (p : ℕ) : Set (ConjClasses F) :=
  {c | (∃ g ∈ c.carrier, g.toWord.length = p) ∧ ∀ g ∈ c.carrier, p ≤ g.toWord.length}

/-- The conjugacy class of a word. -/
def cls (w : Word) : ConjClasses F := ConjClasses.mk (FreeGroup.mk w)

lemma length_split (w : Word) : w.length =
    2 * (reduceCyclically.conjugator w).length + (reduceCyclically w).length := by
  have := congrArg List.length (reduceCyclically.conj_conjugator_reduceCyclically w)
  simp only [List.length_append, invRev_length] at this
  omega

/-- The shortest elements of a class are cyclically reduced, and the class of a cyclically reduced
word of length `p` is one of ours. -/
lemma shortest_eq (p : ℕ) : shortest p = cls '' (ring p : Set Word) := by
  ext c
  constructor
  · rintro ⟨⟨g, hg, len⟩, least⟩
    refine ⟨g.toWord, mem_coe.2 (mem_ring.2 ⟨len, ?_⟩), ?_⟩
    · have cr := reduceCyclically.isCyclicallyReduced (isReduced_toWord (x := g))
      have conj := isConj_mk_reduceCyclically g.toWord
      rw [mk_toWord] at conj
      have := least (FreeGroup.mk (reduceCyclically g.toWord)) (by
        rw [ConjClasses.mem_carrier_iff_mk_eq] at hg ⊢
        rw [← hg]
        exact (ConjClasses.mk_eq_mk_iff_isConj.2 conj).symm)
      rw [toWord_mk, cr.isReduced.reduce_eq] at this
      have split := length_split g.toWord
      have nil : reduceCyclically.conjugator g.toWord = [] :=
        List.eq_nil_of_length_eq_zero (by omega)
      have e := reduceCyclically.conj_conjugator_reduceCyclically g.toWord
      rw [nil] at e
      simp only [List.nil_append, invRev_empty, List.append_nil] at e
      rwa [e] at cr
    · rw [cls, mk_toWord]; exact ConjClasses.mem_carrier_iff_mk_eq.1 hg
  · rintro ⟨w, hw, rfl⟩
    have h := mem_ring.1 (mem_coe.1 hw)
    refine ⟨⟨FreeGroup.mk w, ConjClasses.mem_carrier_iff_mk_eq.2 rfl, ?_⟩, fun g hg => ?_⟩
    · rw [toWord_mk, h.2.isReduced.reduce_eq, h.1]
    · have conj : IsConj (FreeGroup.mk g.toWord) (FreeGroup.mk w) := by
        rw [mk_toWord]
        exact ConjClasses.mk_eq_mk_iff_isConj.1 (ConjClasses.mem_carrier_iff_mk_eq.1 hg)
      have rot := (isConj_mk_iff_isRotated
        (reduceCyclically.isCyclicallyReduced (isReduced_toWord (x := g))) h.2).1
        ((isConj_mk_reduceCyclically g.toWord).symm.trans conj)
      have := rot.perm.length_eq
      have := length_split g.toWord
      omega

lemma cls_eq {p : ℕ} {v w : Word} (hv : v ∈ ring p) (hw : w ∈ ring p) :
    cls v = cls w ↔ v ~r w :=
  ConjClasses.mk_eq_mk_iff_isConj.trans
    (isConj_mk_iff_isRotated (mem_ring.1 hv).2 (mem_ring.1 hw).2)

/-- If a rotation by `k` places with `0 < k < p` leaves a word of prime length `p` as it is, then
so does every rotation, and all letters are equal. -/
lemma all_equal {p k : ℕ} (hp : p.Prime) {w : Word} (len : w.length = p) (h0 : 0 < k) (hk : k < p)
    (h : w.rotate k = w) : ∃ y, w = List.replicate p y := by
  have mult (m : ℕ) : w.rotate (k * m) = w := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, ← List.rotate_rotate, ih, h]
  have all (n : ℕ) : w.rotate n = w := by
    have cop : Nat.Coprime k p := (Nat.coprime_of_lt_prime h0.ne' hk hp).symm
    obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime cop hp.one_lt
    have : (k * (m * n)) % p = n % p := by
      rw [← mul_assoc, Nat.mul_mod, hm, one_mul, Nat.mod_mod]
    rw [← List.rotate_mod, len, ← this, ← len, List.rotate_mod, mult]
  obtain ⟨y, hy⟩ := List.rotate_eq_self_iff_eq_replicate.1 all
  exact ⟨y, by rwa [len] at hy⟩

/-- A word whose letters are not all equal has `p` different rotations. -/
lemma rotations {p : ℕ} (hp : p.Prime) {w : Word} (len : w.length = p)
    (h : ¬∃ y, w = List.replicate p y) : ((range p).image fun k => w.rotate k).card = p := by
  rw [card_image_of_injOn, card_range]
  have key {i j : ℕ} (hij : i < j) (hj : j < p) : w.rotate i ≠ w.rotate j := fun e => by
    refine h (all_equal hp len (k := j - i) (by omega) (by omega) ?_)
    apply List.rotate_injective i
    change (w.rotate (j - i)).rotate i = w.rotate i
    rw [List.rotate_rotate, Nat.sub_add_cancel hij.le, e]
  intro i hi j hj e
  simp only [coe_range, Set.mem_Iio] at hi hj
  rcases lt_trichotomy i j with l | l | l
  exacts [(key l hj e).elim, l, (key l hi e.symm).elim]

lemma constant_ring {p : ℕ} (y : Letter) : List.replicate p y ∈ ring p := by
  refine mem_ring.2 ⟨List.length_replicate, ?_⟩
  have := (IsCyclicallyReduced.singleton (x := y)).flatten_replicate p
  simpa using this

/-- Step 3. The `3^p + 1` words fall into `4` classes with one word and classes with `p` words. -/
theorem classes {p : ℕ} (hp : p.Prime) (odd : Odd p) :
    ∃ m, (shortest p).ncard = 4 + m ∧ 3 ^ p + 1 = 4 + m * p := by
  classical
  let I : Finset (ConjClasses F) := (ring p).image cls
  let K : Finset (ConjClasses F) := univ.image fun y : Letter => cls (List.replicate p y)
  have KI : K ⊆ I := by
    intro c hc
    obtain ⟨y, -, rfl⟩ := mem_image.1 hc
    exact mem_image_of_mem _ (constant_ring y)
  have rep {y : Letter} {w : Word} (h : List.replicate p y ~r w) : w = List.replicate p y := by
    obtain ⟨n, rfl⟩ := h
    simp
  have K4 : K.card = 4 := by
    rw [card_image_of_injective]
    · rfl
    · intro y z h
      have := rep ((cls_eq (constant_ring y) (constant_ring z)).1 h)
      exact ((List.replicate_right_inj hp.ne_zero).1 this).symm
  have fibK (c) (hc : c ∈ K) : ((ring p).filter fun w => cls w = c).card = 1 := by
    obtain ⟨y, -, rfl⟩ := mem_image.1 hc
    rw [card_eq_one]
    refine ⟨List.replicate p y, ?_⟩
    ext w
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hw, e⟩
      exact rep ((cls_eq (constant_ring y) hw).1 e.symm)
    · rintro rfl
      exact ⟨constant_ring y, rfl⟩
  have fibI (c) (hc : c ∈ I \ K) : ((ring p).filter fun w => cls w = c).card = p := by
    obtain ⟨hI, hK⟩ := mem_sdiff.1 hc
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hI
    have len := (mem_ring.1 hw).1
    refine Eq.trans ?_ (rotations hp len (w := w) ?_)
    · congr 1
      ext v
      simp only [mem_filter, mem_image, mem_range]
      constructor
      · rintro ⟨hv, e⟩
        obtain ⟨n, rfl⟩ := ((cls_eq hv hw).1 e).symm
        exact ⟨n % p, Nat.mod_lt _ hp.pos, by rw [← len, List.rotate_mod]⟩
      · rintro ⟨k, -, rfl⟩
        have hv : w.rotate k ∈ ring p :=
          mem_ring.2 ⟨by rw [List.length_rotate, len], (mem_ring.1 hw).2.rotate k⟩
        exact ⟨hv, (cls_eq hv hw).2 (List.IsRotated.symm ⟨k, rfl⟩)⟩
    · rintro ⟨y, rfl⟩
      exact hK (mem_image_of_mem _ (mem_univ y))
  refine ⟨(I \ K).card, ?_, ?_⟩
  · rw [shortest_eq, ← coe_image, Set.ncard_coe_finset, ← card_sdiff_add_card_eq_card KI, K4,
      add_comm]
  · rw [← (formula p hp.one_le).1 odd, r,
      card_eq_sum_card_image cls (ring p)]
    change ∑ c ∈ I, _ = _
    rw [← sum_sdiff KI, sum_congr rfl fibK, sum_congr rfl fibI, sum_const, sum_const, K4]
    simp [add_comm]

/-- `x.grp.letters.rings.solution`: the recursion and the formulas of (a), the number of conjugacy
classes of (b) with the divisibility, and the two values of the remark. -/
theorem solution :
    (r 1 = 4 ∧ r 2 = 12 ∧ (∀ n, 3 ≤ n → r n = r (n - 2) + 8 * 3 ^ (n - 2)) ∧
      ∀ n, 1 ≤ n → (Odd n → r n = 3 ^ n + 1) ∧ (Even n → r n = 3 ^ n + 3)) ∧
    (∀ p : ℕ, p.Prime → Odd p →
      (shortest p).ncard = 4 + (3 ^ p - 3) / p ∧ p ∣ 3 ^ p - 3) ∧
    (shortest 3).ncard = 12 ∧ (shortest 7).ncard = 316 := by
  have b (p : ℕ) (hp : p.Prime) (odd : Odd p) :
      (shortest p).ncard = 4 + (3 ^ p - 3) / p ∧ p ∣ 3 ^ p - 3 := by
    obtain ⟨m, h, e⟩ := classes hp odd
    have e' : 3 ^ p - 3 = m * p := by omega
    exact ⟨by rw [h, e', Nat.mul_div_cancel _ hp.pos], e' ▸ dvd_mul_left _ _⟩
  exact ⟨⟨r_one, r_two, fun n => recursion, formula⟩, b,
    (b 3 (by norm_num) (by decide)).1, (b 7 (by norm_num) (by decide)).1⟩

end Arche.Lessons.Next.N2Letters.Rings
