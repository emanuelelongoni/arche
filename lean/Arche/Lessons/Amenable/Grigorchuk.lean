import Arche.Lessons.Amenable.GrigorchukHalves

namespace Arche.Lessons.Amenable.Grigorchuk

open GrigorchukHalves

/-- A letter `a` and a letter from `b, c, d` alternate. -/
def Alt (w : List L) : Prop := w.IsChain (fun x y => x = .a ↔ y ≠ .a)

/-- Two letters from `b, c, d` can be replaced by one, or cancel. -/
lemma third (x y : L) (hx : x ≠ .a) (hy : y ≠ .a) (h : x ≠ y) :
    ∃ z, z ≠ .a ∧ gen x * gen y = gen z ∧
      [x, y].count .d ≤ [z].count .d + 1 ∧ [x, y].count .c ≤ [z].count .c + 1 := by
  cases x <;> cases y <;> simp at hx hy h
  exacts [⟨.d, by decide, bc, by decide, by decide⟩, ⟨.c, by decide, bd, by decide, by decide⟩,
    ⟨.d, by decide, cb, by decide, by decide⟩, ⟨.b, by decide, cd, by decide, by decide⟩,
    ⟨.c, by decide, db, by decide, by decide⟩, ⟨.b, by decide, dc, by decide, by decide⟩]

/-- Step 4: by the relations each word can be shortened to an alternating word. A relation that
removes `j` letters `d`, or `j` letters `c`, shortens the word by at least `j`. -/
lemma reduce (w : List L) : ∃ v r, ev v = ev w ∧ Alt v ∧ v.length + r = w.length ∧
    w.count .d ≤ v.count .d + r ∧ w.count .c ≤ v.count .c + r := by
  induction w with
  | nil => exact ⟨[], 0, rfl, List.isChain_nil, rfl, by simp, by simp⟩
  | cons x w ih =>
    obtain ⟨v, r, e, hv, hl, hd, hc⟩ := ih
    have keep (h : Alt (x :: v)) : ∃ v' r', ev v' = ev (x :: w) ∧ Alt v' ∧
        v'.length + r' = (x :: w).length ∧ (x :: w).count .d ≤ v'.count .d + r' ∧
        (x :: w).count .c ≤ v'.count .c + r' :=
      ⟨x :: v, r, by simp [e], h, by simp; omega, by simp [List.count_cons]; omega,
        by simp [List.count_cons]; omega⟩
    cases v with
    | nil => exact keep (List.isChain_singleton _)
    | cons y v =>
      by_cases h : x = .a ↔ y ≠ .a
      · exact keep (List.isChain_cons_cons.mpr ⟨h, hv⟩)
      by_cases hxy : x = y
      · subst hxy
        refine ⟨v, r + 2, ?_, hv.tail, ?_, ?_, ?_⟩
        · rw [ev_cons, ← e, ev_cons, ← mul_assoc, sq, one_mul]
        · simp at hl ⊢; omega
        all_goals cases x <;> simp at hd hc ⊢ <;> omega
      · have hx : x ≠ .a := by rintro rfl; apply h; simp [Ne.symm hxy]
        have hy : y ≠ .a := by rintro rfl; apply h; simp [hx]
        obtain ⟨z, hz, ez, zd, zc⟩ := third x y hx hy hxy
        refine ⟨z :: v, r + 1, ?_, ?_, ?_, ?_, ?_⟩
        · rw [ev_cons, ev_cons, ← e, ev_cons, ← mul_assoc, ez]
        · cases v with
          | nil => exact List.isChain_singleton _
          | cons t v =>
            obtain ⟨h1, h2⟩ := List.isChain_cons_cons.mp hv
            exact List.isChain_cons_cons.mpr ⟨by simp [hz]; simp [hy] at h1; exact h1, h2⟩
        · simp at hl ⊢; omega
        · simp only [List.count_cons, List.count_nil] at hd zd ⊢; omega
        · simp only [List.count_cons, List.count_nil] at hc zc ⊢; omega

/-- In an alternating word the two kinds of letters are equally frequent, up to one. -/
lemma alt_count (w : List L) (h : Alt w) :
    w.length ≤ 2 * w.count .a + 1 ∧ 2 * w.count .a ≤ w.length + 1 ∧
    (w.head? = some .a → w.length ≤ 2 * w.count .a) ∧
    (w.head? ≠ some .a → 2 * w.count .a ≤ w.length) := by
  induction w with
  | nil => simp
  | cons x w ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih h.tail
    cases w with
    | nil => cases x <;> simp
    | cons y w =>
      have hxy := (List.isChain_cons_cons.mp h).1
      by_cases hx : x = .a
      · subst hx
        have hy : y ≠ .a := hxy.mp rfl
        simp [hy] at h1 h4 ⊢; omega
      · have hy : y = .a := by simpa [hx] using hxy
        subst hy
        simp at h3
        simp [hx] at h2 ⊢; omega

lemma letters (w : List L) :
    w.count .a + w.count .b + w.count .c + w.count .d = w.length := by
  induction w with
  | nil => rfl
  | cons x w ih => cases x <;> simp <;> omega

/-- Step 4: the numbers of letters in the two halves. A letter `d` gives only one letter, a
letter `c` gives a letter `d`, and a letter `b` gives a letter `c`. -/
lemma halves_count (w : List L) :
    (halves w).1.length ≤ w.length - w.count .a ∧ (halves w).2.length ≤ w.length - w.count .a ∧
    (halves w).1.length + (halves w).2.length + w.count .d = 2 * (w.length - w.count .a) ∧
    (halves w).1.count .d + (halves w).2.count .d = w.count .c ∧
    (halves w).1.count .c + (halves w).2.count .c = w.count .b := by
  induction w with
  | nil => simp [halves]
  | cons x w ih =>
    have := letters w
    cases x <;> simp [halves] <;> omega

lemma halves_append (v w : List L) : halves (v ++ w) =
    if Even (v.count .a) then ((halves v).1 ++ (halves w).1, (halves v).2 ++ (halves w).2)
    else ((halves v).1 ++ (halves w).2, (halves v).2 ++ (halves w).1) := by
  induction v with
  | nil => simp [halves]
  | cons x v ih =>
    cases x <;> simp [halves, ih, Nat.even_add_one] <;> split <;> simp_all

lemma ad4 : (gen .a * gen .d) ^ 4 = 1 := by
  have e : (gen .a * gen .d) ^ 2 = pair (gen .b, gen .b) := by
    rw [pow_two, ← mul_assoc, ada, d_pair, ← pair_mul]; simp
  rw [show 4 = 2 * 2 from rfl, pow_mul, e, ← pair_pow, pow_two]
  simp [sq, show ((1, 1) : Equiv.Perm Om × Equiv.Perm Om) = 1 from rfl, pair_one]

lemma swap_order {x y : L} {n : ℕ} (h : (gen x * gen y) ^ n = 1) : (gen y * gen x) ^ n = 1 := by
  have := congrArg (·⁻¹) h
  simpa [← inv_pow, mul_inv_rev, inv] using this

lemma double {x y : L} (hy : gen y = pair (gen .a, gen x))
    (hc : gen .a * gen y * gen .a = pair (gen x, gen .a)) (n : ℕ) :
    (gen .a * gen y) ^ (2 * n) = 1 ↔ (gen .a * gen x) ^ n = 1 := by
  have e : (gen .a * gen y) ^ 2 = pair (gen x * gen .a, gen .a * gen x) := by
    rw [pow_two, ← mul_assoc, hc]; nth_rw 1 [hy]; rw [← pair_mul]; rfl
  rw [pow_mul, e, ← pair_pow, Prod.pow_mk]
  constructor
  · intro h
    exact congrArg Prod.snd (pair_inj (h.trans pair_one.symm))
  · intro h
    rw [h, swap_order h]
    exact pair_one

lemma ad2 : (gen .a * gen .d) ^ 2 ≠ 1 := by
  have e : (gen .a * gen .d) ^ 2 = pair (gen .b, gen .b) := by
    rw [pow_two, ← mul_assoc, ada, d_pair, ← pair_mul]; simp
  intro h
  have hb : gen .b = 1 := congrArg Prod.fst (pair_inj ((e.symm.trans h).trans pair_one.symm))
  have := congrFun (DFunLike.congr_fun hb (cons false fun _ => false)) 1
  simp [gen_apply, act] at this

/-- Step 5: `ad`, `ac`, `ab` have the orders 4, 8, 16. -/
lemma orders : orderOf (gen .a * gen .d) = 4 ∧ orderOf (gen .a * gen .c) = 8 ∧
    orderOf (gen .a * gen .b) = 16 :=
  have c := double c_pair aca
  have b := double b_pair aba
  ⟨orderOf_eq_prime_pow (p := 2) (n := 1) ad2 ad4,
    orderOf_eq_prime_pow (p := 2) (n := 2) (mt (c 2).mp ad2) ((c 4).mpr ad4),
    orderOf_eq_prime_pow (p := 2) (n := 3) (mt (b 4).mp (mt (c 2).mp ad2))
      ((b 8).mpr ((c 4).mpr ad4))⟩

lemma ab16 : (gen .a * gen .b) ^ 16 = 1 := orders.2.2 ▸ pow_orderOf_eq_one _

/-- The remaining case of step 5: only the letters `a` and `b` occur. -/
lemma only_ab (n : ℕ) : ∀ w : List L, w.length = 2 * n → Alt w → w.count .c = 0 → w.count .d = 0 →
    ev w = (gen .a * gen .b) ^ n ∨ ev w = (gen .b * gen .a) ^ n := by
  have key : ∀ n, ∀ w : List L, w.length = 2 * n → Alt w → w.count .c = 0 → w.count .d = 0 →
      (w.head? ≠ some .b → ev w = (gen .a * gen .b) ^ n) ∧
      (w.head? ≠ some .a → ev w = (gen .b * gen .a) ^ n) := by
    intro n
    induction n with
    | zero => intro w h; simp [List.length_eq_zero_iff.mp h]
    | succ n ih =>
      intro w hl hw hc hd
      match w, hl, hw, hc, hd with
      | x :: y :: w, hl, hw, hc, hd =>
        obtain ⟨hxy, h'⟩ := List.isChain_cons_cons.mp hw
        obtain ⟨i1, i2⟩ := ih w (by simp at hl; omega) h'.tail
          (by simp [List.count_cons] at hc; omega) (by simp [List.count_cons] at hd; omega)
        have hz : ∀ z ∈ w.head?, (y = .a ↔ z ≠ .a) := by
          intro z hz
          cases w with
          | nil => simp at hz
          | cons t w => simp at hz; subst hz; exact (List.isChain_cons_cons.mp h').1
        cases x <;> cases y <;> simp at hxy hc hd ⊢
        · rw [i1 (fun e => by simpa using hz _ e), pow_succ', mul_assoc]
        · rw [i2 (fun e => by simpa using hz _ e), pow_succ', mul_assoc]
  intro w hl hw hc hd
  obtain ⟨h1, h2⟩ := key n w hl hw hc hd
  by_cases h : w.head? = some .a
  · exact .inl (h1 (by simp [h]))
  · exact .inr (h2 h)

/-- The order of `g` is a power of 2. -/
def Two (g : Equiv.Perm Om) : Prop := ∃ m : ℕ, g ^ 2 ^ m = 1

lemma up {g : Equiv.Perm Om} {m n : ℕ} (h : g ^ 2 ^ m = 1) (hn : m ≤ n) : g ^ 2 ^ n = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [pow_add, pow_mul, h, one_pow]

lemma Two.pair {x y} (hx : Two x) (hy : Two y) : Two (pair (x, y)) := by
  obtain ⟨m, hm⟩ := hx
  obtain ⟨n, hn⟩ := hy
  refine ⟨m + n, ?_⟩
  have h1 := up hm (Nat.le_add_right m n)
  have h2 := up hn (Nat.le_add_left n m)
  rw [← pair_pow]
  exact (congrArg _ (Prod.ext h1 h2)).trans pair_one

lemma Two.square {g} (h : Two (g * g)) : Two g := by
  obtain ⟨m, hm⟩ := h
  exact ⟨m + 1, by rw [pow_succ', pow_mul, pow_two, hm]⟩

lemma Two.conj {g} (l : L) (h : Two (gen l * g * gen l)) : Two g := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m, ?_⟩
  have e : gen l * g * gen l = gen l * g * (gen l)⁻¹ := by rw [inv]
  rw [e, conj_pow] at hm
  simpa using hm

/-- Step 5, by induction on the length of a word. -/
lemma power (n : ℕ) : ∀ w : List L, w.length = n → Two (ev w) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have less {w : List L} (h : w.length < n) : Two (ev w) := ih _ h w rfl
  -- the main case: an alternating word of even length
  have odd {w : List L} (hl : w.length = n) (hw : Even (w.length)) (h : Alt w)
      (ho : ¬ Even (w.count .a))
      (h1 : Two (ev ((halves w).1 ++ (halves w).2)))
      (h2 : Two (ev ((halves w).2 ++ (halves w).1))) : Two (ev w) := by
    apply Two.square
    rw [← ev_append, ev_even (by rw [List.count_append]; exact ⟨_, rfl⟩), two, halves_append,
      ite_eq_right ho]
    exact h1.pair h2
  have half {w : List L} (hl : w.length = n) (hw : Even w.length) (h : Alt w) :
      2 * (w.length - w.count .a) = n := by
    obtain ⟨k, hk⟩ := hw
    have := alt_count w h
    omega
  -- a word with a letter `d`
  have hasD {w : List L} (hl : w.length = n) (hw : Even w.length) (h : Alt w) (pos : 0 < n)
      (hd : 0 < w.count .d) : Two (ev w) := by
    have e := half hl hw h
    obtain ⟨c1, c2, c3, -, -⟩ := halves_count w
    by_cases ho : Even (w.count .a)
    · rw [ev_even ho]
      exact (less (by omega)).pair (less (by omega))
    · exact odd hl hw h ho (less (by rw [List.length_append]; omega))
        (less (by rw [List.length_append]; omega))
  -- a word of at most `n` letters with a letter `d`
  have withD {w : List L} (hl : w.length ≤ n) (hn : Even n) (pos : 0 < n)
      (hd : 0 < w.count .d) : Two (ev w) := by
    obtain ⟨v, r, e, hv, hr, hd', -⟩ := reduce w
    rw [← e]
    by_cases hlt : v.length < n
    · exact less hlt
    · exact hasD (by omega) (by rwa [show v.length = n by omega]) hv pos (by omega)
  intro w hl
  obtain ⟨v, r, e, hv, hr, -, -⟩ := reduce w
  rw [← e]
  by_cases hlt : v.length < n
  · exact less hlt
  replace hl : v.length = n := by omega
  clear e hr w hlt
  by_cases small : n ≤ 1
  · match v, hl with
    | [], _ => exact ⟨0, by simp⟩
    | [x], _ => exact ⟨1, by simp [pow_two, sq]⟩
    | _ :: _ :: _, hl => simp at hl; omega
  by_cases hn : Even n
  · rw [← hl] at hn
    by_cases hd : 0 < v.count .d
    · exact hasD hl hn hv (by omega) hd
    have c := halves_count v
    have e := half hl hn hv
    by_cases ho : Even (v.count .a)
    · rw [ev_even ho]
      exact (less (by omega)).pair (less (by omega))
    by_cases hc : 0 < v.count .c
    · exact odd hl hn hv ho
        (withD (by rw [List.length_append]; omega) (hl ▸ hn) (by omega)
          (by rw [List.count_append]; omega))
        (withD (by rw [List.length_append]; omega) (hl ▸ hn) (by omega)
          (by rw [List.count_append]; omega))
    · obtain ⟨k, hk⟩ := hn
      rcases only_ab k v (by omega) hv (by omega) (by omega) with h | h <;> rw [h] <;>
        refine ⟨4, ?_⟩ <;> rw [← pow_mul, mul_comm, pow_mul]
      · rw [show 2 ^ 4 = 16 from rfl, ab16, one_pow]
      · rw [show 2 ^ 4 = 16 from rfl, swap_order ab16, one_pow]
  · -- the first and the last letter are of the same kind: conjugate
    match v, hl, hv with
    | [], hl, _ => simp at hl; omega
    | x :: v, hl, hv =>
      obtain rfl | ⟨u, y, rfl⟩ := v.eq_nil_or_concat
      · simp at hl; omega
      apply Two.conj x
      have e : gen x * ev (x :: (u ++ [y])) * gen x = ev (u ++ [y, x]) := by
        simp only [ev_cons, ev_append, ev_nil, mul_one]
        rw [← mul_assoc (gen x) (gen x), GrigorchukHalves.sq, one_mul, mul_assoc]
      rw [List.concat_eq_append, e]
      rw [List.concat_eq_append] at hl hv
      have hr : Alt (x :: (u ++ [y])).reverse := by
        apply List.isChain_reverse.mpr
        exact hv.imp (fun _ _ h => by tauto)
      obtain ⟨p1, p2, p3, p4⟩ := alt_count _ hv
      obtain ⟨-, -, q3, q4⟩ := alt_count _ hr
      rw [List.length_reverse, List.count_reverse, hl] at q3 q4
      rw [hl] at p1 p2 p3 p4
      have same : x = .a ↔ y = .a := by
        simp at p3 p4 q3 q4
        by_cases hx : x = .a <;> by_cases hy : y = .a <;> simp [hx, hy] at p3 p4 q3 q4 ⊢ <;>
          exact hn (by rw [Nat.even_iff]; omega)
      have hl' : u.length + 2 = n := by simpa using hl
      by_cases hxy : y = x
      · subst hxy
        rw [show ev (u ++ [y, y]) = ev u by simp [GrigorchukHalves.sq]]
        exact less (by omega)
      · obtain ⟨z, -, ez, -⟩ := third y x (fun h => hxy (h.trans (same.mpr h).symm))
          (fun h => hxy ((same.mp h).trans h.symm)) hxy
        rw [show ev (u ++ [y, x]) = ev (u ++ [z]) by simp [ez]]
        exact less (by simp; omega)

/-- grp.amenable.grigorchuk.proof. The group generated by the four motions, which satisfy the
equations of the definition: (a) the relations, (b) it is infinite, (c) every element has an
order that is a power of 2. -/
theorem grigorchuk :
    ((∀ w, gen .a (cons false w) = cons true w) ∧ (∀ w, gen .a (cons true w) = cons false w) ∧
      (∀ w, gen .b (cons false w) = cons false (gen .a w)) ∧
      (∀ w, gen .b (cons true w) = cons true (gen .c w)) ∧
      (∀ w, gen .c (cons false w) = cons false (gen .a w)) ∧
      (∀ w, gen .c (cons true w) = cons true (gen .d w)) ∧
      (∀ w, gen .d (cons false w) = cons false w) ∧
      (∀ w, gen .d (cons true w) = cons true (gen .b w))) ∧
    (gen .a ^ 2 = 1 ∧ gen .b ^ 2 = 1 ∧ gen .c ^ 2 = 1 ∧ gen .d ^ 2 = 1 ∧
      gen .b * gen .c = gen .d ∧ gen .c * gen .b = gen .d ∧
      gen .c * gen .d = gen .b ∧ gen .d * gen .c = gen .b ∧
      gen .d * gen .b = gen .c ∧ gen .b * gen .d = gen .c) ∧
    Infinite (Subgroup.closure {gen .a, gen .b, gen .c, gen .d}) ∧
    ∀ g ∈ Subgroup.closure {gen .a, gen .b, gen .c, gen .d}, ∃ m : ℕ, g ^ 2 ^ m = 1 := by
  refine ⟨⟨act_a false, act_a true, act_b0, act_b1, act_c0, act_c1, act_d0, act_d1⟩, ?_,
    infinite, ?_⟩
  · simp only [pow_two]
    exact ⟨GrigorchukHalves.sq _, GrigorchukHalves.sq _, GrigorchukHalves.sq _,
      GrigorchukHalves.sq _, bc, cb, cd, dc, db, bd⟩
  · intro g hg
    obtain ⟨w, rfl⟩ := (mem_iff g).mp hg
    exact power _ w rfl

end Arche.Lessons.Amenable.Grigorchuk
