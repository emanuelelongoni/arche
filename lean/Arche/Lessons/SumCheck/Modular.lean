import Arche.Lessons.RandomBits.PolyTime
import Arche.Lessons.Complexity.MillerRabin

/-!
# Arithmetic modulo `p` on machines

Numbers are given by their binary digits. Comparison, subtraction, products and powers modulo `p`
and the Miller-Rabin test are computed in polynomial time in the sense of `Poly`.
-/

namespace Arche.Lessons.SumCheck.Modular

open Function Polynomial Arche.Lessons.Complexity TauCeti TauCeti.Computability
open Computability (encodeNat)
open RandomBits.PolyTime (poly_take poly_drop poly_pieces pieces)

abbrev Word := List Bool

variable {α β : Type} [Coded α] [Coded β]

/-! ### Comparison and subtraction -/

lemma poly_num {w : α → Word} (hw : Poly w) : Poly fun a => num (w a) := by
  refine fun _ => (?_ : Poly fun a => encodeNat (num (w a))) ()
  simp only [← trim_eq]
  exact Poly.trim hw

lemma poly_mapNot {w : α → Word} (hw : Poly w) : Poly fun a => (w a).map (!·) := by
  have run (v : Word) : v.foldl (fun (s : Word) b => s ++ [!b]) [] = v.map (!·) := by
    induction v using List.reverseRecOn with
    | nil => rfl
    | append_singleton v b ih => simp [ih]
  obtain ⟨q, hq⟩ := hw.size
  have h := Poly.foldWord hw (init := fun _ => ([] : Word)) (.const _)
    (step := fun _ s b => s ++ [!b]) (by fun_prop) ⟨q, fun a pre hp => by
      rw [run, sz_word, List.length_map]
      exact hp.length_le.trans (by simpa only [sz_word] using hq a)⟩
  simpa only [run] using h

/-- As many ones as `w` has letters. -/
lemma poly_ones {w : α → Word} (hw : Poly w) : Poly fun a => ones (w a).length := by
  simpa [ones] using Poly.clock X hw

lemma num_not (w : Word) : num (w.map (!·)) + num w + 1 = 2 ^ w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.map_cons, num_cons, num_cons, List.length_cons, pow_succ, ← ih]
    cases b <;> simp <;> ring

lemma num_ones (k : ℕ) : num (ones k) + 1 = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have : ones (k + 1) = true :: ones k := rfl
    rw [this, num_cons, pow_succ, ← ih, Bool.toNat_true]; ring

lemma num_lt (w : Word) : num w < 2 ^ w.length := by have := num_not w; omega

lemma num_take (w : Word) (k : ℕ) : num (w.take k) = num w % 2 ^ k := by
  rcases le_total w.length k with h | h
  · rw [List.take_of_length_le h, Nat.mod_eq_of_lt]
    exact (num_lt w).trans_le (Nat.pow_le_pow_right (by omega) h)
  · have e := num_append (w.take k) (w.drop k)
    have l := num_lt (w.take k)
    rw [List.take_append_drop, List.length_take_of_le h] at e
    rw [List.length_take_of_le h] at l
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt l]

/-- The digits of `2^L + m - n`, where `L` is the number of the digits of `m` and `n` together. -/
def diff (m n : ℕ) : Word :=
  encodeNat (m + num ((encodeNat n).map (!·) ++ ones (encodeNat m).length) + 1)

lemma diff_eq (m n : ℕ) : num (diff m n) + n =
    m + 2 ^ ((encodeNat n).length + (encodeNat m).length) := by
  have h₁ := num_not (encodeNat n)
  have h₂ := num_ones (encodeNat m).length
  rw [diff, num_encodeNat, num_append, List.length_map, pow_add, ← h₂, mul_add]
  rw [num_encodeNat] at h₁
  omega

lemma lt_pow (n : ℕ) : n < 2 ^ (encodeNat n).length := by
  rw [length_encodeNat]; exact Nat.lt_size_self n

lemma poly_diff {f g : α → ℕ} (hf : Poly f) (hg : Poly g) : Poly fun a => diff (f a) (g a) :=
  Poly.digits (Poly.add (Poly.add hf (poly_num (Poly.append (poly_mapNot hg.digits)
    (poly_ones hf.digits)))) (.const 1))

lemma le_iff_diff (m n : ℕ) :
    n ≤ m ↔ ¬ (diff m n).length ≤ (encodeNat n ++ encodeNat m).length := by
  have h := diff_eq m n
  have e : (diff m n).length = (num (diff m n)).size := by
    rw [← length_encodeNat, diff, num_encodeNat]
  rw [e, List.length_append, Nat.size_le]
  omega

@[fun_prop] lemma poly_le {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly fun a => decide (g a ≤ f a) := by
  have h := (Poly.lengthLE (hg.digits.append hf.digits) (poly_diff hf hg)).not
  convert h using 2 with a
  rw [← decide_not, decide_eq_decide]
  exact le_iff_diff _ _

@[fun_prop] lemma poly_sub {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly fun a => f a - g a := by
  have h := (poly_le hf hg).ite (poly_num (poly_take (hg.digits.append hf.digits) (poly_diff hf hg)))
    (.const 0)
  convert h using 2 with a
  have e := diff_eq (f a) (g a)
  have l := lt_pow (f a)
  have l' : 2 ^ (encodeNat (f a)).length ≤
      2 ^ ((encodeNat (g a)).length + (encodeNat (f a)).length) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  rw [num_take, List.length_append]
  by_cases h : g a ≤ f a
  · have : num (diff (f a) (g a)) = (f a - g a) +
        2 ^ ((encodeNat (g a)).length + (encodeNat (f a)).length) := by omega
    simp only [h, decide_true, ite_true]
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]; omega

/-! ### Products and powers -/

/-- Subtract `p` once if this is possible. -/
def red (p x : ℕ) : ℕ := if decide (p ≤ x) then x - p else x

lemma red_le (p x : ℕ) : red p x ≤ x := by unfold red; split <;> omega

lemma red_eq {p x : ℕ} (h : x < 2 * p) : red p x = x % p := by
  unfold red
  by_cases h' : p ≤ x
  · rw [Nat.mod_eq_sub_mod h', Nat.mod_eq_of_lt (by omega : x - p < p)]; simp [h']
  · rw [Nat.mod_eq_of_lt (by omega)]; simp [h']

lemma poly_red {p x : α → ℕ} (hp : Poly p) (hx : Poly x) : Poly fun a => red (p a) (x a) :=
  Poly.ite (by fun_prop) (by fun_prop) hx

/-- Double and add, beginning with the highest digit. -/
def times (p a : ℕ) (w : Word) : ℕ :=
  w.foldr (fun b s => red p (red p (s + s) + if b then a else 0)) 0

lemma times_eq {p a : ℕ} (ha : a < p) (w : Word) : times p a w = a * num w % p := by
  induction w with
  | nil => simp [times]
  | cons b w ih =>
    have e : times p a (b :: w) = red p (red p (times p a w + times p a w) + if b then a else 0) := rfl
    have l : times p a w < p := by rw [ih]; exact Nat.mod_lt _ (by omega)
    have l' : (times p a w + times p a w) % p < p := Nat.mod_lt _ (by omega)
    rw [e, red_eq (x := times p a w + _) (by omega), red_eq (by split <;> omega), ih, num_cons]
    have : a * (b.toNat + 2 * num w) = (a * num w + a * num w) + if b then a else 0 := by
      cases b <;> simp <;> ring
    rw [this, ← Nat.add_mod, Nat.mod_add_mod]

lemma times_le (p a : ℕ) (w : Word) : times p a w + a ≤ 2 ^ w.length * a := by
  induction w with
  | nil => simp [times]
  | cons b w ih =>
    have e : times p a (b :: w) = red p (red p (times p a w + times p a w) + if b then a else 0) := rfl
    have h₁ := red_le p (red p (times p a w + times p a w) + if b then a else 0)
    have h₂ := red_le p (times p a w + times p a w)
    have h₃ : (if b then a else 0) ≤ a := by split <;> omega
    rw [e, List.length_cons, pow_succ]
    nlinarith

lemma size_shift (a k : ℕ) : (2 ^ k * a).size ≤ k + a.size := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self a) (by positivity)

lemma size_mono {a b : ℕ} (h : a ≤ b) : a.size ≤ b.size := Nat.size_le_size h

lemma poly_times {p x : α → ℕ} {w : α → Word} (hp : Poly p) (hx : Poly x) (hw : Poly w) :
    Poly fun a => times (p a) (x a) (w a) := by
  have run (a) (v : Word) : v.foldl (fun s b => red (p a) (red (p a) (s + s) + if b then x a else 0))
      0 = times (p a) (x a) v.reverse := by rw [times, List.foldr_reverse]
  obtain ⟨q, hq⟩ := hw.size
  obtain ⟨q', hq'⟩ := hx.size
  have hs : Poly fun t : (α × ℕ) × Bool =>
      red (p t.1.1) (red (p t.1.1) (t.1.2 + t.1.2) + if t.2 then x t.1.1 else 0) := by
    have h₁ : Poly fun t : (α × ℕ) × Bool => p t.1.1 := hp.comp (by fun_prop)
    have h₂ : Poly fun t : (α × ℕ) × Bool => x t.1.1 := hx.comp (by fun_prop)
    exact poly_red h₁ (Poly.add (poly_red h₁ (by fun_prop)) (Poly.ite (by fun_prop) h₂ (.const 0)))
  have h := Poly.foldWord (Poly.reverse hw) (init := fun _ => 0) (.const _)
    (step := fun a s b => red (p a) (red (p a) (s + s) + if b then x a else 0)) hs
    ⟨q + q', fun a pre h => by
      rw [run, sz_nat]
      have h₁ := times_le (p a) (x a) pre.reverse
      have h₂ := (size_mono ((Nat.le_add_right _ _).trans h₁)).trans (size_shift _ _)
      have h₃ := h.length_le
      have h₄ := hq a
      have h₅ := hq' a
      simp only [List.length_reverse, sz_word, sz_nat, eval_add] at *
      omega⟩
  simpa only [run, List.reverse_reverse] using h

/-- The product modulo `p`, for `p > 1`. -/
def mulm (p x y : ℕ) : ℕ := if decide (1 < p) then x * y % p else 0

lemma mulm_eq {p : ℕ} (hp : 1 < p) (x y : ℕ) : mulm p x y = x * y % p := by simp [mulm, hp]

lemma mulm_le (p x y : ℕ) : mulm p x y ≤ p := by
  unfold mulm; split
  · next h => exact (Nat.mod_lt _ (by have := of_decide_eq_true h; omega)).le
  · omega

@[fun_prop] lemma poly_mulm {p x y : α → ℕ} (hp : Poly p) (hx : Poly x) (hy : Poly y) :
    Poly fun a => mulm (p a) (x a) (y a) := by
  have h := (poly_le hp (.const 2)).ite
    (poly_times hp (poly_times hp (.const 1) hx.digits) hy.digits) (.const 0)
  convert h using 2 with a
  by_cases h : 1 < p a
  · have h' : 2 ≤ p a := h
    simp only [h', decide_true, ite_true]
    rw [mulm_eq h, times_eq h, times_eq (Nat.mod_lt _ (by omega)), num_encodeNat, num_encodeNat,
      one_mul, Nat.mod_mul_mod]
  · have h' : ¬ 2 ≤ p a := h
    simp [mulm, h, h']

/-- The power modulo `p`, for `p > 1`. -/
def powm (p x e : ℕ) : ℕ := if decide (1 < p) then x ^ e % p else 0

lemma powm_eq {p : ℕ} (hp : 1 < p) (x e : ℕ) : powm p x e = x ^ e % p := by simp [powm, hp]

/-- Square and multiply, beginning with the highest digit. -/
def power (p x : ℕ) (w : Word) : ℕ :=
  w.foldr (fun b s => mulm p (mulm p s s) (if b then x else 1)) 1

lemma power_eq {p : ℕ} (hp : 1 < p) (x : ℕ) (w : Word) : power p x w = x ^ num w % p := by
  induction w with
  | nil => simp [power, Nat.mod_eq_of_lt hp]
  | cons b w ih =>
    have e : power p x (b :: w) = mulm p (mulm p (power p x w) (power p x w))
      (if b then x else 1) := rfl
    have e' : x ^ num (b :: w) = x ^ num w * x ^ num w * if b then x else 1 := by
      cases b <;> simp [pow_add, two_mul]; ring
    rw [e, mulm_eq hp, mulm_eq hp, ih, e', ← Nat.mul_mod, Nat.mod_mul_mod]

lemma power_le (p x : ℕ) (w : Word) : power p x w ≤ p + 1 := by
  cases w with
  | nil => simp [power]
  | cons b w => exact (mulm_le p _ _).trans (by omega)

@[fun_prop] lemma poly_powm {p x e : α → ℕ} (hp : Poly p) (hx : Poly x) (he : Poly e) :
    Poly fun a => powm (p a) (x a) (e a) := by
  have run (a) (v : Word) : v.foldl (fun s b => mulm (p a) (mulm (p a) s s) (if b then x a else 1))
      1 = power (p a) (x a) v.reverse := by rw [power, List.foldr_reverse]
  obtain ⟨q, hq⟩ := (hp.add (.const 1)).size
  have hs : Poly fun t : (α × ℕ) × Bool =>
      mulm (p t.1.1) (mulm (p t.1.1) t.1.2 t.1.2) (if t.2 then x t.1.1 else 1) := by
    have h₁ : Poly fun t : (α × ℕ) × Bool => p t.1.1 := hp.comp (by fun_prop)
    have h₂ : Poly fun t : (α × ℕ) × Bool => x t.1.1 := hx.comp (by fun_prop)
    exact poly_mulm h₁ (poly_mulm h₁ (by fun_prop) (by fun_prop)) (Poly.ite (by fun_prop) h₂ (.const 1))
  have h := Poly.foldWord (Poly.reverse he.digits) (init := fun _ => 1) (.const _)
    (step := fun a s b => mulm (p a) (mulm (p a) s s) (if b then x a else 1)) hs
    ⟨q, fun a pre _ => by
      rw [run, sz_nat]
      have := hq a
      rw [sz_nat] at this
      exact (size_mono (power_le _ _ _)).trans this⟩
  simp only [run, List.reverse_reverse] at h
  have h := (poly_le hp (.const 2)).ite h (.const 0)
  convert h using 2 with a
  by_cases h : 1 < p a
  · have h' : 2 ≤ p a := h
    simp only [h', decide_true, ite_true]
    rw [powm_eq h, power_eq h, num_encodeNat]
  · have h' : ¬ 2 ≤ p a := h
    simp [powm, h, h']

/-! ### Products of lists, ranges -/

/-- The product of a list modulo `p`, for `p > 1`. -/
def prodm (p : ℕ) (l : List ℕ) : ℕ := l.foldl (mulm p) 1

lemma prodm_eq {p : ℕ} (hp : 1 < p) (l : List ℕ) : prodm p l = l.prod % p := by
  induction l using List.reverseRecOn with
  | nil => simp [prodm, Nat.mod_eq_of_lt hp]
  | append_singleton l x ih =>
    have e : prodm p (l ++ [x]) = mulm p (prodm p l) x := by simp [prodm]
    rw [e, ih, mulm_eq hp, Nat.mod_mul_mod, List.prod_append, List.prod_singleton]

lemma prodm_le (p : ℕ) (l : List ℕ) : prodm p l ≤ p + 1 := by
  cases l using List.reverseRecOn with
  | nil => simp [prodm]
  | append_singleton l x =>
    have e : prodm p (l ++ [x]) = mulm p (prodm p l) x := by simp [prodm]
    rw [e]; exact (mulm_le _ _ _).trans (by omega)

lemma poly_prodm {p : α → ℕ} {l : α → List ℕ} (hp : Poly p) (hl : Poly l) :
    Poly fun a => prodm (p a) (l a) := by
  obtain ⟨q, hq⟩ := (hp.add (.const 1)).size
  refine Poly.foldl hl (init := fun _ => 1) (.const _) (step := fun a s x => mulm (p a) s x)
    (poly_mulm (hp.comp (by fun_prop)) (by fun_prop) (by fun_prop)) ⟨q, fun a pre _ => ?_⟩
  have := hq a
  rw [sz_nat] at this ⊢
  exact (size_mono (prodm_le (p a) pre)).trans this

/-- The words `1^i` for `i < |t|`. -/
lemma poly_upto {t : α → Word} (ht : Poly t) :
    Poly fun a => (List.range (t a).length).map ones := by
  have h := Poly.range (poly_pieces (c := fun _ : α => []) (.const []) ht (w := fun _ => []) (.const []))
  convert h using 2 with a
  rw [range_eq]
  refine List.ext_getElem (by simp [pieces]) fun i _ _ => by simp

/-- Functions of `i` with `i` in ones, for all `i < |t|`. -/
lemma poly_rangeMap {t : α → Word} (ht : Poly t) {f : α → ℕ → β}
    (hf : Poly fun q : α × Word => f q.1 q.2.length) :
    Poly fun a => (List.range (t a).length).map (f a) := by
  have h := Poly.map (poly_upto ht) (f := fun a w => f a w.length) hf
  simpa [List.map_map, Function.comp_def] using h

lemma poly_rangeAll {t : α → Word} (ht : Poly t) {f : α → ℕ → Bool}
    (hf : Poly fun q : α × Word => f q.1 q.2.length) :
    Poly fun a => (List.range (t a).length).all (f a) := by
  have h := Poly.all (poly_upto ht) (f := fun a w => f a w.length) hf
  simpa [List.all_map, Function.comp_def] using h

lemma poly_rangeAny {t : α → Word} (ht : Poly t) {f : α → ℕ → Bool}
    (hf : Poly fun q : α × Word => f q.1 q.2.length) :
    Poly fun a => (List.range (t a).length).any (f a) := by
  have h := Poly.any (poly_upto ht) (f := fun a w => f a w.length) hf
  simpa [List.any_map, Function.comp_def] using h

/-- The length of a word in binary form. -/
lemma poly_len {t : α → Word} (ht : Poly t) : Poly fun a => (t a).length := by
  have h := Poly.length (poly_upto ht)
  simpa using h

/-- A product of numbers in ones. -/
lemma poly_onesMul {x y : α → Word} (hx : Poly x) (hy : Poly y) :
    Poly fun a => ones ((x a).length * (y a).length) := by
  have h := Poly.joinWords (poly_upto hx) (f := fun a _ => ones (y a).length)
    ((poly_ones hy).comp (by fun_prop))
  convert h using 2 with a
  rw [List.flatMap_map]
  induction (x a).length with
  | zero => simp [ones]
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ← ih, Nat.succ_mul]
    rw [ones, ones, List.replicate_add]; simp [ones]

/-! ### The Miller-Rabin test -/

/-- The digits of `m` in `k = 2^s m` with odd `m`. -/
def oddPart (k : ℕ) : Word := (encodeNat k).dropWhile (!·)

/-- The number `s` in `k = 2^s m` with odd `m`. -/
def zeros (k : ℕ) : ℕ := (encodeNat k).length - (oddPart k).length

lemma strip (w : Word) : num w = 2 ^ (w.length - (w.dropWhile (!·)).length) * num (w.dropWhile (!·)) ∧
    (num w ≠ 0 → Odd (num (w.dropWhile (!·)))) := by
  induction w with
  | nil => simp
  | cons b w ih =>
    cases b with
    | true => simp
    | false =>
      have l : (w.dropWhile (!·)).length ≤ w.length := (List.dropWhile_sublist _).length_le
      simp only [Bool.not_false, List.dropWhile_cons_of_pos, num_cons, Bool.toNat_false, zero_add,
        List.length_cons]
      rw [Nat.succ_sub l, pow_succ]
      exact ⟨by rw [mul_right_comm, ← ih.1]; ring, fun h => ih.2 (by omega)⟩

lemma oddPart_spec {k : ℕ} (hk : k ≠ 0) :
    k = 2 ^ zeros k * num (oddPart k) ∧ Odd (num (oddPart k)) := by
  have h := strip (encodeNat k)
  rw [num_encodeNat] at h
  exact ⟨h.1, h.2 hk⟩

lemma poly_oddPart {k : α → ℕ} (hk : Poly k) : Poly fun a => oddPart (k a) := by
  let step (s : Bool × Word) (b : Bool) : Bool × Word :=
    if s.1 || b then (true, s.2 ++ [b]) else s
  have run (v : Word) : (v.foldl step (false, [])).2 = v.dropWhile (!·) ∧
      ((v.foldl step (false, [])).1 = true ↔ v.dropWhile (!·) ≠ []) := by
    induction v using List.reverseRecOn with
    | nil => simp
    | append_singleton v b ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.dropWhile_append]
      generalize v.foldl step (false, []) = s at ih
      obtain ⟨o, u⟩ := s
      obtain ⟨rfl, h⟩ := ih
      cases o <;> cases b <;> simp_all [step]
  obtain ⟨q, hq⟩ := hk.digits.size
  have h := Poly.foldWord hk.digits (init := fun _ => (false, ([] : Word))) (.const _)
    (step := fun _ => step) (by fun_prop) ⟨q + 2, fun a pre hp => by
      have h₁ := hq a
      have h₂ := hp.length_le
      have h₃ : (pre.dropWhile (!·)).length ≤ pre.length := (List.dropWhile_sublist _).length_le
      rw [sz_prod, sz_bool, sz_word, (run pre).1]
      simp only [sz_word, eval_add, eval_ofNat] at *
      omega⟩
  have h := h.snd'
  simp only [(run _).1] at h
  exact h

/-- The number `a` is not a witness against `p`. -/
def passB (p a : ℕ) : Bool :=
  decide (powm p a (num (oddPart (p - 1))) = 1) || (List.range (zeros (p - 1))).any fun i =>
    decide (powm p a (num (List.replicate i false ++ oddPart (p - 1))) = p - 1)

lemma poly_passB {p x : α → ℕ} (hp : Poly p) (hx : Poly x) : Poly fun a => passB (p a) (x a) := by
  have ho : Poly fun a => oddPart (p a - 1) := poly_oddPart (poly_sub hp (.const 1))
  refine Poly.or (Poly.eq (poly_powm hp hx (poly_num ho)) (.const 1)) ?_
  have hz : Poly fun a => (ones (encodeNat (p a - 1)).length).drop (oddPart (p a - 1)).length :=
    poly_drop ho (poly_ones (Poly.digits (poly_sub hp (.const 1))))
  have h := poly_rangeAny hz (f := fun a i => decide (powm (p a) (x a)
    (num (List.replicate i false ++ oddPart (p a - 1))) = p a - 1)) (by
      have h₁ : Poly fun q : α × Word => p q.1 := hp.comp (by fun_prop)
      have h₂ : Poly fun q : α × Word => x q.1 := hx.comp (by fun_prop)
      have h₃ : Poly fun q : α × Word => oddPart (p q.1 - 1) := ho.comp (by fun_prop)
      have h₄ : Poly fun q : α × Word => List.replicate q.2.length false := by
        have := poly_mapNot (poly_ones (w := fun q : α × Word => q.2) (by fun_prop))
        simpa [ones] using this
      exact Poly.eq (poly_powm h₁ h₂ (poly_num (h₄.append h₃))) (poly_sub h₁ (.const 1)))
  simpa [zeros] using h

lemma mod_eq_iff {p x y : ℕ} (hy : y < p) : x % p = y ↔ (x : ZMod p) = y := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hy]

/-- The machine carries out the test of `logic.complexity.miller-rabin`. -/
theorem passB_iff {p : ℕ} (hp : 3 ≤ p) (a : ℕ) : passB p a = true ↔
    ¬ MillerRabin.IsWitness p (zeros (p - 1)) (num (oddPart (p - 1))) a := by
  have c : ((p - 1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self]; simp
  rw [MillerRabin.not_witness, passB, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq,
    powm_eq (by omega), mod_eq_iff (by omega), MillerRabinSubgroup.passes]
  refine or_congr (by push_cast; rfl) (exists_congr fun i => and_congr List.mem_range ?_)
  rw [decide_eq_true_eq, powm_eq (by omega), mod_eq_iff (by omega), c, num_append, num_zeros,
    List.length_replicate, zero_add]
  push_cast; rfl

end Arche.Lessons.SumCheck.Modular
