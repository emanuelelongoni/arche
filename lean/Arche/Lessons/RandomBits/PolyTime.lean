import Arche.Lessons.RandomBits.TapeModels
import Arche.Lessons.Complexity.GraphsTools

/-!
# Polynomial time for tests on pairs of words

`ptime_iff_poly` describes the class `PTime` by functions with `Poly`. Then the operations that the
algorithms with random bits need: take and drop a part of a word, write and read a pair, cut a word
into pieces of equal length, add two words mod 2, and count the entries of a list with a property.
-/

namespace Arche.Lessons.RandomBits.PolyTime

open Shared Function Polynomial Arche.Lessons.Complexity

variable {α β : Type} [Coded α] [Coded β]

/-- `PTime` with deciders that give a truth value. -/
theorem ptime_iff_poly {L : Set Word} :
    L ∈ PTime ↔ ∃ d : Word → Bool, Poly d ∧ ∀ x, x ∈ L ↔ d x = true :=
  TapeModels.ptime_iff.trans inP_iff_poly

/-! ### Numbers that depend polynomially on `n` -/

/-- The function is given by a polynomial with coefficients in `ℕ`. -/
def IsPolynomial (f : ℕ → ℕ) : Prop := ∃ P : Polynomial ℕ, ∀ n, f n = P.eval n

lemma IsPolynomial.const (c : ℕ) : IsPolynomial fun _ => c := ⟨C c, by simp⟩
lemma IsPolynomial.id : IsPolynomial fun n => n := ⟨X, by simp⟩
lemma IsPolynomial.add {f g : ℕ → ℕ} (hf : IsPolynomial f) (hg : IsPolynomial g) :
    IsPolynomial fun n => f n + g n := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨P + Q, fun n => by simp [hP, hQ]⟩
lemma IsPolynomial.mul {f g : ℕ → ℕ} (hf : IsPolynomial f) (hg : IsPolynomial g) :
    IsPolynomial fun n => f n * g n := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨P * Q, fun n => by simp [hP, hQ]⟩
lemma isPolynomial_poly (c k : ℕ) : IsPolynomial (poly c k) :=
  ⟨C c * (X + 1) ^ k, fun n => by simp [poly]⟩

/-- A clock: `f(|x|)` ones. -/
lemma poly_clock {f : ℕ → ℕ} (hf : IsPolynomial f) {x : α → Word} (hx : Poly x) :
    Poly fun a => List.replicate (f (x a).length) true := by
  obtain ⟨P, hP⟩ := hf
  simp only [hP]
  exact Poly.clock P hx

/-! ### Parts of a word -/

/-- The first `|c|` letters. -/
lemma poly_take {c w : α → Word} (hc : Poly c) (hw : Poly w) :
    Poly fun a => (w a).take (c a).length :=
  Poly.comp (g := fun p : Word × Word => p.2.take p.1.length)
    (fun _ => ⟨_, printer_take (V := Slot (Word × Word)) (.inl ()) (.inr ()), fun _ => rfl⟩)
    (hc.prodMk hw)

/-- What comes after the first `|c|` letters. -/
lemma poly_drop {c w : α → Word} (hc : Poly c) (hw : Poly w) :
    Poly fun a => (w a).drop (c a).length := by
  have run (a) (pre : Word) : pre.foldl (fun (s : Word) _ => s.tail) (w a) =
      (w a).drop pre.length := by
    induction pre using List.reverseRecOn with
    | nil => simp
    | append_singleton l b ih => simp [ih, List.tail_drop]
  obtain ⟨q, hq⟩ := hw.size
  have h := Poly.foldWord hc hw (step := fun _ s _ => s.tail) (by fun_prop) ⟨q, fun a pre _ => by
    have := hq a
    rw [run]; simp only [sz_word, List.length_drop] at *; omega⟩
  simpa only [run] using h

/-- Whether a word is shorter than another one. -/
lemma poly_lt {x y : α → Word} (hx : Poly x) (hy : Poly y) :
    Poly fun a => decide ((x a).length < (y a).length) := by
  have h := (Poly.lengthLE hx hy).not
  convert h using 2 with a
  rw [← decide_not, decide_eq_decide]; omega

lemma poly_lengthEq {x y : α → Word} (hx : Poly x) (hy : Poly y) :
    Poly fun a => decide ((x a).length = (y a).length) := by
  have h := (Poly.lengthLE hx hy).and (Poly.lengthLE hy hx)
  convert h using 2 with a
  rw [← Bool.decide_and, decide_eq_decide]; omega

/-! ### Pairs -/

lemma poly_twice {x : α → Word} (hx : Poly x) : Poly fun a => twice (x a) := by
  have run (pre : Word) : pre.foldl (fun (s : Word) b => s ++ [b, b]) [] = twice pre := by
    induction pre using List.reverseRecOn with
    | nil => rfl
    | append_singleton l b ih => simp [ih, twice]
  obtain ⟨q, hq⟩ := hx.size
  have h := Poly.foldWord hx (init := fun _ => ([] : Word)) (.const _)
    (step := fun _ s b => s ++ [b, b]) (by fun_prop) ⟨2 * q, fun a pre hp => by
      have h₁ := hq a
      have h₂ := hp.length_le
      rw [run, sz_word, length_twice]
      simp only [sz_word, eval_mul, eval_ofNat] at *; omega⟩
  simpa only [run] using h

/-- The pair of two words is written in polynomial time. -/
lemma poly_pair {x w : α → Word} (hx : Poly x) (hw : Poly w) :
    Poly fun a => Shared.pair (x a) (w a) :=
  (poly_twice hx).append (Poly.cons (.const _) (Poly.cons (.const _) hw))

/-- Read two letters: they are equal, or the first word is complete. -/
def splitStep (s : Word × Word × Bool) : Word × Word × Bool :=
  if s.2.2 then s else if decide (s.1.head? = s.1.tail.head?) then
    (s.1.tail.tail, s.2.1 ++ s.1.take 1, false) else (s.1.tail.tail, s.2.1, true)

/-- The two words of a pair. -/
def split (y : Word) : Word × Word :=
  let s := splitStep^[y.length] (y, [], false)
  (s.2.1, s.1)

lemma split_run (x w : Word) : ∀ (n : ℕ) (u : Word), x.length < n →
    splitStep^[n] (Shared.pair x w, u, false) = (w, u ++ x, true) := by
  have stop : ∀ (n : ℕ) (u : Word), splitStep^[n] (w, u, true) = (w, u, true) :=
    fun n u => iterate_fixed (by simp [splitStep]) n
  induction x with
  | nil =>
    intro n u hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by simp at hn; omega : n ≠ 0)
    rw [iterate_succ_apply]
    have : splitStep (Shared.pair [] w, u, false) = (w, u, true) := by
      simp [splitStep, Shared.pair, twice]
    rw [this, stop]; simp
  | cons b x ih =>
    intro n u hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by simp at hn; omega : n ≠ 0)
    rw [iterate_succ_apply]
    have : splitStep (Shared.pair (b :: x) w, u, false) = (Shared.pair x w, u ++ [b], false) := by
      simp [splitStep, Shared.pair, twice]
    rw [this, ih n _ (by simpa using hn)]; simp

@[simp] lemma split_pair (x w : Word) : split (Shared.pair x w) = (x, w) := by
  unfold split
  rw [split_run x w _ [] (by rw [length_pair]; omega)]
  simp

lemma poly_split {y : α → Word} (hy : Poly y) : Poly fun a => split (y a) := by
  refine Poly.comp (g := split) ?_ hy
  have hF : Poly splitStep := by
    have h₁ : Poly fun s : Word × Word × Bool => decide (s.1.head? = s.1.tail.head?) :=
      Poly.eq (by fun_prop) (by fun_prop)
    have h₂ : Poly fun s : Word × Word × Bool => s.1.take 1 :=
      poly_take (c := fun _ => [true]) (.const _) .fst
    exact Poly.ite (by fun_prop) (by fun_prop) (h₁.ite
      (Poly.prodMk (by fun_prop) (Poly.prodMk (Poly.append (by fun_prop) h₂) (.const _)))
      (by fun_prop))
  have len (y : Word) (i : ℕ) : (splitStep^[i] (y, [], false)).1.length +
      (splitStep^[i] (y, [], false)).2.1.length ≤ y.length := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [iterate_succ_apply']
      generalize splitStep^[i] (y, [], false) = s at ih
      unfold splitStep
      split_ifs <;> (try simp) <;> omega
  have h := Poly.iterate (α := Word) (init := fun y => (y, ([] : Word), false)) (by fun_prop) hF
    (c := fun y => y) .id ⟨X + 2, fun y i _ => by
      have := len y i
      simp only [sz_prod, sz_word, sz_bool, eval_add, eval_X, eval_ofNat]; omega⟩
  exact h.snd'.fst'.prodMk h.fst'

/-- Whether a word is a pair. -/
def isPair (y : Word) : Bool := decide (Shared.pair (split y).1 (split y).2 = y)

lemma isPair_iff {y : Word} : isPair y = true ↔ ∃ x w, y = Shared.pair x w := by
  constructor
  · intro h; exact ⟨_, _, (of_decide_eq_true h).symm⟩
  · rintro ⟨x, w, rfl⟩; simp [isPair]

lemma poly_isPair {y : α → Word} (hy : Poly y) : Poly fun a => isPair (y a) :=
  Poly.eqWord (poly_pair (poly_split hy).fst' (poly_split hy).snd') hy

/-! ### Pieces of equal length -/

/-- The piece number `i` of length `m`. -/
def piece (m : ℕ) (w : Word) (i : ℕ) : Word := (w.drop (i * m)).take m

/-- The first `t` pieces of length `m`. -/
def pieces (m t : ℕ) (w : Word) : List Word := (List.range t).map (piece m w)

lemma pieces_succ (m t : ℕ) (w : Word) : pieces m (t + 1) w = pieces m t w ++ [piece m w t] := by
  simp [pieces, List.range_succ]

lemma sz_pieces (m t : ℕ) (w : Word) : sz (pieces m t w) ≤ t * (2 * m + 2) := by
  have h : Fintype.card (Slot Word) = 1 := rfl
  induction t with
  | zero => simp [pieces]
  | succ t ih =>
    have : (piece m w t).length ≤ m := by simp [piece]
    rw [pieces_succ, sz_append, sz_cons, sz_nil, sz_word, h, add_mul, one_mul]
    omega

/-- The lengths `m`, `t` are given by words of these lengths. -/
theorem poly_pieces {c t w : α → Word} (hc : Poly c) (ht : Poly t) (hw : Poly w) :
    Poly fun a => pieces (c a).length (t a).length (w a) := by
  let step (a : α) (s : Word × List Word) (_ : Bool) : Word × List Word :=
    (s.1.drop (c a).length, s.2 ++ [s.1.take (c a).length])
  have hs : Poly fun p : (α × (Word × List Word)) × Bool => step p.1.1 p.1.2 p.2 := by
    have hc' : Poly fun p : (α × (Word × List Word)) × Bool => c p.1.1 := hc.comp (by fun_prop)
    have h₁ := poly_drop hc' (w := fun p : (α × (Word × List Word)) × Bool => p.1.2.1) (by fun_prop)
    have h₂ := poly_take hc' (w := fun p : (α × (Word × List Word)) × Bool => p.1.2.1) (by fun_prop)
    exact h₁.prodMk (Poly.listAppend (by fun_prop) (h₂.listCons (.const _)))
  have run (a) (pre : Word) : pre.foldl (step a) (w a, []) =
      ((w a).drop (pre.length * (c a).length), pieces (c a).length pre.length (w a)) := by
    induction pre using List.reverseRecOn with
    | nil => simp [pieces]
    | append_singleton l b ih =>
      rw [List.foldl_append, ih, List.length_append, List.length_singleton, pieces_succ]
      simp only [step, List.foldl_cons, List.foldl_nil, List.drop_drop, Nat.succ_mul, piece]
  obtain ⟨qc, hqc⟩ := hc.size
  obtain ⟨qt, hqt⟩ := ht.size
  obtain ⟨qw, hqw⟩ := hw.size
  have h := Poly.foldWord ht (init := fun a => (w a, ([] : List Word))) (by fun_prop) hs
    ⟨qw + qt * (2 * qc + 2), fun a pre hp => by
      rw [run]
      have h₁ := hqw a
      have h₂ := hp.length_le.trans ((sz_word (t a)).symm.le.trans (hqt a))
      have h₃ := hqc a
      have h₄ := sz_pieces (c a).length pre.length (w a)
      have h₅ : pre.length * (2 * (c a).length + 2) ≤
          qt.eval (sz a) * (2 * qc.eval (sz a) + 2) := by
        rw [sz_word] at h₃; gcongr
      simp only [sz_prod, sz_word, List.length_drop, eval_add, eval_mul, eval_ofNat] at *
      omega⟩
  simp only [run] at h
  exact h.snd'

/-- As many ones as there are entries with the property `f`. -/
lemma poly_count {l : α → List β} (hl : Poly l) {f : α → β → Bool}
    (hf : Poly fun p : α × β => f p.1 p.2) :
    Poly fun a => List.replicate ((l a).filter (f a)).length true := Poly.ones (Poly.filter hl hf)

/-- The number of the pieces with a property. -/
lemma count_pieces (m t : ℕ) (w : Word) (f : Word → Bool) :
    ((pieces m t w).filter f).length =
      (Finset.univ.filter fun i : Fin t => f (piece m w i) = true).card := by
  have h : ((pieces m t w).filter f).length =
      ∑ i ∈ Finset.range t, if f (piece m w i) = true then 1 else 0 := by
    induction t with
    | zero => simp [pieces]
    | succ t ih =>
      rw [pieces_succ, List.filter_append, List.length_append, ih, Finset.sum_range_succ]
      congr 1
      cases h : f (piece m w t) <;> simp [h]
  rw [h, Finset.sum_range, Finset.card_filter]

/-! ### The sum mod 2 -/

lemma poly_xor {v u : α → Word} (hv : Poly v) (hu : Poly u) :
    Poly fun a => List.zipWith xor (v a) (u a) := by
  let step (_ : α) (s : Word × Word) (b : Bool) : Word × Word :=
    (s.1.tail, if s.1.head?.isSome then s.2 ++ [xor b (s.1.head?.getD false)] else s.2)
  have hs : Poly fun p : (α × (Word × Word)) × Bool => step p.1.1 p.1.2 p.2 := by
    have h₁ : Poly fun p : (α × (Word × Word)) × Bool => p.1.2.1.head?.isSome :=
      (Poly.ofFin Option.isSome).comp (by fun_prop)
    have h₂ : Poly fun p : (α × (Word × Word)) × Bool => p.1.2.1.head?.getD false :=
      (Poly.ofFin (Option.getD · false)).comp (by fun_prop)
    have h₃ : Poly fun p : (α × (Word × Word)) × Bool => xor p.2 (p.1.2.1.head?.getD false) :=
      Poly.cases (q := fun p : (α × (Word × Word)) × Bool => p.2) (by fun_prop)
        (f := fun i p => xor i (p.1.2.1.head?.getD false)) fun i => (Poly.ofFin (xor i)).comp h₂
    exact Poly.prodMk (by fun_prop) (h₁.ite (Poly.append (by fun_prop) (h₃.cons (.const _)))
      (by fun_prop))
  have run (a) (v u acc : Word) : v.foldl (step a) (u, acc) =
      (u.drop v.length, acc ++ List.zipWith xor v u) := by
    induction v generalizing u acc with
    | nil => simp
    | cons b v ih =>
      rw [List.foldl_cons]
      cases u with
      | nil =>
        have : step a ([], acc) b = ([], acc) := by simp [step]
        rw [this, ih]; simp
      | cons c u =>
        have : step a (c :: u, acc) b = (u, acc ++ [xor b c]) := by simp [step]
        rw [this, ih]; simp
  obtain ⟨qv, hqv⟩ := hv.size
  obtain ⟨qu, hqu⟩ := hu.size
  have h := Poly.foldWord hv (init := fun a => (u a, ([] : Word))) (by fun_prop) hs
    ⟨qu + qv, fun a pre hp => by
      rw [run a]
      have h₁ := hqv a
      have h₂ := hqu a
      have h₃ := hp.length_le
      simp only [sz_prod, sz_word, List.length_drop, List.nil_append, List.length_zipWith,
        eval_add] at *
      omega⟩
  simp only [run] at h
  simpa using h.snd'

end Arche.Lessons.RandomBits.PolyTime
