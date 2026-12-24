import Arche.Lessons.Complexity.Shared

/-!
# Numbers, places of a list and tables on machines

Tools for the reductions from 3-SAT to problems on graphs and numbers, all in polynomial time in
the sense of `Poly`: lists of words are written and read, numbers in binary form are added, the
places of a list are numbered, and the table of a relation on a list is written.
-/

namespace Arche.Lessons.Complexity

open Function Polynomial TauCeti TauCeti.Computability TauCeti.BitString
open Loops (Word)
open Computability (encodeNat)

variable {α β γ : Type} [Coded α] [Coded β] [Coded γ]

/-! ### Lists of words -/

/-- A list of words as one word: a one and the delimited word for each entry, and a final zero. -/
def listWord (l : List Word) : Word := encodeList delim l

@[fun_prop] lemma Poly.listWord {l : α → List Word} (hl : Poly l) :
    Poly fun a => listWord (l a) := by
  simp only [Complexity.listWord, encodeList_eq_flatMap]
  exact (Poly.joinWords hl (f := fun _ w => true :: BitString.delim w) (by fun_prop)).append (.const _)

/-- Take one entry from the word and put it in front of the entries found before. -/
def readStep (s : Word × List Word) : Word × List Word :=
  if s.1.head? == some true then ((cut s.1.tail).2, (cut s.1.tail).1 :: s.2) else s

/-- Read a list of words. -/
def readList (w : Word) : List Word := (readStep^[w.length] (w, [])).2.reverse

lemma readStep_run (l : List Word) : ∀ (n : ℕ) (m : List Word), l.length ≤ n →
    readStep^[n] (listWord l, m) = ([false], l.reverse ++ m) := by
  induction l with
  | nil =>
    intro n m _
    exact iterate_fixed (by simp [readStep, listWord]) n
  | cons w l ih =>
    intro n m h
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp at h; omega⟩
    have e : readStep (listWord (w :: l), m) = (listWord l, w :: m) := by
      have : (listWord (w :: l)).tail = pair w (listWord l) := rfl
      simp only [readStep, this, cut_pair]
      simp [listWord]
    rw [iterate_succ_apply, e, ih _ _ (by simpa using h)]
    simp

lemma length_le_listWord (l : List Word) : l.length + (l.map List.length).sum ≤ (listWord l).length := by
  rw [listWord, length_encodeList]
  induction l with
  | nil => simp
  | cons w l ih =>
    simp only [length_delim] at ih
    simp only [List.map_cons, List.sum_cons, List.length_cons, length_delim]; omega

@[simp] theorem readList_listWord (l : List Word) : readList (listWord l) = l := by
  have := length_le_listWord l
  rw [readList, readStep_run l _ _ (by omega)]; simp

lemma cut_length (w : Word) : (cut w).1.length + (cut w).2.length ≤ w.length := by
  have := PairDecoder.length_fields_le w
  simp only [cut, List.length_reverse]; omega

@[fun_prop] theorem Poly.readList {w : α → Word} (hw : Poly w) : Poly fun a => readList (w a) := by
  refine Poly.comp (g := Complexity.readList) ?_ hw
  have hF : Poly readStep :=
    Poly.ite ((Poly.ofFin (· == some true)).comp (by fun_prop)) (by fun_prop) .id
  have hΦ (s : Word × List Word) : 4 * (readStep s).1.length + sz (readStep s).2 ≤
      4 * s.1.length + sz s.2 := by
    obtain ⟨w, l⟩ := s
    unfold readStep
    split
    · next h =>
      cases w with
      | nil => simp at h
      | cons b w =>
        have := cut_length w
        have h₁ : Fintype.card (Slot Word) = 1 := rfl
        simp only [List.tail_cons, sz_cons, sz_word, h₁, List.length_cons]; omega
    · exact le_rfl
  have hit (w : Word) (i : ℕ) : 4 * (readStep^[i] (w, [])).1.length +
      sz (readStep^[i] (w, [])).2 ≤ 4 * w.length := by
    induction i with
    | zero => simp
    | succ i ih => rw [iterate_succ_apply']; exact (hΦ _).trans ih
  have h := Poly.iterate (init := fun w : Word => (w, ([] : List Word))) (by fun_prop) hF
    (c := fun w => w) .id ⟨4 * X, fun w i _ => by
      have := hit w i
      simp only [sz_prod, sz_word, eval_mul, eval_ofNat, eval_X]; omega⟩
  exact Poly.listReverse h.snd'

/-! ### Addition of numbers in binary form -/

/-- The number with given binary digits, the last ones first. -/
def num (w : Word) : ℕ := w.foldr (fun b n => b.toNat + 2 * n) 0

@[simp] lemma num_nil : num [] = 0 := rfl
@[simp] lemma num_cons (b : Bool) (w : Word) : num (b :: w) = b.toNat + 2 * num w := rfl
lemma num_append (v w : Word) : num (v ++ w) = num v + 2 ^ v.length * num w := by
  induction v with
  | nil => simp
  | cons b v ih => simp only [List.cons_append, num_cons, ih, List.length_cons, pow_succ]; ring
lemma num_zeros (n : ℕ) : num (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

@[simp] lemma num_encodeNat (n : ℕ) : num (encodeNat n) = n := by
  have h (p : PosNum) : num (Computability.encodePosNum p) = (p : ℕ) := by
    induction p with
    | one => rfl
    | bit0 p ih => simp [Computability.encodePosNum, ih, PosNum.cast_bit0]; omega
    | bit1 p ih => simp [Computability.encodePosNum, ih, PosNum.cast_bit1]; omega
  have h' (p : Num) : num (Computability.encodeNum p) = (p : ℕ) := by
    cases p with
    | zero => rfl
    | pos p => exact h p
  rw [Computability.encodeNat, h']; simp

/-- Remove superfluous zeros. -/
def trim (w : Word) : Word := w.foldr (fun b v => if v.head?.isNone && !b then [] else b :: v) []

lemma trim_cons (b : Bool) (w : Word) :
    trim (b :: w) = if (trim w).head?.isNone && !b then [] else b :: trim w := rfl

lemma trim_eq (w : Word) : trim w = encodeNat (num w) := by
  have h₁ : num (trim w) = num w := by
    induction w with
    | nil => rfl
    | cons b w ih =>
      rw [trim_cons]
      split
      · next h =>
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, List.head?_eq_none_iff,
          Bool.not_eq_true'] at h
        rw [h.1] at ih
        simp [← ih, h.2]
      · simp [ih]
  have h₂ : trim w = [] ∨ (trim w).getLast? = some true := by
    clear h₁
    induction w with
    | nil => exact .inl rfl
    | cons b w ih =>
      rw [trim_cons]
      cases h : trim w with
      | nil => cases b <;> simp
      | cons c v => right; rw [h] at ih; simpa using ih
  obtain ⟨n, hn⟩ := mem_range_encodeNat_iff.mpr h₂
  rw [← h₁, ← hn, num_encodeNat]

lemma Poly.trim {w : α → Word} (hw : Poly w) : Poly fun a => trim (w a) := by
  have hs (v : Word) : v.foldl (fun (s : Word) b => if s.head?.isNone && !b then [] else b :: s) [] =
      Complexity.trim v.reverse := by rw [Complexity.trim, List.foldr_reverse]
  have hl (v : Word) : (Complexity.trim v).length ≤ v.length := by
    induction v with
    | nil => simp [Complexity.trim]
    | cons b v ih => rw [trim_cons]; split <;> simp [ih]
  obtain ⟨q, hq⟩ := hw.size
  have h := Poly.foldWord (Poly.reverse hw) (init := fun _ => ([] : Word)) (.const _)
    (step := fun _ s b => if s.head?.isNone && !b then [] else b :: s)
    (Poly.ite (Poly.and ((Poly.ofFin Option.isNone).comp (by fun_prop)) (by fun_prop))
      (.const _) (by fun_prop)) ⟨q, fun a pre hp => by
      rw [hs, sz_word]
      have h₁ := hl pre.reverse
      have h₂ := hp.length_le
      have h₃ := hq a
      simp only [List.length_reverse, sz_word] at *
      omega⟩
  convert h using 2 with a
  rw [hs, List.reverse_reverse]

/-- One digit of the addition by hand: the state is the carry, the digits of the second number
that are left, and the digits found, in reverse order. -/
def addStep (s : Bool × Word × Word) (b : Bool) : Bool × Word × Word :=
  let d := s.2.1.head? == some true
  ((b && d) || (s.1 && (b || d)), s.2.1.tail, (!((!(b == d)) == s.1)) :: s.2.2)

lemma addStep_run (x : Word) : ∀ s : Bool × Word × Word, let t := x.foldl addStep s
    t.2.1 = s.2.1.drop x.length ∧ t.2.2.length = s.2.2.length + x.length ∧
    num t.2.2.reverse + 2 ^ t.2.2.length * (t.1.toNat + num t.2.1) =
      num s.2.2.reverse + 2 ^ s.2.2.length * (num x + num s.2.1 + s.1.toNat) := by
  induction x with
  | nil => intro s; simp [add_comm]
  | cons b x ih =>
    intro s
    obtain ⟨h₁, h₂, h₃⟩ := ih (addStep s b)
    obtain ⟨c, y, o⟩ := s
    refine ⟨?_, ?_, ?_⟩
    · rw [List.foldl_cons, h₁]; simp [addStep]
    · rw [List.foldl_cons, h₂]; simp [addStep]; omega
    · rw [List.foldl_cons, h₃]
      have key : (addStep (c, y, o) b).1.toNat * 2 + 2 * num (addStep (c, y, o) b).2.1 +
          num [!((!(b == (y.head? == some true))) == c)] = b.toNat + num y + c.toNat := by
        rcases y with _ | ⟨d, y⟩
        · cases b <;> cases c <;> simp [addStep]
        · cases b <;> cases c <;> cases d <;> simp [addStep] <;> omega
      simp only [addStep, List.reverse_cons, num_append, List.length_cons, List.length_reverse,
        num_cons, pow_succ] at key ⊢
      linear_combination 2 ^ o.length * key

/-- The sum, digit by digit. -/
def addWord (x y : Word) : Word :=
  let s := (x ++ List.replicate y.length false).foldl addStep (false, y, [])
  trim (if s.1 then true :: s.2.2 else s.2.2).reverse

lemma addWord_eq (m n : ℕ) : addWord (encodeNat m) (encodeNat n) = encodeNat (m + n) := by
  obtain ⟨h₁, h₂, h₃⟩ := addStep_run (encodeNat m ++ List.replicate (encodeNat n).length false)
    (false, encodeNat n, [])
  rw [addWord, trim_eq]
  congr 1
  generalize List.foldl addStep _ _ = t at *
  have : t.2.1 = [] := by rw [h₁]; simp
  rw [this] at h₃
  simp only [num_append, num_zeros, num_encodeNat, num_nil, List.reverse_nil, List.length_nil,
    pow_zero, Bool.toNat_false, mul_zero, add_zero, zero_add, one_mul] at h₃
  rw [← h₃]
  cases t.1 <;> simp [num_append]

@[fun_prop] theorem Poly.add {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly fun a => f a + g a := by
  refine fun _ => (?_ : Poly fun a => encodeNat (f a + g a)) ()
  simp only [← addWord_eq]
  have hx := hf.digits
  have hy := hg.digits
  obtain ⟨q, hq⟩ := hy.size
  have hpad : Poly fun a => List.replicate (encodeNat (g a)).length false := by
    have run (w : Word) : w.foldl (fun (s : Word) _ => false :: s) [] =
        List.replicate w.length false := by
      induction w using List.reverseRecOn with
      | nil => rfl
      | append_singleton w b ih => simp [ih, List.replicate_succ]
    have := Poly.foldWord hy (init := fun _ => ([] : Word)) (.const _)
      (step := fun _ s _ => false :: s) (by fun_prop) ⟨q, fun a pre hp => by
        rw [run, sz_word, List.length_replicate]
        exact hp.length_le.trans (by simpa only [sz_word] using hq a)⟩
    simpa only [run] using this
  obtain ⟨r, hr⟩ := (hx.append hpad).size
  have hstep : Poly fun p : (α × Bool × Word × Word) × Bool => addStep p.1.2 p.2 := by
    have hd : Poly fun p : (α × Bool × Word × Word) × Bool => p.1.2.2.1.head? == some true :=
      (Poly.ofFin (· == some true)).comp (by fun_prop)
    unfold addStep
    fun_prop
  obtain ⟨k, hk⟩ := fin_size Bool
  have h := Poly.foldWord (hx.append hpad) (init := fun a => (false, encodeNat (g a), ([] : Word)))
    (by fun_prop) (step := fun _ => addStep) hstep ⟨C k + q + r, fun a pre hp => by
      obtain ⟨h₁, h₂, -⟩ := addStep_run pre (false, encodeNat (g a), [])
      have h₃ := hp.length_le
      have h₄ := hr a
      have h₅ := hq a
      have h₆ := hk (pre.foldl addStep (false, encodeNat (g a), [])).1
      simp only [sz_prod, sz_word, h₁, h₂, List.length_drop, eval_add, eval_C, List.length_nil]
        at *
      omega⟩
  exact Poly.trim (Poly.reverse (h.fst'.ite (by fun_prop) (by fun_prop)))

lemma size_add_le (m n : ℕ) : (m + n).size ≤ m.size + n.size + 1 := by
  rw [Nat.size_le]
  have h₁ := (Nat.lt_size_self m).trans_le (Nat.pow_le_pow_right (n := 2) (by omega)
    (show m.size ≤ m.size + n.size by omega))
  have h₂ := (Nat.lt_size_self n).trans_le (Nat.pow_le_pow_right (n := 2) (by omega)
    (show n.size ≤ m.size + n.size by omega))
  rw [pow_succ]; omega

/-- The sum of a list of numbers. -/
theorem Poly.sum {l : α → List ℕ} (hl : Poly l) : Poly fun a => (l a).sum := by
  obtain ⟨q, hq⟩ := hl.size
  have run (l : List ℕ) : l.foldl (fun s n => s + n) 0 = l.sum := List.sum_eq_foldl.symm
  have h := Poly.foldl hl (init := fun _ => 0) (.const _) (step := fun _ s n => s + n)
    (by fun_prop) ⟨q, fun a pre hp => by
      refine le_trans ?_ ((sz_sublist hp.sublist).trans (hq a))
      rw [run, sz_nat]
      generalize pre = m
      induction m with
      | nil => simp
      | cons n m ih =>
        have := size_add_le n m.sum
        rw [List.sum_cons, sz_cons, sz_nat]; omega⟩
  simpa only [run] using h

/-- The number of entries of a list. -/
theorem Poly.length {l : α → List β} (hl : Poly l) : Poly fun a => (l a).length := by
  have h := Poly.sum (Poly.map hl (f := fun _ _ => 1) (.const _))
  convert h using 2 with a
  simp

/-! ### Places of a list -/

/-- A place is given in ones. -/
def ones (n : ℕ) : Word := List.replicate n true

@[simp] lemma length_ones (n : ℕ) : (ones n).length = n := List.length_replicate
lemma ones_inj {m n : ℕ} (h : ones m = ones n) : m = n := by simpa using congrArg List.length h
@[simp] lemma ones_eq {m n : ℕ} : ones m = ones n ↔ m = n := ⟨ones_inj, congrArg ones⟩

/-- The entry of a word in a given place. -/
theorem Poly.getBit {w i : α → Word} (hw : Poly w) (hi : Poly i) :
    Poly fun a => (w a)[(i a).length]? := by
  have run (w pre : Word) : pre.foldl (fun (s : Word) _ => s.tail) w = w.drop pre.length := by
    induction pre using List.reverseRecOn with
    | nil => simp
    | append_singleton l b ih => simp [ih, List.tail_drop]
  obtain ⟨q, hq⟩ := hw.size
  have h := Poly.foldWord hi hw (step := fun _ s _ => s.tail) (by fun_prop) ⟨q, fun a pre _ => by
    have := hq a
    rw [run]; simp only [sz_word, List.length_drop] at *; omega⟩
  simpa only [run, List.head?_drop] using h.head?

/-- The entry of a list in a given place. -/
theorem Poly.get {l : α → List β} {i : α → Word} (hl : Poly l) (hi : Poly i) :
    Poly fun a => (l a)[(i a).length]? := by
  have hu : Poly fun l : List β => l.tail := by
    have := (poly_uncons (β := β)).optElim (.const []) (s := fun _ q => q.2) (by fun_prop)
    convert this using 2 with l
    cases l <;> rfl
  have hh : Poly fun l : List β => l.head? := by
    have := (poly_uncons (β := β)).optElim (.const none) (s := fun _ q => some q.1) (by fun_prop)
    convert this using 2 with l
    cases l <;> rfl
  have run (l : List β) (pre : Word) : pre.foldl (fun (s : List β) _ => s.tail) l =
      l.drop pre.length := by
    induction pre using List.reverseRecOn with
    | nil => simp
    | append_singleton l b ih => simp [ih, List.tail_drop]
  obtain ⟨q, hq⟩ := hl.size
  have h := Poly.foldWord hi hl (step := fun _ s _ => s.tail) (hu.comp (by fun_prop))
    ⟨q, fun a pre _ => by rw [run]; exact (sz_sublist (List.drop_sublist _ _)).trans (hq a)⟩
  have h' := hh.comp h
  simpa only [run, List.head?_drop] using h'

/-- The entries of a list with their places. -/
def places (l : List β) : List (Word × β) := l.mapIdx fun i b => (ones i, b)

omit [Coded β] in
lemma mem_places {l : List β} {w : Word} {b : β} :
    (w, b) ∈ places l ↔ ∃ i, w = ones i ∧ l[i]? = some b := by
  rw [places, List.mem_mapIdx]
  constructor
  · rintro ⟨i, h, e⟩
    simp only [Prod.mk.injEq] at e
    exact ⟨i, e.1.symm, by simp [h, e.2]⟩
  · rintro ⟨i, rfl, h⟩
    obtain ⟨h, e⟩ := List.getElem?_eq_some_iff.mp h
    exact ⟨i, h, by rw [e]⟩

theorem Poly.places {l : α → List β} (hl : Poly l) : Poly fun a => places (l a) := by
  let step (s : Word × List (Word × β)) (b : β) : Word × List (Word × β) :=
    (true :: s.1, (s.1, b) :: s.2)
  have run (l : List β) : l.foldl step ([], []) = (Complexity.ones l.length, (Complexity.places l).reverse) := by
    induction l using List.reverseRecOn with
    | nil => rfl
    | append_singleton l b ih =>
      rw [List.foldl_append, ih]
      simp [step, Complexity.places, Complexity.ones, List.replicate_succ, List.mapIdx_append]
  obtain ⟨q, hq⟩ := hl.size
  let c := Fintype.card (Slot (Word × β))
  have bound (l : List β) : sz (l.foldl step ([], [])).2 ≤
      l.length * (1 + 2 * l.length + c) + 2 * sz l := by
    induction l using List.reverseRecOn with
    | nil => simp
    | append_singleton l b ih =>
      rw [List.foldl_append]
      have e : (l.foldl step ([], [])).1.length = l.length := by rw [run]; simp
      have h₁ : sz (l ++ [b]) = sz l + (1 + 2 * sz b + Fintype.card (Slot β)) := by
        rw [sz_append, sz_cons]; simp
      simp only [List.foldl_cons, List.foldl_nil, step, sz_cons, sz_prod, sz_word, e, h₁,
        List.length_append, List.length_singleton]
      change _ + c + _ ≤ _
      nlinarith
  have h := Poly.foldl hl (init := fun _ => (([], []) : Word × List (Word × β))) (.const _)
    (step := fun _ => step) (by simp only [step]; fun_prop)
    ⟨q + (q * (1 + 2 * q + C c) + 2 * q), fun a pre hp => by
      have h₁ := bound pre
      have h₂ := (sz_sublist hp.sublist).trans (hq a)
      have h₃ := (length_le_sz pre).trans h₂
      have h₄ : (pre.foldl step ([], [])).1.length = pre.length := by rw [run]; simp
      simp only [sz_prod, sz_word, h₄, eval_add, eval_mul, eval_one, eval_ofNat, eval_C]
      have := Nat.mul_le_mul h₃ (show 1 + 2 * pre.length + c ≤ 1 + 2 * q.eval (sz a) + c by omega)
      omega⟩
  have h' := Poly.listReverse h.snd'
  simpa only [run, List.reverse_reverse] using h'

/-- The places of a list. -/
def range (l : List β) : List Word := (places l).map Prod.fst

omit [Coded β] in
lemma range_eq (l : List β) : range l = (List.finRange l.length).map fun i : Fin l.length => ones i := by
  refine List.ext_getElem (by simp [range, places]) fun i h₁ h₂ => by simp [range, places]

lemma Poly.range {l : α → List β} (hl : Poly l) : Poly fun a => range (l a) :=
  Poly.map (Poly.places hl) (f := fun _ p => p.1) (by fun_prop)

/-! ### Tables -/

/-- The table of a relation: one row for each entry of the list. -/
def table (V : List β) (r : β → β → Bool) : List Word := V.map fun x => V.map (r x)

theorem Poly.table {V : α → List β} (hV : Poly V) {r : α → β → β → Bool}
    (hr : Poly fun p : α × β × β => r p.1 p.2.1 p.2.2) : Poly fun a => table (V a) (r a) := by
  refine Poly.map hV (f := fun a x => (V a).map (r a x)) ?_
  have h := Poly.joinWords (α := α × β) (l := fun p => V p.1) (hV.comp (by fun_prop))
    (f := fun p y => [r p.1 p.2 y]) (Poly.bit.comp (hr.comp
      (f := fun p : (α × β) × β => (p.1.1, p.1.2, p.2)) (by fun_prop)))
  convert h using 2 with a
  exact List.map_eq_flatMap

end Arche.Lessons.Complexity
