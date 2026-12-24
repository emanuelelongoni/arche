import Arche.Lessons.Complexity.Coding

/-!
# Words and lists on machines

Folds over words and over lists of coded data, splitting of a pair of words, comparison, and
the usual operations on lists, all in polynomial time in the sense of `Poly`.
-/

namespace Arche.Lessons.Complexity

open Function Polynomial TauCeti TauCeti.Computability TauCeti.BitPrinter
open TauCeti.BitString (delim pair PairDecoder unpair unpair_pair)
open Loops (Word)

variable {α β γ σ : Type} [Coded α] [Coded β] [Coded γ] [Coded σ]

lemma eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := p.eval_monotone h

/-! ### Words -/

@[fun_prop] lemma Poly.append {f g : α → Word} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => f a ++ g a) := by
  obtain ⟨f', h₁, e₁⟩ := hf ()
  obtain ⟨g', h₂, e₂⟩ := hg ()
  exact fun _ => ⟨_, h₁.append h₂, fun a => by simp only [e₁, e₂]; rfl⟩

@[fun_prop] lemma Poly.tail {f : α → Word} (hf : Poly f) : Poly (fun a => (f a).tail) :=
  Poly.comp (g := List.tail) (fun _ => ⟨_, printer_tail (), fun _ => rfl⟩) hf

@[fun_prop] lemma Poly.head? {f : α → Word} (hf : Poly f) : Poly (fun a => (f a).head?) := by
  refine Poly.comp (g := List.head?) (fun (q : Option Bool) => ?_) hf
  refine ⟨_, (isPoly_const [true]).branch (isPoly_const [false]) () (fun o => decide (q = o)),
    fun w => ?_⟩
  have e : enc w.head? q = [decide (q = w.head?)] :=
    congrArg (fun b => [b]) (decide_eq_decide.mpr eq_comm)
  rw [e]
  by_cases h : q = w.head? <;> simp [h]

@[fun_prop] lemma Poly.delim {f : α → Word} (hf : Poly f) : Poly (fun a => delim (f a)) :=
  Poly.comp (g := BitString.delim) (fun _ => ⟨_, (isPoly_arg ()).delim, fun _ => rfl⟩) hf

@[fun_prop] lemma Poly.pair {f g : α → Word} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => pair (f a) (g a)) := by
  simp only [BitString.pair_def]; fun_prop

lemma Poly.bit : Poly (fun b : Bool => [b]) := Poly.ofFin _

@[fun_prop] lemma Poly.cons {b : α → Bool} {f : α → Word} (hb : Poly b) (hf : Poly f) :
    Poly (fun a => b a :: f a) :=
  (Poly.bit.comp hb).append hf

/-- A word of ones whose length is a polynomial in the length of a given word. -/
lemma Poly.clock (p : Polynomial ℕ) {f : α → Word} (hf : Poly f) :
    Poly (fun a => List.replicate (p.eval (f a).length) true) :=
  Poly.comp (g := fun w : Word => List.replicate (p.eval w.length) true)
    (fun _ => ⟨_, (isPolyCount_length ()).eval p, fun _ => rfl⟩) hf

/-- A word of ones whose length is a polynomial in the length of the code. -/
lemma Poly.clockSize (p : Polynomial ℕ) :
    Poly (fun a : α => List.replicate (p.eval (sz a)) true) :=
  fun _ => ⟨_, printer_total.eval p, fun _ => rfl⟩

lemma fin_size (Q : Type) [FinCoded Q] : ∃ k, ∀ q : Q, sz q ≤ k := by
  have := FinCoded.finite (Q := Q)
  exact ⟨Finset.univ.sup sz, fun q => Finset.le_sup (f := sz) (Finset.mem_univ q)⟩

/-- A fold over the bits of a word. The states must stay short on each prefix. -/
theorem Poly.foldWord {x : α → Word} (hx : Poly x) {init : α → σ} (hi : Poly init)
    {step : α → σ → Bool → σ} (hs : Poly fun p : (α × σ) × Bool => step p.1.1 p.1.2 p.2)
    (hm : ∃ p : Polynomial ℕ, ∀ a pre, pre <+: x a → sz (pre.foldl (step a) (init a)) ≤
      p.eval (sz a)) : Poly fun a => (x a).foldl (step a) (init a) := by
  let F (s : α × Word × σ) : α × Word × σ := (s.1, s.2.1.tail,
    if s.2.1.head?.isSome then step s.1 s.2.2 (s.2.1.head?.getD false) else s.2.2)
  have hF : Poly F := by
    have h₁ : Poly fun s : α × Word × σ => s.2.1.head?.isSome :=
      (Poly.ofFin Option.isSome).comp (by fun_prop)
    have h₂ : Poly fun s : α × Word × σ => s.2.1.head?.getD false :=
      (Poly.ofFin (Option.getD · false)).comp (by fun_prop)
    have h₃ : Poly fun s : α × Word × σ => step s.1 s.2.2 (s.2.1.head?.getD false) :=
      hs.comp (f := fun s : α × Word × σ => ((s.1, s.2.2), s.2.1.head?.getD false)) (by fun_prop)
    exact Poly.fst.prodMk (Poly.prodMk (by fun_prop) (h₁.ite h₃ (by fun_prop)))
  have run a i (hle : i ≤ (x a).length) : F^[i] (a, x a, init a) =
      (a, (x a).drop i, ((x a).take i).foldl (step a) (init a)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [iterate_succ_apply', ih (by omega)]
      have h : i < (x a).length := by omega
      rw [List.take_add_one, List.getElem?_eq_getElem h, List.drop_eq_getElem_cons h]
      generalize (x a)[i] = b
      simp only [F, List.tail_cons, List.head?_cons, Option.isSome_some, ite_true,
        Option.getD_some, Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]
  obtain ⟨p, hp⟩ := hm
  have hx' := hx
  obtain ⟨q, hq⟩ := hx'.size
  have key := Poly.iterate (init := fun a => (a, x a, init a)) (by fun_prop) hF hx
    ⟨X + q + p, fun a i hle => by
      rw [run a i hle]
      have h₁ := hq a
      have h₂ := hp a _ (List.take_prefix i (x a))
      simp only [sz_prod, sz_word, List.length_drop, eval_add, eval_X] at h₁ ⊢
      omega⟩
  have h : (fun a => (x a).foldl (step a) (init a)) =
      fun a => (F^[(x a).length] (a, x a, init a)).2.2 := by
    funext a; rw [run a _ le_rfl]; simp
  rw [h]
  fun_prop

omit [Coded σ] in
/-- A bound for folds: each step raises a potential by at most a constant. -/
lemma growth {B : Type} {step : σ → B → σ} {init : σ} (Φ : σ → ℕ) (c : ℕ)
    (hΦ : ∀ s b, Φ (step s b) ≤ Φ s + c) (l : List B) :
    Φ (l.foldl step init) ≤ Φ init + c * l.length := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l b ih =>
    have := hΦ (l.foldl step init) b
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
      List.length_singleton, mul_add, mul_one] at *
    omega

/-- A fold with finitely many states. -/
lemma Poly.foldFin {Q : Type} [FinCoded Q] {x : α → Word} (hx : Poly x) {init : α → Q}
    (hi : Poly init) (step : Q → Bool → Q) : Poly fun a => (x a).foldl step (init a) := by
  obtain ⟨k, hk⟩ := fin_size Q
  refine Poly.foldWord hx hi (step := fun _ => step) ?_ ⟨C k, fun a pre _ => by simpa using hk _⟩
  exact Poly.cases (q := fun p : (α × Q) × Bool => p.1.2) (by fun_prop)
    (f := fun i p => step i p.2) fun i => (Poly.ofFin (step i)).comp (by fun_prop)

/-- `y` is not longer than `x`. -/
lemma Poly.lengthLE {x y : α → Word} (hx : Poly x) (hy : Poly y) :
    Poly fun a => decide ((y a).length ≤ (x a).length) := by
  have run (a) (pre : Word) : pre.foldl (fun (s : Word) _ => s.tail) (y a) =
      (y a).drop pre.length := by
    induction pre using List.reverseRecOn with
    | nil => simp
    | append_singleton l b ih => simp [ih, List.tail_drop]
  obtain ⟨q, hq⟩ := hy.size
  have h := Poly.foldWord hx hy (step := fun _ s _ => s.tail) (by fun_prop) ⟨q, fun a pre _ => by
    have := hq a
    rw [run]; simp only [sz_word, List.length_drop] at *; omega⟩
  have h' := (Poly.ofFin Option.isNone).comp h.head?
  convert h' using 2 with a
  rw [run]
  by_cases h : (y a).length ≤ (x a).length
  · simp [h]
  · simp [h, List.head?_drop]; omega

/-- Two words are compared bit by bit. -/
lemma Poly.eqWord {x y : α → Word} (hx : Poly x) (hy : Poly y) :
    Poly fun a => decide (x a = y a) := by
  let step (_ : α) (s : Word × Bool) (b : Bool) : Word × Bool :=
    (s.1.tail, s.2 && (s.1.head? == some b))
  have hstep : Poly fun p : (α × (Word × Bool)) × Bool => step p.1.1 p.1.2 p.2 := by
    have : Poly fun p : (α × (Word × Bool)) × Bool => p.1.2.1.head? == some p.2 :=
      Poly.cases (q := fun p : (α × (Word × Bool)) × Bool => p.2) (by fun_prop)
        (f := fun i p => p.1.2.1.head? == some i)
        fun i => (Poly.ofFin (· == some i)).comp (by fun_prop)
    simp only [step]
    fun_prop
  have run a (u : Word) (w : Word) (ok : Bool) : let s := u.foldl (step a) (w, ok)
      s.1.length ≤ w.length ∧ ((s.2 = true ∧ s.1 = []) ↔ (ok = true ∧ u = w)) := by
    induction u generalizing w ok with
    | nil => simp [eq_comm]
    | cons b u ih =>
      obtain ⟨h₁, h₂⟩ := ih w.tail (ok && (w.head? == some b))
      refine ⟨h₁.trans (by simp), h₂.trans ?_⟩
      cases w with
      | nil => simp
      | cons c w =>
        simp only [List.tail_cons, List.head?_cons, Bool.and_eq_true, beq_iff_eq,
          Option.some.injEq, List.cons.injEq]
        constructor
        · rintro ⟨⟨h, h'⟩, h''⟩; exact ⟨h, h'.symm, h''⟩
        · rintro ⟨h, h', h''⟩; exact ⟨⟨h, h'.symm⟩, h''⟩
  obtain ⟨q, hq⟩ := hy.size
  obtain ⟨k, hk⟩ := fin_size Bool
  have h := Poly.foldWord hx (init := fun a => (y a, true)) (by fun_prop) hstep
    ⟨q + C k, fun a pre _ => by
      have h₁ := (run a pre (y a) true).1
      have h₂ := hq a
      have h₃ := hk (pre.foldl (step a) (y a, true)).2
      simp only [sz_prod, sz_word, eval_add, eval_C] at *
      omega⟩
  have h' := h.snd'.and ((Poly.ofFin Option.isNone).comp h.fst'.head?)
  convert h' using 2 with a
  have := (run a (x a) (y a) true).2
  rw [Bool.eq_iff_iff]
  simp only [true_and] at this
  simp [← this]

/-! ### Splitting a pair -/

/-- The two fields of a pair, and the empty fields for other words. -/
def cut (w : Word) : Word × Word :=
  ((PairDecoder.read w).firstRev.reverse, (PairDecoder.read w).secondRev.reverse)

@[simp] lemma cut_pair (x w : Word) : cut (pair x w) = (x, w) := by
  have h := unpair_pair x w
  unfold BitString.unpair at h
  simp only at h
  split at h
  · have := Option.some.inj h
    exact this
  · simp at h

@[simp] lemma cut_nil : cut [] = ([], []) := by simp [cut]

instance : FinCoded PairDecoder.Phase := .ofFintype _

lemma Poly.reverse {f : α → Word} (hf : Poly f) : Poly fun a => (f a).reverse := by
  have h := Poly.foldWord hf (init := fun _ => ([] : Word)) (by fun_prop)
    (step := fun _ s b => b :: s) (by fun_prop) (by
      obtain ⟨q, hq⟩ := hf.size
      exact ⟨q, fun a pre hp => by simpa using hp.length_le.trans (by simpa using hq a)⟩)
  simpa using h

private abbrev Split := PairDecoder.Phase × Word × Word

lemma poly_read : Poly fun w : Word => (((PairDecoder.read w).phase,
    (PairDecoder.read w).firstRev, (PairDecoder.read w).secondRev) : Split) := by
  let step (_ : Word) (s : Split) (b : Bool) : Split :=
    let t := PairDecoder.step ⟨s.1, s.2.1, s.2.2⟩ b
    (t.phase, t.firstRev, t.secondRev)
  have hs : Poly fun p : (Word × Split) × Bool => step p.1.1 p.1.2 p.2 := by
    have h (i : PairDecoder.Phase) : Poly fun p : (Word × Split) × Bool =>
        step p.1.1 (i, p.1.2.2) p.2 := by
      have h' (j : Bool) : Poly fun p : (Word × Split) × Bool => step p.1.1 (i, p.1.2.2) j := by
        cases i <;> simp only [step, PairDecoder.step_tag, PairDecoder.step_bit,
          PairDecoder.step_suffix] <;> fun_prop
      exact Poly.cases (q := fun p : (Word × Split) × Bool => p.2) (by fun_prop)
        (f := fun j p => step p.1.1 (i, p.1.2.2) j) h'
    exact Poly.cases (q := fun p : (Word × Split) × Bool => p.1.2.1) (by fun_prop)
      (f := fun i p => step p.1.1 (i, p.1.2.2) p.2) h
  have run (a w : Word) : w.foldl (step a) (.tag, [], []) = ((PairDecoder.read w).phase,
      (PairDecoder.read w).firstRev, (PairDecoder.read w).secondRev) := by
    induction w using List.reverseRecOn with
    | nil => simp
    | append_singleton w b ih => simp [ih, step]
  obtain ⟨k, hk⟩ := fin_size PairDecoder.Phase
  have h := Poly.foldWord (x := fun w : Word => w) .id
    (init := fun _ => ((.tag, [], []) : Split)) (.const _) hs ⟨X + C k, fun a pre hp => by
      rw [run a]
      have h₁ := PairDecoder.length_fields_le pre
      have h₂ := hk (PairDecoder.read pre).phase
      have h₃ := hp.length_le
      simp only [sz_prod, sz_word, eval_add, eval_X, eval_C] at *
      omega⟩
  simpa only [run] using h

@[fun_prop] lemma Poly.cut {f : α → Word} (hf : Poly f) : Poly fun a => cut (f a) := by
  refine Poly.comp (g := Complexity.cut) ?_ hf
  exact (Poly.reverse (poly_read.snd'.fst')).prodMk (Poly.reverse (poly_read.snd'.snd'))

/-- Whether a word is a pair. -/
def isPair (w : Word) : Bool := decide ((PairDecoder.read w).phase = .suffix)

lemma isPair_iff (w : Word) : isPair w = true ↔ ∃ x y, w = pair x y := by
  constructor
  · intro h
    exact ⟨_, _, BitString.unpair_eq_some_iff.mp
      (BitString.unpair_of_phase_eq_suffix (by simpa [isPair] using h))⟩
  · rintro ⟨x, y, rfl⟩
    by_contra h
    have := BitString.unpair_of_phase_ne_suffix (bits := pair x y) (by simpa [isPair] using h)
    simp at this

lemma isPair_eq {w : Word} (h : isPair w = true) : w = pair (cut w).1 (cut w).2 := by
  obtain ⟨x, y, rfl⟩ := (isPair_iff w).mp h; simp

@[fun_prop] lemma Poly.isPair {f : α → Word} (hf : Poly f) : Poly fun a => isPair (f a) :=
  Poly.comp (g := Complexity.isPair)
    ((Poly.ofFin (fun q : PairDecoder.Phase => decide (q = .suffix))).comp poly_read.fst') hf

end Arche.Lessons.Complexity
