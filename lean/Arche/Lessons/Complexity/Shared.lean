import Arche.Lessons.Complexity.LongRun
import TauCeti.Computability.SAT.CookLevin

/-!
# Common lemmas on machines for the lessons on complexity

`Shared` collects the toolkit. `Poly f` (file `Coding`) says that a finite stack machine computes
`f` on coded data in polynomial time. `Loops`, `Words`, `Lists` have loops, words and lists,
`Simulate` runs an arbitrary machine as a subroutine, `LongRun` gives machines with any time
bound. Here the classes P and NP and the reductions are expressed by `Poly`, and formulas are
read and written: `Poly.encodeCNF` and `Poly.parse`.
-/

namespace Arche.Lessons.Complexity

open Function Polynomial TauCeti TauCeti.Computability TauCeti.Propositional
open TauCeti.BitString (delim pair)
open Loops (Word)
open Std.Sat (Literal)

variable {α β : Type} [Coded α] [Coded β]

/-! ### Classes and reductions -/

/-- P with deciders that give a truth value. -/
theorem inP_iff_poly {L : Language Bool} :
    InP L ↔ ∃ d : Word → Bool, Poly d ∧ ∀ x, x ∈ L ↔ d x = true := by
  rw [inP_iff]
  constructor
  · rintro ⟨f, hf, h⟩
    exact ⟨fun x => decide (f x = [true]), (Poly.ofPolyTime hf).eq (.const _), by simpa using h⟩
  · rintro ⟨d, hd, h⟩
    exact ⟨fun x => [d x], (Poly.bit.comp hd).isPolyTime, by simpa using h⟩

theorem reducible_iff_poly {L M : Language Bool} :
    PolyTimeReducible L M ↔ ∃ f : Word → Word, Poly f ∧ ∀ x, x ∈ L ↔ f x ∈ M := by
  simp only [polyTimeReducible_iff, poly_iff_isPolyTime]

/-- A verifier with a truth value, and a polynomial bound for the certificates. -/
theorem inNP_iff_poly {L : Language Bool} :
    InNP L ↔ ∃ d : Word × Word → Bool, Poly d ∧ ∃ p : Polynomial ℕ, ∀ x,
      x ∈ L ↔ ∃ w : Word, w.length ≤ p.eval x.length ∧ d (x, w) = true := by
  rw [inNP_iff]
  constructor
  · rintro ⟨R, hR, p, h⟩
    obtain ⟨d, hd, e⟩ := inP_iff_poly.mp hR
    exact ⟨fun q => d (pair q.1 q.2), hd.comp (by fun_prop), p, fun x => by simp only [h, e]⟩
  · rintro ⟨d, hd, p, h⟩
    refine ⟨{y | d (cut y) = true}, inP_iff_poly.mpr ⟨fun y => d (cut y),
      hd.comp (by fun_prop), fun _ => Iff.rfl⟩, p, fun x => ?_⟩
    rw [h]
    refine exists_congr fun w => and_congr_right fun _ => ?_
    change _ ↔ d (cut (pair x w)) = true
    rw [cut_pair]

/-- Every polynomial is bounded by some `C (n + 1) ^ k`. -/
lemma poly_le_pow (p : Polynomial ℕ) : ∃ C k : ℕ, ∀ n, p.eval n ≤ C * (n + 1) ^ k :=
  ⟨p.eval 1, p.natDegree, fun n => (eval_mono p (Nat.le_succ n)).trans
    (p.eval_le_eval_one_mul_pow_natDegree (by omega))⟩

/-! ### Numbers, literals, formulas -/

/-- A number is given by its binary digits. -/
instance : Coded ℕ where
  Slot := Unit
  fin := inferInstance
  enc n _ := Computability.encodeNat n
  inj _ _ h := Computability.encodingNatBool.encode_injective (congrFun h ())

@[fun_prop] lemma Poly.digits {f : α → ℕ} (hf : Poly f) :
    Poly fun a => Computability.encodeNat (f a) := fun _ => hf ()

lemma sz_nat (n : ℕ) : sz n = n.size := by
  change ∑ _ : Unit, (Computability.encodeNat n).length = _; simp

@[simp] lemma sz_bool (b : Bool) : sz b = 2 := by cases b <;> rfl

/-- A word is read as a number. Superfluous digits at the end are dropped. -/
def value (w : Word) : ℕ :=
  if w.getLast? = some true then Computability.decodeNat w else 0

lemma value_encodeNat (n : ℕ) : value (Computability.encodeNat n) = n := by
  obtain h | h := mem_range_encodeNat_iff.mp ⟨n, rfl⟩
  · have := congrArg Computability.decodeNat h
    rw [Computability.decode_encodeNat] at this
    rw [h, this]; rfl
  · rw [value, h]; simp [Computability.decode_encodeNat]

lemma Poly.value {f : α → Word} (hf : Poly f) : Poly fun a => value (f a) := by
  refine Poly.comp (g := Complexity.value) (fun _ => ?_) hf
  have h : Poly fun w : Word => if w.reverse.head? == some true then w else [] :=
    ((Poly.ofFin (· == some true)).comp (Poly.reverse .id).head?).ite .id (.const _)
  obtain ⟨g, hg, e⟩ := h ()
  refine ⟨g, hg, fun w => (e w).trans ?_⟩
  change (if _ then w else []) = Computability.encodeNat (Complexity.value w)
  rw [List.head?_reverse, Complexity.value]
  by_cases hw : w.getLast? = some true
  · simp only [hw, beq_self_eq_true, ite_true]
    exact (encodeNat_decodeNat_of_getLast? hw).symm
  · simp [hw]; rfl

abbrev Lit := Literal ℕ
abbrev Formula := List (List Lit)

@[fun_prop] lemma Poly.encodeLit {f : α → Lit} (hf : Poly f) : Poly fun a => encodeLit (f a) := by
  simp only [encodeLit_def]
  exact Poly.cons (by fun_prop) (Poly.delim (Poly.digits (by fun_prop)))

@[fun_prop] lemma Poly.encodeClause {f : α → List Lit} (hf : Poly f) :
    Poly fun a => encodeClause (f a) := by
  simp only [encodeClause_eq_flatMap]
  exact (Poly.joinWords hf (f := fun _ l => true :: Propositional.encodeLit l)
    (by fun_prop)).append (.const _)

/-- A formula is written as a word. -/
@[fun_prop] lemma Poly.encodeCNF {f : α → Formula} (hf : Poly f) :
    Poly fun a => encodeCNF (f a) := by
  simp only [encodeCNF_eq_flatMap]
  exact (Poly.joinWords hf (f := fun _ l => true :: Propositional.encodeClause l)
    (by fun_prop)).append (.const _)

instance : FinCoded CNFParseState := .ofFintype _

/-- What the parser keeps: the position in the code, the digits of the current number and the
sign before it, the literals of the current clause and the clauses before it, in reverse order. -/
abbrev Parser := CNFParseState × Word × Bool × List Lit × Formula

/-- Read one bit. -/
def parseStep (s : Parser) (b : Bool) : Parser :=
  (s.1.next b, match s.1 with
    | .literal => if b then s.2 else (s.2.1, s.2.2.1, [], s.2.2.2.1.reverse :: s.2.2.2.2)
    | .sign => (s.2.1, b, s.2.2.2)
    | .numeral _ => if b then s.2 else
        ([], s.2.2.1, (value s.2.1.reverse, s.2.2.1) :: s.2.2.2.1, s.2.2.2.2)
    | .digit => (b :: s.2.1, s.2.2)
    | _ => s.2)

/-- Read a formula, or nothing if the word is not the code of a formula. -/
def parse (w : Word) : Option Formula :=
  let s := w.foldl parseStep (.clause, [], false, [], [])
  if decide (s.1 = .done) then some s.2.2.2.2.reverse else none

private lemma parse_digits (ds pre : Word) (c b : Bool) (C : List Lit) (F : Formula) :
    ∃ c', (ds.flatMap fun d => [true, d]).foldl parseStep (.numeral c, pre, b, C, F) =
      (.numeral c', ds.reverse ++ pre, b, C, F) ∧ c' = ds.getLast?.getD c := by
  induction ds generalizing pre c with
  | nil => exact ⟨c, rfl, rfl⟩
  | cons d ds ih =>
    obtain ⟨c', h, h'⟩ := ih (d :: pre) d
    refine ⟨c', ?_, ?_⟩
    · simpa [parseStep] using h
    · rw [h']; cases ds <;> simp [List.getLast?_cons]

private lemma parse_lit (l : Lit) (pre : Bool) (C : List Lit) (F : Formula) :
    (true :: encodeLit l).foldl parseStep (.literal, [], pre, C, F) =
      (.literal, [], l.2, l :: C, F) := by
  obtain ⟨v, b⟩ := l
  obtain ⟨c', h, h'⟩ := parse_digits (Computability.encodeNat v) [] true b C F
  rw [getD_getLast?_encodeNat] at h'
  subst h'
  have e : (true :: encodeLit (v, b)) = [true, b] ++
      ((Computability.encodeNat v).flatMap fun d => [true, d]) ++ [false] := by
    simp [encodeLit_def, BitString.delim_eq_flatMap]
  have h₀ : ([true, b] : Word).foldl parseStep (.literal, [], pre, C, F) =
      (.numeral true, [], b, C, F) := by simp [parseStep]
  rw [e, List.foldl_append, List.foldl_append, h₀, h]
  simp [parseStep, value_encodeNat]

private lemma parse_clause (C : List Lit) (pre : Bool) (D : List Lit) (F : Formula) : ∃ b,
    (encodeClause C).foldl parseStep (.literal, [], pre, D, F) =
      (.clause, [], b, [], (D.reverse ++ C) :: F) := by
  induction C generalizing pre D with
  | nil => exact ⟨pre, by simp [parseStep]⟩
  | cons l C ih =>
    obtain ⟨b, h⟩ := ih l.2 (l :: D)
    refine ⟨b, ?_⟩
    rw [encodeClause_cons, ← List.cons_append, List.foldl_append, parse_lit, h]
    simp

private lemma parse_cnf (F G : Formula) (pre : Bool) : ∃ b,
    (encodeCNF F).foldl parseStep (.clause, [], pre, [], G) =
      (.done, [], b, [], F.reverse ++ G) := by
  induction F generalizing G pre with
  | nil => exact ⟨pre, by simp [parseStep]⟩
  | cons C F ih =>
    obtain ⟨b, h⟩ := parse_clause C pre [] G
    obtain ⟨b', h'⟩ := ih (C :: G) b
    refine ⟨b', ?_⟩
    rw [encodeCNF_cons, List.foldl_cons, List.foldl_append]
    have h₀ : parseStep (.clause, [], pre, [], G) true = (.literal, [], pre, [], G) := by
      simp [parseStep]
    rw [h₀, h, List.reverse_nil, List.nil_append, h']
    simp

@[simp] theorem parse_encodeCNF (F : Formula) : parse (encodeCNF F) = some F := by
  obtain ⟨b, h⟩ := parse_cnf F [] false
  simp [parse, h]

theorem parse_eq_some_iff {w : Word} {F : Formula} : parse w = some F ↔ w = encodeCNF F := by
  constructor
  · intro h
    have hd : (w.foldl parseStep (.clause, [], false, [], [])).1 = .done := by
      by_contra hne
      simp [parse, hne] at h
    obtain ⟨G, rfl⟩ := (CNFParseState.phase_foldl_eq_done_iff (fun s : Parser => s.1) parseStep
      (fun _ _ => rfl) _ rfl w).mp hd
    rw [parse_encodeCNF] at h
    rw [Option.some.inj h]
  · rintro rfl; exact parse_encodeCNF F

private lemma poly_parseStep : Poly fun p : Parser × Bool => parseStep p.1 p.2 := by
  refine Poly.prodMk ?_ ?_
  · exact Poly.cases (q := fun p : Parser × Bool => p.1.1) (by fun_prop)
      (f := fun i p => i.next p.2) fun i => (Poly.ofFin i.next).comp (by fun_prop)
  · refine Poly.cases (q := fun p : Parser × Bool => p.1.1) (by fun_prop)
      (f := fun i p => match i with
        | .literal => if p.2 then p.1.2 else
            (p.1.2.1, p.1.2.2.1, [], p.1.2.2.2.1.reverse :: p.1.2.2.2.2)
        | .sign => (p.1.2.1, p.2, p.1.2.2.2)
        | .numeral _ => if p.2 then p.1.2 else
            ([], p.1.2.2.1, (value p.1.2.1.reverse, p.1.2.2.1) :: p.1.2.2.2.1, p.1.2.2.2.2)
        | .digit => (p.2 :: p.1.2.1, p.1.2.2)
        | _ => p.1.2) ?_
    have h₁ : Poly fun p : Parser × Bool => p.1.2.2.2.1.reverse := Poly.listReverse (by fun_prop)
    have h₂ : Poly fun p : Parser × Bool => value p.1.2.1.reverse :=
      Poly.value (Poly.reverse (by fun_prop))
    rintro (_ | _ | _ | _ | _ | _ | _)
    · fun_prop
    · exact Poly.ite (by fun_prop) (by fun_prop) (Poly.prodMk (by fun_prop)
        (Poly.prodMk (by fun_prop) (Poly.prodMk (.const _) (h₁.listCons (by fun_prop)))))
    · fun_prop
    · exact Poly.ite (by fun_prop) (by fun_prop) (Poly.prodMk (.const _)
        (Poly.prodMk (by fun_prop) (Poly.prodMk
          ((h₂.prodMk (by fun_prop)).listCons (by fun_prop)) (by fun_prop))))
    · fun_prop
    · fun_prop
    · fun_prop

private lemma value_size (w : Word) : (value w).size ≤ w.length := by
  rw [← length_encodeNat, value]
  split
  · next h => rw [encodeNat_decodeNat_of_getLast? h]
  · exact Nat.zero_le _

private noncomputable def weight (s : Parser) : ℕ := 4 * s.2.1.length + 2 * sz s.2.2.2.1 + sz s.2.2.2.2

private lemma weight_step (s : Parser) (b : Bool) : weight (parseStep s b) ≤ weight s + 16 := by
  obtain ⟨q, ds, c, C, F⟩ := s
  have hC : sz C.reverse = sz C := sz_perm (List.reverse_perm C)
  have h₁ : Fintype.card (Slot (List Lit)) = 1 := rfl
  have h₂ : Fintype.card (Slot Lit) = 3 := rfl
  have h₃ := value_size ds.reverse
  rw [List.length_reverse] at h₃
  rcases q with _ | _ | _ | _ | _ | _ | _ <;> cases b <;>
    simp [parseStep, weight, sz_cons, hC, h₁, h₂, sz_nat] <;> omega

/-- Formulas are read in polynomial time. -/
@[fun_prop] theorem Poly.parse {f : α → Word} (hf : Poly f) : Poly fun a => parse (f a) := by
  refine Poly.comp (g := Complexity.parse) ?_ hf
  obtain ⟨k, hk⟩ := fin_size CNFParseState
  have h := Poly.foldWord (α := Word) (x := fun w => w) .id
    (init := fun _ => ((.clause, [], false, [], []) : Parser)) (.const _)
    (step := fun _ => parseStep) (poly_parseStep.comp (f := fun p : (Word × Parser) × Bool => (p.1.2, p.2)) (by fun_prop))
    ⟨16 * X + C (k + 2), fun w pre hp => by
      have h₁ := growth (step := parseStep) (init := ((.clause, [], false, [], []) : Parser))
        weight 16 weight_step pre
      have h₂ := hp.length_le
      generalize pre.foldl parseStep (.clause, [], false, [], []) = s at h₁
      have h₃ := hk s.1
      have h₄ : weight (.clause, [], false, [], []) = 0 := by simp [weight]
      rw [h₄] at h₁
      simp only [weight] at h₁
      simp only [sz_prod, sz_word, sz_bool, eval_add, eval_mul, eval_ofNat, eval_X, eval_C]
      omega⟩
  have hr : Poly fun w : Word =>
      (w.foldl parseStep (.clause, [], false, [], [])).2.2.2.2.reverse :=
    Poly.listReverse h.snd'.snd'.snd'.snd'
  exact ((Poly.ofFin fun q : CNFParseState => decide (q = .done)).comp h.fst').ite hr.mkSome
    (.const _)

/-! ### Repetitions, number of entries -/

lemma sz_nodup_subset {l m : List β} (h : l.Nodup) (hs : l ⊆ m) : sz l ≤ sz m := by
  obtain ⟨l', hl, hl'⟩ := h.subperm hs
  rw [← sz_perm hl]; exact sz_sublist hl'

/-- Put `b` in front of `l` unless it occurs in `l`. -/
def insertNew [DecidableEq β] (b : β) (l : List β) : List β := if b ∈ l then l else b :: l

omit [Coded β] in
lemma mem_insertNew [DecidableEq β] {b c : β} {l : List β} : c ∈ insertNew b l ↔ c = b ∨ c ∈ l := by
  unfold insertNew; split <;> simp_all

omit [Coded β] in
lemma nodup_insertNew [DecidableEq β] {b : β} {l : List β} (h : l.Nodup) :
    (insertNew b l).Nodup := by
  unfold insertNew; split
  · exact h
  · next hb => exact List.nodup_cons.mpr ⟨hb, h⟩

lemma Poly.insertNew [DecidableEq β] {b : α → β} {l : α → List β} (hb : Poly b) (hl : Poly l) :
    Poly fun a => insertNew (b a) (l a) := by
  have h := (hl.mem hb).ite hl (hb.listCons hl)
  convert h using 2 with a
  simp [Complexity.insertNew]

/-- The entries of a list without repetitions. -/
def nub [DecidableEq β] (l : List β) : List β := l.foldl (fun s b => insertNew b s) []

omit [Coded β] in
lemma nub_spec [DecidableEq β] (l : List β) : (nub l).Nodup ∧ ∀ b, b ∈ nub l ↔ b ∈ l := by
  induction l using List.reverseRecOn with
  | nil => simp [nub]
  | append_singleton l b ih =>
    have e : nub (l ++ [b]) = insertNew b (nub l) := by simp [nub]
    rw [e]
    refine ⟨nodup_insertNew ih.1, fun c => ?_⟩
    rw [mem_insertNew, ih.2]; simp [or_comm]

omit [Coded β] in
lemma length_nub [DecidableEq β] (l : List β) : (nub l).length = l.toFinset.card := by
  rw [← List.toFinset_card_of_nodup (nub_spec l).1]
  congr 1; ext b; simp [(nub_spec l).2]

lemma Poly.nub [DecidableEq β] {l : α → List β} (hl : Poly l) : Poly fun a => nub (l a) := by
  obtain ⟨q, hq⟩ := hl.size
  exact Poly.foldl hl (init := fun _ => ([] : List β)) (.const _)
    (step := fun _ s b => Complexity.insertNew b s) (Poly.insertNew (by fun_prop) (by fun_prop))
    ⟨q, fun a pre hp => (sz_nodup_subset (nub_spec pre).1 fun b hb =>
      hp.subset (((nub_spec pre).2 b).mp hb)).trans (hq a)⟩

/-- The number of entries of a list, in ones. -/
lemma Poly.ones {l : α → List β} (hl : Poly l) :
    Poly fun a => List.replicate (l a).length true := by
  have h := Poly.joinWords hl (f := fun _ _ => [true]) (.const _)
  convert h using 2 with a
  induction l a with
  | nil => rfl
  | cons b m ih => simp [List.replicate_succ, ih]

/-- Each clause has at most `k` different literals. -/
def narrow (k : ℕ) (F : Formula) : Bool := F.all fun C => decide ((nub C).length ≤ k)

lemma narrow_iff (k : ℕ) (F : Formula) :
    narrow k F = true ↔ ∀ C ∈ cnfOfLists F, C.card ≤ k := by
  simp [narrow, length_nub]

lemma Poly.narrow (k : ℕ) {F : α → Formula} (hF : Poly F) : Poly fun a => narrow k (F a) := by
  refine Poly.all hF (f := fun _ C => decide ((Complexity.nub C).length ≤ k)) ?_
  have h := Poly.lengthLE (α := α × List Lit) (.const (List.replicate k true))
    (Poly.ones (Poly.nub (l := fun p : α × List Lit => p.2) (by fun_prop)))
  simpa using h

end Arche.Lessons.Complexity
