import Arche.Lessons.Next.N13LowerB.Staircase
import Arche.Lessons.RandomBits.MachineCircuit
import Mathlib.Computability.RE
import Mathlib.Data.List.GetD

/-! The first function that is not computed with at most `2^n/(4n)` gates gives a decidable
language without polynomial circuits. The order of the functions is that of their tables. -/

namespace Arche.Lessons.Next.N13LowerB.FirstHard

open Arche.Lessons.LowerBounds.Shannon Arche.Lessons.RandomBits.MachineCircuit
  Arche.Lessons.RandomBits.Shared

variable {n : ℕ}

/-! ### The definitions -/

/-- The input whose bits `x_1 ⋯ x_n` are the binary number `k`. -/
def bits (n k : ℕ) : Cube n := fun i => k.testBit (n - 1 - i)

/-- The word of the `2^n` values of `f`, with the inputs in the order of the binary numbers. -/
def table (f : Cube n → Bool) : Word := (List.range (2 ^ n)).map fun k => f (bits n k)

/-- `f` is not computed by a circuit with at most `2^n/(4n)` gates. -/
def Hard (f : Cube n → Bool) : Prop := ¬ ∃ s : ℕ, (s : ℝ) ≤ 2 ^ n / (4 * n) ∧ HasCircuit f s

/-- `f` is the first hard function; the tables are ordered like words (`false < true`). -/
def First (f : Cube n → Bool) : Prop := Hard f ∧ ∀ g : Cube n → Bool, Hard g → table f ≤ table g

/-- The words `w` of a length `n ≥ 5` with `f_n(w) = 1`. -/
def L : Set Word :=
  {w | ∃ n, 5 ≤ n ∧ ∃ f : Cube n → Bool, First f ∧ ∃ x, w = List.ofFn x ∧ f x = true}

/-! ### The words of a length in their order -/

/-- The words of the length `n` in the order of the binary numbers. -/
def words : ℕ → List Word
  | 0 => [[]]
  | n + 1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

theorem words_eq (n : ℕ) : words n = (List.range (2 ^ n)).map fun k => List.ofFn (bits n k) := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words, ih, pow_succ, mul_two, List.range_add, List.map_append, List.map_map, List.map_map,
      List.map_map]
    congr 1 <;> refine List.map_congr_left fun k hk => ?_
    · have hk := List.mem_range.1 hk
      simp only [Function.comp, List.ofFn_succ]
      congr 1
      · simp [bits, Nat.testBit_lt_two_pow hk]
      · congr 1; funext i; simp only [bits, Fin.val_succ]; congr 1; omega
    · have hk := List.mem_range.1 hk
      simp only [Function.comp, List.ofFn_succ]
      congr 1
      · simp [bits, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hk]
      · congr 1; funext i
        simp only [bits, Fin.val_succ]
        rw [Nat.testBit_two_pow_add_gt (by omega)]
        congr 1; omega

@[simp] theorem length_words (n : ℕ) : (words n).length = 2 ^ n := by simp [words_eq]

theorem mem_words {n : ℕ} {w : Word} : w ∈ words n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    rcases w with _ | ⟨b, w⟩
    · simp [words]
    · cases b <;> simp [words, ih]

theorem sorted (n : ℕ) : (words n).Pairwise (· < ·) := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words, List.pairwise_append, List.pairwise_map, List.pairwise_map]
    refine ⟨ih.imp fun h => List.cons_lt_cons_iff.2 (.inr ⟨rfl, h⟩),
      ih.imp fun h => List.cons_lt_cons_iff.2 (.inr ⟨rfl, h⟩), fun a ha b hb => ?_⟩
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 ha
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hb
    exact List.cons_lt_cons_iff.2 (.inl (by decide))

theorem idx_lt (x : Cube n) : (words n).idxOf (List.ofFn x) < 2 ^ n := by
  rw [← length_words n]
  exact List.idxOf_lt_length_iff.2 (mem_words.2 (by simp))

theorem bits_idx (x : Cube n) : bits n ((words n).idxOf (List.ofFn x)) = x := by
  have h : (words n).idxOf (List.ofFn x) < (words n).length := by simpa using idx_lt x
  have e := List.getElem_idxOf h
  simp only [words_eq, List.getElem_map, List.getElem_range] at e
  rw [words_eq]
  exact List.ofFn_injective e

/-- Looking up the value at `x` in the table. -/
theorem lookup (f : Cube n → Bool) (x : Cube n) :
    (table f).getD ((words n).idxOf (List.ofFn x)) false = f x := by
  have h := idx_lt x
  rw [List.getD_eq_getElem _ _ (by simpa [table] using h)]
  simp only [table, List.getElem_map, List.getElem_range]
  rw [bits_idx]

theorem table_injective : Function.Injective (table (n := n)) := fun f g h => by
  funext x; rw [← lookup f, h, lookup]

@[simp] theorem length_table (f : Cube n → Bool) : (table f).length = 2 ^ n := by simp [table]

theorem exists_table {t : Word} (ht : t.length = 2 ^ n) : ∃ f : Cube n → Bool, table f = t := by
  refine ⟨fun x => t.getD ((words n).idxOf (List.ofFn x)) false, List.ext_getElem (by simp [ht])
    fun k hk hk' => ?_⟩
  have hk2 : k < 2 ^ n := ht ▸ hk'
  have nd : (words n).Nodup := (sorted n).imp fun h => ne_of_lt h
  have e : (words n).idxOf (List.ofFn (bits n k)) = k := by
    have h1 : k < (words n).length := by simpa using hk2
    have h2 : (words n)[k] = List.ofFn (bits n k) := by simp [words_eq]
    rw [← h2]
    exact nd.idxOf_getElem k h1
  simp only [table, List.getElem_map, List.getElem_range]
  rw [e, List.getD_eq_getElem _ _ hk']

/-! ### Step 1: there is a first function -/

theorem exists_first (hn : 5 ≤ n) : ∃! f : Cube n → Bool, First f := by
  classical
  obtain ⟨g, hg⟩ : ∃ g : Cube n → Bool, Hard g := Staircase.exists_hard hn
  obtain ⟨f, hf, h⟩ := Finset.exists_min_image (Finset.univ.filter fun f : Cube n → Bool => Hard f)
    table ⟨g, by simpa using hg⟩
  refine ⟨f, ⟨by simpa using hf, fun g hg => h g (by simpa using hg)⟩, fun f' h' => ?_⟩
  exact table_injective (le_antisymm (h'.2 f (by simpa using hf)) (h f' (by simpa using h'.1)))

/-! ### Step 2: the procedure -/

/-- The table of a function of two bits. -/
abbrev Quad := Bool × Bool × Bool × Bool

def op (q : Quad) (u v : Bool) : Bool :=
  cond u (cond v q.1 q.2.1) (cond v q.2.2.1 q.2.2.2)

theorem op_surjective (h : Bool → Bool → Bool) : ∃ q, op q = h :=
  ⟨(h true true, h true false, h false true, h false false), by
    funext u v; cases u <;> cases v <;> rfl⟩

/-- The table of a gate, from the tables of its two entries. -/
def row (q : Quad) (N : ℕ) (u v : Word) : Word :=
  (List.range N).map fun k => op q (u.getD k false) (v.getD k false)

theorem row_table (q : Quad) (f g : Cube n → Bool) :
    row q (2 ^ n) (table f) (table g) = table fun x => op q (f x) (g x) := by
  refine List.map_congr_left fun k hk => ?_
  have hk := List.mem_range.1 hk
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getD_eq_getElem _ _ (by simpa using hk)]
  simp [table]

/-- The tables of the variables. -/
def vars (n : ℕ) : List Word := (List.range n).map fun i => (words n).map fun w => w.getD i false

theorem mem_vars {t : Word} : t ∈ vars n ↔ ∃ i : Fin n, t = table fun x => x i := by
  have key : ∀ i : Fin n, ((words n).map fun w => w.getD i false) = table fun x => x i := fun i => by
    simp [words_eq, table]
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
    exact ⟨⟨i, List.mem_range.1 hi⟩, key ⟨i, _⟩⟩
  · rintro ⟨i, rfl⟩
    exact List.mem_map.2 ⟨i, List.mem_range.2 i.2, key i⟩

noncomputable def quads : List Quad := Finset.univ.toList

/-- All ways to put one more gate behind the entries with the tables `l`, the last one first. -/
noncomputable def next (N : ℕ) (l : List Word) : List (List Word) :=
  quads.flatMap fun q => l.flatMap fun u => l.map fun v => row q N u v :: l

/-- The lists of the tables of all circuits with `s` gates for `n` variables. -/
noncomputable def circuits (n s : ℕ) : List (List Word) :=
  Nat.rec [vars n] (fun _ I => I.flatMap (next (words n).length)) s

/-- The tables of the entries of a circuit, the last one first. -/
def tabs : {s : ℕ} → Circuit n s → List Word
  | _, .nil => vars n
  | _, .snoc c g =>
    table (fun x => g.1 (Sum.elim x (c.val x) g.2.1) (Sum.elim x (c.val x) g.2.2)) :: tabs c

theorem mem_tabs {s : ℕ} (c : Circuit n s) {t : Word} :
    t ∈ tabs c ↔ ∃ u : Fin n ⊕ Fin s, t = table fun x => Sum.elim x (c.val x) u := by
  induction c with
  | nil => simp [tabs, mem_vars]
  | snoc c g ih =>
    rw [tabs, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨u | u, rfl⟩)
      · exact ⟨.inr (Fin.last _), by simp [Circuit.val]⟩
      · exact ⟨.inl u, rfl⟩
      · exact ⟨.inr u.castSucc, by simp [Circuit.val]⟩
    · rintro ⟨u | u, rfl⟩
      · exact .inr ⟨.inl u, rfl⟩
      · refine Fin.lastCases ?_ (fun u => ?_) u
        · exact .inl (by simp [Circuit.val])
        · exact .inr ⟨.inr u, by simp [Circuit.val]⟩

theorem mem_circuits {s : ℕ} {l : List Word} :
    l ∈ circuits n s ↔ ∃ c : Circuit n s, l = tabs c := by
  induction s generalizing l with
  | zero =>
    refine List.mem_singleton.trans ⟨fun h => ⟨.nil, h⟩, ?_⟩
    rintro ⟨c, rfl⟩
    cases c; rfl
  | succ s ih =>
    change l ∈ (circuits n s).flatMap (next (words n).length) ↔ _
    simp only [List.mem_flatMap, next, List.mem_map, length_words]
    constructor
    · rintro ⟨l, hl, q, -, u, hu, v, hv, rfl⟩
      obtain ⟨c, rfl⟩ := ih.1 hl
      obtain ⟨u, rfl⟩ := (mem_tabs c).1 hu
      obtain ⟨v, rfl⟩ := (mem_tabs c).1 hv
      exact ⟨.snoc c (op q, u, v), by rw [row_table]; rfl⟩
    · rintro ⟨c, rfl⟩
      obtain _ | ⟨c, h, u, v⟩ := c
      obtain ⟨q, rfl⟩ := op_surjective h
      exact ⟨tabs c, ih.2 ⟨c, rfl⟩, q, by simp [quads], _, (mem_tabs c).2 ⟨u, rfl⟩, _,
        (mem_tabs c).2 ⟨v, rfl⟩, by rw [row_table]; rfl⟩

/-- The tables of the functions that are computed with at most `2^n/(4n)` gates. -/
noncomputable def easy (n : ℕ) : List Word :=
  (List.range ((words n).length / (4 * n))).flatMap fun s =>
    (circuits n (s + 1)).map List.headI

theorem bound_iff (hn : 1 ≤ n) (s : ℕ) : (s : ℝ) ≤ 2 ^ n / (4 * n) ↔ s ≤ 2 ^ n / (4 * n) := by
  have h : 0 < 4 * n := by omega
  rw [Nat.le_div_iff_mul_le h, le_div_iff₀ (by exact_mod_cast h)]
  exact_mod_cast Iff.rfl

theorem headI_tabs {r : ℕ} (c : Circuit n (r + 1)) :
    (tabs c).headI = table fun x => c.val x (Fin.last r) := by
  cases c with
  | snoc c g => simp [tabs, Circuit.val]

theorem mem_easy (hn : 1 ≤ n) (f : Cube n → Bool) : table f ∈ easy n ↔ ¬ Hard f := by
  simp only [easy, Hard, not_not, List.mem_flatMap, List.mem_map, List.mem_range, length_words,
    bound_iff hn]
  constructor
  · rintro ⟨r, hr, l, hl, e⟩
    obtain ⟨c, rfl⟩ := mem_circuits.1 hl
    rw [headI_tabs] at e
    exact ⟨r + 1, hr, r, rfl, c, fun x => congrFun (table_injective e) x⟩
  · rintro ⟨_, hr, r, rfl, c, hc⟩
    exact ⟨r, hr, tabs c, mem_circuits.2 ⟨c, rfl⟩, by rw [headI_tabs, funext hc]⟩

/-- The first table that is not on the list. -/
noncomputable def firstTable (n : ℕ) : Word :=
  (words (words n).length).getD ((words (words n).length).findIdx fun t =>
    !decide ((easy n).idxOf t < (easy n).length)) []

theorem firstTable_eq (hn : 5 ≤ n) {f : Cube n → Bool} (hf : First f) : firstTable n = table f := by
  have test : ∀ g : Cube n → Bool,
      (!decide ((easy n).idxOf (table g) < (easy n).length)) = true ↔ Hard g := fun g => by
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    rw [List.idxOf_lt_length_iff, mem_easy (by omega), not_not]
  unfold firstTable
  rw [length_words]
  set p : Word → Bool := fun t => !decide ((easy n).idxOf t < (easy n).length)
  have mem : table f ∈ words (2 ^ n) := mem_words.2 (by simp)
  have lt : (words (2 ^ n)).findIdx p < (words (2 ^ n)).length :=
    List.findIdx_lt_length_of_exists ⟨_, mem, (test f).2 hf.1⟩
  rw [List.getD_eq_getElem _ _ lt]
  obtain ⟨g, hg⟩ := exists_table (n := n) (mem_words.1 (List.getElem_mem lt))
  have hp : p (words (2 ^ n))[(words (2 ^ n)).findIdx p] = true := List.findIdx_getElem
  rw [← hg] at hp ⊢
  refine le_antisymm (not_lt.1 fun h => ?_) (hf.2 g ((test g).1 hp))
  -- a smaller table stands before
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem mem
  have hi' : i < (words (2 ^ n)).findIdx p := by
    by_contra hge
    rcases (not_lt.1 hge).lt_or_eq with h' | h'
    · have := List.pairwise_iff_getElem.1 (sorted (2 ^ n)) _ _ lt hi h'
      rw [← hg, e] at this
      exact lt_asymm h this
    · have e2 : table g = table f := hg.trans ((getElem_congr_idx h').trans e)
      rw [e2] at h; exact lt_irrefl _ h
  have := List.not_of_lt_findIdx hi'
  rw [e, show p (table f) = true from (test f).2 hf.1] at this
  simp at this

/-- The answer of the procedure for the word `w`. -/
noncomputable def answer (w : Word) : Bool :=
  decide (5 ≤ w.length) && (firstTable w.length).getD ((words w.length).idxOf w) false

theorem mem_L (w : Word) : w ∈ L ↔ answer w = true := by
  simp only [answer, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨n, hn, f, hf, x, rfl, hx⟩
    simp only [List.length_ofFn]
    exact ⟨hn, by rw [firstTable_eq hn hf, lookup, hx]⟩
  · rintro ⟨hn, h⟩
    obtain ⟨f, hf, -⟩ := exists_first hn
    refine ⟨w.length, hn, f, hf, w.get, (List.ofFn_get w).symm, ?_⟩
    rw [← lookup f, List.ofFn_get, ← firstTable_eq hn hf]; exact h

/-! ### The procedure is computable, even primitive recursive -/

theorem primrec_words : Primrec words := by
  have h : Primrec₂ fun (_ : ℕ) (I : List Word) => I.map (false :: ·) ++ I.map (true :: ·) :=
    Primrec.list_append.comp
      (Primrec.list_map Primrec.snd (Primrec.list_cons.comp (.const false) .snd).to₂)
      (Primrec.list_map Primrec.snd (Primrec.list_cons.comp (.const true) .snd).to₂)
  refine (Primrec.nat_rec₁ [[]] h).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [words, ← ih]

theorem primrec_length : Primrec fun n => (words n).length := Primrec.list_length.comp primrec_words

theorem primrec_vars : Primrec vars := by
  have h : Primrec fun p : ℕ × ℕ => (words p.1).map fun w => w.getD p.2 false :=
    Primrec.list_map (primrec_words.comp .fst)
      ((Primrec.list_getD false).comp Primrec.snd (Primrec.snd.comp .fst)).to₂
  exact Primrec.list_map Primrec.list_range h.to₂

theorem primrec_row : Primrec fun p : Quad × ℕ × Word × Word => row p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hop : Primrec fun p : Quad × Bool × Bool => op p.1 p.2.1 p.2.2 := Primrec.dom_finite _
  refine Primrec.list_map (Primrec.list_range.comp (Primrec.fst.comp .snd)) ?_
  have hu : Primrec fun z : (Quad × ℕ × Word × Word) × ℕ => z.1.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp .fst))
  have hv : Primrec fun z : (Quad × ℕ × Word × Word) × ℕ => z.1.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp .fst))
  exact (hop.comp (Primrec.pair (Primrec.fst.comp .fst) (Primrec.pair
    ((Primrec.list_getD false).comp hu .snd) ((Primrec.list_getD false).comp hv .snd)))).to₂

theorem primrec_next : Primrec₂ next := by
  have hl : Primrec fun z : (((ℕ × List Word) × Quad) × Word) × Word => z.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp .fst)
  have h1 : Primrec fun z : (((ℕ × List Word) × Quad) × Word) × Word =>
      row z.1.1.2 z.1.1.1.1 z.1.2 z.2 :: z.1.1.1.2 :=
    Primrec.list_cons.comp (primrec_row.comp (Primrec.pair
      (Primrec.snd.comp (Primrec.fst.comp .fst)) (Primrec.pair (Primrec.fst.comp hl)
        (Primrec.pair (Primrec.snd.comp .fst) .snd)))) (Primrec.snd.comp hl)
  have h2 : Primrec fun z : ((ℕ × List Word) × Quad) × Word =>
      z.1.1.2.map fun v => row z.1.2 z.1.1.1 z.2 v :: z.1.1.2 :=
    Primrec.list_map (Primrec.snd.comp (Primrec.fst.comp .fst)) h1.to₂
  have h3 : Primrec fun z : (ℕ × List Word) × Quad =>
      z.1.2.flatMap fun u => z.1.2.map fun v => row z.2 z.1.1 u v :: z.1.2 :=
    Primrec.list_flatMap (Primrec.snd.comp .fst) h2.to₂
  exact Primrec.list_flatMap (.const quads) h3.to₂

theorem primrec_circuits : Primrec₂ circuits := by
  refine Primrec.nat_rec (g := fun n p => p.2.flatMap (next (words n).length))
    (Primrec.list_cons.comp primrec_vars (.const [])) ?_
  exact (Primrec.list_flatMap (Primrec.snd.comp .snd)
    (primrec_next.comp (primrec_length.comp (Primrec.fst.comp .fst)) .snd).to₂).to₂

theorem primrec_easy : Primrec easy := by
  have h : Primrec fun p : ℕ × ℕ => (circuits p.1 (p.2 + 1)).map List.headI :=
    Primrec.list_map (primrec_circuits.comp .fst (Primrec.succ.comp .snd))
      (Primrec.list_headI.comp .snd).to₂
  exact Primrec.list_flatMap (Primrec.list_range.comp (Primrec.nat_div.comp primrec_length
    (Primrec.nat_mul.comp (.const 4) .id))) h.to₂

theorem primrec_idxOf : Primrec₂ fun (w : Word) (l : List Word) => l.idxOf w := by
  rw [show (List.instBEq : BEq Word) = instBEqOfDecidableEq from lawful_beq_subsingleton _ _]
  exact Primrec.list_idxOf

theorem primrec_firstTable : Primrec firstTable := by
  have hw : Primrec fun n => words (words n).length := primrec_words.comp primrec_length
  refine (Primrec.list_getD []).comp hw (Primrec.list_findIdx hw ?_)
  have he : Primrec fun z : ℕ × Word => easy z.1 := primrec_easy.comp .fst
  exact (Primrec.not.comp (Primrec.nat_lt.comp (primrec_idxOf.comp .snd he)
    (Primrec.list_length.comp he)).decide).to₂

theorem primrec_answer : Primrec answer :=
  Primrec.and.comp (Primrec.nat_le.comp (.const 5) Primrec.list_length).decide
    ((Primrec.list_getD false).comp (primrec_firstTable.comp .list_length)
      (primrec_idxOf.comp .id (primrec_words.comp .list_length)))

/-- Step 2, part (a). -/
theorem step2 : ComputablePred fun w => w ∈ L := by
  classical
  refine ⟨inferInstance, primrec_answer.to_comp.of_eq fun w => ?_⟩
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  exact (mem_L w).symm

/-! ### Step 3 -/

theorem eventually_small (C k : ℕ) : ∃ n, 5 ≤ n ∧ (poly C k n : ℝ) ≤ 2 ^ n / (4 * n) := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt (k + 1) (r := 2) (by norm_num)
  have e : (0 : ℝ) < 1 / (C * 2 ^ k * 4 + 1) := by positivity
  obtain ⟨n, h1, h2⟩ := ((h.eventually_lt_const e).and (Filter.eventually_ge_atTop 5)).exists
  refine ⟨n, h2, ?_⟩
  have h5 : (5 : ℝ) ≤ n := by exact_mod_cast h2
  have p : (0 : ℝ) < 2 ^ n := by positivity
  rw [div_lt_div_iff₀ p (by positivity)] at h1
  rw [le_div_iff₀ (by linarith)]
  unfold poly
  push_cast
  calc (C : ℝ) * (n + 1) ^ k * (4 * n) ≤ C * (2 * n) ^ k * (4 * n) := by
        gcongr; linarith
    _ = n ^ (k + 1) * (C * 2 ^ k * 4) := by rw [mul_pow, pow_succ]; ring
    _ ≤ n ^ (k + 1) * (C * 2 ^ k * 4 + 1) := by gcongr; linarith
    _ ≤ 2 ^ n := by linarith

theorem step3 : ¬ PolyCircuits L := by
  rintro ⟨C, k, h⟩
  obtain ⟨n, hn, hs⟩ := eventually_small C k
  obtain ⟨s, hsp, g, hg, hL⟩ := h n (by omega)
  obtain ⟨f, hf, uniq⟩ := exists_first hn
  -- the circuit computes `f_n`
  have e : g = f := by
    funext x
    rw [Bool.eq_iff_iff, hL]
    constructor
    · rintro ⟨n', -, f', hf', x', e, hx⟩
      obtain rfl : n = n' := by simpa using congrArg List.length e
      rwa [List.ofFn_injective e, ← uniq f' hf']
    · exact fun hx => ⟨n, hn, f, hf, x, rfl, hx⟩
  exact hf.1 ⟨s, le_trans (by exact_mod_cast hsp) hs, e ▸ hg⟩

/-- `logic.lower-bounds.first-hard.proof`. For `n ≥ 5` there is exactly one first function `f_n`
that is not computed with at most `2^n/(4n)` gates. The language `L` of the words `w` with
`f_n(w) = 1` is decidable; it does not have polynomial circuits, and it is not in `P`. -/
theorem first_hard :
    (∀ n, 5 ≤ n → ∃! f : Cube n → Bool, First f) ∧ (ComputablePred fun w => w ∈ L) ∧
      ¬ PolyCircuits L ∧ L ∉ PTime :=
  ⟨fun _ => exists_first, step2, step3, fun h => step3 (p_circuits h)⟩

end Arche.Lessons.Next.N13LowerB.FirstHard
