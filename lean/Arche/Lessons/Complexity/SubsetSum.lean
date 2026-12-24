import Arche.Lessons.Complexity.GraphsClique
import Arche.Lessons.Complexity.SubsetSumDigits
import Arche.Lessons.Complexity.SubsetSumTable
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# SUBSET-SUM is NP-complete, and the table method is not polynomial

The numbers of the prose are written by a machine in polynomial time. `SubsetSumDigits` has the
argument with the digits, and `SubsetSumTable` the table method.
-/

namespace Arche.Lessons.Complexity.SubsetSum

open Function Polynomial TauCeti TauCeti.Computability TauCeti.BitString
open Loops (Word)
open Computability (encodeNat)
open GraphsClique SubsetSumDigits SubsetSumTable

/-! ### The problem -/

/-- The number `s` and the numbers `a₁, …, a_r`, all in binary form, as one word. -/
def sumWord (as : List ℕ) (s : ℕ) : Word := pair (encodeNat s) (listWord (as.map encodeNat))

/-- Some of the numbers have the sum `s`. -/
def Solvable (as : List ℕ) (s : ℕ) : Prop := ∃ I : Finset (Fin as.length), ∑ i ∈ I, as[i] = s

/-- SUBSET-SUM: the words of positive numbers `a₁, …, a_r` and `s` for which it is solvable. -/
def subsetSum : Language Bool :=
  {x | ∃ (as : List ℕ) (s : ℕ), (∀ a ∈ as, 0 < a) ∧ 0 < s ∧ x = sumWord as s ∧ Solvable as s}

/-- The numbers of a word. -/
def readSum (x : Word) : List ℕ × ℕ := ((readList (cut x).2).map value, value (cut x).1)

@[simp] lemma readSum_sumWord (as : List ℕ) (s : ℕ) : readSum (sumWord as s) = (as, s) := by
  simp only [readSum, sumWord, cut_pair, readList_listWord, value_encodeNat, List.map_map]
  simp [comp_def, value_encodeNat]

lemma mem_subsetSum {as : List ℕ} {s : ℕ} (has : ∀ a ∈ as, 0 < a) (hs : 0 < s) :
    sumWord as s ∈ subsetSum ↔ Solvable as s := by
  constructor
  · rintro ⟨as', s', -, -, e, h⟩
    have := congrArg readSum e
    simp only [readSum_sumWord, Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    exact h
  · exact fun h => ⟨as, s, has, hs, rfl, h⟩

section
variable {α : Type} [Coded α]
lemma Poly.sumWord {as : α → List ℕ} {s : α → ℕ} (has : Poly as) (hs : Poly s) :
    Poly fun a => sumWord (as a) (s a) :=
  Poly.pair hs.digits (Poly.listWord (Poly.map has (f := fun _ n => encodeNat n)
    (Poly.digits (by fun_prop))))
end

/-! ### A set of places is a certificate -/

/-- The sum of the numbers that are marked in `w`. -/
def marked (as : List ℕ) (w : Word) : ℕ :=
  ((places as).map fun p => if w[p.1.length]? == some true then p.2 else 0).sum

lemma marked_eq (as : List ℕ) (w : Word) : marked as w =
    ∑ i ∈ Finset.univ.filter (fun i : Fin as.length => (w[(i : ℕ)]? == some true) = true), as[i] := by
  have : (places as).map (fun p => if w[p.1.length]? == some true then p.2 else 0) =
      List.ofFn fun i : Fin as.length => if w[(i : ℕ)]? == some true then as[i] else 0 :=
    List.ext_getElem (by simp [places]) fun i h₁ h₂ => by simp [places]
  rw [marked, this, List.sum_ofFn, Finset.sum_filter]

theorem subsetSum_inNP : InNP subsetSum := by
  let d (q : Word × Word) : Bool := decide (sumWord (readSum q.1).1 (readSum q.1).2 = q.1) &&
    (((readSum q.1).1.all fun a => !decide (a = 0)) && (!decide ((readSum q.1).2 = 0) &&
      decide (marked (readSum q.1).1 q.2 = (readSum q.1).2)))
  have hr : Poly fun q : Word × Word => readSum q.1 := by
    refine Poly.prodMk ?_ (Poly.value (Poly.cut (by fun_prop)).fst')
    exact Poly.map (l := fun q : Word × Word => readList (cut q.1).2) (by fun_prop)
      (f := fun _ => value) (Poly.value (by fun_prop))
  have hm : Poly fun q : Word × Word => marked (readSum q.1).1 q.2 := by
    refine Poly.sum (Poly.map (Poly.places hr.fst')
      (f := fun q p => if q.2[p.1.length]? == some true then p.2 else 0) ?_)
    exact ((Poly.ofFin (· == some true)).comp (Poly.getBit (by fun_prop) (by fun_prop))).ite
      (by fun_prop) (.const _)
  have hd : Poly d :=
    (Poly.eq (Poly.sumWord hr.fst' hr.snd') (by fun_prop)).and
      ((Poly.all hr.fst' (f := fun _ a => !decide (a = 0))
        (Poly.eq (by fun_prop) (.const 0)).not).and
        ((Poly.eq hr.snd' (.const 0)).not.and (Poly.eq hm hr.snd')))
  refine inNP_iff_poly.mpr ⟨d, hd, X, fun x => ?_⟩
  simp only [d, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, ← Nat.pos_iff_ne_zero]
  constructor
  · classical
    rintro ⟨as, s, has, hs, rfl, I, hI⟩
    have hlen : as.length ≤ (sumWord as s).length := by
      have := length_le_listWord (as.map encodeNat)
      rw [List.length_map] at this
      simp only [sumWord, pair_def, List.length_append]; omega
    refine ⟨List.ofFn fun i => decide (i ∈ I), by simpa using hlen, ?_⟩
    rw [readSum_sumWord]
    refine ⟨rfl, has, hs, ?_⟩
    rw [marked_eq, ← hI]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i; simp
  · rintro ⟨w, -, h₁, h₂, h₃, h₄⟩
    exact ⟨_, _, h₂, h₃, h₁.symm, _, by rw [← h₄, marked_eq]⟩

/-! ### The numbers, as the machine writes them -/

/-- The variables, and one more if there is none. -/
def vars (F : Formula) : List ℕ :=
  let l := nub (F.flatMap fun C => C.map Prod.fst)
  if decide (l = []) then [0] else l

lemma vars_nodup (F : Formula) : (vars F).Nodup := by
  unfold vars; dsimp only; split
  · simp
  · exact (nub_spec _).1

lemma vars_pos (F : Formula) : 0 < (vars F).length := by
  unfold vars; dsimp only; split
  · simp
  · next h => exact List.length_pos_iff.mpr (by simpa using h)

lemma mem_vars {F : Formula} {C : List Lit} {l : Lit} (hC : C ∈ F) (hl : l ∈ C) : l.1 ∈ vars F := by
  have h : l.1 ∈ nub (F.flatMap fun C => C.map Prod.fst) :=
    ((nub_spec _).2 _).mpr (List.mem_flatMap.mpr ⟨C, hC, List.mem_map_of_mem hl⟩)
  unfold vars; dsimp only
  rw [ite_eq_right (by simpa using List.ne_nil_of_mem h)]
  exact h

/-- A decimal place: it belongs to a variable, or to a clause that is given with its place. -/
abbrev Column := Bool × ℕ × Word × List Lit
/-- A number: it belongs to a literal, or to the clause in a given place. -/
abbrev Item := Bool × Lit × Word

def columns (F : Formula) : List Column :=
  ((vars F).map fun v => (true, v, [], [])) ++ (places F).map fun p => (false, 0, p.1, p.2)

def items (F : Formula) : List Item :=
  ((vars F).flatMap fun v => [(true, (v, true), []), (true, (v, false), [])]) ++
    (places F).flatMap fun p => [(false, (0, true), p.1), (false, (0, true), p.1)]

/-- Whether the number has the digit `1` in this place. -/
def isOne (r : Item) (c : Column) : Bool :=
  if c.1 then r.1 && decide (r.2.1.1 = c.2.1)
  else if r.1 then decide (r.2.1 ∈ c.2.2.2) else decide (r.2.2 = c.2.2.1)

/-- The number for an item, and the number `s`. -/
def number (F : Formula) (r : Item) : ℕ :=
  SubsetSumDigits.pack (fun c => if isOne r c then 1 else 0) (columns F)
def target (F : Formula) : ℕ := SubsetSumDigits.pack (fun c : Column => if c.1 then 1 else 3) (columns F)

/-! ### They are the numbers of the argument -/

section
variable (F : Formula)

/-- The literals of a clause, with the variables numbered from `0`. -/
def lits (j : Fin F.length) : Finset (SubsetSumDigits.Lit (vars F).length) :=
  Finset.univ.filter fun l => ((vars F)[l.1], l.2) ∈ F[j]

def columnOf : Col (vars F).length F.length → Column
  | .inl x => (true, (vars F)[x], [], [])
  | .inr j => (false, 0, ones j, F[j])

def itemOf : Row (vars F).length F.length → Item
  | (.inl x, b) => (true, ((vars F)[x], b), [])
  | (.inr j, _) => (false, (0, true), ones j)

lemma places_eq {β : Type} (l : List β) :
    places l = (List.finRange l.length).map fun i : Fin l.length => (ones i, l[i]) :=
  List.ext_getElem (by simp [places]) fun i h₁ h₂ => by simp [places]

lemma list_eq {β : Type} (l : List β) : l = (List.finRange l.length).map fun i => l[i] :=
  List.ext_getElem (by simp) (by simp)

lemma columns_eq : columns F = (cols (vars F).length F.length).map (columnOf F) := by
  rw [columns, cols, places_eq]
  conv_lhs => rw [list_eq (vars F)]
  simp only [List.map_append, List.map_map]
  simp [comp_def, columnOf]

/-- All rows, in the order in which the machine writes them. -/
def rowList (n m : ℕ) : List (Row n m) :=
  ((List.finRange n).flatMap fun x => [(.inl x, true), (.inl x, false)]) ++
    (List.finRange m).flatMap fun j => [(.inr j, true), (.inr j, false)]

lemma items_eq : items F = (rowList (vars F).length F.length).map (itemOf F) := by
  rw [items, rowList, places_eq]
  conv_lhs => rw [list_eq (vars F)]
  simp only [List.map_append, List.flatMap_map, List.map_flatMap]
  simp [itemOf]

lemma rowList_nodup (n m : ℕ) : (rowList n m).Nodup := by
  have h {k : ℕ} (e : Fin k → Col n m) (he : Injective e) :
      ((List.finRange k).flatMap fun x => [(e x, true), (e x, false)]).Nodup := by
    refine List.nodup_flatMap.mpr ⟨by simp, (List.nodup_finRange k).imp fun {x y} hne => ?_⟩
    have := he.ne hne
    simp [onFun, this.symm]
  refine (h _ Sum.inl_injective).append (h _ Sum.inr_injective) ?_
  intro r h₁ h₂
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
  obtain ⟨x, -, rfl | rfl⟩ := h₁ <;> obtain ⟨y, -, e | e⟩ := h₂ <;> simp at e

lemma mem_rowList {n m : ℕ} (r : Row n m) : r ∈ rowList n m := by
  obtain ⟨x | j, b⟩ := r <;> cases b <;> simp [rowList]

lemma pack_map {A B : Type} (d : B → ℕ) (g : A → B) (l : List A) :
    SubsetSumDigits.pack d (l.map g) = SubsetSumDigits.pack (fun a => d (g a)) l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, SubsetSumDigits.pack, ih]

lemma isOne_iff (i : Row (vars F).length F.length) (a : Col (vars F).length F.length) :
    isOne (itemOf F i) (columnOf F a) = true ↔ i ∈ rows (lits F) a := by
  obtain ⟨y | k, b⟩ := i <;> obtain x | j := a
  · have : (vars F)[y] = (vars F)[x] ↔ y = x := by
      rw [Fin.getElem_fin, Fin.getElem_fin, (vars_nodup F).getElem_inj_iff, Fin.ext_iff]
    simp only [isOne, itemOf, columnOf, ite_true, Bool.true_and, decide_eq_true_eq, this]
    cases b <;> simp [rows]
  · refine Iff.trans (b := ((vars F)[y], b) ∈ F[j]) decide_eq_true_iff ?_
    simp [rows, lits]
  · simp [isOne, itemOf, columnOf, rows]
  · simp only [isOne, itemOf, columnOf, Bool.false_eq_true, ite_false, decide_eq_true_eq, ones_eq,
      ← Fin.ext_iff]
    cases b <;> simp [rows]

lemma number_eq (i : Row (vars F).length F.length) : number F (itemOf F i) =
    SubsetSumDigits.pack (digit (rows (lits F)) i) (cols (vars F).length F.length) := by
  rw [number, columns_eq, pack_map]
  congr 1; funext a
  simp only [isOne_iff, digit]

lemma target_eq : target F = SubsetSumDigits.pack goal (cols (vars F).length F.length) := by
  rw [target, columns_eq, pack_map]
  congr 1; funext a
  cases a <;> rfl

/-- Sets of places of a list, and sets of the things that are listed. -/
lemma solvable_map {ι : Type} [DecidableEq ι] {E : List ι} (hE : E.Nodup) (all : ∀ i, i ∈ E)
    (g : ι → ℕ) (s : ℕ) : Solvable (E.map g) s ↔ ∃ S : Finset ι, ∑ i ∈ S, g i = s := by
  have hl : (E.map g).length = E.length := List.length_map _
  let f (i : Fin (E.map g).length) : ι := E[(i : ℕ)]'(hl ▸ i.2)
  have hf : Injective f := fun i j e => Fin.ext ((hE.getElem_inj_iff).mp e)
  have hg (i) : (E.map g)[i] = g (f i) := by simp [f]
  constructor
  · rintro ⟨I, rfl⟩
    exact ⟨I.image f, by rw [Finset.sum_image fun i _ j _ e => hf e]; simp only [hg]⟩
  · rintro ⟨S, rfl⟩
    have hs : Surjective f := fun i =>
      ⟨⟨E.idxOf i, hl ▸ List.idxOf_lt_length_iff.mpr (all i)⟩, by simp [f]⟩
    refine ⟨S.preimage f hf.injOn, ?_⟩
    simp only [hg]
    exact Finset.sum_preimage f S hf.injOn g fun x _ hx => absurd (hs x) (by simpa using hx)

lemma lits_card (hF : ∀ C ∈ F, (nub C).length ≤ 3) (j : Fin F.length) : (lits F j).card ≤ 3 := by
  refine le_trans ?_ (hF F[j] (by simp))
  rw [length_nub]
  refine Finset.card_le_card_of_injOn (fun l => ((vars F)[l.1], l.2)) ?_ ?_
  · intro l hl
    simpa [lits] using hl
  · rintro ⟨x, b⟩ - ⟨y, c⟩ - e
    simp only [Prod.mk.injEq, Fin.getElem_fin, (vars_nodup F).getElem_inj_iff] at e
    exact Prod.ext (Fin.ext e.1) e.2

/-- Step 2. Some of the numbers have the sum `s` if and only if the clauses can be made true. -/
theorem equivalence (hF : ∀ C ∈ F, (nub C).length ≤ 3) :
    Sat F ↔ Solvable ((items F).map (number F)) (target F) := by
  rw [items_eq, List.map_map, solvable_map (rowList_nodup _ _) mem_rowList]
  simp only [comp_apply, number_eq, target_eq]
  rw [reduction (lits F) (lits_card F hF)]
  constructor
  · rintro ⟨τ, h⟩
    refine ⟨fun x => τ (vars F)[x], fun j => ?_⟩
    obtain ⟨l, hl, e⟩ := h F[j] (by simp)
    obtain ⟨x, hx, ex⟩ := List.getElem_of_mem (mem_vars (F := F) (by simp) hl)
    refine ⟨(⟨x, hx⟩, l.2), ?_, ?_⟩
    · simp only [lits, Finset.mem_filter, Finset.mem_univ, true_and, Fin.getElem_fin, ex]
      exact hl
    · simp only [Fin.getElem_fin, ex]; exact e
  · rintro ⟨v, h⟩
    refine ⟨fun a => if ha : a ∈ vars F then v ⟨(vars F).idxOf a, List.idxOf_lt_length_iff.mpr ha⟩
      else true, fun C hC => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hC
    obtain ⟨⟨x, b⟩, hl, e⟩ := h ⟨j, hj⟩
    simp only [lits, Finset.mem_filter, Finset.mem_univ, true_and] at hl
    refine ⟨_, hl, ?_⟩
    simp only [Fin.getElem_fin, List.getElem_mem, dite_true, (vars_nodup F).idxOf_getElem]
    exact e

lemma positive : (∀ a ∈ (items F).map (number F), 0 < a) ∧ 0 < target F := by
  have h := binary (lits F)
  constructor
  · rw [items_eq, List.map_map]
    simp only [List.mem_map, comp_apply, number_eq]
    rintro _ ⟨i, -, rfl⟩
    exact (h.1 i).1
  · rw [target_eq]
    exact h.2.1.mpr (Nat.add_pos_left (vars_pos F) _)
end

/-! ### The machine -/

lemma Poly.vars : Poly vars := by
  have h : Poly fun F : Formula => nub (F.flatMap fun C => C.map Prod.fst) :=
    Poly.nub (Poly.flatMap .id (f := fun _ (C : List Lit) => C.map Prod.fst)
      (Poly.map (l := fun p : Formula × List Lit => p.2) (by fun_prop) (f := fun _ l => l.1)
        (by fun_prop)))
  exact (Poly.eq h (.const [])).ite (.const _) h

lemma poly_columns : Poly columns :=
  (Poly.map Poly.vars (f := fun _ v => ((true, v, [], []) : Column)) (by fun_prop)).listAppend
    (Poly.map (Poly.places .id) (f := fun _ p => ((false, 0, p.1, p.2) : Column)) (by fun_prop))

lemma poly_items : Poly items :=
  (Poly.flatMap Poly.vars (f := fun _ v =>
    ([(true, (v, true), []), (true, (v, false), [])] : List Item)) (by fun_prop)).listAppend
    (Poly.flatMap (Poly.places .id) (f := fun _ p =>
      ([(false, (0, true), p.1), (false, (0, true), p.1)] : List Item)) (by fun_prop))

section
variable {α β : Type} [Coded α] [Coded β]

/-- Numbers are written digit by digit: a digit is added to ten times the number before. -/
lemma Poly.packDigits {l : α → List β} (hl : Poly l) {d : α → β → ℕ}
    (hd : Poly fun p : α × β => d p.1 p.2) (h9 : ∀ a b, d a b < 10) :
    Poly fun a => SubsetSumDigits.pack (d a) (l a) := by
  have ten : Poly fun n : ℕ => 10 * n := by
    have h₂ : Poly fun n : ℕ => n + n := by fun_prop
    have h := (h₂.comp (h₂.comp h₂)).add h₂
    convert h using 2 with n
    omega
  have run (a) (m : List β) : m.reverse.foldl (fun s b => d a b + 10 * s) 0 =
      SubsetSumDigits.pack (d a) m := by
    rw [List.foldl_reverse]
    induction m with
    | nil => rfl
    | cons b m ih => rw [List.foldr_cons, ih, SubsetSumDigits.pack]
  have hr := Poly.listReverse hl
  obtain ⟨q, hq⟩ := hr.size
  have h := Poly.foldl hr (init := fun _ => 0) (.const _) (step := fun a s b => d a b + 10 * s)
    ((hd.comp (f := fun p : (α × ℕ) × β => (p.1.1, p.2)) (by fun_prop)).add
      (ten.comp (by fun_prop)))
    ⟨4 * q, fun a pre hp => by
      have h₁ := growth (step := fun s b => d a b + 10 * s) (init := 0) Nat.size 4 (fun s b => by
        rw [Nat.size_le, pow_add]
        have := Nat.lt_size_self s
        have := h9 a b
        omega) pre
      have h₂ := (hp.length_le.trans (length_le_sz _)).trans (hq a)
      rw [sz_nat]
      simp only [Nat.size_zero, zero_add, eval_mul, eval_ofNat] at *
      omega⟩
  simpa only [run] using h
end

/-- The instance of SUBSET-SUM for a formula. -/
def reductionWord (F : Formula) : Word := sumWord ((items F).map (number F)) (target F)

lemma poly_reductionWord : Poly reductionWord := by
  have hone : Poly fun p : (Formula × Item) × Column => isOne p.1.2 p.2 := by
    unfold isOne
    exact Poly.ite (by fun_prop) (by fun_prop) (Poly.ite (by fun_prop)
      (Poly.mem (by fun_prop) (by fun_prop)) (by fun_prop))
  refine Poly.sumWord (Poly.map poly_items (f := number) ?_) ?_
  · exact Poly.packDigits (α := Formula × Item) (l := fun p => columns p.1)
      (poly_columns.comp (by fun_prop)) (d := fun p c => if isOne p.2 c then 1 else 0)
      (hone.ite (.const _) (.const _)) (by intro a b; split <;> decide)
  · exact Poly.packDigits poly_columns (d := fun _ c => if c.1 then 1 else 3)
      (Poly.ite (by fun_prop) (.const _) (.const _)) (by intro a b; split <;> decide)

/-- SUBSET-SUM is NP-complete. -/
theorem subsetSum_complete : NPComplete subsetSum := by
  refine NpFacts.complete_of_reducible ThreeSat.threeSat_complete subsetSum_inNP
    (reduce poly_reductionWord (no := sumWord [] 1) ?_ fun F hF => ?_)
  · rw [mem_subsetSum (by simp) one_pos]
    rintro ⟨I, h⟩
    have : I = ∅ := Finset.eq_empty_of_forall_notMem fun i => i.elim0
    simp [this] at h
  · rw [equivalence F fun C hC => (hF C hC).2]
    exact (mem_subsetSum (positive F).1 (positive F).2).symm

/-! ### The table method is not polynomial in the length of the input -/

/-- No polynomial in the length of the input is a bound for `r s`. -/
theorem not_polynomial : ¬ ∃ p : Polynomial ℕ, ∀ (as : List ℕ) (s : ℕ), (∀ a ∈ as, 0 < a) → 0 < s →
    as.length * s ≤ p.eval (sumWord as s).length := by
  rintro ⟨p, h⟩
  obtain ⟨C, k, hC⟩ := poly_le_pow p
  -- the single number `1`, and `s = 2 ^ d` with its `d + 1` digits
  let c := (listWord [encodeNat 1]).length + 4
  have key (d : ℕ) (hd : 1 ≤ d) : 2 ^ d ≤ C * (2 + c) ^ k * d ^ k := by
    have h₁ := (h [1] (2 ^ d) (by simp) (by positivity)).trans (hC _)
    have h₂ : (sumWord [1] (2 ^ d)).length + 1 = 2 * d + c := by
      simp only [sumWord, pair_def, List.length_append, length_delim, length_encodeNat,
        Nat.size_pow, List.map_cons, List.map_nil, c]
      omega
    rw [h₂] at h₁
    simp only [List.length_singleton, one_mul] at h₁
    refine h₁.trans ?_
    rw [mul_assoc, ← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _)
  have lim := tendsto_pow_const_div_const_pow_of_one_lt k (r := (2 : ℝ)) (by norm_num)
  have small := (lim.const_mul ((C * (2 + c) ^ k : ℕ) : ℝ)).eventually_lt_const
    (show ((C * (2 + c) ^ k : ℕ) : ℝ) * 0 < 1 by simp)
  obtain ⟨d, h₁, h₂⟩ := (small.and (Filter.eventually_ge_atTop 1)).exists
  rw [← mul_div_assoc, div_lt_one (by positivity)] at h₁
  have h₃ := key d h₂
  have : ((2 ^ d : ℕ) : ℝ) ≤ ((C * (2 + c) ^ k * d ^ k : ℕ) : ℝ) := by exact_mod_cast h₃
  push_cast at this h₁
  linarith

/-- The second claim. The table method decides whether some of the numbers have the sum `s` with at
most `12 r s` additions and comparisons. -/
theorem table_method (as : List ℕ) (s : ℕ) (hs : 0 < s) :
    ((decideSum as s).result = true ↔ Solvable as s) ∧ (decideSum as s).cost ≤ 12 * as.length * s :=
  ⟨decideSum_result as s, (decideSum_cost as hs).2⟩

/-- logic.complexity.subset-sum.proof. SUBSET-SUM is NP-complete. It can be decided with `C r s`
additions and comparisons. For no `C > 0` is this bounded by a polynomial in the length of the
input, and the same holds for the number of operations that are made; the number `s` lies between
`2 ^ (l - 1)` and `2 ^ l`, where `l` is the number of its digits. -/
theorem subset_sum : NPComplete subsetSum ∧
    (∃ C : ℕ, ∀ (as : List ℕ) (s : ℕ), (∀ a ∈ as, 0 < a) → 0 < s →
      ((decideSum as s).result = true ↔ Solvable as s) ∧
        (decideSum as s).cost ≤ C * as.length * s) ∧
    (∀ C > 0, ¬ ∃ p : Polynomial ℕ, ∀ (as : List ℕ) (s : ℕ), (∀ a ∈ as, 0 < a) → 0 < s →
      C * as.length * s ≤ p.eval (sumWord as s).length) ∧
    (¬ ∃ p : Polynomial ℕ, ∀ (as : List ℕ) (s : ℕ), (∀ a ∈ as, 0 < a) → 0 < s →
      (decideSum as s).cost ≤ p.eval (sumWord as s).length) ∧
    ∀ s > 0, 2 ^ ((encodeNat s).length - 1) ≤ s ∧ s < 2 ^ (encodeNat s).length := by
  refine ⟨subsetSum_complete, ⟨12, fun as s _ hs => table_method as s hs⟩, ?_, ?_, ?_⟩
  · rintro C hC ⟨p, h⟩
    refine not_polynomial ⟨p, fun as s has hs => le_trans ?_ (h as s has hs)⟩
    rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ hC
  · rintro ⟨p, h⟩
    exact not_polynomial ⟨p, fun as s has hs => (decideSum_cost as hs).1.trans (h as s has hs)⟩
  · intro s hs
    rw [length_encodeNat]
    have := Nat.size_pos.mpr hs
    exact ⟨Nat.lt_size.mp (by omega), Nat.lt_size_self s⟩

end Arche.Lessons.Complexity.SubsetSum
