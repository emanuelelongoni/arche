import Arche.Lessons.Complexity.CookLevinTable

/-!
# The clauses for the table

Step 2 of `logic.complexity.cook-levin.proof`. The variable `var i j a` says that the entry in the row
`i` and the column `j` is `a`. The clauses are of four kinds: each place has exactly one entry; row
`0` is a beginning with `x`, the mark and a short word; each entry belongs to the three entries over
it; the last row contains the accepting state. They can be made true exactly if there is a table with
these properties (`satisfiable_iff_table`), and they are written down in polynomial time
(`poly_formula`). Rows and columns are counted by words of ones.
-/

namespace Arche.Lessons.Complexity.CookLevinFormula

open Function CookLevinMachine CookLevinTable Polynomial
open Loops (Word)

/-! ### Words of ones, and lists of them -/

variable {α β γ : Type} [Coded α] [Coded β] [Coded γ]

/-- The word of `n` ones. -/
abbrev ones (n : ℕ) : Word := List.replicate n true

/-- The words of ones that are shorter than `w`. -/
def units (w : Word) : List Word := (List.range w.length).map ones

lemma mem_units {w u : Word} : u ∈ units w ↔ ∃ j < w.length, u = ones j := by
  simp [units, eq_comm]

lemma Poly.dropWord {f g : α → Word} (hf : Poly f) (hg : Poly g) :
    Poly fun a => (f a).drop (g a).length := by
  obtain ⟨q, hq⟩ := hf.size
  have run (w : Word) (i : ℕ) : List.tail^[i] w = w.drop i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [iterate_succ_apply', ih, List.tail_drop]
  have h := Poly.iterate hf (F := List.tail) (Poly.tail .id) hg ⟨q, fun a i _ => by
    rw [run, sz_word]
    have := hq a
    rw [sz_word] at this
    rw [List.length_drop]; omega⟩
  simpa only [run] using h

lemma Poly.units {f : α → Word} (hf : Poly f) : Poly fun a => units (f a) := by
  refine Poly.comp (g := CookLevinFormula.units) ?_ hf
  let step (_ : Word) (s : Word × List Word) (_ : Bool) : Word × List Word :=
    (true :: s.1, s.1 :: s.2)
  have run (w pre : Word) : pre.foldl (step w) ([], []) =
      (ones pre.length, (CookLevinFormula.units pre).reverse) := by
    induction pre using List.reverseRecOn with
    | nil => rfl
    | append_singleton pre b ih =>
      rw [List.foldl_append, ih]
      simp [step, CookLevinFormula.units, List.range_succ, List.replicate_succ]
  have size (pre : Word) : sz (CookLevinFormula.units pre).reverse ≤
      (2 * pre.length + 2) * pre.length := by
    rw [sz_perm (List.reverse_perm _)]
    have (n : ℕ) : sz ((List.range n).map ones) ≤ (2 * n + 2) * n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.map_append, sz_append, List.map_singleton, sz_cons, sz_nil]
        have : Fintype.card (Slot Word) = 1 := rfl
        simp only [this, sz_word, List.length_replicate]
        nlinarith
    exact this _
  have h := Poly.foldWord (α := Word) (x := fun w => w) .id
    (init := fun _ => (([], []) : Word × List Word)) (.const _) (step := step)
    (Poly.prodMk (by fun_prop) (Poly.listCons (by fun_prop) (by fun_prop)))
    ⟨X + (2 * X + 2) * X, fun w pre hp => by
      have h₁ := hp.length_le
      have h₂ := size pre
      have h₃ : (2 * pre.length + 2) * pre.length ≤ (2 * w.length + 2) * w.length := by gcongr
      simp only [run, sz_prod, sz_word, eval_add, eval_mul, eval_X, eval_ofNat,
        List.length_replicate]
      omega⟩
  have h' := Poly.listReverse h.snd'
  convert h' using 2 with w
  rw [run w w, List.reverse_reverse]

lemma Poly.flatConst {ι : Type} (l : List ι) {f : ι → α → List γ} (hf : ∀ i, Poly (f i)) :
    Poly fun a => l.flatMap fun i => f i a := by
  induction l with
  | nil => exact .const _
  | cons i l ih => simp only [List.flatMap_cons]; exact (hf i).listAppend ih

/-! ### The variables -/

/-- The number of a variable. -/
def var (i j : Word) (a : ℕ) : ℕ := value (i ++ false :: (j ++ false :: (ones a ++ [true])))

lemma value_inj {v w : Word} (hv : v.getLast? = some true) (hw : w.getLast? = some true)
    (h : value v = value w) : v = w := by
  simp only [value, hv, hw, ite_true] at h
  rw [← TauCeti.Computability.encodeNat_decodeNat_of_getLast? hv, h,
    TauCeti.Computability.encodeNat_decodeNat_of_getLast? hw]

lemma ones_inj {i j : ℕ} {v w : Word} (h : ones i ++ false :: v = ones j ++ false :: w) :
    i = j ∧ v = w := by
  induction i generalizing j with
  | zero => cases j with
    | zero => simpa using h
    | succ j => simp [ones, List.replicate_succ] at h
  | succ i ih => cases j with
    | zero => simp [ones, List.replicate_succ] at h
    | succ j =>
      have := ih (j := j) (by simpa [ones, List.replicate_succ] using h)
      exact ⟨by omega, this.2⟩

lemma var_inj {i j a i' j' a' : ℕ} (h : var (ones i) (ones j) a = var (ones i') (ones j') a') :
    i = i' ∧ j = j' ∧ a = a' := by
  have l (i j : Word) (a : ℕ) : (i ++ false :: (j ++ false :: (ones a ++ [true]))).getLast? =
      some true := by simp [List.getLast?_append, List.getLast?_cons]
  obtain ⟨h₁, h⟩ := ones_inj (value_inj (l _ _ _) (l _ _ _) h)
  obtain ⟨h₂, h⟩ := ones_inj h
  have := congrArg List.length h
  simp at this
  exact ⟨h₁, h₂, this⟩

lemma Poly.var {i j : α → Word} (hi : Poly i) (hj : Poly j) (a : ℕ) :
    Poly fun p => var (i p) (j p) a := by
  unfold CookLevinFormula.var
  exact Poly.value (by fun_prop)

/-! ### The clauses -/

variable (M : Mono)

instance : Finite M.Γ := M.finΓ
instance : Finite M.Q := M.finQ
noncomputable instance : Fintype (Entry M) := Fintype.ofFinite _

/-- All entries. -/
noncomputable def all : List (Entry M) := (Finset.univ : Finset (Entry M)).toList

variable {M}

lemma mem_all (a : Entry M) : a ∈ all M := by simp [all]

/-- The number of an entry. -/
noncomputable def num (a : Entry M) : ℕ := Fintype.equivFin (Entry M) a

lemma num_inj {a b : Entry M} (h : num a = num b) : a = b :=
  (Fintype.equivFin (Entry M)).injective (Fin.ext h)

/-- "The entry at this place is `a`", or its negation. -/
noncomputable def lit (i j : Word) (a : Entry M) (b : Bool) : Lit := (var i j (num a), b)

open Classical in
variable (M) in
/-- The place has exactly one entry. -/
noncomputable def placeClauses (i j : Word) : Formula :=
  (all M).map (fun a => lit i j a true) :: (all M).flatMap fun a => (all M).flatMap fun b =>
    if a = b then [] else [[lit i j a false, lit i j b false]]

/-- The part of the word of ones `j` beyond the column `N`. -/
def cell (K j : Word) : Word := j.drop K.length

open Classical in
/-- May the entry `a` stand in row `0` in the column `j`? The word `K` has the length `N`, and `m`
is given by a word of ones. -/
noncomputable def okay (x m K j : Word) (a : Entry M) : Bool :=
  if decide (K.length ≤ j.length) then
    (if decide ((cell K j).length ≤ x.length) then
      (if decide ((cell K j).length ≤ 0) then
        decide (a = (M.sym (x.drop (cell K j).length).head?, some M.start))
        else decide (a = (M.sym (x.drop (cell K j).length).head?, none)))
      else (decide (a = void M) || (decide ((cell K j).length ≤ (x ++ m).length) &&
        decide (∃ b, a = (M.sym (some b), none)))))
  else decide (a = void M)

/-- Is the column `j` one for the certificate? -/
def free (x m K j : Word) : Bool :=
  decide (K.length ≤ j.length) && (!decide ((cell K j).length ≤ x.length) &&
    decide ((cell K j).length ≤ (x ++ m).length))

open Classical in
variable (M) in
/-- The conditions for row `0` at the column `j`. -/
noncomputable def firstClauses (x m K j : Word) : Formula :=
  ((all M).flatMap fun a => if okay x m K j a then [] else [[lit [] j a false]]) ++
    if free x m K j then (all M).flatMap fun b =>
      if b = void M then [] else [[lit [] j (void M) false, lit [] (true :: j) b false]]
    else []

open Classical in
/-- The clause that says: if the three entries over the place are `a`, `b`, `c`, then the entry is
`window a b c`. Places outside the table are empty. `W` has the length `2 N + 1`. -/
noncomputable def windowClause (W i j : Word) (a b c : Entry M) : Formula :=
  if (decide (j.length ≤ 0) && decide (a ≠ void M)) ||
      (decide (W.length ≤ (true :: j).length) && decide (c ≠ void M)) then []
  else [(if decide (j.length ≤ 0) then [] else [lit i j.tail a false]) ++
    (lit i j b false :: ((if decide (W.length ≤ (true :: j).length) then [] else
      [lit i (true :: j) c false]) ++ [lit (true :: i) j (window a b c) true]))]

variable (M) in
/-- The conditions for the entry under the row `i` in the column `j`. -/
noncomputable def stepClauses (W i j : Word) : Formula :=
  (all M).flatMap fun a => (all M).flatMap fun b => (all M).flatMap fun c => windowClause W i j a b c

open Classical in
variable (M) in
/-- The clause for the last row. -/
noncomputable def lastClause (K W : Word) : List Lit :=
  (units W).flatMap fun j => ((all M).filter fun a => decide (Accepts a)).map fun a => lit K j a true

variable (M) in
/-- All clauses. `K` and `W` have the lengths `N` and `2 N + 1`. -/
noncomputable def formula (x m K W : Word) : Formula :=
  ((units (true :: K)).flatMap fun i => (units W).flatMap fun j => placeClauses M i j) ++
  (((units W).flatMap fun j => firstClauses M x m K j) ++
  (((units K).flatMap fun i => (units W).flatMap fun j => stepClauses M W i j) ++
  [lastClause M K W]))

/-! ### Polynomial time -/

lemma Poly.lit {i j : α → Word} (hi : Poly i) (hj : Poly j) (a : Entry M) (b : Bool) :
    Poly fun p => lit (i p) (j p) a b := (Poly.var hi hj _).prodMk (.const _)

lemma Poly.one {f : α → β} (hf : Poly f) : Poly fun a => [f a] := hf.listCons (.const _)

lemma poly_place {i j : α → Word} (hi : Poly i) (hj : Poly j) :
    Poly fun p => placeClauses M (i p) (j p) := by
  classical
  refine Poly.listCons ?_ (Poly.flatConst _ fun a => Poly.flatConst _ fun b => ?_)
  · have := Poly.flatConst (all M) (f := fun a p => [lit (i p) (j p) a true])
      fun a => Poly.one (Poly.lit hi hj a true)
    simpa only [← List.map_eq_flatMap] using this
  · by_cases h : a = b
    · simp only [h, ite_true]; exact .const _
    · simp only [h, ite_false]
      exact Poly.one ((Poly.lit hi hj _ _).listCons (Poly.one (Poly.lit hi hj _ _)))

lemma poly_okay {x m K j : α → Word} (hx : Poly x) (hm : Poly m) (hK : Poly K) (hj : Poly j)
    (a : Entry M) : Poly fun p => okay (x p) (m p) (K p) (j p) a := by
  classical
  have hc : Poly fun p => cell (K p) (j p) := Poly.dropWord hj hK
  have hh : Poly fun p => ((x p).drop (cell (K p) (j p)).length).head? :=
    Poly.head? (Poly.dropWord hx hc)
  have h0 : Poly fun p => decide ((cell (K p) (j p)).length ≤ ([] : Word).length) :=
    Poly.lengthLE (.const []) hc
  refine Poly.ite (Poly.lengthLE hj hK) (Poly.ite (Poly.lengthLE hx hc) (Poly.ite h0
    ((Poly.ofFin fun o => decide (a = (M.sym o, some M.start))).comp hh)
    ((Poly.ofFin fun o => decide (a = (M.sym o, none))).comp hh))
    (Poly.or (.const _) (Poly.and (Poly.lengthLE (hx.append hm) hc) (.const _)))) (.const _)

lemma poly_free {x m K j : α → Word} (hx : Poly x) (hm : Poly m) (hK : Poly K) (hj : Poly j) :
    Poly fun p => free (x p) (m p) (K p) (j p) := by
  have hc : Poly fun p => cell (K p) (j p) := Poly.dropWord hj hK
  exact Poly.and (Poly.lengthLE hj hK) (Poly.and (Poly.not (Poly.lengthLE hx hc))
    (Poly.lengthLE (hx.append hm) hc))

lemma poly_first {x m K j : α → Word} (hx : Poly x) (hm : Poly m) (hK : Poly K) (hj : Poly j) :
    Poly fun p => firstClauses M (x p) (m p) (K p) (j p) := by
  classical
  have hj' : Poly fun p => true :: j p := by fun_prop
  refine Poly.listAppend (Poly.flatConst _ fun a => Poly.ite (poly_okay hx hm hK hj a) (.const _)
    (Poly.one (Poly.one (Poly.lit (.const _) hj _ _)))) (Poly.ite (poly_free hx hm hK hj)
    (Poly.flatConst _ fun b => ?_) (.const _))
  by_cases h : b = void M
  · simp only [h, ite_true]; exact .const _
  · simp only [h, ite_false]
    exact Poly.one ((Poly.lit (.const _) hj _ _).listCons (Poly.one (Poly.lit (.const _) hj' _ _)))

lemma poly_step {W i j : α → Word} (hW : Poly W) (hi : Poly i) (hj : Poly j) :
    Poly fun p => stepClauses M (W p) (i p) (j p) := by
  classical
  have hj' : Poly fun p => true :: j p := by fun_prop
  have hi' : Poly fun p => true :: i p := by fun_prop
  have h0 : Poly fun p => decide ((j p).length ≤ ([] : Word).length) := Poly.lengthLE (.const []) hj
  have h1 := Poly.lengthLE hj' hW
  refine Poly.flatConst _ fun a => Poly.flatConst _ fun b => Poly.flatConst _ fun c => ?_
  exact Poly.ite (Poly.or (Poly.and h0 (.const _)) (Poly.and h1 (.const _))) (.const _)
    (Poly.one (Poly.listAppend (Poly.ite h0 (.const _) (Poly.one (Poly.lit hi hj.tail _ _)))
      ((Poly.lit hi hj _ _).listCons (Poly.listAppend (Poly.ite h1 (.const _)
        (Poly.one (Poly.lit hi hj' _ _))) (Poly.one (Poly.lit hi' hj _ _))))))

/-- **The clauses are written down in polynomial time.** -/
theorem poly_formula {x m K W : α → Word} (hx : Poly x) (hm : Poly m) (hK : Poly K) (hW : Poly W) :
    Poly fun p => formula M (x p) (m p) (K p) (W p) := by
  classical
  have f₁ {f : α → Word} (hf : Poly f) : Poly fun p : α × Word => f p.1 := hf.comp .fst
  have f₂ {f : α → Word} (hf : Poly f) : Poly fun p : (α × Word) × Word => f p.1.1 :=
    hf.comp (f := fun p : (α × Word) × Word => p.1.1) (by fun_prop)
  refine Poly.listAppend (Poly.flatMap (Poly.units (by fun_prop))
      (f := fun p i => (units (W p)).flatMap fun j => placeClauses M i j)
      (Poly.flatMap (Poly.units (f₁ hW)) (f := fun p j => placeClauses M p.2 j)
        (poly_place (by fun_prop) (by fun_prop))))
    (Poly.listAppend (Poly.flatMap (Poly.units hW) (f := fun p j => firstClauses M (x p) (m p) (K p) j)
        (poly_first (f₁ hx) (f₁ hm) (f₁ hK) .snd))
    (Poly.listAppend (Poly.flatMap (Poly.units hK)
      (f := fun p i => (units (W p)).flatMap fun j => stepClauses M (W p) i j)
      (Poly.flatMap (Poly.units (f₁ hW)) (f := fun p j => stepClauses M (W p.1) p.2 j)
        (poly_step (f₂ hW) (by fun_prop) (by fun_prop)))) (Poly.one ?_)))
  refine Poly.flatMap (Poly.units hW) (f := fun p j =>
    ((all M).filter fun a => decide (Accepts a)).map fun a => lit (K p) j a true) ?_
  have := Poly.flatConst ((all M).filter fun a => decide (Accepts a))
    (f := fun a (p : α × Word) => [lit (K p.1) p.2 a true])
    fun a => Poly.one (Poly.lit (f₁ hK) .snd a true)
  simpa only [← List.map_eq_flatMap] using this

end Arche.Lessons.Complexity.CookLevinFormula
