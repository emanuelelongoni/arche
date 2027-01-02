import Arche.Lessons.Next.N8Self.Church
import Arche.Lessons.First.W1Sentences.Symmetry

/-!
# Truth in a finite structure can be computed

Step 2 of `x.logic.self.has-a-model.solution`, for the language of `logic.self.church` with the
numbering of its sentences from `Church.lean`, and the sentence of Step 3 in the language with one
relation symbol only. The main theorem is in `HasAModel.lean`.
-/

namespace Arche.Lessons.Next.N8Self.FiniteModels

open Arche.Lessons.First.W1Sentences Syntax
open Arche.Lessons.Next.N8Truth.Lists
open Church Primrec

/-- `φ` is true in some structure. -/
def Possible {L : Syntax.Language.{0, 0}} (φ : Formula L) : Prop :=
  ∃ (M : Type) (_ : Nonempty M) (S : Str L M), True' S φ

/-- `φ` is true in some structure with finitely many elements. -/
def FinPossible {L : Syntax.Language.{0, 0}} (φ : Formula L) : Prop :=
  ∃ (M : Type) (_ : Nonempty M) (_ : Finite M) (S : Str L M), True' S φ

/-- A program can list the set `P`: in the step `n` it writes down one element or nothing, and it writes
down exactly the elements of `P`. -/
def CanList {α : Type} [Primcodable α] (P : α → Prop) : Prop :=
  ∃ f : ℕ → Option α, Computable f ∧ ∀ a, P a ↔ ∃ n, f n = some a

/-- Go through all pairs `(a, b)` and write down `a` if `(a, b)` passes a test. -/
theorem canList_of_test {α β : Type} [Primcodable α] [Primcodable β] {R : α × β → Prop}
    (hR : PrimrecPred R) {P : α → Prop} (h : ∀ a, P a ↔ ∃ b, R (a, b)) : CanList P := by
  obtain ⟨_, hR⟩ := hR
  refine ⟨fun n => (Encodable.decode (α := α × β) n).bind fun p => if R p then some p.1 else none,
    (Primrec.option_bind Primrec.decode (Primrec.ite (PrimrecPred.comp ⟨_, hR⟩ Primrec.snd)
      (option_some.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const none)).to₂).to_comp,
    fun a => (h a).trans ⟨?_, ?_⟩⟩
  · rintro ⟨b, hb⟩
    exact ⟨Encodable.encode (a, b), by simp [hb]⟩
  · rintro ⟨n, hn⟩
    obtain ⟨⟨a', b⟩, -, h2⟩ := Option.bind_eq_some_iff.mp hn
    split_ifs at h2 with h3
    cases h2
    exact ⟨b, h3⟩

/-! ### Tables -/

variable {m : ℕ}

/-- The tables `(k, c, F, R)` of a structure with the elements `0, …, k`: the constant, the values of
the functions one behind the other, and the relation as a list of zeros and ones. -/
abbrev Tables := ℕ × ℕ × List ℕ × List ℕ

/-- The structure with the given tables. Missing entries count as `0`, and numbers that are too
large are reduced. -/
def str (D : Tables) : Str (lang m) (Fin (D.1 + 1)) where
  fn {_} g x := match g, x with
    | .c, _ => Fin.ofNat _ D.2.1
    | .f i, x => Fin.ofNat _ (D.2.2.1.getD (i * (D.1 + 1) + x 0) 0)
  rel {_} r := match r with
    | .E => {x | D.2.2.2.getD (x 0 * (D.1 + 1) + x 1) 0 = 1}

/-- Every finite structure is isomorphic to one of these. -/
theorem exists_tables {M : Type} [Nonempty M] [Finite M] (S : Str (lang m) M) :
    ∃ (D : Tables) (e : M → Fin (D.1 + 1)), Symmetry.IsIso S (str D) e := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin M
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero ?_
    rintro rfl
    exact (e (Classical.arbitrary M)).elim0
  let F : List ℕ := (List.range (m * (k + 1))).map fun j =>
    if h : j / (k + 1) < m then (e (fn S ⟨j / (k + 1), h⟩ (e.symm (Fin.ofNat _ j)))).val else 0
  let R : List ℕ := (List.range ((k + 1) * (k + 1))).map fun j =>
    if Rl S (e.symm (Fin.ofNat _ (j / (k + 1)))) (e.symm (Fin.ofNat _ j)) then 1 else 0
  have dv : ∀ (i : ℕ) (a : Fin (k + 1)), (i * (k + 1) + a) / (k + 1) = i := by
    intro i a
    rw [add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos k), Nat.div_eq_of_lt a.isLt, zero_add]
  have md : ∀ (i : ℕ) (a : Fin (k + 1)), Fin.ofNat (k + 1) (i * (k + 1) + a) = a := by
    intro i a
    apply Fin.ext
    simp [Fin.ofNat, Nat.mod_eq_of_lt a.isLt]
  have lt : ∀ (i l : ℕ) (a : Fin (k + 1)), i < l → i * (k + 1) + a < l * (k + 1) := by
    intro i l a h
    calc _ < i * (k + 1) + (k + 1) := by omega
      _ = (i + 1) * (k + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h
  refine ⟨(k, (e (S.fn Fn.c Fin.elim0)).val, F, R), e, e.bijective, ?_, ?_⟩
  · intro l g x
    cases g with
    | c =>
      have : x = Fin.elim0 := Subsingleton.elim _ _
      subst this
      apply Fin.ext
      simp [str, Fin.ofNat, Nat.mod_eq_of_lt (e _).isLt]
    | f i =>
      have hx : x = fun _ => x 0 := funext fun j => by rw [Subsingleton.elim j 0]
      change e (S.fn (Fn.f i) x) = Fin.ofNat (k + 1) (F.getD (i * (k + 1) + e (x 0)) 0)
      have h : F.getD (i * (k + 1) + e (x 0)) 0 = (e (fn S i (x 0))).val := by
        have l1 := lt i m (e (x 0)) i.isLt
        rw [List.getD_eq_getElem _ _ (by simpa [F] using l1)]
        simp only [F, List.getElem_map, List.getElem_range, dv, md, i.isLt, dite_true,
          Equiv.symm_apply_apply]
      rw [h]
      apply Fin.ext
      rw [hx]
      simp [Fin.ofNat, fn, Nat.mod_eq_of_lt (e _).isLt]
  · intro l r x
    cases r
    have hx : x = ![x 0, x 1] := by funext j; fin_cases j <;> rfl
    change _ ↔ R.getD (e (x 0) * (k + 1) + e (x 1)) 0 = 1
    have h : R.getD (e (x 0) * (k + 1) + e (x 1)) 0 = if Rl S (x 0) (x 1) then 1 else 0 := by
      have l1 := lt (e (x 0)) (k + 1) (e (x 1)) (e (x 0)).isLt
      rw [List.getD_eq_getElem _ _ (by simpa [R] using l1)]
      simp only [R, List.getElem_map, List.getElem_range, dv, md, Fin.ofNat_val_eq_self,
        Equiv.symm_apply_apply]
    rw [h]
    conv_lhs => rw [hx]
    change Rl S (x 0) (x 1) ↔ _
    split_ifs with c <;> simp [c]

/-! ### Assignments are numbers

If all variables are less than `N`, an assignment in `{0, …, n-1}` is a number less than `n ^ N` with
the digits `a(0), …, a(N-1)` in base `n`. -/

section codes
variable {n N : ℕ}

def code (g : Fin N → Fin n) : ℕ := (finFunctionFinEquiv g).val

theorem code_lt (g : Fin N → Fin n) : code g < n ^ N := (finFunctionFinEquiv g).isLt

theorem digit (g : Fin N → Fin n) (x : Fin N) : code g / n ^ x.val % n = (g x).val := by
  have h := congrFun (finFunctionFinEquiv.symm_apply_apply g) x
  rw [← h]; rfl

/-- Change the digit number `x` to `v`. -/
def upd (n c x v : ℕ) : ℕ := c + v * n ^ x - c / n ^ x % n * n ^ x

theorem code_update (g : Fin N → Fin n) (x : Fin N) (v : Fin n) :
    code (Function.update g x v) = upd n (code g) x v := by
  classical
  have h (g : Fin N → Fin n) : code g = (g x).val * n ^ x.val +
      ∑ i ∈ Finset.univ.erase x, (g i).val * n ^ i.val :=
    (finFunctionFinEquiv_apply g).trans (Finset.add_sum_erase _ _ (Finset.mem_univ x)).symm
  have e : ∑ i ∈ Finset.univ.erase x, (Function.update g x v i).val * n ^ i.val =
      ∑ i ∈ Finset.univ.erase x, (g i).val * n ^ i.val :=
    Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [upd, digit, h (Function.update g x v), e, h g, Function.update_self]
  omega

/-- The assignment, with the value `0` for the variables that do not occur. -/
def asg {k : ℕ} (g : Fin N → Fin (k + 1)) (x : ℕ) : Fin (k + 1) :=
  if h : x < N then g ⟨x, h⟩ else 0

theorem asg_update {k : ℕ} (g : Fin N → Fin (k + 1)) (x : Fin N) (v : Fin (k + 1)) :
    asg (Function.update g x v) = Function.update (asg g) x.val v := by
  funext y
  by_cases h : y = x.val
  · subst h; simp [asg]
  · rw [Function.update_of_ne h]
    unfold asg
    split_ifs with hy
    · rw [Function.update_of_ne fun e => h (congrArg Fin.val e)]
    · rfl
end codes

/-! ### The table of a formula -/

/-- A number that is larger than all variables. -/
def bound (t : Tok) (l : List ℕ) : ℕ := t.2 + 1 + (l.getD 0 0 + l.getD 1 0)

/-- The value of a term, or the truth value `0` or `1` of a formula, for the assignment number `c`,
from the tables `u`, `v` of its parts (the last part first). -/
def entry (D : Tables) (t : Tok) (u v : List ℕ) (c : ℕ) : ℕ :=
  if t.1 = 0 then c / (D.1 + 1) ^ t.2 % (D.1 + 1) else
  if t.1 = 1 then D.2.1 % (D.1 + 1) else
  if t.1 = 2 then D.2.2.1.getD (t.2 * (D.1 + 1) + u.getD c 0) 0 % (D.1 + 1) else
  if t.1 = 3 then D.2.2.2.getD (v.getD c 0 * (D.1 + 1) + u.getD c 0) 0 else
  if t.1 = 4 then (if v.getD c 0 = u.getD c 0 then 1 else 0) else
  if t.1 = 5 then 0 else
  if t.1 = 6 then (if v.getD c 0 = 1 ∧ u.getD c 0 = 1 then 1 else 0) else
  if t.1 = 7 then (if v.getD c 0 = 1 ∨ u.getD c 0 = 1 then 1 else 0) else
  if t.1 = 8 then (if ¬ v.getD c 0 = 1 ∨ u.getD c 0 = 1 then 1 else 0) else
  if t.1 = 9 then (if ∀ w < D.1 + 1, u.getD (upd (D.1 + 1) c t.2 w) 0 = 1 then 1 else 0) else
  if ∃ w < D.1 + 1, u.getD (upd (D.1 + 1) c t.2 w) 0 = 1 then 1 else 0

/-- The table of a term or formula: its values for all assignments of the variables less than `N`. -/
def table (p : Tables × ℕ) (t : Tok) (l : List (List ℕ)) : List ℕ :=
  (List.range ((p.1.1 + 1) ^ p.2)).map (entry p.1 t (l.getD 0 []) (l.getD 1 []))

theorem table_getD (D : Tables) (N : ℕ) (t : Tok) (l : List (List ℕ))
    (g : Fin N → Fin (D.1 + 1)) : (table (D, N) t l).getD (code g) 0 =
      entry D t (l.getD 0 []) (l.getD 1 []) (code g) := by
  rw [List.getD_eq_getElem _ _ (by simpa [table] using code_lt g)]
  simp [table]

theorem term_table (D : Tables) (N : ℕ) (t : Tm m) : foldT bound t ≤ N →
    ∀ g : Fin N → Fin (D.1 + 1),
      (foldT (table (D, N)) t).getD (code g) 0 = (t.value (str D) (asg g)).val := by
  induction t using term_ind with
  | var x =>
    intro h g
    have hx : x < N := by simp only [foldT, bound] at h; omega
    rw [foldT, table_getD]
    change code g / (D.1 + 1) ^ x % (D.1 + 1) = (asg g x).val
    rw [asg, dite_eq_left hx, ← digit]
  | c =>
    intro h g
    rw [cst, foldT, table_getD]
    rfl
  | f i t ih =>
    intro h g
    have h' : foldT bound t ≤ N := by
      change bound (2, i.val) [foldT bound t] ≤ N at h
      simp only [bound, List.getD_cons_zero] at h; omega
    change (table (D, N) (2, i.val) [foldT (table (D, N)) t]).getD (code g) 0 = _
    rw [table_getD]
    change D.2.2.1.getD (i * (D.1 + 1) + (foldT (table (D, N)) t).getD (code g) 0) 0 % _ = _
    rw [ih h' g]
    rfl

theorem formula_table (D : Tables) (N : ℕ) (φ : Fm m) : fold bound φ ≤ N →
    ∀ g : Fin N → Fin (D.1 + 1),
      ((fold (table (D, N)) φ).getD (code g) 0 = 1 ↔ φ.Holds (str D) (asg g)) := by
  have ite1 : ∀ (p : Prop) [Decidable p], (if p then 1 else 0) = 1 ↔ p := by
    intro p _; split_ifs with h <;> simp [h]
  have two : ∀ {a b k : ℕ}, bound (k, 0) [b, a] ≤ N → a ≤ N ∧ b ≤ N := by
    intro a b k h
    simp only [bound, List.getD_cons_zero, List.getD_cons_succ] at h; omega
  have one : ∀ {a k x : ℕ}, bound (k, x) [a] ≤ N → a ≤ N ∧ x < N := by
    intro a k x h
    simp only [bound, List.getD_cons_zero] at h; omega
  induction φ using formula_ind with
  | bot =>
    intro h g
    rw [fold, table_getD]
    change (0 : ℕ) = 1 ↔ False
    simp
  | eq s t =>
    intro h g
    obtain ⟨hs, ht⟩ := two h
    rw [fold, table_getD]
    refine (ite1 ((foldT (table (D, N)) s).getD (code g) 0 =
      (foldT (table (D, N)) t).getD (code g) 0)).trans ?_
    rw [term_table D N s hs, term_table D N t ht]
    exact Fin.val_inj
  | rel s t =>
    intro h g
    obtain ⟨hs, ht⟩ := two (a := foldT bound s) (b := foldT bound t) h
    change (table (D, N) (3, 0) [foldT (table (D, N)) t, foldT (table (D, N)) s]).getD _ 0 = 1 ↔ _
    rw [table_getD, holds_E]
    change D.2.2.2.getD ((foldT (table (D, N)) s).getD (code g) 0 * (D.1 + 1) +
      (foldT (table (D, N)) t).getD (code g) 0) 0 = 1 ↔ _
    rw [term_table D N s hs, term_table D N t ht]
    rfl
  | and φ ψ h k =>
    intro b g
    obtain ⟨h', k'⟩ := two b
    rw [fold, table_getD]
    exact (ite1 _).trans (and_congr (h h' g) (k k' g))
  | or φ ψ h k =>
    intro b g
    obtain ⟨h', k'⟩ := two b
    rw [fold, table_getD]
    exact (ite1 _).trans (or_congr (h h' g) (k k' g))
  | imp φ ψ h k =>
    intro b g
    obtain ⟨h', k'⟩ := two b
    rw [fold, table_getD]
    exact (ite1 _).trans ((or_congr (not_congr (h h' g)) (k k' g)).trans
      (imp_iff_not_or (a := φ.Holds (str D) (asg g))).symm)
  | all x φ h =>
    intro b g
    obtain ⟨h', hx⟩ := one b
    rw [fold, table_getD]
    refine (ite1 _).trans ⟨fun H v => ?_, fun H w hw => ?_⟩
    · have := H v v.isLt
      rw [← code_update g ⟨x, hx⟩ v] at this
      rw [← asg_update g ⟨x, hx⟩ v]
      exact (h h' _).1 this
    · have := H ⟨w, hw⟩
      rw [← asg_update g ⟨x, hx⟩ ⟨w, hw⟩, ← h h', code_update] at this
      exact this
  | ex x φ h =>
    intro b g
    obtain ⟨h', hx⟩ := one b
    rw [fold, table_getD]
    refine (ite1 _).trans ⟨fun ⟨w, hw, H⟩ => ⟨⟨w, hw⟩, ?_⟩, fun ⟨v, H⟩ => ⟨v, v.isLt, ?_⟩⟩
    · rw [← asg_update g ⟨x, hx⟩ ⟨w, hw⟩, ← h h', code_update]
      exact H
    · rw [← asg_update g ⟨x, hx⟩ v, ← h h', code_update] at H
      exact H

/-- The test: the first entry of the table is `1`. -/
def Passes (p : Sentence m × Tables) : Prop :=
  (fold (table (p.2, fold bound p.1.1)) p.1.1).getD 0 0 = 1

theorem passes_iff (φ : Sentence m) (D : Tables) : Passes (φ, D) ↔ True' (str D) φ.1 := by
  let N := fold bound φ.1
  let g : Fin N → Fin (D.1 + 1) := finFunctionFinEquiv.symm ⟨0, by positivity⟩
  have hg : code g = 0 := by simp [code, g]
  have h := formula_table D N φ.1 le_rfl g
  rw [hg] at h
  refine h.trans ⟨fun H a => ?_, fun H => H _⟩
  exact (Semantics.free_variables (str D) φ.1 fun x hx => by rw [φ.2] at hx; exact hx.elim).1 H

/-! ### The test is primitive recursive -/

theorem p_pow {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a ^ g a :=
  (Primrec₂.unpaired'.mp Nat.Primrec.pow).comp hf hg

theorem p_upd {α : Type} [Primcodable α] {n c x w : α → ℕ} (hn : Primrec n) (hc : Primrec c)
    (hx : Primrec x) (hw : Primrec w) : Primrec fun a => upd (n a) (c a) (x a) (w a) :=
  nat_sub.comp (nat_add.comp hc (nat_mul.comp hw (p_pow hn hx)))
    (nat_mul.comp (nat_mod.comp (nat_div.comp hc (p_pow hn hx)) hn) (p_pow hn hx))

private abbrev X := (Tables × Tok) × (List ℕ × List ℕ) × ℕ

theorem primrec_digit : Primrec fun p : X =>
    p.2.2 / (p.1.1.1 + 1) ^ p.1.2.2 % (p.1.1.1 + 1) := by
  have n : Primrec fun p : X => p.1.1.1 + 1 :=
    Primrec.succ.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have x : Primrec fun p : X => p.1.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have c : Primrec fun p : X => p.2.2 := Primrec.snd.comp Primrec.snd
  exact nat_mod.comp (nat_div.comp c (p_pow n x)) n

/-- The entry after the digit number `t.2` has been changed to `w`. -/
theorem primrec_changed : PrimrecRel fun (w : ℕ) (p : X) =>
    p.2.1.1.getD (upd (p.1.1.1 + 1) p.2.2 p.1.2.2 w) 0 = 1 := by
  have p : Primrec fun q : ℕ × X => q.2 := Primrec.snd
  have a : Primrec fun q : ℕ × X => q.2.1 := Primrec.fst.comp p
  have b : Primrec fun q : ℕ × X => q.2.2 := Primrec.snd.comp p
  have n : Primrec fun q : ℕ × X => q.2.1.1.1 + 1 :=
    Primrec.succ.comp (Primrec.fst.comp (Primrec.fst.comp a))
  have x : Primrec fun q : ℕ × X => q.2.1.2.2 := Primrec.snd.comp (Primrec.snd.comp a)
  have c : Primrec fun q : ℕ × X => q.2.2.2 := Primrec.snd.comp b
  have u : Primrec fun q : ℕ × X => q.2.2.1.1 := Primrec.fst.comp (Primrec.fst.comp b)
  exact Primrec.eq.comp ((list_getD 0).comp u (p_upd n c x Primrec.fst)) (Primrec.const 1)

theorem primrec_all : Primrec fun p : X =>
    if ∀ w < p.1.1.1 + 1, p.2.1.1.getD (upd (p.1.1.1 + 1) p.2.2 p.1.2.2 w) 0 = 1 then 1 else 0 := by
  have h : PrimrecRel fun (n : ℕ) (p : X) =>
      ∀ w < n, p.2.1.1.getD (upd (p.1.1.1 + 1) p.2.2 p.1.2.2 w) 0 = 1 :=
    ((PrimrecRel.forall_mem_list primrec_changed).comp (list_range.comp Primrec.fst)
      Primrec.snd).of_eq fun p => by simp
  have n : Primrec fun p : X => p.1.1.1 + 1 :=
    Primrec.succ.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have h' : PrimrecPred fun p : X =>
      ∀ w < p.1.1.1 + 1, p.2.1.1.getD (upd (p.1.1.1 + 1) p.2.2 p.1.2.2 w) 0 = 1 :=
    PrimrecRel.comp h n Primrec.id
  exact Primrec.ite h' (Primrec.const 1) (Primrec.const 0)

theorem primrec_ex : Primrec fun p : X =>
    if ∃ w < p.1.1.1 + 1, p.2.1.1.getD (upd (p.1.1.1 + 1) p.2.2 p.1.2.2 w) 0 = 1 then 1 else 0 := by
  have h : PrimrecRel fun (n : ℕ) (p : X) =>
      ∃ w < n, p.2.1.1.getD (upd (p.1.1.1 + 1) p.2.2 p.1.2.2 w) 0 = 1 :=
    ((PrimrecRel.exists_mem_list primrec_changed).comp (list_range.comp Primrec.fst)
      Primrec.snd).of_eq fun p => by simp
  have n : Primrec fun p : X => p.1.1.1 + 1 :=
    Primrec.succ.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have h' : PrimrecPred fun p : X =>
      ∃ w < p.1.1.1 + 1, p.2.1.1.getD (upd (p.1.1.1 + 1) p.2.2 p.1.2.2 w) 0 = 1 :=
    PrimrecRel.comp h n Primrec.id
  exact Primrec.ite h' (Primrec.const 1) (Primrec.const 0)

theorem primrec_entry : Primrec fun p : X =>
    entry p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2 := by
  have D : Primrec fun p : X => p.1.1 := Primrec.fst.comp Primrec.fst
  have n : Primrec fun p : X => p.1.1.1 + 1 := Primrec.succ.comp (Primrec.fst.comp D)
  have cc : Primrec fun p : X => p.1.1.2.1 := Primrec.fst.comp (Primrec.snd.comp D)
  have F : Primrec fun p : X => p.1.1.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp D))
  have R : Primrec fun p : X => p.1.1.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp D))
  have t1 : Primrec fun p : X => p.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have t2 : Primrec fun p : X => p.1.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have u : Primrec fun p : X => p.2.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have v : Primrec fun p : X => p.2.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have c : Primrec fun p : X => p.2.2 := Primrec.snd.comp Primrec.snd
  have uc : Primrec fun p : X => p.2.1.1.getD p.2.2 0 := (list_getD 0).comp u c
  have vc : Primrec fun p : X => p.2.1.2.getD p.2.2 0 := (list_getD 0).comp v c
  have k (i : ℕ) : PrimrecPred fun p : X => p.1.2.1 = i := Primrec.eq.comp t1 (Primrec.const i)
  have is1 {f : X → ℕ} (hf : Primrec f) : PrimrecPred fun p => f p = 1 :=
    Primrec.eq.comp hf (Primrec.const 1)
  have bit {q : X → Prop} [DecidablePred q] (hq : PrimrecPred q) :
      Primrec fun p => if q p then 1 else 0 := Primrec.ite hq (Primrec.const 1) (Primrec.const 0)
  have e9 := Primrec.ite (k 9) primrec_all primrec_ex
  have e8 := Primrec.ite (k 8) (bit ((is1 vc).not.or (is1 uc))) e9
  have e7 := Primrec.ite (k 7) (bit ((is1 vc).or (is1 uc))) e8
  have e6 := Primrec.ite (k 6) (bit ((is1 vc).and (is1 uc))) e7
  have e5 := Primrec.ite (k 5) (Primrec.const 0) e6
  have e4 := Primrec.ite (k 4) (bit (Primrec.eq.comp vc uc)) e5
  have e3 := Primrec.ite (k 3) ((list_getD 0).comp R (nat_add.comp (nat_mul.comp vc n) uc)) e4
  have e2 := Primrec.ite (k 2)
    (nat_mod.comp ((list_getD 0).comp F (nat_add.comp (nat_mul.comp t2 n) uc)) n) e3
  have e1 := Primrec.ite (k 1) (nat_mod.comp cc n) e2
  have e0 := Primrec.ite (k 0) primrec_digit e1
  refine e0.of_eq fun p => ?_
  unfold entry
  rfl

theorem primrec_table : Primrec fun p : (Tables × ℕ) × Tok × List (List ℕ) =>
    table p.1 p.2.1 p.2.2 := by
  let X := (Tables × ℕ) × Tok × List (List ℕ)
  have D : Primrec fun p : X => p.1.1 := Primrec.fst.comp Primrec.fst
  have t : Primrec fun p : X => p.2.1 := Primrec.fst.comp Primrec.snd
  have l : Primrec fun p : X => p.2.2 := Primrec.snd.comp Primrec.snd
  have part (i : ℕ) : Primrec fun p : X => p.2.2.getD i [] :=
    (list_getD []).comp l (Primrec.const i)
  exact list_map (list_range.comp (p_pow (Primrec.succ.comp (Primrec.fst.comp D))
      (Primrec.snd.comp Primrec.fst)))
    (primrec_entry.comp (((D.pair t).pair ((part 0).pair (part 1))).comp Primrec.fst |>.pair
      Primrec.snd |> fun h => (Primrec.fst.comp (Primrec.fst.comp h)).pair
        ((Primrec.snd.comp (Primrec.fst.comp h)).pair (Primrec.snd.comp h)))).to₂

theorem primrec_bound : Primrec fun p : Unit × Tok × List ℕ => bound p.2.1 p.2.2 := by
  have l : Primrec fun p : Unit × Tok × List ℕ => p.2.2 := Primrec.snd.comp Primrec.snd
  exact nat_add.comp (Primrec.succ.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
    (nat_add.comp ((list_getD 0).comp l (Primrec.const 0)) ((list_getD 0).comp l (Primrec.const 1)))

/-- One can compute whether a sentence is true in a structure that is given by its tables. -/
theorem primrec_passes : PrimrecPred (Passes (m := m)) := by
  have φ : Primrec fun p : Sentence m × Tables => p.1.1 :=
    (Primrec.subtypeVal (hp := primrec_isSentence)).comp Primrec.fst
  have N : Primrec fun p : Sentence m × Tables => fold bound p.1.1 :=
    primrec_fold (α := Sentence m × Tables) (op := fun _ => bound) (primrec_bound.comp ((Primrec.const ()).pair Primrec.snd)) φ
  have T := primrec_fold (op := fun p : Sentence m × Tables => table (p.2, fold bound p.1.1))
    (primrec_table.comp (((Primrec.snd.pair N).comp Primrec.fst).pair Primrec.snd)) φ
  exact Primrec.eq.comp ((list_getD 0).comp T (Primrec.const 0)) (Primrec.const 1)

/-- **Step 2.** Go through all pairs of a sentence and a finite structure. -/
theorem list_finPossible : CanList fun φ : Sentence m => FinPossible φ.1 := by
  refine canList_of_test primrec_passes fun φ => ⟨?_, ?_⟩
  · rintro ⟨M, _, _, S, hS⟩
    obtain ⟨D, e, he⟩ := exists_tables S
    exact ⟨D, (passes_iff φ D).2 (((Symmetry.isomorphism he φ.1).2 φ.2).1 hS)⟩
  · rintro ⟨D, hD⟩
    exact ⟨Fin (D.1 + 1), inferInstance, inferInstance, str D, (passes_iff φ D).1 hD⟩

/-! ### The sentence of Step 3 -/

/-- The language with one relation symbol with two places and no other symbols. -/
abbrev oneRel : Syntax.Language.{0, 0} := ⟨fun _ => Empty, Rel⟩

/-- `E(x, y)` for variables. -/
def Ev (x y : ℕ) : Formula oneRel := .rel (L := oneRel) (k := 2) Rel.E ![.var x, .var y]

/-- `E` is irreflexive and transitive, and for each `x` there is `y` with `E(x, y)`. -/
def endless : Formula oneRel :=
  .and (.all 0 (Ev 0 0).not) (.and
    (.all 0 (.all 1 (.all 2 (((Ev 0 1).and (Ev 1 2)).imp (Ev 0 2)))))
    (.all 0 (.ex 1 (Ev 0 1))))

theorem endless_sentence : IsSentence endless := by
  have h : ∀ x y, (Ev x y).free = {x, y} := by
    intro x y; ext z; simp [Ev, Formula.free, Fin.exists_fin_two, Term.vars]
  ext z
  simp [endless, Formula.free, Formula.not, h]

theorem endless_holds {M : Type} (S : Str oneRel M) (a : ℕ → M) : endless.Holds S a ↔
    (∀ x, ![x, x] ∉ S.rel Rel.E) ∧
    (∀ x y z, ![x, y] ∈ S.rel Rel.E ∧ ![y, z] ∈ S.rel Rel.E → ![x, z] ∈ S.rel Rel.E) ∧
    ∀ x, ∃ y, ![x, y] ∈ S.rel Rel.E := by
  have h : ∀ (x y : ℕ) (a : ℕ → M), (Ev x y).Holds S a ↔ ![a x, a y] ∈ S.rel Rel.E := by
    intro x y a
    have : (fun i => ((![.var x, .var y] : Fin 2 → Term oneRel) i).value S a) = ![a x, a y] := by
      funext i; fin_cases i <;> rfl
    change (fun i => ((![.var x, .var y] : Fin 2 → Term oneRel) i).value S a) ∈ _ ↔ _
    rw [this]
  simp [endless, Formula.Holds, Formula.not, h]

/-- The sentence is true for the order `<` on `ℕ`. -/
theorem endless_possible : Possible endless := by
  refine ⟨ℕ, ⟨0⟩, ⟨fun g => g.elim, fun {_} r => match r with | .E => {x | x 0 < x 1}⟩, fun a => ?_⟩
  refine (endless_holds _ a).2 ⟨fun x => lt_irrefl x,
    fun x y z h => show x < z from lt_trans (show x < y from h.1) h.2,
    fun x => ⟨x + 1, Nat.lt_succ_self x⟩⟩

/-- A structure in which it is true is infinite: go on from any element. -/
theorem endless_infinite {M : Type} [Nonempty M] (S : Str oneRel M) (hS : True' S endless) :
    Infinite M := by
  let x₁ : M := Classical.arbitrary M
  obtain ⟨irr, tr, next⟩ := (endless_holds S fun _ => x₁).1 (hS _)
  choose f hf using next
  let x : ℕ → M := fun i => f^[i] x₁
  have step : ∀ i, ![x i, x (i + 1)] ∈ S.rel Rel.E := by
    intro i
    simp only [x, Function.iterate_succ_apply']
    exact hf _
  have far : ∀ i j, i < j → ![x i, x j] ∈ S.rel Rel.E := by
    intro i j h
    induction j, h using Nat.le_induction with
    | base => exact step i
    | succ j _ ih => exact tr _ _ _ ⟨ih, step j⟩
  have ne : ∀ i j, i < j → x i ≠ x j := fun i j h e => irr (x j) (by simpa [e] using far i j h)
  refine Infinite.of_injective x fun i j e => ?_
  rcases lt_trichotomy i j with h | h | h
  exacts [(ne i j h e).elim, h, (ne j i h e.symm).elim]

theorem endless_not_finPossible : ¬ FinPossible endless := by
  rintro ⟨M, _, _, S, hS⟩
  exact (endless_infinite S hS).not_finite inferInstance

end Arche.Lessons.Next.N8Self.FiniteModels
