import Arche.Lessons.RandomBits.Amplify
import Arche.Lessons.Complexity.FalseSearch

/-!
# Search, then check

If satisfiability has an algorithm with random bits, then truth values can be found with random
bits in polynomial time, one variable after the other. The final check removes all wrong answers for
clauses that cannot be made true. Formulas, their codes and the insertion of a value are those of
`Complexity.FalseSearch`, where the questions are answered without error.
-/

namespace Arche.Lessons.RandomBits.Search

open Shared PolyTime Amplify Arche.Lessons.LowerBounds.Shannon Arche.Lessons.Complexity
open Arche.Lessons.Complexity.FalseSearch TauCeti.Propositional Polynomial
open TauCeti.Computability (IsPolyTime)

/-! ### Step 1: the algorithm -/

section algorithm
variable (ans : Formula → Word → Bool) (B : ℕ)

/-- One question: can the clauses still be made true if `v` is true? For its answer the next `B`
random bits are used. Then the value is inserted. -/
def step (s : Formula × List Lit × Word) (v : ℕ) : Formula × List Lit × Word :=
  let b := ans (restrict s.1 v true) (s.2.2.take B)
  (restrict s.1 v b, (v, b) :: s.2.1, s.2.2.drop B)

/-- The values that are found, for the clauses `F` and the random bits `w`. -/
def found (F : Formula) (w : Word) : List Lit := ((vars F).foldl (step ans B) (F, [], w)).2.1

/-- The truth values of a list. -/
def assign (A : List Lit) (v : ℕ) : Bool := decide ((v, true) ∈ A)

/-- The last test: the values make all clauses true. -/
def check (F : Formula) (A : List Lit) : Bool := F.all fun C => C.any fun l => assign A l.1 == l.2

/-- The values are written down only if they pass the test. The empty word means "no". -/
def output (F : Formula) (w : Word) : Word :=
  if check F (found ans B F w) then encodeClause (found ans B F w) else []

variable {ans B}

lemma check_iff {F : Formula} {A : List Lit} : check F A = true ↔ models F (assign A) := by
  simp [check, models]

/-- The same list, written from the first value to the last one. -/
def vals (ans : Formula → Word → Bool) (B : ℕ) : List ℕ → Formula → Word → List Lit
  | [], _, _ => []
  | v :: vs, G, w =>
    let b := ans (restrict G v true) (w.take B)
    (v, b) :: vals ans B vs (restrict G v b) (w.drop B)

lemma foldl_step (xs : List ℕ) : ∀ (G : Formula) (A : List Lit) (w : Word),
    (xs.foldl (step ans B) (G, A, w)).2.1 = (vals ans B xs G w).reverse ++ A := by
  induction xs with
  | nil => intro G A w; rfl
  | cons x xs ih => intro G A w; simp [vals, step, ih]

lemma keys (xs : List ℕ) : ∀ (G : Formula) (w : Word),
    (vals ans B xs G w).map Prod.fst = xs := by
  induction xs with
  | nil => intro G w; rfl
  | cons x xs ih => intro G w; simp [vals, ih]

lemma found_eq (F : Formula) (w : Word) :
    found ans B F w = (vals ans B (vars F) F w).reverse := by
  rw [found, foldl_step, List.append_nil]

/-- What is written down is right. -/
lemma output_right (F : Formula) (w : Word) :
    (output ans B F w = [] ∧ ¬ models F (assign (found ans B F w))) ∨
      (Solves F (output ans B F w) ∧ models F (assign (found ans B F w))) := by
  unfold output
  by_cases h : check F (found ans B F w) = true
  · refine .inr ⟨?_, check_iff.mp h⟩
    rw [ite_eq_left h]
    have hv : (found ans B F w).map Prod.fst = (vars F).reverse := by
      rw [found_eq, List.map_reverse, keys]
    refine ⟨_, rfl, by rw [hv]; exact List.nodup_reverse.mpr (nub_spec _).1,
      fun v => by rw [hv, List.mem_reverse, mem_vars], check_iff.mp h⟩
  · exact .inl ⟨ite_eq_right h, fun k => h (check_iff.mpr k)⟩

/-! ### Step 2: the errors -/

lemma assign_cons {G : Formula} {x : ℕ} {b : Bool} {A : List Lit} (hx : x ∉ A.map Prod.fst) :
    models G (assign ((x, b) :: A)) ↔ models (restrict G x b) (assign A) := by
  rw [substitution]
  have : assign ((x, b) :: A) = Function.update (assign A) x b := by
    funext v
    by_cases h : v = x
    · subst h
      have : (v, true) ∉ A := fun k => hx (List.mem_map_of_mem k)
      cases b <;> simp [assign, this]
    · simp [assign, h]
  rw [this]

/-- The first `B` bits and the other ones are independent. -/
def halves (B M : ℕ) : Cube (B + M) ≃ Cube M × Cube B where
  toFun w := (fun j => w (Fin.natAdd B j), fun j => w (Fin.castAdd M j))
  invFun p := Fin.append p.2 p.1
  left_inv w := by
    funext j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · exact Fin.append_left _ _ _
    · exact Fin.append_right _ _ _
  right_inv p := Prod.ext (by funext j; exact Fin.append_right _ _ _)
    (by funext j; exact Fin.append_left _ _ _)

lemma take_halves {B M : ℕ} (w : Cube (B + M)) :
    (List.ofFn w).take B = List.ofFn (halves B M w).2 ∧
      (List.ofFn w).drop B = List.ofFn (halves B M w).1 := by
  constructor
  · refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
    simp [halves]
  · refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
    simp [halves]

/-- If each answer to a question of length at most `n` is wrong with probability at most `ε`,
whatever the earlier random bits have given, then the values are wrong with probability at most
`s ε`, where `s` is the number of the variables. -/
lemma errors {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hA : ∀ q, (encodeCNF q).length ≤ n →
      (chance fun c : Cube B => ¬ (ans q (List.ofFn c) = true ↔ sat q)) ≤ ε)
    (xs : List ℕ) (hx : xs.Nodup) : ∀ (N M : ℕ), xs.length ≤ N → M = N * B → ∀ F : Formula,
    (encodeCNF F).length ≤ n → sat F → (∀ C ∈ F, ∀ l ∈ C, l.1 ∈ xs) →
    (chance fun w : Cube M => ¬ models F (assign (vals ans B xs F (List.ofFn w)))) ≤
      xs.length * ε := by
  induction xs with
  | nil =>
    intro N M _ _ F _ h cov
    have : ∀ τ, models F τ := by
      intro τ C hC
      obtain ⟨v, hv⟩ := h
      obtain ⟨l, hl, -⟩ := hv C hC
      exact absurd (cov C hC l hl) (by simp)
    simp [chance, this]
  | cons x xs ih =>
    intro N M hN hM F hF h cov
    obtain ⟨hx₁, hx₂⟩ := List.nodup_cons.mp hx
    obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by simp at hN; omega : N ≠ 0)
    obtain rfl : M = B + N * B := by rw [hM, Nat.succ_mul, add_comm]
    -- the first answer is wrong, or it is right and a later one is wrong
    let wrong : Cube B → Prop := fun c =>
      ¬ (ans (restrict F x true) (List.ofFn c) = true ↔ sat (restrict F x true))
    let later : Cube (N * B) × Cube B → Prop := fun p => ¬ wrong p.2 ∧
      ¬ models (restrict F x (ans (restrict F x true) (List.ofFn p.2)))
        (assign (vals ans B xs (restrict F x (ans (restrict F x true) (List.ofFn p.2)))
          (List.ofFn p.1)))
    have first : (chance fun p : Cube (N * B) × Cube B => wrong p.2) ≤ ε := by
      have swap := chance_equiv (Equiv.prodComm (Cube (N * B)) (Cube B)) fun p => wrong p.1
      exact (swap.trans (chance_fst wrong)).trans_le (hA _ ((restrict_shorter F x true).trans hF))
    have second : chance later ≤ xs.length * ε := by
      refine chance_slices (by positivity) fun c => ?_
      by_cases w : wrong c
      · simp only [later, w, not_true_eq_false, false_and]
        simp only [chance, Finset.filter_false, Finset.card_empty, Nat.cast_zero, zero_div]
        positivity
      · -- the clauses can still be made true
        have remains : sat (restrict F x (ans (restrict F x true) (List.ofFn c))) := by
          have right := not_not.mp w
          by_cases k : sat (restrict F x true)
          · rw [right.mpr k]; exact k
          · have e : ans (restrict F x true) (List.ofFn c) = false := by
              rw [← Bool.not_eq_true, right]; exact k
            obtain ⟨τ, hτ⟩ := h
            have h' : sat (restrict F x (τ x)) := ⟨τ, (substitution ..).mpr (by simpa using hτ)⟩
            rw [e]
            cases e' : τ x with
            | true => exact absurd (e' ▸ h') k
            | false => exact e' ▸ h'
        refine (chance_mono fun ω hω => hω.2).trans (ih hx₂ N _ (by simpa using hN) rfl
          (restrict F x (ans (restrict F x true) (List.ofFn c)))
          ((restrict_shorter F x _).trans hF) remains ?_)
        simp only [restrict, List.forall_mem_map, List.mem_filter, Bool.not_eq_true',
          decide_eq_false_iff_not]
        rintro C ⟨hC, _⟩ l ⟨hl, ne⟩
        exact (List.mem_cons.mp (cov C hC l hl)).resolve_left ne
    have split : ∀ w : Cube (B + N * B),
        ¬ models F (assign (vals ans B (x :: xs) F (List.ofFn w))) →
        ∃ i : Bool, (if i then wrong (halves B (N * B) w).2 else later (halves B (N * B) w)) := by
      intro w hw
      by_cases k : wrong (halves B (N * B) w).2
      · exact ⟨true, k⟩
      · refine ⟨false, k, fun good => hw ?_⟩
        rw [vals, assign_cons (by rw [keys]; exact hx₁), (take_halves w).1, (take_halves w).2]
        exact good
    refine (chance_mono split).trans ((chance_union _).trans ?_)
    rw [Fintype.sum_bool]
    have e₁ := chance_equiv (halves B (N * B)) fun p => wrong p.2
    have e₂ := chance_equiv (halves B (N * B)) later
    simp only [ite_true, Bool.false_eq_true, ite_false]
    rw [e₁, e₂, List.length_cons]
    push_cast
    linarith

end algorithm

/-! ### The answers by repeated runs -/

/-- The answer to the question `q`: the majority of `t` runs of the test `d`, each with the first
`m(|q|)` of its `M` random bits. -/
def answer (d : Word → Bool) (m : ℕ → ℕ) (M t : ℕ) (q : Formula) (c : Word) : Bool :=
  let l := (pieces M t c).filter fun w =>
    d (pair (encodeCNF q) (w.take (m (encodeCNF q).length)))
  decide (t < l.length + l.length)

/-- Bits that are not used do not change a probability. -/
lemma chance_take {t a M : ℕ} (h : a ≤ M) (B : (Fin t → Word) → Prop) :
    (chance fun ω : Fin t → Cube M => B fun i => (List.ofFn (ω i)).take a) =
      chance fun ω : Fin t → Cube a => B fun i => List.ofFn (ω i) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  let e : (Fin t → Cube (a + d)) ≃ (Fin t → Cube a) × (Fin t → Cube d) :=
    ⟨fun ω => (fun i j => ω i (Fin.castAdd d j), fun i j => ω i (Fin.natAdd a j)),
      fun p i => Fin.append (p.1 i) (p.2 i),
      fun ω => by
        funext i j
        refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · exact Fin.append_left _ _ _
        · exact Fin.append_right _ _ _,
      fun p => Prod.ext (by funext i j; exact Fin.append_left _ _ _)
        (by funext i j; exact Fin.append_right _ _ _)⟩
  have same : ∀ ω : Fin t → Cube (a + d),
      (fun i => (List.ofFn (ω i)).take a) = fun i => List.ofFn ((e ω).1 i) := by
    intro ω
    funext i
    refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
    simp [e]
  simp only [same]
  rw [chance_equiv e fun p => B fun i => List.ofFn (p.1 i)]
  exact chance_fst fun ω : Fin t → Cube a => B fun i => List.ofFn (ω i)

/-- One answer is wrong with probability at most `e ^ (-(n + 2))`. -/
lemma answer_right {R : Set Word} {C k : ℕ} (h : Coins satLang R (poly C k)) {d : Word → Bool}
    (e : ∀ x, x ∈ R ↔ d x = true) {n : ℕ} {q : Formula} (hq : (encodeCNF q).length ≤ n) :
    (chance fun c : Cube (18 * (n + 2) * poly C k n) =>
      ¬ (answer d (poly C k) (poly C k n) (18 * (n + 2)) q (List.ofFn c) = true ↔ sat q)) ≤
        Real.exp (-(n + 2)) := by
  have le : poly C k (encodeCNF q).length ≤ poly C k n := by unfold poly; gcongr
  have a := partA h (t := 18 * (n + 2)) (by omega) (encodeCNF q)
  replace a := ((chance_equiv (cut (18 * (n + 2)) (poly C k n)) _).trans (chance_take le fun w =>
    ¬ (Majority R (encodeCNF q) w ↔ encodeCNF q ∈ (satLang : Set Word)))).trans_le a
  have ex : -((18 * (n + 2) : ℕ) : ℝ) / 18 = -(n + 2) := by push_cast; ring
  rw [ex] at a
  refine le_trans (chance_mono fun c hc => ?_) a
  rw [mem_sat]
  convert hc using 2
  rw [answer, decide_eq_true_eq, count_pieces, Majority, ← two_mul]
  simp only [piece_cut, e]

/-! ### The time -/

/-- The number of random bits: `n` times `18 (n + 2)` runs with `m(n)` bits each. -/
def randomBits (C k n : ℕ) : ℕ := n * (18 * (n + 2) * poly C k n)

/-- The algorithm for the clauses `F` whose code has length `n`. -/
def algorithm (d : Word → Bool) (C k : ℕ) (F : Formula) (w : Word) : Word :=
  let n := (encodeCNF F).length
  output (answer d (poly C k) (poly C k n) (18 * (n + 2))) (18 * (n + 2) * poly C k n) F w

variable {d : Word → Bool} (hd : Poly d) (C k : ℕ)

include hd in
lemma poly_answer : Poly fun p : Formula × Formula × Word =>
    answer d (poly C k) (poly C k (encodeCNF p.1).length) (18 * ((encodeCNF p.1).length + 2))
      p.2.1 p.2.2 := by
  have hx : Poly fun p : Formula × Formula × Word => encodeCNF p.1 := by fun_prop
  have hM := poly_clock (isPolynomial_poly C k) hx
  have ht := poly_clock ((IsPolynomial.const 18).mul (IsPolynomial.id.add (.const 2))) hx
  have hl := poly_pieces hM ht (w := fun p => p.2.2) (by fun_prop)
  simp only [List.length_replicate] at hl
  have hq : Poly fun q : (Formula × Formula × Word) × Word => encodeCNF q.1.2.1 := by fun_prop
  have h := poly_count hl (f := fun p w => d (pair (encodeCNF p.2.1)
    (w.take (poly C k (encodeCNF p.2.1).length)))) (by
      refine hd.comp (poly_pair hq ?_)
      have := poly_take (poly_clock (isPolynomial_poly C k) hq)
        (w := fun q : (Formula × Formula × Word) × Word => q.2) .snd
      simpa only [List.length_replicate] using this)
  have := poly_lt ht (h.append h)
  simp only [List.length_append, List.length_replicate] at this
  exact this

include hd in
lemma poly_found : Poly fun a : Formula × Word =>
    found (answer d (poly C k) (poly C k (encodeCNF a.1).length) (18 * ((encodeCNF a.1).length + 2)))
      (18 * ((encodeCNF a.1).length + 2) * poly C k (encodeCNF a.1).length) a.1 a.2 := by
  let st (a : Formula × Word) := step
    (answer d (poly C k) (poly C k (encodeCNF a.1).length) (18 * ((encodeCNF a.1).length + 2)))
    (18 * ((encodeCNF a.1).length + 2) * poly C k (encodeCNF a.1).length)
  -- one step
  have hs : Poly fun p : ((Formula × Word) × (Formula × List Lit × Word)) × ℕ =>
      st p.1.1 p.1.2 p.2 := by
    have hx : Poly fun p : ((Formula × Word) × (Formula × List Lit × Word)) × ℕ =>
      encodeCNF p.1.1.1 := by fun_prop
    have hc := poly_clock (((IsPolynomial.const 18).mul (IsPolynomial.id.add (.const 2))).mul
      (isPolynomial_poly C k)) hx
    have h₁ := poly_take hc (w := fun p => p.1.2.2.2) (by fun_prop)
    have h₂ := poly_drop hc (w := fun p => p.1.2.2.2) (by fun_prop)
    simp only [List.length_replicate] at h₁ h₂
    have hr : Poly fun p : ((Formula × Word) × (Formula × List Lit × Word)) × ℕ =>
        restrict p.1.2.1 p.2 true := poly_restrict.comp
      (f := fun p : ((Formula × Word) × (Formula × List Lit × Word)) × ℕ =>
        ((p.1.2.1, p.2), true)) (by fun_prop)
    have hb := (poly_answer hd C k).comp
      (f := fun p : ((Formula × Word) × (Formula × List Lit × Word)) × ℕ => (p.1.1.1,
        restrict p.1.2.1 p.2 true, p.1.2.2.2.take (18 * ((encodeCNF p.1.1.1).length + 2) *
          poly C k (encodeCNF p.1.1.1).length))) (.prodMk (by fun_prop) (.prodMk hr h₁))
    have hr' := poly_restrict.comp
      (Poly.prodMk (f := fun p : ((Formula × Word) × (Formula × List Lit × Word)) × ℕ =>
        (p.1.2.1, p.2)) (by fun_prop) hb)
    exact hr'.prodMk (.prodMk (Poly.listCons (.prodMk .snd hb) (by fun_prop)) h₂)
  -- the state stays short
  have bound (a : Formula × Word) (pre : List ℕ) :
      sz (pre.foldl (st a) (a.1, [], a.2)).1 ≤ sz a.1 ∧
      sz (pre.foldl (st a) (a.1, [], a.2)).2.1 ≤ 7 * sz pre ∧
      (pre.foldl (st a) (a.1, [], a.2)).2.2.length ≤ a.2.length := by
    induction pre using List.reverseRecOn with
    | nil => simp
    | append_singleton pre v ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      generalize pre.foldl (st a) (a.1, [], a.2) = s at ih ⊢
      refine ⟨(restrict_size _ _ _).trans ih.1, ?_, ?_⟩
      · have h₁ : Fintype.card (Slot Lit) = 3 := rfl
        have h₂ : Fintype.card (Slot ℕ) = 1 := rfl
        simp only [st, step, sz_cons, sz_append, sz_prod, sz_bool, sz_nil, h₁, h₂]
        omega
      · simp only [st, step, List.length_drop]; omega
  have hv : Poly fun a : Formula × Word => vars a.1 := poly_vars.comp .fst
  obtain ⟨q, hq⟩ := hv.size
  exact (Poly.foldl hv (init := fun a => (a.1, ([] : List Lit), a.2)) (by fun_prop)
    (step := st) hs ⟨2 * X + 7 * q, fun a pre hp => by
      have h := bound a pre
      have h₁ := (sz_sublist hp.sublist).trans (hq a)
      have h₂ : sz a = sz a.1 + a.2.length := by rw [sz_prod, sz_word]
      rw [sz_prod, sz_prod, sz_word]
      simp only [eval_add, eval_X, eval_mul, eval_ofNat]
      omega⟩).snd'.fst'

lemma poly_check : Poly fun p : Formula × List Lit => check p.1 p.2 := by
  refine Poly.all (α := Formula × List Lit) (l := fun p => p.1) .fst
    (f := fun p C => C.any fun l => assign p.2 l.1 == l.2) ?_
  refine Poly.any (α := (Formula × List Lit) × List Lit) (l := fun p => p.2) .snd
    (f := fun p l => assign p.1.2 l.1 == l.2) (Poly.beq ?_ (by fun_prop))
  exact Poly.mem (l := fun p : ((Formula × List Lit) × List Lit) × Lit => p.1.1.2) (by fun_prop)
    (by fun_prop)

include hd in
lemma poly_algorithm : Poly fun a : Formula × Word => algorithm d C k a.1 a.2 := by
  have h := poly_found hd C k
  exact (poly_check.comp (.prodMk .fst h)).ite (Poly.encodeClause h) (.const _)

/-- Each variable is written in the input. -/
lemma vars_length (F : Formula) : (vars F).length ≤ (encodeCNF F).length := by
  have one : ∀ C : List Lit, C.length ≤ (encodeClause C).length := by
    intro C
    induction C with
    | nil => simp
    | cons l C ih =>
      rw [encodeClause_cons]; simp only [List.length_cons, List.length_append]; omega
  rw [vars, length_nub]
  refine (List.toFinset_card_le _).trans ?_
  induction F with
  | nil => simp
  | cons C F ih =>
    have := one C
    rw [List.flatMap_cons, encodeCNF_cons]
    simp only [List.length_append, List.length_map, List.length_cons] at ih ⊢
    omega

/-- `x.logic.complexity.np-in-bpp.solution`. Let SAT be in `BPP`. Then there are a function `g` that
is computed in polynomial time and a polynomial `r` such that for all sets `F` of clauses, with a
code of length `n`, the following holds. For all random bits `w` the word `g (F, w)` is empty, which
means "no", or it gives truth values for the variables of `F` that make all clauses true. If the
clauses cannot be made true, it is always empty. If they can, then for `r(n)` uniform random bits it
gives such truth values with probability at least `2/3`. -/
theorem solution (h : (satLang : Set Word) ∈ BPP) : ∃ g : Word → Word, IsPolyTime g ∧
    ∃ r : ℕ → ℕ, IsPolynomial r ∧ ∀ F : Formula,
      (∀ w, g (pair (encodeCNF F) w) = [] ∨ Solves F (g (pair (encodeCNF F) w))) ∧
      (¬ sat F → ∀ w, g (pair (encodeCNF F) w) = []) ∧
      (sat F → 2 / 3 ≤ chance fun w : Cube (r (encodeCNF F).length) =>
        Solves F (g (pair (encodeCNF F) (List.ofFn w)))) := by
  obtain ⟨R, hR, C, k, -, hc⟩ := h
  obtain ⟨d, hd, e⟩ := ptime_iff_poly.mp hR
  let g (y : Word) : Word := (parse (split y).1).elim [] fun F => algorithm d C k F (split y).2
  have hg : Poly g := by
    have hs : Poly split := poly_split .id
    exact (Poly.parse hs.fst').optElim (.const _) (s := fun y F => algorithm d C k F (split y).2)
      ((poly_algorithm hd C k).comp (.prodMk .snd (hs.snd'.comp .fst)))
  have value : ∀ F w, g (pair (encodeCNF F) w) = algorithm d C k F w := by
    intro F w; simp [g]
  refine ⟨g, hg.isPolyTime, randomBits C k, IsPolynomial.id.mul (((IsPolynomial.const 18).mul
    (IsPolynomial.id.add (.const 2))).mul (isPolynomial_poly C k)), fun F => ?_⟩
  simp only [value]
  refine ⟨fun w => ?_, fun hF w => ?_, fun hF => ?_⟩
  · rcases output_right F w with h | h
    exacts [.inl h.1, .inr h.1]
  · rcases output_right F w with h | h
    · exact h.1
    · exact absurd ⟨_, h.2⟩ hF
  · set n := (encodeCNF F).length with hn
    let ans := answer d (poly C k) (poly C k n) (18 * (n + 2))
    let B := 18 * (n + 2) * poly C k n
    have all := errors (ans := ans) (B := B) (n := n) (Real.exp_pos (-(n + 2))).le
      (fun q hq => answer_right hc e hq) (vars F) (nub_spec _).1 n (randomBits C k n)
      (vars_length F) rfl F le_rfl hF fun C hC l hl => mem_vars.mpr ⟨C, hC, l, hl, rfl⟩
    -- `n e ^ (-(n + 2)) ≤ e ^ (-2) < 1/3`
    have bound : ((vars F).length : ℝ) * Real.exp (-(n + 2)) ≤ 1 / 3 := by
      have s : ((vars F).length : ℝ) ≤ n := by exact_mod_cast vars_length F
      have g : (n : ℝ) ≤ Real.exp n := by linarith [Real.add_one_le_exp (n : ℝ)]
      calc _ ≤ Real.exp n * Real.exp (-(n + 2)) :=
            mul_le_mul_of_nonneg_right (s.trans g) (Real.exp_pos _).le
        _ = Real.exp (-2) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ 1 / 3 := by
            rw [Real.exp_neg, ← one_div]
            exact one_div_le_one_div_of_le (by norm_num)
              (by linarith [Real.add_one_le_exp (2 : ℝ)])
    have same : ∀ w, assign (found ans B F w) = assign (vals ans B (vars F) F w) := by
      intro w; funext v; simp [found_eq, assign]
    have good : (chance fun w : Cube (randomBits C k n) =>
        ¬ ¬ models F (assign (vals ans B (vars F) F (List.ofFn w)))) ≤
        chance fun w : Cube (randomBits C k n) => Solves F (algorithm d C k F (List.ofFn w)) := by
      refine chance_mono fun w hw => ?_
      rcases output_right (ans := ans) (B := B) F (List.ofFn w) with h | h
      · exact absurd (same _ ▸ not_not.mp hw) h.2
      · exact h.1
    rw [chance_not] at good
    linarith

end Arche.Lessons.RandomBits.Search
