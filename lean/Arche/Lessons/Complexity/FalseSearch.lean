import Arche.Lessons.Complexity.NpFacts

/-!
# Fix one variable after the other

A machine that decides SAT in polynomial time gives a machine that finds satisfying truth values
in polynomial time. The same is shown for the certificates of every problem in NP, if one
NP-complete problem is in P.
-/

namespace Arche.Lessons.Complexity.FalseSearch

open Function Polynomial TauCeti.Computability TauCeti.Propositional
open TauCeti.BitString (pair)
open Loops (Word)

/-- The truth values `τ` make the formula true. -/
def models (F : Formula) (τ : ℕ → Bool) : Prop := ∀ C ∈ F, ∃ l ∈ C, τ l.1 = l.2
def sat (F : Formula) : Prop := ∃ τ, models F τ

lemma mem_sat (F : Formula) : encodeCNF F ∈ satLang ↔ sat F := by
  simp only [encodeCNF_mem_satLang_iff, satisfiable_iff, models_cnfOfLists_iff, sat, models]

/-- Insert the value `b` for `x`: delete the clauses that contain a true literal, and delete the
false literals from the other ones. -/
def restrict (F : Formula) (x : ℕ) (b : Bool) : Formula :=
  (F.filter fun C => !decide ((x, b) ∈ C)).map fun C => C.filter fun l => !decide (l.1 = x)

lemma substitution (F : Formula) (τ : ℕ → Bool) (x : ℕ) (b : Bool) :
    models (restrict F x b) τ ↔ models F (update τ x b) := by
  simp only [models, restrict, List.forall_mem_map, List.mem_filter, Bool.not_eq_true',
    decide_eq_false_iff_not]
  constructor
  · intro h C hC
    by_cases e : (x, b) ∈ C
    · exact ⟨(x, b), e, by simp⟩
    obtain ⟨l, ⟨hl, ne⟩, t⟩ := h C ⟨hC, e⟩
    exact ⟨l, hl, by simpa [update_of_ne ne] using t⟩
  · rintro h C ⟨hC, e⟩
    obtain ⟨⟨y, d⟩, hl, t⟩ := h C hC
    by_cases ne : y = x
    · subst y
      simp only [update_self] at t
      exact absurd (t ▸ hl : (x, b) ∈ C) e
    exact ⟨(y, d), ⟨hl, ne⟩, by simpa [update_of_ne ne] using t⟩

/-- The questions are not longer than the first formula. -/
lemma restrict_shorter (F : Formula) (x : ℕ) (b : Bool) :
    (encodeCNF (restrict F x b)).length ≤ (encodeCNF F).length := by
  have key (C : List Lit) := length_encodeClause_le_of_sublist
    (List.filter_sublist (l := C) (p := fun l => !decide (l.1 = x)))
  induction F with
  | nil => simp [restrict]
  | cons C F ih =>
    have := key C
    by_cases e : (x, b) ∈ C
    · have : restrict (C :: F) x b = restrict F x b := by simp [restrict, e]
      rw [this, encodeCNF_cons, List.length_cons, List.length_append]; omega
    · have : restrict (C :: F) x b =
          (C.filter fun l => !decide (l.1 = x)) :: restrict F x b := by simp [restrict, e]
      rw [this, encodeCNF_cons, encodeCNF_cons]
      simp only [List.length_cons, List.length_append]; omega

lemma restrict_size (F : Formula) (x : ℕ) (b : Bool) : sz (restrict F x b) ≤ sz F := by
  induction F with
  | nil => simp [restrict]
  | cons C F ih =>
    have := sz_sublist (List.filter_sublist (l := C) (p := fun l => !decide (l.1 = x)))
    by_cases e : (x, b) ∈ C
    · have : restrict (C :: F) x b = restrict F x b := by simp [restrict, e]
      rw [this, sz_cons]; omega
    · have : restrict (C :: F) x b =
          (C.filter fun l => !decide (l.1 = x)) :: restrict F x b := by simp [restrict, e]
      rw [this, sz_cons, sz_cons]; omega

/-! ### The search -/

variable (d : Word → Bool)

/-- One question: can the formula still be made true if `v` is true? Then insert the value. -/
def ask (s : Formula × List Lit) (v : ℕ) : Formula × List Lit :=
  let b := d (encodeCNF (restrict s.1 v true))
  (restrict s.1 v b, (v, b) :: s.2)

/-- The variables of a formula. -/
def vars (F : Formula) : List ℕ := nub (F.flatMap fun C => C.map Prod.fst)

/-- The list of the values that are found. -/
def values (F : Formula) : List Lit := ((vars F).foldl (ask d) (F, [])).2

variable {d}

/-- The formula can be made true after each choice, and at the end all values are found. -/
lemma search (hd : ∀ F, d (encodeCNF F) = true ↔ sat F) (xs : List ℕ) (hx : xs.Nodup)
    (F : Formula) (A : List Lit) (hF : sat F) (cov : ∀ C ∈ F, ∀ l ∈ C, l.1 ∈ xs) :
    ∃ τ, models F τ ∧
      (xs.foldl (ask d) (F, A)).2 = (xs.map fun v => (v, τ v)).reverse ++ A := by
  induction xs generalizing F A with
  | nil => obtain ⟨τ, h⟩ := hF; exact ⟨τ, h, rfl⟩
  | cons x xs ih =>
    obtain ⟨hx₁, hx₂⟩ := List.nodup_cons.mp hx
    set b := d (encodeCNF (restrict F x true)) with hb
    -- the formula can still be made true
    have remains : sat (restrict F x b) := by
      by_cases h : sat (restrict F x true)
      · rw [hb, (hd _).mpr h]; exact h
      · have e : b = false := by rw [hb, ← Bool.not_eq_true, hd]; exact h
        obtain ⟨τ, hτ⟩ := hF
        have h' : sat (restrict F x (τ x)) := ⟨τ, (substitution ..).mpr (by simpa using hτ)⟩
        rw [e]
        cases e' : τ x with
        | true => exact absurd (e' ▸ h') h
        | false => exact e' ▸ h'
    obtain ⟨τ, h₁, h₂⟩ := ih hx₂ (restrict F x b) ((x, b) :: A) remains (by
      simp only [restrict, List.forall_mem_map, List.mem_filter, Bool.not_eq_true',
        decide_eq_false_iff_not]
      rintro C ⟨hC, _⟩ l ⟨hl, ne⟩
      exact (List.mem_cons.mp (cov C hC l hl)).resolve_left ne)
    refine ⟨update τ x b, (substitution ..).mp h₁, ?_⟩
    have e : ask d (F, A) x = (restrict F x b, (x, b) :: A) := rfl
    rw [List.foldl_cons, e, h₂]
    have : xs.map (fun v => (v, update τ x b v)) = xs.map fun v => (v, τ v) :=
      List.map_congr_left fun v hv => by rw [update_of_ne (by rintro rfl; exact hx₁ hv)]
    simp [this]

lemma mem_vars {F : Formula} {v : ℕ} : v ∈ vars F ↔ ∃ C ∈ F, ∃ l ∈ C, l.1 = v := by
  simp only [vars, (nub_spec _).2, List.mem_flatMap, List.mem_map]

/-- A word gives satisfying truth values: it is a list with one value for each variable, and
these values make the formula true. -/
def Solves (F : Formula) (y : Word) : Prop := ∃ A : List Lit, y = encodeClause A ∧
  (A.map Prod.fst).Nodup ∧ (∀ v, v ∈ A.map Prod.fst ↔ ∃ C ∈ F, ∃ l ∈ C, l.1 = v) ∧
  models F fun v => decide ((v, true) ∈ A)

lemma values_solve (hd : ∀ F, d (encodeCNF F) = true ↔ sat F) {F : Formula} (hF : sat F) :
    Solves F (encodeClause (values d F)) := by
  obtain ⟨τ, h, e⟩ := search hd (vars F) (nub_spec _).1 F [] hF
    fun C hC l hl => mem_vars.mpr ⟨C, hC, l, hl, rfl⟩
  rw [List.append_nil] at e
  have hv : (values d F).map Prod.fst = (vars F).reverse := by
    rw [values, e, List.map_reverse, List.map_map]
    congr 1
    exact List.map_id' _
  refine ⟨_, rfl, by rw [hv]; exact List.nodup_reverse.mpr (nub_spec _).1,
    fun v => by rw [hv, List.mem_reverse, mem_vars], fun C hC => ?_⟩
  obtain ⟨l, hl, t⟩ := h C hC
  refine ⟨l, hl, ?_⟩
  have hm : l.1 ∈ vars F := mem_vars.mpr ⟨C, hC, l, hl, rfl⟩
  rw [← t, values, e, Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, List.mem_reverse, List.mem_map, Prod.mk.injEq]
  exact ⟨fun ⟨v, _, h₁, h₂⟩ => h₁ ▸ h₂, fun h => ⟨l.1, hm, rfl, h⟩⟩

/-! ### The time -/

lemma poly_restrict : Poly fun q : (Formula × ℕ) × Bool => restrict q.1.1 q.1.2 q.2 := by
  refine Poly.map (α := (Formula × ℕ) × Bool)
    (l := fun q => q.1.1.filter fun C => !decide ((q.1.2, q.2) ∈ C))
    (Poly.filter (α := (Formula × ℕ) × Bool) (l := fun q => q.1.1) (by fun_prop)
      (f := fun q C => !decide ((q.1.2, q.2) ∈ C)) (Poly.mem .snd (by fun_prop)).not)
    (f := fun q C => C.filter fun l => !decide (l.1 = q.1.2)) ?_
  exact Poly.filter (α := ((Formula × ℕ) × Bool) × List Lit) (l := fun p => p.2) .snd
    (f := fun p l => !decide (l.1 = p.1.1.2)) (Poly.not (Poly.eq (by fun_prop) (by fun_prop)))

lemma poly_ask (hd : Poly d) : Poly fun q : (Formula × List Lit) × ℕ => ask d q.1 q.2 := by
  have hb : Poly fun q : (Formula × List Lit) × ℕ => d (encodeCNF (restrict q.1.1 q.2 true)) :=
    hd.comp (Poly.encodeCNF (poly_restrict.comp
      (f := fun q : (Formula × List Lit) × ℕ => ((q.1.1, q.2), true)) (by fun_prop)))
  exact Poly.prodMk
    (poly_restrict.comp (f := fun q : (Formula × List Lit) × ℕ => ((q.1.1, q.2),
      d (encodeCNF (restrict q.1.1 q.2 true)))) (.prodMk (by fun_prop) hb))
    (Poly.listCons (.prodMk .snd hb) (by fun_prop))

lemma poly_vars : Poly vars :=
  Poly.nub (Poly.flatMap (α := Formula) .id (f := fun _ C => C.map Prod.fst)
    (Poly.map (α := Formula × List Lit) .snd (f := fun _ l => l.1) (by fun_prop)))

/-- There are `n` questions about formulas that are not longer than the first one. So the search
needs polynomial time. -/
lemma poly_values (hd : Poly d) : Poly (values d) := by
  obtain ⟨q, hq⟩ := poly_vars.size
  have bound (F : Formula) (pre : List ℕ) : sz (pre.foldl (ask d) (F, [])).1 ≤ sz F ∧
      sz (pre.foldl (ask d) (F, [])).2 ≤ 7 * sz pre := by
    induction pre using List.reverseRecOn with
    | nil => simp
    | append_singleton pre v ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨(restrict_size _ _ _).trans ih.1, ?_⟩
      have h₁ : Fintype.card (Slot Lit) = 3 := rfl
      have h₂ : Fintype.card (Slot ℕ) = 1 := rfl
      simp only [ask, sz_cons, sz_append, sz_prod, sz_bool, sz_nil, h₁, h₂]
      omega
  exact (Poly.foldl (α := Formula) poly_vars (init := fun F => (F, ([] : List Lit))) (by fun_prop)
    (step := fun _ => ask d) ((poly_ask hd).comp
      (f := fun p : (Formula × (Formula × List Lit)) × ℕ => (p.1.2, p.2)) (by fun_prop))
    ⟨X + 7 * q, fun F pre hp => by
      have h := bound F pre
      have h₁ := (sz_sublist hp.sublist).trans (hq F)
      rw [sz_prod]
      simp only [eval_add, eval_X, eval_mul, eval_ofNat]
      omega⟩).snd'

/-- If SAT is in P, a machine finds satisfying truth values in polynomial time. -/
theorem find_values (h : InP satLang) : ∃ g : Word → Word, IsPolyTime g ∧
    ∀ F : Formula, encodeCNF F ∈ satLang → Solves F (g (encodeCNF F)) := by
  obtain ⟨d, hd, e⟩ := inP_iff_poly.mp h
  refine ⟨fun x => (parse x).elim [] fun F => encodeClause (values d F), Poly.isPolyTime
    (Poly.optElim (.parse .id) (.const _) (s := fun _ F => encodeClause (values d F))
      (Poly.encodeClause ((poly_values hd).comp .snd))), fun F hF => ?_⟩
  simp only [parse_encodeCNF, Option.elim_some]
  exact values_solve (fun F => (e _).symm.trans (mem_sat F)) ((mem_sat F).mp hF)

/-! ### What is true -/

/-- If one NP-complete problem is in P, then certificates can be found in polynomial time, for
each problem in NP and each way to check its certificates. The certificate is found bit by bit:
the question whether a word can be continued to a certificate is a problem in NP, so it reduces
to the complete problem. -/
theorem find_certificates {L : Language Bool} (hL : NPComplete L) (h : InP L)
    {A R : Language Bool} (hR : InP R) (p : Polynomial ℕ)
    (hA : ∀ x, x ∈ A ↔ ∃ w : Word, w.length ≤ p.eval x.length ∧ pair x w ∈ R) :
    ∃ g : Word → Word, IsPolyTime g ∧
      ∀ x ∈ A, (g x).length ≤ p.eval x.length ∧ pair x (g x) ∈ R := by
  obtain ⟨r, hr, e⟩ := inP_iff_poly.mp hR
  -- the words that can be continued
  let good (y v : Word) : Bool :=
    decide (((cut y).2 ++ v).length ≤ (List.replicate (p.eval (cut y).1.length) true).length) &&
      r (pair (cut y).1 ((cut y).2 ++ v))
  let E : Language Bool := {y | ∃ v, good y v = true}
  have hE : InNP E := by
    refine inNP_iff_poly.mpr ⟨fun q => good q.1 q.2, ?_, p, fun y => ?_⟩
    · exact (Poly.lengthLE (Poly.clock p (by fun_prop)) (by fun_prop)).and
        (hr.comp (by fun_prop))
    · refine ⟨fun ⟨v, hv⟩ => ⟨v, ?_, hv⟩, fun ⟨v, _, hv⟩ => ⟨v, hv⟩⟩
      simp only [good, List.length_append, List.length_replicate, Bool.and_eq_true,
        decide_eq_true_eq] at hv
      have h₁ := TauCeti.BitString.PairDecoder.length_fields_le y
      have h₂ : (cut y).1.length ≤ y.length := by
        simp only [cut, List.length_reverse]; omega
      have := eval_mono p h₂
      omega
  obtain ⟨c, hc, hc'⟩ := inP_iff_poly.mp (NpFacts.inP_of_reducible
    (npHard_iff.mp (npComplete_iff.mp hL).2 E hE) h)
  have hcont (x u : Word) : c (pair x u) = true ↔
      ∃ v, (u ++ v).length ≤ p.eval x.length ∧ r (pair x (u ++ v)) = true := by
    rw [← hc']
    change (∃ v, good (pair x u) v = true) ↔ _
    simp [good]
  let F (s : Word × Word) : Word × Word := (s.1, if r (pair s.1 s.2) then s.2 else
    if c (pair s.1 (s.2 ++ [true])) then s.2 ++ [true] else s.2 ++ [false])
  have hF : Poly F := by
    have h₁ : Poly fun s : Word × Word => r (pair s.1 s.2) := hr.comp (by fun_prop)
    have h₂ : Poly fun s : Word × Word => c (pair s.1 (s.2 ++ [true])) := hc.comp (by fun_prop)
    exact Poly.fst.prodMk (h₁.ite .snd (h₂.ite (by fun_prop) (by fun_prop)))
  have fst (x : Word) (i : ℕ) : (F^[i] (x, [])).1 = x := by
    induction i with
    | zero => rfl
    | succ i ih => rw [iterate_succ_apply']; exact ih
  have len (x : Word) (i : ℕ) : (F^[i] (x, [])).2.length ≤ i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [iterate_succ_apply']
      generalize F^[i] (x, []) = s at ih
      simp only [F]
      split_ifs
      · omega
      all_goals rw [List.length_append, List.length_singleton]; omega
  have hrun := (Poly.iterate (α := Word) (init := fun x => (x, ([] : Word))) (by fun_prop) hF
    (c := fun x => List.replicate (p.eval x.length) true) (Poly.clock p .id)
    ⟨X + p, fun x i hi => by
      have h₁ := len x i
      rw [List.length_replicate] at hi
      simp only [sz_prod, sz_word, fst, eval_add, eval_X]
      omega⟩).snd'
  refine ⟨_, hrun.isPolyTime, fun x hx => ?_⟩
  rw [List.length_replicate]
  refine ⟨len x _, (e _).mpr ?_⟩
  -- the word can be continued after each step, and it grows until it is a certificate
  have inv (i : ℕ) : (∃ v, ((F^[i] (x, [])).2 ++ v).length ≤ p.eval x.length ∧
      r (pair x ((F^[i] (x, [])).2 ++ v)) = true) ∧
      (r (pair x (F^[i] (x, [])).2) = true ∨ (F^[i] (x, [])).2.length = i) := by
    induction i with
    | zero =>
      obtain ⟨w, hw, h⟩ := (hA x).mp hx
      exact ⟨⟨w, hw, (e _).mp h⟩, .inr rfl⟩
    | succ i ih =>
      rw [iterate_succ_apply']
      have hfst := fst x i
      generalize F^[i] (x, []) = s at ih hfst
      obtain ⟨y, u⟩ := s
      obtain rfl : y = x := hfst
      obtain ⟨⟨v, hv, h₁⟩, h₂⟩ := ih
      by_cases h₃ : r (pair y u) = true
      · simp only [F, h₃, ite_true]
        exact ⟨⟨v, hv, h₁⟩, .inl trivial⟩
      · have hl := h₂.resolve_left h₃
        by_cases h₄ : c (pair y (u ++ [true])) = true
        · simp only [F, h₃, h₄, ite_true]
          exact ⟨(hcont _ _).mp h₄, .inr (by simpa using hl)⟩
        · simp only [F, h₃, h₄]
          refine ⟨?_, .inr (by simpa using hl)⟩
          match v with
          | [] => exact absurd (by simpa using h₁) h₃
          | true :: v => exact absurd ((hcont _ _).mpr ⟨v, by simpa using hv, by simpa using h₁⟩) h₄
          | false :: v => exact ⟨v, by simpa using hv, by simpa using h₁⟩
  obtain ⟨⟨v, hv, h₁⟩, h₂⟩ := inv (p.eval x.length)
  rcases h₂ with h₂ | h₂
  · exact h₂
  · rw [List.length_append, h₂] at hv
    obtain rfl : v = [] := List.eq_nil_of_length_eq_zero (by omega)
    simpa using h₁

/-- logic.complexity.false-search.witness. The claim is refuted, and the part "What is true": the
same holds for the certificates of every NP-complete problem in P. -/
theorem refuted :
    ¬ (InP satLang ∧ ¬ ∃ g : Word → Word, IsPolyTime g ∧
      ∀ F : Formula, encodeCNF F ∈ satLang → Solves F (g (encodeCNF F))) ∧
    ∀ L : Language Bool, NPComplete L → InP L → ∀ R : Language Bool, InP R → ∀ p : Polynomial ℕ,
      (∀ x, x ∈ L ↔ ∃ w : Word, w.length ≤ p.eval x.length ∧ pair x w ∈ R) →
      ∃ g : Word → Word, IsPolyTime g ∧
        ∀ x ∈ L, (g x).length ≤ p.eval x.length ∧ pair x (g x) ∈ R :=
  ⟨fun ⟨h, h'⟩ => h' (find_values h), fun _ hL h _ hR p hA => find_certificates hL h hR p hA⟩

end Arche.Lessons.Complexity.FalseSearch
