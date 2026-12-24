import Arche.Lessons.SumCheck.IP
import Arche.Lessons.RandomBits.PolyTime

/-!
# Verifiers without random choices (x.logic.interactive.no-coins)

The interactive proofs are those of `SumCheck.IP`, with verifiers computed by machines in polynomial
time. The problems that have such a proof with a verifier who never makes a random choice are
exactly the problems in `NP`.
-/

namespace Arche.Lessons.ZeroKnowledge.NoCoins

open Function Polynomial TauCeti.Computability Arche.Lessons.Complexity
open Arche.Lessons.SumCheck.IP
open Arche.Lessons.RandomBits.PolyTime (poly_take)

/-- The verifier makes no random choices. -/
def NoChoice (V : Verifier) : Prop := ∀ k M, V.act k ≠ .choose M

/-- The problems with an interactive proof in which the verifier makes no random choices. -/
def IPwithoutCoins : Set (Language Bool) :=
  {L | ∃ V : Verifier, NoChoice V ∧
    (∀ x, x ∈ L → ∃ P : Prover, 2 / 3 ≤ V.accepts P x) ∧
    (∀ x, x ∉ L → ∀ P : Prover, V.accepts P x ≤ 1 / 3)}

/-! ### Step 1: the conversation as a certificate -/

/-- Carry out the algorithm of the verifier and give him the entries of `as` as answers. -/
def replay (act : Known → Action) (B : ℕ) (x : Word) : ℕ → List Word → List Word → Bool
  | 0, _, _ => false
  | t + 1, as, ms => match act (x, [], ms) with
    | .stop b => b
    | .choose _ => false
    | .send w => replay act B x t as.tail (ms ++ [w, (as.headD []).take B])

/-- The prover whose `i`-th answer is the `i`-th entry of the list, whatever has been said. -/
def reciter (as : List Word) : Prover := fun _ ms => as.getD (ms.length / 2) []

variable {act : Known → Action} {B : ℕ} {x : Word}

/-- The whole conversation with a given prover is determined, and its probability is `0` or `1`. -/
lemma win_zero_one (hact : ∀ k M, act k ≠ .choose M) (P : Prover) (t : ℕ) (ms : List Word) :
    win act P B x t [] ms = 0 ∨ win act P B x t [] ms = 1 := by
  induction t generalizing ms with
  | zero => exact .inl rfl
  | succ t ih =>
    cases h : act (x, [], ms) with
    | stop b => rw [win_stop h]; cases b <;> simp
    | send w => rw [win_send h]; exact ih _
    | choose M => exact (hact _ _ h).elim

/-- If the verifier accepts with some prover, the answers that he reads are a certificate. -/
lemma certificate (hact : ∀ k M, act k ≠ .choose M) (P : Prover) (t : ℕ) (ms : List Word)
    (h : win act P B x t [] ms ≠ 0) :
    ∃ as : List Word, as.length ≤ t ∧ (∀ a ∈ as, a.length ≤ B) ∧ replay act B x t as ms = true := by
  induction t generalizing ms with
  | zero => exact (h rfl).elim
  | succ t ih =>
    cases ha : act (x, [], ms) with
    | stop b =>
      rw [win_stop ha] at h
      refine ⟨[], by simp, by simp, ?_⟩
      cases b
      · simp at h
      · simp [replay, ha]
    | send w =>
      rw [win_send ha] at h
      obtain ⟨as, h₁, h₂, h₃⟩ := ih _ h
      refine ⟨(P x (ms ++ [w])).take B :: as, by simpa using h₁, ?_, ?_⟩
      · rintro a (_ | ⟨_, m⟩)
        · simp
        · exact h₂ a m
      · simpa [replay, ha, List.take_take] using h₃
    | choose M => exact (hact _ _ ha).elim

/-- If a list is accepted, the verifier accepts with the prover who recites it. -/
lemma recite (as : List Word) (t i : ℕ) (ms : List Word) (hi : ms.length = 2 * i)
    (h : replay act B x t (as.drop i) ms = true) : win act (reciter as) B x t [] ms = 1 := by
  induction t generalizing ms i with
  | zero => simp [replay] at h
  | succ t ih =>
    cases ha : act (x, [], ms) with
    | stop b => rw [win_stop ha]; simpa [replay, ha] using h
    | send w =>
      rw [win_send ha]
      have e : reciter as x (ms ++ [w]) = (as.drop i).headD [] := by
        have : (2 * i + 1) / 2 = i := by omega
        simp [reciter, hi, this, List.headD_eq_head?_getD, List.getD_eq_getElem?_getD]
      rw [e]
      refine ih (i + 1) _ (by simp [hi]; omega) ?_
      simpa [replay, ha] using h
    | choose M => simp [replay, ha] at h

/-! The check of a certificate in polynomial time: one pass of the loop is one action. -/

/-- The word `x`, a word of length `B`, the messages, the remaining answers, the verdict. -/
abbrev Run := Word × Word × List Word × List Word × Option Bool

/-- One action. -/
def pass (act : Known → Action) (s : Run) : Run :=
  if s.2.2.2.2.isSome then s else
    let T := (act (s.1, [], s.2.2.1)).triple
    if T.1 == some true then
      (s.1, s.2.1, s.2.2.1 ++ [T.2.2, (s.2.2.2.1.headD []).take s.2.1.length], s.2.2.2.1.tail, none)
    else (s.1, s.2.1, s.2.2.1, s.2.2.2.1, some (T.1 == some false && T.2.2.head? == some true))

lemma pass_done (b : Word) (ms as : List Word) (v : Bool) (t : ℕ) :
    (pass act)^[t] (x, b, ms, as, some v) = (x, b, ms, as, some v) :=
  iterate_fixed (by simp [pass]) t

lemma pass_run (b : Word) (t : ℕ) (ms as : List Word) :
    ((pass act)^[t] (x, b, ms, as, none)).2.2.2.2 = some true ↔
      replay act b.length x t as ms = true := by
  induction t generalizing ms as with
  | zero => simp [replay]
  | succ t ih =>
    rw [iterate_succ_apply]
    cases ha : act (x, [], ms) with
    | stop v =>
      have : pass act (x, b, ms, as, none) = (x, b, ms, as, some v) := by
        simp [pass, ha, Action.triple]
      rw [this, pass_done]; simp [replay, ha]
    | send w =>
      have : pass act (x, b, ms, as, none) =
          (x, b, ms ++ [w, (as.headD []).take b.length], as.tail, none) := by
        simp [pass, ha, Action.triple]
      rw [this, ih]; simp [replay, ha]
    | choose M =>
      have : pass act (x, b, ms, as, none) = (x, b, ms, as, some false) := by
        simp [pass, ha, Action.triple]
      rw [this, pass_done]; simp [replay, ha]

/-- Messages stay short, because the verifier keeps to his bound whatever the answers are. -/
lemma pass_size (b : Word) (t : ℕ) (ms as : List Word) (h : Ends act b.length x t [] ms) (i : ℕ)
    (hi : i ≤ t) : let s := (pass act)^[i] (x, b, ms, as, none)
      s.1 = x ∧ s.2.1 = b ∧ sz s.2.2.1 ≤ sz ms + i * (4 * b.length + 4) ∧
        sz s.2.2.2.1 ≤ sz as := by
  induction i generalizing t ms as with
  | zero => simp
  | succ i ih =>
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    rw [iterate_succ_apply]
    have grow : sz ms ≤ sz ms + (i + 1) * (4 * b.length + 4) := Nat.le_add_right _ _
    cases ha : act (x, [], ms) with
    | stop v =>
      have : pass act (x, b, ms, as, none) = (x, b, ms, as, some v) := by
        simp [pass, ha, Action.triple]
      rw [this, pass_done]; exact ⟨rfl, rfl, grow, le_rfl⟩
    | send w =>
      have : pass act (x, b, ms, as, none) =
          (x, b, ms ++ [w, (as.headD []).take b.length], as.tail, none) := by
        simp [pass, ha, Action.triple]
      rw [this]
      obtain ⟨hw, hn⟩ := (ends_send ha).mp h
      have ht : ((as.headD []).take b.length).length ≤ b.length := by simp
      obtain ⟨h₁, h₂, h₃, h₄⟩ := ih t _ as.tail (hn _ ht) (by omega)
      have c : Fintype.card (Slot Word) = 1 := rfl
      refine ⟨h₁, h₂, h₃.trans ?_, h₄.trans (sz_sublist (List.tail_sublist as))⟩
      rw [sz_append, sz_cons, sz_cons, sz_nil, sz_word, sz_word, c, add_mul, one_mul]
      omega
    | choose M =>
      have : pass act (x, b, ms, as, none) = (x, b, ms, as, some false) := by
        simp [pass, ha, Action.triple]
      rw [this, pass_done]; exact ⟨rfl, rfl, grow, le_rfl⟩

lemma poly_triple : Poly Action.triple := fun u => ⟨_, TauCeti.BitPrinter.isPoly_arg u, fun _ => rfl⟩

lemma poly_headD {α : Type} [Coded α] {l : α → List Word} (hl : Poly l) :
    Poly fun a => (l a).headD [] := by
  have h := (poly_uncons.comp hl).optElim (.const []) (s := fun _ q => q.1) (by fun_prop)
  convert h using 2 with a
  cases l a <;> rfl

lemma poly_tail {α : Type} [Coded α] {l : α → List Word} (hl : Poly l) :
    Poly fun a => (l a).tail := by
  have h := (poly_uncons.comp hl).optElim (.const []) (s := fun _ q => q.2) (by fun_prop)
  convert h using 2 with a
  cases l a <;> rfl

lemma poly_pass (h : Poly act) : Poly (pass act) := by
  have hT : Poly fun s : Run => (act (s.1, [], s.2.2.1)).triple :=
    poly_triple.comp (h.comp (by fun_prop))
  have h₁ : Poly fun s : Run => (act (s.1, [], s.2.2.1)).triple.1 == some true :=
    (Poly.ofFin (· == some true)).comp hT.fst'
  have h₂ : Poly fun s : Run => (act (s.1, [], s.2.2.1)).triple.1 == some false :=
    (Poly.ofFin (· == some false)).comp hT.fst'
  have h₃ : Poly fun s : Run => (act (s.1, [], s.2.2.1)).triple.2.2.head? == some true :=
    (Poly.ofFin (· == some true)).comp hT.snd'.snd'.head?
  have h₄ : Poly fun s : Run => (s.2.2.2.1.headD []).take s.2.1.length :=
    poly_take (by fun_prop) (poly_headD (by fun_prop))
  have h₅ : Poly fun s : Run => s.2.2.2.1.tail := poly_tail (by fun_prop)
  have h₆ : Poly fun s : Run => s.2.2.2.2.isSome := (Poly.ofFin Option.isSome).comp (by fun_prop)
  refine h₆.ite .id (h₁.ite ?_ ?_)
  · exact Poly.prodMk (by fun_prop) (Poly.prodMk (by fun_prop) (Poly.prodMk
      (Poly.listAppend (by fun_prop) (hT.snd'.snd'.listCons (h₄.listCons (.const _))))
      (h₅.prodMk (.const _))))
  · exact Poly.prodMk (by fun_prop) (Poly.prodMk (by fun_prop) (Poly.prodMk (by fun_prop)
      (Poly.prodMk (by fun_prop) ((Poly.ofFin some).comp (h₂.and h₃)))))

/-- Step 1: a verifier without random choices gives a problem in `NP`. -/
theorem step_one {L : Language Bool} (h : L ∈ IPwithoutCoins) : InNP L := by
  obtain ⟨V, hV, yes, no⟩ := h
  let b (x : Word) : Word := List.replicate (V.q.eval x.length) true
  have hb (x : Word) : (b x).length = V.q.eval x.length := by simp [b]
  let start (p : Word × Word) : Run := (p.1, b p.1, [], readList p.2, none)
  let d (p : Word × Word) : Bool :=
    ((pass V.act)^[(b p.1).length] (start p)).2.2.2.2 == some true
  have hd : Poly d := by
    have hs : Poly start := by
      have : Poly fun p : Word × Word => b p.1 := Poly.clock V.q (by fun_prop)
      exact Poly.prodMk (by fun_prop) (this.prodMk (by fun_prop))
    obtain ⟨r, hr⟩ := (show Poly fun p : Word × Word => readList p.2 by fun_prop).size
    obtain ⟨c, hc⟩ := fin_size (Option Bool)
    have loop := Poly.iterate hs (poly_pass V.poly) (c := fun p : Word × Word => b p.1)
      (Poly.clock V.q (by fun_prop)) ⟨X + V.q + V.q * (4 * V.q + 4) + r + C c, fun p i hi => by
        obtain ⟨h₁, h₂, h₃, h₄⟩ := pass_size (b p.1) _ [] (readList p.2)
          (by rw [hb]; exact V.ends p.1) i (by simpa [hb] using hi)
        have h₅ := hc ((pass V.act)^[i] (start p)).2.2.2.2
        have h₆ := hr p
        have h₇ : i * (4 * (b p.1).length + 4) ≤
            V.q.eval (sz p) * (4 * V.q.eval (sz p) + 4) := by
          have : (b p.1).length ≤ V.q.eval (sz p) := by
            rw [hb]; exact eval_mono _ (by simp)
          gcongr
          exact hi.trans this
        have h₈ : V.q.eval p.1.length ≤ V.q.eval (sz p) := eval_mono _ (by simp)
        have h₉ : p.1.length ≤ sz p := by simp
        change sz ((pass V.act)^[i] (p.1, b p.1, [], readList p.2, none)) ≤ _
        simp only [start] at h₅
        rw [sz_nil, zero_add] at h₃
        rw [sz_prod, sz_prod, sz_prod, sz_prod, h₁, h₂, sz_word, sz_word, hb]
        simp only [eval_add, eval_mul, eval_X, eval_C, eval_ofNat]
        omega⟩
    exact (Poly.ofFin (· == some true)).comp loop.snd'.snd'.snd'.snd'
  have key (x w : Word) : d (x, w) = true ↔
      replay V.act (V.q.eval x.length) x (V.q.eval x.length) (readList w) [] = true := by
    have := pass_run (act := V.act) (x := x) (b x) (b x).length [] (readList w)
    rw [hb] at this
    simp only [d, start, beq_iff_eq, hb]
    exact this
  refine inNP_iff_poly.mpr ⟨d, hd, V.q * (2 * V.q + 3) + 1, fun x => ?_⟩
  constructor
  · intro hx
    obtain ⟨P, hP⟩ := yes x hx
    have pos : win V.act P (V.q.eval x.length) x (V.q.eval x.length) [] [] ≠ 0 := by
      intro e
      change 2 / 3 ≤ win _ _ _ _ _ _ _ at hP
      rw [e] at hP; norm_num at hP
    obtain ⟨as, h₁, h₂, h₃⟩ := certificate hV P _ [] pos
    refine ⟨listWord as, ?_, by rw [key, readList_listWord]; exact h₃⟩
    have len (l : List Word) (B : ℕ) (hl : ∀ a ∈ l, a.length ≤ B) :
        (listWord l).length ≤ l.length * (2 * B + 3) + 1 := by
      induction l with
      | nil => simp [listWord]
      | cons a l ih =>
        have h₁ := ih fun c hc => hl c (List.mem_cons_of_mem _ hc)
        have h₂ := hl a List.mem_cons_self
        simp only [listWord, TauCeti.BitString.length_encodeList, List.map_cons, List.sum_cons,
          TauCeti.BitString.length_delim, List.length_cons, add_mul, one_mul] at h₁ ⊢
        omega
    refine (len as _ h₂).trans ?_
    simp only [eval_add, eval_mul, eval_ofNat, eval_one]
    gcongr
  · rintro ⟨w, -, hw⟩
    by_contra hx
    have h₁ := recite (readList w) _ 0 [] rfl ((key x w).mp hw)
    have h₂ := no x hx (reciter (readList w))
    change win _ _ _ _ _ _ _ ≤ _ at h₂
    rw [h₁] at h₂; norm_num at h₂

/-! ### Step 2: the certificate as a message -/

/-- The verifier asks once and checks the answer, which must not be longer than `p(|x|)`. -/
def asker (d : Word × Word → Bool) (p : Polynomial ℕ) (k : Known) : Action :=
  (k.2.2[1]?).elim (.send []) fun a => .stop (decide (a.length ≤ p.eval k.1.length) && d (k.1, a))

/-- Step 2: every problem in `NP` has an interactive proof without random choices. -/
theorem step_two {L : Language Bool} (h : InNP L) : L ∈ IPwithoutCoins := by
  obtain ⟨d, hd, p, hL⟩ := inNP_iff_poly.mp h
  have poly : Poly (asker d p) := by
    refine Poly.optElim (o := fun k : Known => k.2.2[1]?)
      (Poly.get (i := fun _ => [true]) (by fun_prop) (.const _)) (poly_send (.const []))
      (s := fun k a => .stop (decide (a.length ≤ p.eval k.1.length) && d (k.1, a))) (poly_stop ?_)
    have h₁ : Poly fun q : Known × Word =>
        decide (q.2.length ≤ (List.replicate (p.eval q.1.1.length) true).length) :=
      Poly.lengthLE (Poly.clock p (by fun_prop)) (by fun_prop)
    simp only [List.length_replicate] at h₁
    exact h₁.and (hd.comp (f := fun q : Known × Word => (q.1.1, q.2)) (by fun_prop))
  have first (x : Word) : asker d p (x, [], []) = .send [] := rfl
  have second (x a : Word) : asker d p (x, [], [] ++ [[], a]) =
      .stop (decide (a.length ≤ p.eval x.length) && d (x, a)) := rfl
  have two (x : Word) : (p + 2).eval x.length = p.eval x.length + 1 + 1 := by simp
  let V : Verifier := ⟨asker d p, poly, p + 2, fun x => by
    rw [two, ends_send (first x)]
    exact ⟨by simp, fun a _ => ends_stop (second x a)⟩⟩
  have acc (P : Prover) (x : Word) : V.accepts P x = if (decide
      (((P x [[]]).take ((p + 2).eval x.length)).length ≤ p.eval x.length) &&
        d (x, (P x [[]]).take ((p + 2).eval x.length))) = true then 1 else 0 := by
    change win (asker d p) P ((p + 2).eval x.length) x ((p + 2).eval x.length) [] [] = _
    generalize hB : (p + 2).eval x.length = B
    conv_lhs => arg 5; rw [← hB, two]
    rw [win_send (first x), win_stop (second x _)]
    rfl
  refine ⟨V, fun k M => ?_, fun x hx => ?_, fun x hx P => ?_⟩
  · change asker d p k ≠ _
    unfold asker
    cases k.2.2[1]? <;> simp
  · obtain ⟨w, hw, h⟩ := (hL x).mp hx
    refine ⟨fun _ _ => w, ?_⟩
    rw [acc, List.take_of_length_le (by rw [two]; omega)]
    simp [hw, h]; norm_num
  · rw [acc]
    split_ifs with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact (hx ((hL x).mpr ⟨_, h⟩)).elim
    · norm_num

/-- x.logic.interactive.no-coins.solution: the problems that have an interactive proof with a
verifier without random choices are exactly the problems in `NP`. -/
theorem solution (L : Language Bool) : L ∈ IPwithoutCoins ↔ InNP L := ⟨step_one, step_two⟩

end Arche.Lessons.ZeroKnowledge.NoCoins
