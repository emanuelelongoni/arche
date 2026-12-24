import Arche.Lessons.Complexity.Shared

/-!
# First facts about NP

Machines are Mathlib's finite stack machines `FinTM2`, with TauCeti's classes `InP`, `InNP` and
reductions `PolyTimeReducible`. EXP is defined with the same machines.
-/

namespace Arche.Lessons.Complexity.NpFacts

open Function Polynomial Turing TauCeti.Computability
open TauCeti.BitString (pair)
open Loops (Word)

/-- A machine decides `L` in time `t`: on each word `x` it stops after at most `t |x|` steps, and
it writes the word `1` exactly if `x` belongs to `L`. -/
def DecidedIn (L : Language Bool) (t : ℕ → ℕ) : Prop :=
  ∃ f : Word → Word, ∃ M : TM2ComputableInTime (id : Word → Word) id f,
    (∀ n, M.time n ≤ t n) ∧ ∀ x, x ∈ L ↔ f x = [true]

/-- EXP: problems that are decided in time `2 ^ (C (n + 1) ^ k)`. -/
def InEXP (L : Language Bool) : Prop := ∃ C k : ℕ, DecidedIn L fun n => 2 ^ (C * (n + 1) ^ k)

/-- P in the form of the definition: problems that are decided in time `C (n + 1) ^ k`. -/
theorem inP_iff_decidedIn {L : Language Bool} :
    InP L ↔ ∃ C k : ℕ, DecidedIn L fun n => C * (n + 1) ^ k := by
  rw [inP_iff]
  constructor
  · rintro ⟨f, hf, h⟩
    obtain ⟨M⟩ := isPolyTime_iff.mp hf
    obtain ⟨C, k, hC⟩ := poly_le_pow M.time
    exact ⟨C, k, f, M.toTM2ComputableInTime, hC, h⟩
  · rintro ⟨C, k, f, M, hM, h⟩
    refine ⟨f, isPolyTime_iff.mpr ⟨⟨M.toTM2ComputableAux, Polynomial.C C * (X + 1) ^ k,
      fun x => ?_⟩⟩, h⟩
    have o := M.outputsFun x
    exact ⟨o.toEvalsTo, o.steps_le_m.trans (by simpa using hM x.length)⟩

/-- NP in the form of the definition, with the bound `C (|x| + 1) ^ k` for the certificates. -/
theorem inNP_iff_pow {L : Language Bool} :
    InNP L ↔ ∃ R : Language Bool, InP R ∧ ∃ C k : ℕ, ∀ x,
      x ∈ L ↔ ∃ w : Word, w.length ≤ C * (x.length + 1) ^ k ∧ pair x w ∈ R := by
  constructor
  · intro h
    obtain ⟨d, hd, p, h⟩ := inNP_iff_poly.mp h
    obtain ⟨C, k, hC⟩ := poly_le_pow p
    let e (y : Word) : Bool := d (cut y) &&
      decide ((cut y).2.length ≤ (List.replicate (p.eval (cut y).1.length) true).length)
    have he : Poly e := (hd.comp (by fun_prop)).and
      (Poly.lengthLE (Poly.clock p (by fun_prop)) (by fun_prop))
    refine ⟨{y | e y = true}, inP_iff_poly.mpr ⟨e, he, fun _ => Iff.rfl⟩, C, k, fun x => ?_⟩
    rw [h]
    constructor
    · rintro ⟨w, hw, hx⟩
      refine ⟨w, hw.trans (hC _), ?_⟩
      change e (pair x w) = true
      simp [e, hx, hw]
    · rintro ⟨w, -, hx⟩
      replace hx : e (pair x w) = true := hx
      simp only [e, cut_pair, List.length_replicate, Bool.and_eq_true, decide_eq_true_eq] at hx
      exact ⟨w, hx.2, hx.1⟩
  · rintro ⟨R, hR, C, k, h⟩
    exact inNP_iff.mpr ⟨R, hR, Polynomial.C C * (X + 1) ^ k, by simpa using h⟩

/-! ### All words, one after the other -/

/-- The word after `w`: first by length, and words of one length as binary counters. -/
def next : Word → Word
  | [] => [false]
  | false :: w => true :: w
  | true :: w => false :: next w

/-- The number of words before `w`. -/
def place : Word → ℕ
  | [] => 0
  | false :: w => 2 * place w + 1
  | true :: w => 2 * place w + 2

lemma place_next (w : Word) : place (next w) = place w + 1 := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [next, place, ih]; omega

lemma place_inj : Injective place := by
  intro v w h
  induction v generalizing w with
  | nil => cases w with
    | nil => rfl
    | cons c w => cases c <;> simp [place] at h
  | cons b v ih => cases w with
    | nil => cases b <;> simp [place] at h
    | cons c w =>
      cases b <;> cases c <;> simp only [place] at h
      · rw [ih (w := w) (by omega)]
      · omega
      · omega
      · rw [ih (w := w) (by omega)]

lemma place_run (i : ℕ) : place (next^[i] []) = i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply', place_next, ih]

lemma run_place (w : Word) : next^[place w] [] = w := place_inj (place_run _)

lemma place_bounds (w : Word) : 2 ^ w.length ≤ place w + 1 ∧ place w + 1 < 2 ^ (w.length + 1) := by
  induction w with
  | nil => simp [place]
  | cons b w ih =>
    rw [List.length_cons, pow_succ, pow_succ 2 (w.length + 1)]
    cases b <;> simp only [place] <;> omega

/-- There are fewer than `2 ^ (m + 1)` words of length at most `m`, and they come first. -/
lemma short_iff (w : Word) (m : ℕ) : w.length ≤ m ↔ place w < 2 ^ (m + 1) - 1 := by
  obtain ⟨h₁, h₂⟩ := place_bounds w
  constructor
  · intro h
    have := Nat.pow_le_pow_right (n := 2) (by omega) (Nat.succ_le_succ h)
    simp only [Nat.succ_eq_add_one] at this
    omega
  · intro h
    by_contra hlt
    have := Nat.pow_le_pow_right (n := 2) (by omega) (show m + 1 ≤ w.length by omega)
    omega

lemma poly_next : Poly next := by
  let step (_ : Word) (s : Bool × Word) (b : Bool) : Bool × Word := (s.1 && b, (s.1 != b) :: s.2)
  have hs : Poly fun p : (Word × (Bool × Word)) × Bool => step p.1.1 p.1.2 p.2 := by
    have : Poly fun p : (Word × (Bool × Word)) × Bool => (p.1.2.1 != p.2) :=
      Poly.not (Poly.beq (by fun_prop) (by fun_prop))
    exact Poly.prodMk (by fun_prop) (this.cons (by fun_prop))
  have len (a : Word) (w : Word) (s : Bool × Word) :
      (w.foldl (step a) s).2.length = s.2.length + w.length := by
    induction w generalizing s with
    | nil => rfl
    | cons b w ih => rw [List.foldl_cons, ih]; simp [step]; omega
  have h := Poly.foldWord (α := Word) (x := fun w => w) .id
    (init := fun _ => ((true, []) : Bool × Word)) (.const _) hs ⟨X + C 2, fun w pre hp => by
      have h₁ := len w pre (true, [])
      have h₂ := hp.length_le
      simp only [sz_prod, sz_bool, sz_word, h₁, eval_add, eval_X, eval_C, List.length_nil]
      omega⟩
  have h' := (h.snd'.reverse).append (h.fst'.ite (.const ([false] : Word)) (.const []))
  convert h' using 2 with w
  have still (a : Word) (w acc : Word) :
      w.foldl (step a) (false, acc) = (false, w.reverse ++ acc) := by
    induction w generalizing acc with
    | nil => rfl
    | cons b w ih => rw [List.foldl_cons]; simpa [step] using ih (b :: acc)
  have run (a : Word) (w acc : Word) : (w.foldl (step a) (true, acc)).2.reverse ++
      (if (w.foldl (step a) (true, acc)).1 then [false] else []) = acc.reverse ++ next w := by
    induction w generalizing acc with
    | nil => simp [next]
    | cons b w ih =>
      rw [List.foldl_cons]
      cases b
      · have : step a (true, acc) false = (false, true :: acc) := rfl
        rw [this, still a]; simp [next]
      · have : step a (true, acc) true = (true, false :: acc) := rfl
        rw [this, ih]; simp [next]
  simpa using (run w w []).symm

/-! ### Step 1 -/

/-- Each problem in P has empty certificates: take `R = {(x, w) : x ∈ L}`. -/
theorem p_subset_np {L : Language Bool} (h : InP L) : InNP L := by
  obtain ⟨d, hd, e⟩ := inP_iff_poly.mp h
  exact inNP_iff_poly.mpr ⟨fun p => d p.1, hd.comp .fst, 0, fun x =>
    ⟨fun hx => ⟨[], by simp, (e x).mp hx⟩, fun ⟨_, _, hx⟩ => (e x).mpr hx⟩⟩

/-- The machine tries all words of length at most `m = p |x|`. It makes fewer than `2 ^ (m + 1)`
passes, each of polynomial length. -/
theorem np_subset_exp {L : Language Bool} (h : InNP L) : InEXP L := by
  obtain ⟨d, hd, p, e⟩ := inNP_iff_poly.mp h
  let init (x : Word) : Word × Word × Word × Bool :=
    (x, List.replicate (p.eval x.length) true, [], false)
  let F (s : Word × Word × Word × Bool) : Word × Word × Word × Bool :=
    (s.1, s.2.1, next s.2.2.1, s.2.2.2 || d (s.1, s.2.2.1))
  let go (s : Word × Word × Word × Bool) : Bool := decide (s.2.2.1.length ≤ s.2.1.length)
  let N (x : Word) : ℕ := 2 ^ (p.eval x.length + 1) - 1
  have run (x : Word) (i : ℕ) : F^[i] (init x) = (x, List.replicate (p.eval x.length) true,
      next^[i] [], decide (∃ j < i, d (x, next^[j] []) = true)) := by
    induction i with
    | zero => simp [init]
    | succ i ih =>
      rw [iterate_succ_apply', ih, iterate_succ_apply']
      simp only [F, Prod.mk.injEq, true_and]
      rw [Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, decide_eq_true_eq, Nat.lt_succ_iff_lt_or_eq]
      constructor
      · rintro (⟨j, hj, h⟩ | h)
        exacts [⟨j, .inl hj, h⟩, ⟨i, .inr rfl, h⟩]
      · rintro ⟨j, hj | rfl, h⟩
        exacts [.inl ⟨j, hj, h⟩, .inr h]
  have hF : Poly F := by
    have h₁ : Poly fun s : Word × Word × Word × Bool => next s.2.2.1 :=
      poly_next.comp (by fun_prop)
    have h₂ : Poly fun s : Word × Word × Word × Bool => d (s.1, s.2.2.1) :=
      hd.comp (by fun_prop)
    exact Poly.prodMk (by fun_prop) (Poly.prodMk (by fun_prop)
      (h₁.prodMk (Poly.or (by fun_prop) h₂)))
  have hinit : Poly init := Poly.prodMk .id ((Poly.clock p .id).prodMk (.const _))
  obtain ⟨q, M, hM⟩ := longRun hinit hF (go := go) (Poly.lengthLE (by fun_prop) (by fun_prop))
    (out := fun s => [s.2.2.2]) (Poly.bit.comp (by fun_prop)) N
    (fun n => 2 ^ (p.eval n + 1) - 1) (fun _ => le_rfl)
    (fun x i hi => by
      simp only [go, run, List.length_replicate, decide_eq_true_eq]
      rw [short_iff, place_run]; exact hi)
    (fun x => by
      simp only [go, run, List.length_replicate, decide_eq_false_iff_not]
      rw [short_iff, place_run]; exact lt_irrefl _)
    (X + 2 * p + 3) (fun x i hi => by
      have h₁ : (next^[i] []).length ≤ p.eval x.length + 1 := by
        rw [short_iff, place_run]
        have := pow_succ 2 (p.eval x.length + 1)
        have := Nat.one_le_two_pow (n := p.eval x.length + 1)
        simp only [N] at hi
        omega
      rw [run]
      simp only [sz_prod, sz_word, sz_bool, List.length_replicate, eval_add, eval_mul, eval_X,
        eval_ofNat]
      omega)
  obtain ⟨C, k, hC⟩ := poly_le_pow (p + 1 + q)
  refine ⟨C, k, _, M, fun n => ?_, fun x => ?_⟩
  · rw [hM, Nat.sub_add_cancel Nat.one_le_two_pow]
    calc 2 ^ (p.eval n + 1) * q.eval n ≤ 2 ^ (p.eval n + 1) * 2 ^ q.eval n :=
          Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
      _ = 2 ^ ((p + 1 + q).eval n) := by rw [← pow_add]; simp
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (hC n)
  · rw [e, run]
    simp only [List.cons.injEq, and_true, decide_eq_true_eq]
    constructor
    · rintro ⟨w, hw, hx⟩
      exact ⟨place w, (short_iff _ _).mp hw, by rwa [run_place]⟩
    · rintro ⟨j, hj, hx⟩
      exact ⟨_, (short_iff _ _).mpr (by rwa [place_run]), hx⟩

/-! ### Step 2 -/

/-- Two reductions can be composed. The second machine is run on the word that the first one has
written; this word has polynomial length. -/
theorem reduction_trans {L L' L'' : Language Bool} (h : PolyTimeReducible L L')
    (h' : PolyTimeReducible L' L'') : PolyTimeReducible L L'' := by
  obtain ⟨g, hg, e⟩ := reducible_iff_poly.mp h
  obtain ⟨g', hg', e'⟩ := reducible_iff_poly.mp h'
  exact reducible_iff_poly.mpr ⟨fun x => g' (g x), hg'.comp hg, fun x => (e x).trans (e' _)⟩

theorem inP_of_reducible {L L' : Language Bool} (h : PolyTimeReducible L L') (h' : InP L') :
    InP L := by
  obtain ⟨g, hg, e⟩ := reducible_iff_poly.mp h
  obtain ⟨d, hd, e'⟩ := inP_iff_poly.mp h'
  exact inP_iff_poly.mpr ⟨fun x => d (g x), hd.comp hg, fun x => (e x).trans (e' _)⟩

/-! ### Step 3 -/

theorem p_eq_np {L : Language Bool} (h : NPComplete L) (h' : InP L) :
    {A : Language Bool | InP A} = {A | InNP A} := by
  ext A
  exact ⟨p_subset_np, fun hA => inP_of_reducible (npHard_iff.mp (npComplete_iff.mp h).2 A hA) h'⟩

theorem complete_of_reducible {L L' : Language Bool} (h : NPComplete L) (h' : InNP L')
    (r : PolyTimeReducible L L') : NPComplete L' :=
  npComplete_iff.mpr ⟨h', npHard_iff.mpr fun A hA =>
    reduction_trans (npHard_iff.mp (npComplete_iff.mp h).2 A hA) r⟩

/-- logic.complexity.np-facts.proof. Parts (a), (b) and (c), for finite stack machines. -/
theorem facts :
    ({L : Language Bool | InP L} ⊆ {L | InNP L} ∧ {L : Language Bool | InNP L} ⊆ {L | InEXP L}) ∧
    ((∀ L L' L'' : Language Bool, PolyTimeReducible L L' → PolyTimeReducible L' L'' →
        PolyTimeReducible L L'') ∧
      ∀ L L' : Language Bool, PolyTimeReducible L L' → InP L' → InP L) ∧
    ((∀ L : Language Bool, NPComplete L → InP L → {A : Language Bool | InP A} = {A | InNP A}) ∧
      ∀ L L' : Language Bool, NPComplete L → InNP L' → PolyTimeReducible L L' → NPComplete L') :=
  ⟨⟨fun _ => p_subset_np, fun _ => np_subset_exp⟩,
    ⟨fun _ _ _ => reduction_trans, fun _ _ => inP_of_reducible⟩,
    ⟨fun _ => p_eq_np, fun _ _ => complete_of_reducible⟩⟩

end Arche.Lessons.Complexity.NpFacts
