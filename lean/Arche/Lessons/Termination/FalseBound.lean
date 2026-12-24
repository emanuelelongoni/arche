import Arche.Lessons.Undecidable.Ackermann

/-! While-programs with their number of steps, a program for `x ↦ A(x,x)`, and the refutation.
Variables are numbered by natural numbers; a program mentions only finitely many of them. -/

namespace Arche.Lessons.Termination.FalseBound

open Undecidable.Ackermann Relation

/-! ### The language of the claim -/

inductive Prog
  | zero (x : ℕ)                    -- x := 0
  | copy (x y : ℕ)                  -- x := y
  | succ (x y : ℕ)                  -- x := y+1
  | pred (x y : ℕ)                  -- x := max(y-1,0)
  | seq (P Q : Prog)                -- P; Q
  | ite (x : ℕ) (P Q : Prog)        -- if x = 0 then P else Q
  | loop (x : ℕ) (P : Prog)         -- while x ≠ 0 do P

abbrev State := ℕ → ℕ

/-- `Run P σ t τ`: started in `σ`, the program `P` halts in `τ` after exactly `t` steps. Each
assignment and each test of a condition is one step. -/
inductive Run : Prog → State → ℕ → State → Prop
  | zero {x σ} : Run (.zero x) σ 1 (Function.update σ x 0)
  | copy {x y σ} : Run (.copy x y) σ 1 (Function.update σ x (σ y))
  | succ {x y σ} : Run (.succ x y) σ 1 (Function.update σ x (σ y + 1))
  | pred {x y σ} : Run (.pred x y) σ 1 (Function.update σ x (σ y - 1))
  | seq {P Q σ τ ρ s t} : Run P σ s τ → Run Q τ t ρ → Run (.seq P Q) σ (s + t) ρ
  | iteZero {x P Q σ τ t} : σ x = 0 → Run P σ t τ → Run (.ite x P Q) σ (1 + t) τ
  | iteSucc {x P Q σ τ t} : σ x ≠ 0 → Run Q σ t τ → Run (.ite x P Q) σ (1 + t) τ
  | loopEnd {x P σ} : σ x = 0 → Run (.loop x P) σ 1 σ
  | loopStep {x P σ τ ρ s t} : σ x ≠ 0 → Run P σ s τ → Run (.loop x P) τ t ρ →
      Run (.loop x P) σ (1 + s + t) ρ

/-- The variable `v` has the value `n`, and all others are 0. -/
def start (v n : ℕ) : State := Function.update (fun _ => 0) v n

def Halts (P : Prog) (v n : ℕ) : Prop := ∃ t τ, Run P (start v n) t τ

/-- The claim, for a program `P` with the input variable `v`. -/
def Claim : Prop := ∀ (P : Prog) (v : ℕ), (∀ n, Halts P v n) →
  ∃ g : ℕ → ℕ, PR (k := 1) (fun x => g (x 0)) ∧ ∀ n t τ, Run P (start v n) t τ → t ≤ g n

/-- The number of steps and the final state are determined by the program and the start. -/
lemma Run.unique {P σ s t τ ρ} (h : Run P σ s τ) (k : Run P σ t ρ) : s = t ∧ τ = ρ := by
  induction h generalizing t ρ with
  | zero => cases k; exact ⟨rfl, rfl⟩
  | copy => cases k; exact ⟨rfl, rfl⟩
  | succ => cases k; exact ⟨rfl, rfl⟩
  | pred => cases k; exact ⟨rfl, rfl⟩
  | seq _ _ ih₁ ih₂ =>
    cases k with
    | seq a b =>
      obtain ⟨rfl, rfl⟩ := ih₁ a
      obtain ⟨rfl, rfl⟩ := ih₂ b
      exact ⟨rfl, rfl⟩
  | iteZero h _ ih =>
    cases k with
    | iteZero _ a => obtain ⟨rfl, rfl⟩ := ih a; exact ⟨rfl, rfl⟩
    | iteSucc h' _ => exact absurd h h'
  | iteSucc h _ ih =>
    cases k with
    | iteZero h' _ => exact absurd h' h
    | iteSucc _ a => obtain ⟨rfl, rfl⟩ := ih a; exact ⟨rfl, rfl⟩
  | loopEnd h =>
    cases k with
    | loopEnd _ => exact ⟨rfl, rfl⟩
    | loopStep h' _ _ => exact absurd h h'
  | loopStep h _ _ ih₁ ih₂ =>
    cases k with
    | loopEnd h' => exact absurd h' h
    | loopStep _ a b =>
      obtain ⟨rfl, rfl⟩ := ih₁ a
      obtain ⟨rfl, rfl⟩ := ih₂ b
      exact ⟨rfl, rfl⟩

/-- One step increases the largest value of the variables by at most 1. -/
lemma Run.size {P σ t τ} (h : Run P σ t τ) (B : ℕ) (hB : ∀ i, σ i ≤ B) : ∀ i, τ i ≤ B + t := by
  have upd (σ : State) (B x v : ℕ) (hB : ∀ i, σ i ≤ B) (hv : v ≤ B + 1) (i : ℕ) :
      Function.update σ x v i ≤ B + 1 := by
    rw [Function.update_apply]
    split
    · exact hv
    · exact (hB i).trans (Nat.le_succ B)
  induction h generalizing B with
  | zero => exact upd _ B _ _ hB (Nat.zero_le _)
  | @copy x y σ => exact upd _ B _ _ hB (by have := hB y; omega)
  | @succ x y σ => exact upd _ B _ _ hB (by have := hB y; omega)
  | @pred x y σ => exact upd _ B _ _ hB (by have := hB y; omega)
  | seq _ _ ih₁ ih₂ => intro i; have := ih₂ _ (ih₁ B hB) i; omega
  | iteZero _ _ ih => intro i; have := ih B hB i; omega
  | iteSucc _ _ ih => intro i; have := ih B hB i; omega
  | loopEnd _ => intro i; have := hB i; omega
  | loopStep _ _ _ ih₁ ih₂ => intro i; have := ih₂ _ (ih₁ B hB) i; omega

/-! ### Lists as numbers -/

/-- The code of a list of numbers. The last member of the list of the text is the head here. -/
def code : List ℕ → ℕ
  | [] => 0
  | m :: L => 2 ^ m * (2 * code L + 1)

lemma code_pos (m : ℕ) (L : List ℕ) : code (m :: L) ≠ 0 := by simp [code]

lemma code_injective : Function.Injective code := by
  have odd (m a b : ℕ) (k : ℕ) (h : 2 ^ m * (2 * a + 1) = 2 ^ (m + k) * (2 * b + 1)) :
      k = 0 ∧ a = b := by
    rw [pow_add, mul_assoc] at h
    have h := Nat.eq_of_mul_eq_mul_left (by positivity) h
    cases k with
    | zero => exact ⟨rfl, by simpa using h⟩
    | succ k => rw [pow_succ', mul_assoc] at h; omega
  intro L
  induction L with
  | nil => intro M h; cases M with
    | nil => rfl
    | cons m M => exact absurd h.symm (code_pos m M)
  | cons l L ih =>
    intro M h
    cases M with
    | nil => exact absurd h (code_pos l L)
    | cons m M =>
      simp only [code] at h
      rcases le_total l m with hlm | hlm <;> obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hlm
      · obtain ⟨rfl, e⟩ := odd _ _ _ _ h; rw [ih e]; rfl
      · obtain ⟨rfl, e⟩ := odd _ _ _ _ h.symm; rw [ih e.symm]; rfl

lemma code_surjective : Function.Surjective code := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact ⟨[], rfl⟩
  rcases Nat.even_or_odd' s with ⟨h, rfl | rfl⟩
  · obtain ⟨L, hL⟩ := ih h (by omega)
    cases L with
    | nil => simp only [code] at hL; omega
    | cons m L => exact ⟨(m + 1) :: L, by rw [← hL]; simp only [code]; ring⟩
  · obtain ⟨L, hL⟩ := ih h (by omega)
    exact ⟨0 :: L, by simp [code, hL]⟩

/-! ### The program

The variables are `x = 0`, `n = 1`, `s = 2`, `m = 3` and the auxiliary ones
`t = 4`, `k = 5`, `h = 6`, `r = 7`, `c = 8`, which are 0 between the rounds. -/

/-- The state with these values. -/
def st (x n s m t k h r c : ℕ) : State
  | 0 => x | 1 => n | 2 => s | 3 => m | 4 => t | 5 => k | 6 => h | 7 => r | 8 => c | _ => 0

infixr:60 " ;; " => Prog.seq

/-- `s := 2s`. -/
def double : Prog := .loop 2 (.pred 2 2 ;; .succ 4 4 ;; .succ 4 4) ;; .copy 2 4 ;; .zero 4

/-- Add the number `k` to the list with the code `s`, and let `k := 0`. -/
def push : Prog := double ;; .succ 2 2 ;; .loop 5 (double ;; .pred 5 5)

/-- `h := ⌊s/2⌋`, `r := s mod 2`, `s := 0`. -/
def halve : Prog := .loop 2 (.pred 2 2 ;; .ite 7 (.succ 7 7) (.pred 7 7 ;; .succ 6 6))

/-- Take the last member off the list with the code `s` and store it in `m`. -/
def pop : Prog := .succ 8 8 ;; .loop 8
  (halve ;; .copy 2 6 ;; .zero 6 ;; .ite 7 (.succ 3 3) (.pred 7 7 ;; .pred 8 8))

/-- One round: the three cases of the text. -/
def body : Prog := pop ;; .ite 3 (.succ 1 1) (.pred 3 3 ;; .ite 1
  (.succ 1 1 ;; .copy 5 3 ;; push ;; .zero 3)
  (.pred 1 1 ;; .copy 5 3 ;; push ;; .succ 5 3 ;; push ;; .zero 3))

def ackProg : Prog := .copy 1 0 ;; .copy 5 0 ;; push ;; .loop 2 body

/-! ### What the parts of the program do -/

/-- `P` leads from `σ` to `τ` in some number of steps. -/
def Leads (P : Prog) (σ τ : State) : Prop := ∃ t, Run P σ t τ

lemma Leads.seq {P Q σ τ ρ} (h : Leads P σ τ) (k : Leads Q τ ρ) : Leads (P ;; Q) σ ρ := by
  obtain ⟨s, h⟩ := h; obtain ⟨t, k⟩ := k; exact ⟨_, .seq h k⟩

lemma Leads.iteZero {x P Q σ τ} (h : σ x = 0) (k : Leads P σ τ) : Leads (.ite x P Q) σ τ := by
  obtain ⟨t, k⟩ := k; exact ⟨_, .iteZero h k⟩

lemma Leads.iteSucc {x P Q σ τ} (h : σ x ≠ 0) (k : Leads Q σ τ) : Leads (.ite x P Q) σ τ := by
  obtain ⟨t, k⟩ := k; exact ⟨_, .iteSucc h k⟩

lemma Leads.loopEnd {x P σ} (h : σ x = 0) : Leads (.loop x P) σ σ := ⟨_, .loopEnd h⟩

lemma Leads.loopStep {x P σ τ ρ} (h : σ x ≠ 0) (k : Leads P σ τ) (l : Leads (.loop x P) τ ρ) :
    Leads (.loop x P) σ ρ := by
  obtain ⟨s, k⟩ := k; obtain ⟨t, l⟩ := l; exact ⟨_, .loopStep h k l⟩

section
variable (x n s m t k h r c v : ℕ)

lemma st_ext {σ τ : State} (e : ∀ i < 9, σ i = τ i) (o : ∀ i, σ (i + 9) = τ (i + 9)) : σ = τ := by
  funext i
  rcases lt_or_ge i 9 with hi | hi
  · exact e i hi
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi; rw [Nat.add_comm]; exact o j

/-- Assignments in a state `st …`: the new state is found by checking every variable. -/
macro "assign" c:term : tactic => `(tactic|
  (refine ⟨1, ?_⟩
   convert ($c) using 1
   refine st_ext (fun i hi => ?_) (fun i => ?_)
   · interval_cases i <;> simp [st, Function.update_apply]
   · simp [st, Function.update_apply]))

lemma double_loop : Leads (.loop 2 (.pred 2 2 ;; .succ 4 4 ;; .succ 4 4))
    (st x n s m t k h r c) (st x n 0 m (t + 2 * s) k h r c) := by
  induction s generalizing t with
  | zero => exact .loopEnd rfl
  | succ s ih =>
    refine .loopStep (τ := st x n s m (t + 1 + 1) k h r c) (Nat.succ_ne_zero s) ?_ ?_
    · refine .seq (τ := st x n s m t k h r c) (by assign Run.pred) ?_
      exact .seq (τ := st x n s m (t + 1) k h r c) (by assign Run.succ) (by assign Run.succ)
    · rw [show t + 2 * (s + 1) = t + 1 + 1 + 2 * s by ring]; exact ih _

lemma double_leads : Leads double (st x n s m 0 k h r c) (st x n (2 * s) m 0 k h r c) := by
  refine .seq (double_loop x n s m 0 k h r c) ?_
  rw [Nat.zero_add]
  exact .seq (τ := st x n (2 * s) m (2 * s) k h r c) (by assign Run.copy) (by assign Run.zero)

lemma push_loop : Leads (.loop 5 (double ;; .pred 5 5))
    (st x n s m 0 k h r c) (st x n (2 ^ k * s) m 0 0 h r c) := by
  induction k generalizing s with
  | zero => rw [pow_zero, Nat.one_mul]; exact .loopEnd rfl
  | succ k ih =>
    refine .loopStep (τ := st x n (2 * s) m 0 k h r c) (Nat.succ_ne_zero k) ?_ ?_
    · exact .seq (double_leads ..) (by assign Run.pred)
    · rw [show 2 ^ (k + 1) * s = 2 ^ k * (2 * s) by ring]; exact ih _

/-- `push` adds the member `k` to the list. -/
lemma push_leads (L : List ℕ) : Leads push
    (st x n (code L) m 0 k h r c) (st x n (code (k :: L)) m 0 0 h r c) :=
  .seq (double_leads ..) (.seq (τ := st x n (2 * code L + 1) m 0 k h r c) (by assign Run.succ)
    (push_loop ..))

lemma halve_leads (a b : ℕ) (hb : b < 2) : Leads halve
    (st x n (2 * a + b) m t k h 0 c) (st x n 0 m t k (h + a) b c) := by
  have first (s h : ℕ) : Leads (.pred 2 2 ;; .ite 7 (.succ 7 7) (.pred 7 7 ;; .succ 6 6))
      (st x n (s + 1) m t k h 0 c) (st x n s m t k h 1 c) :=
    .seq (τ := st x n s m t k h 0 c) (by assign Run.pred) (.iteZero rfl (by assign Run.succ))
  have second (s h : ℕ) : Leads (.pred 2 2 ;; .ite 7 (.succ 7 7) (.pred 7 7 ;; .succ 6 6))
      (st x n (s + 1) m t k h 1 c) (st x n s m t k (h + 1) 0 c) :=
    .seq (τ := st x n s m t k h 1 c) (by assign Run.pred) (.iteSucc Nat.one_ne_zero
      (.seq (τ := st x n s m t k h 0 c) (by assign Run.pred) (by assign Run.succ)))
  induction a generalizing h with
  | zero =>
    interval_cases b
    · exact .loopEnd rfl
    · exact .loopStep Nat.one_ne_zero (first 0 h) (.loopEnd rfl)
  | succ a ih =>
    rw [show 2 * (a + 1) + b = 2 * a + b + 1 + 1 by ring, show h + (a + 1) = h + 1 + a by ring]
    exact .loopStep (Nat.succ_ne_zero _) (first _ h)
      (.loopStep (Nat.succ_ne_zero _) (second _ h) (ih (h + 1)))

/-- `pop` takes the last member `v` off the list and stores it in `m`. -/
lemma pop_leads (L : List ℕ) : Leads pop
    (st x n (code (v :: L)) 0 0 0 0 0 0) (st x n (code L) v 0 0 0 0 0) := by
  have main (v m : ℕ) : Leads (.loop 8
      (halve ;; .copy 2 6 ;; .zero 6 ;; .ite 7 (.succ 3 3) (.pred 7 7 ;; .pred 8 8)))
      (st x n (code (v :: L)) m 0 0 0 0 1) (st x n (code L) (m + v) 0 0 0 0 0) := by
    induction v generalizing m with
    | zero =>
      -- `s` is odd: `v` is found
      refine .loopStep (τ := st x n (code L) m 0 0 0 0 0) Nat.one_ne_zero ?_ (.loopEnd rfl)
      have := halve_leads x n m 0 0 0 1 (code L) 1 (by omega)
      rw [Nat.zero_add] at this
      rw [show code (0 :: L) = 2 * code L + 1 by simp [code]]
      refine .seq this (.seq (τ := st x n (code L) m 0 0 (code L) 1 1) (by assign Run.copy) ?_)
      refine .seq (τ := st x n (code L) m 0 0 0 1 1) (by assign Run.zero) ?_
      exact .iteSucc Nat.one_ne_zero
        (.seq (τ := st x n (code L) m 0 0 0 0 1) (by assign Run.pred) (by assign Run.pred))
    | succ v ih =>
      -- `s` is even: halve it and count
      have ih := ih (m + 1)
      rw [show m + 1 + v = m + (v + 1) by ring] at ih
      refine .loopStep Nat.one_ne_zero ?_ ih
      have := halve_leads x n m 0 0 0 1 (code (v :: L)) 0 (by omega)
      rw [Nat.zero_add] at this
      rw [show code ((v + 1) :: L) = 2 * code (v :: L) + 0 by simp only [code]; ring]
      refine .seq this
        (.seq (τ := st x n (code (v :: L)) m 0 0 (code (v :: L)) 0 1) (by assign Run.copy) ?_)
      refine .seq (τ := st x n (code (v :: L)) m 0 0 0 0 1) (by assign Run.zero) ?_
      exact .iteZero rfl (by assign Run.succ)
  have := main v 0
  rw [Nat.zero_add] at this
  exact .seq (τ := st x n (code (v :: L)) 0 0 0 0 0 1) (by assign Run.succ) this

end

/-- The state between two rounds. -/
abbrev mid (x n : ℕ) (L : List ℕ) : State := st x n (code L) 0 0 0 0 0 0

/-! The three cases of a round. -/

lemma round_zero (x n : ℕ) (L : List ℕ) : Leads body (mid x n (0 :: L)) (mid x (n + 1) L) :=
  .seq (pop_leads ..) (.iteZero rfl (by assign Run.succ))

lemma round_empty (x m : ℕ) (L : List ℕ) :
    Leads body (mid x 0 ((m + 1) :: L)) (mid x 1 (m :: L)) := by
  refine .seq (pop_leads ..) (.iteSucc (Nat.succ_ne_zero m) ?_)
  refine .seq (τ := st x 0 (code L) m 0 0 0 0 0) (by assign Run.pred) (.iteZero rfl ?_)
  refine .seq (τ := st x 1 (code L) m 0 0 0 0 0) (by assign Run.succ) ?_
  refine .seq (τ := st x 1 (code L) m 0 m 0 0 0) (by assign Run.copy) ?_
  exact .seq (push_leads ..) (by assign Run.zero)

lemma round_succ (x m n : ℕ) (L : List ℕ) :
    Leads body (mid x (n + 1) ((m + 1) :: L)) (mid x n ((m + 1) :: m :: L)) := by
  refine .seq (pop_leads ..) (.iteSucc (Nat.succ_ne_zero m) ?_)
  refine .seq (τ := st x (n + 1) (code L) m 0 0 0 0 0) (by assign Run.pred)
    (.iteSucc (Nat.succ_ne_zero n) ?_)
  refine .seq (τ := st x n (code L) m 0 0 0 0 0) (by assign Run.pred) ?_
  refine .seq (τ := st x n (code L) m 0 m 0 0 0) (by assign Run.copy) (.seq (push_leads ..) ?_)
  refine .seq (τ := st x n (code (m :: L)) m 0 (m + 1) 0 0 0) (by assign Run.succ) ?_
  exact .seq (push_leads ..) (by assign Run.zero)

/-! ### It halts with `n = A(x,x)` -/

/-- Finitely many rounds of the loop `while s ≠ 0`. -/
abbrev Rounds : State → State → Prop := ReflTransGen fun σ τ => σ 2 ≠ 0 ∧ Leads body σ τ

/-- If the list is `L` followed by `m`, then after finitely many rounds the list is `L`, and the
value `n₀` has become `A(m,n₀)`. -/
lemma rounds (x m n₀ : ℕ) (L : List ℕ) : Rounds (mid x n₀ (m :: L)) (mid x (ack m n₀) L) := by
  induction m generalizing n₀ L with
  | zero => rw [ack_zero]; exact .single ⟨code_pos _ _, round_zero ..⟩
  | succ m ih =>
    induction n₀ generalizing L with
    | zero =>
      rw [ack_succ_zero]
      exact .head ⟨code_pos _ _, round_empty ..⟩ (ih 1 L)
    | succ n inner =>
      rw [ack_succ_succ]
      exact .head ⟨code_pos _ _, round_succ ..⟩ ((inner (m :: L)).trans (ih _ L))

lemma Leads.rounds {σ τ : State} (w : Rounds σ τ) (h : τ 2 = 0) : Leads (.loop 2 body) σ τ := by
  induction w using ReflTransGen.head_induction_on with
  | refl => exact .loopEnd h
  | head s _ ih => exact .loopStep s.1 s.2 ih

lemma start_eq (x : ℕ) : start 0 x = st x 0 0 0 0 0 0 0 0 :=
  st_ext (fun i hi => by interval_cases i <;> simp [start, st])
    (fun i => by simp [start, st])

/-- For every input `x` the program halts, and then `n = A(x,x)`. -/
lemma ackProg_halts (x : ℕ) : ∃ t τ, Run ackProg (start 0 x) t τ ∧ τ 1 = ack x x := by
  have : Leads ackProg (start 0 x) (mid x (ack x x) []) := by
    rw [start_eq]
    refine .seq (τ := st x x 0 0 0 0 0 0 0) (by assign Run.copy) ?_
    refine .seq (τ := st x x 0 0 0 x 0 0 0) (by assign Run.copy) ?_
    exact .seq (push_leads (L := []) ..) (.rounds (rounds x x x []) rfl)
  obtain ⟨t, h⟩ := this
  exact ⟨t, _, h, rfl⟩

/-! ### It needs many steps -/

lemma ackProg_steps {x t : ℕ} {τ : State} (h : Run ackProg (start 0 x) t τ) :
    ack x x ≤ x + t := by
  obtain ⟨t', τ', h', e⟩ := ackProg_halts x
  obtain ⟨rfl, rfl⟩ := h.unique h'
  rw [← e]
  refine h.size x (fun i => ?_) 1
  rw [start, Function.update_apply]
  split
  · exact le_rfl
  · exact Nat.zero_le _

/-- `x ↦ x + g(x)` is primitive recursive with `g`. -/
lemma add_pr {g : ℕ → ℕ} (hg : PR (k := 1) fun x => g (x 0)) :
    PR (k := 1) fun x => x 0 + g (x 0) := by
  have next : PR (k := 3) (fun y => y 0 + 1) :=
    PR.comp (u := fun _ => fun y : Args 3 => y 0) PR.succ fun _ => PR.proj 0
  have value (x : Args 1) (i : ℕ) :
      loop (fun x : Args 1 => x 0) (fun y : Args 3 => y 0 + 1) x i = i + x 0 := by
    induction i with
    | zero => simp [loop]
    | succ i hi =>
      change loop _ _ x i + 1 = _
      rw [hi]; omega
  have sum : PR (k := 2) (fun y => y 0 + y 1) := by
    have := PR.recn (PR.proj (k := 1) 0) next
    simp only [value] at this
    exact this
  refine PR.comp (u := fun j => fun x : Args 1 => if j = 0 then x 0 else g (x 0)) sum fun j => ?_
  fin_cases j
  · simpa using PR.proj (k := 1) 0
  · simpa using hg

lemma no_bound (g : ℕ → ℕ) (hg : PR (k := 1) fun x => g (x 0)) :
    ¬ ∀ x t τ, Run ackProg (start 0 x) t τ → t ≤ g x := by
  intro bound
  obtain ⟨m, hm⟩ := certificate.1 1 _ (add_pr hg)
  have lt : m + g m < ack m m := by simpa using hm fun _ => m
  obtain ⟨t, τ, h, -⟩ := ackProg_halts m
  have h1 := ackProg_steps h
  have h2 := bound m t τ h
  omega

/-- logic.termination.false-bound.witness. The coding of lists is a bijection, the program halts
for every input `x` with `n = A(x,x)` after at least `A(x,x) - x` steps, no primitive recursive
function bounds its number of steps, and so the claim is false. -/
theorem falseBound :
    Function.Bijective code ∧
    (∀ x, ∃ t τ, Run ackProg (start 0 x) t τ ∧ τ 1 = ack x x ∧ ack x x - x ≤ t) ∧
    (¬ ∃ g : ℕ → ℕ, PR (k := 1) (fun x => g (x 0)) ∧
      ∀ x t τ, Run ackProg (start 0 x) t τ → t ≤ g x) ∧
    ¬ Claim := by
  have none : ¬ ∃ g : ℕ → ℕ, PR (k := 1) (fun x => g (x 0)) ∧
      ∀ x t τ, Run ackProg (start 0 x) t τ → t ≤ g x := fun ⟨g, hg, h⟩ => no_bound g hg h
  refine ⟨⟨code_injective, code_surjective⟩, fun x => ?_, none, fun claim => none ?_⟩
  · obtain ⟨t, τ, h, e⟩ := ackProg_halts x
    exact ⟨t, τ, h, e, by have := ackProg_steps h; omega⟩
  · exact claim ackProg 0 fun x => by
      obtain ⟨t, τ, h, -⟩ := ackProg_halts x; exact ⟨t, τ, h⟩

end Arche.Lessons.Termination.FalseBound
