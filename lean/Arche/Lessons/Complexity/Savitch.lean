import Arche.Lessons.Complexity.MachineWays

/-!
# Savitch's theorem

The points are the configurations of a nondeterministic machine, written as words
(`MachineGraph`). `Half E k u v` is the statement `W(u, v, k)` of the proof. The program `inner`
decides it with a stack that has one frame for each level of the recursion: the frame contains the
two ends, the middle that is tested, the level and which half is tested. `main` tries all accepting
configurations one after the other.
-/

namespace Arche.Lessons.Complexity.Savitch

set_option linter.unusedSimpArgs false

open Machine Relation

section recursion
variable {V : Type} (E : V → V → Prop)

/-- Look for the middle of the way. -/
def Half : ℕ → V → V → Prop
  | 0, u, v => u = v ∨ E u v
  | k + 1, u, v => ∃ m, Half k u m ∧ Half k m v

lemma half_iff (k : ℕ) (u v : V) : Half E k u v ↔ way E (2 ^ k) u v := by
  induction k generalizing u v with
  | zero => simp [Half, way]
  | succ k ih => rw [pow_succ, mul_two, way_add]; simp only [Half, ih]

/-- Step 1: there are at most `N ≤ 2 ^ K` configurations, so a way of at most `2 ^ K` steps is
enough. -/
lemma half_reach {num : V → ℕ} (inj : Function.Injective num) {N K : ℕ} (hN : ∀ v, num v < N)
    (le : N ≤ 2 ^ K) (u v : V) : Half E K u v ↔ ReflTransGen E u v := by
  rw [half_iff]
  refine ⟨way_reach, fun h => ?_⟩
  obtain ⟨n, hn, h⟩ := way_short inj hN h
  exact way_mono (by omega) h

end recursion

/-- The variables: the beginning `a`, the ends `u` and `v`, the middle `m`, the accepting point
`z`, the level, an auxiliary one, the half that is tested, and two constants. -/
inductive Var
  | a | u | v | m | z | lev | aux | half | first | second
  deriving DecidableEq, Fintype

structure Ctrl where
  call : Bool
  ret : Bool
  stop : Bool
  deriving DecidableEq, Fintype

abbrev Pr := Prog (Bool × Ctrl) (Ins Ctrl Var)

local infixr:60 " ;; " => Prog.seq

open Ins Var

def skip : Pr := .atom (ctrl id)

/-- Test the first half: from `u` to `m`. -/
def child₁ : Pr := .atom push ;; .atom (copy v m) ;; .atom (bump lev) ;;
  .atom (ctrl fun q => (q.1, { q.2 with call := true }))

/-- Test the second half: from `m` to `v`. -/
def child₂ : Pr := .atom push ;; .atom (copy u m) ;; .atom (bump lev) ;;
  .atom (ctrl fun q => (q.1, { q.2 with call := true }))

/-- The case `k = 0` is tested directly. -/
def leaf : Pr := .atom (eq u v) ;; .atom (ctrl fun q => (q.1, { q.2 with ret := q.1 })) ;;
  .atom (edge u v) ;; .atom (ctrl fun q => (q.1, { q.2 with ret := q.2.ret || q.1, call := false }))

def callBody : Pr := .atom (copy aux lev) ;; .atom (bump aux) ;;
  .ite (fun q => q.1 = true) leaf (.atom (zero m) ;; .atom (copy half first) ;; child₁)

def retBody : Pr := .atom pop ;; .ite (fun q => q.2.ret = true)
  (.atom (eq half second) ;;
    .ite (fun q => q.1 = true) skip (.atom (copy half second) ;; child₂))
  (.atom (next m) ;; .ite (fun q => q.1 = true) skip (.atom (copy half first) ;; child₁))

def body : Pr := .ite (fun q => q.2.call = true) callBody retBody ;; .atom (eq lev first)

/-- The recursion of the proof, with a stack. -/
def inner : Pr := .loop (fun q => q.2.call = true ∨ q.1 = false) body

def outerBody : Pr := .atom (ctrl fun q => (q.1, { q.2 with ret := false })) ;; .atom (acc z) ;;
  .ite (fun q => q.1 = true)
    (.atom (copy u a) ;; .atom (copy v z) ;; .atom (copy lev first) ;;
      .atom (ctrl fun q => (q.1, { q.2 with call := true })) ;; inner) skip ;;
  .ite (fun q => q.2.ret = true) (.atom (ctrl fun q => (q.1, { q.2 with stop := true })))
    (.atom (next z) ;; .atom (ctrl fun q => (q.1, { q.2 with stop := q.1 })))

def begin : Pr := .atom (zero first) ;; .atom (zero second) ;; .atom (next second) ;;
  .atom (zero z) ;; .atom (ctrl fun q => (q.1, { q.2 with stop := false }))

def outer : Pr := .loop (fun q => q.2.stop = false) outerBody

def main : Pr := begin ;; outer ;; .atom (ctrl fun q => (q.2.ret, q.2))

lemma main_det : main.All Ins.Det := by
  simp only [main, begin, outer, outerBody, inner, body, callBody, retBody, leaf, child₁, child₂,
    skip, Prog.All, Ins.Det, and_self]

section run
variable {V : Type} {w : World V} {a : V} {N K : ℕ} {num lv : V → ℕ}

/-- The word that stands for the level `k`. -/
def level (w : World V) : ℕ → V
  | 0 => w.zero
  | k + 1 => w.bump (level w k)

lemma lev_level (G : Good w a N K num lv) {k : ℕ} (h : k ≤ K) : lv (level w k) = k := by
  induction k with
  | zero => exact G.lev_zero
  | succ k ih =>
    have := ih (by omega)
    rw [level, G.lev_bump _ (fun f => by rw [G.lev_full] at f; omega), this]

lemma full_level (G : Good w a N K num lv) {k : ℕ} (h : k ≤ K) : w.full (level w k) ↔ k = K := by
  rw [G.lev_full, lev_level G h]

lemma level_ne (G : Good w a N K num lv) {k : ℕ} (h : k + 1 ≤ K) : level w (k + 1) ≠ w.zero := by
  intro e
  have := lev_level G h
  rw [e, G.lev_zero] at this
  omega

lemma second_ne (G : Good w a N K num lv) : w.next w.zero ≠ w.zero := by
  obtain ⟨v, hv⟩ := G.spare
  have ne : v ≠ a := fun e => hv (e ▸ .refl)
  have := G.num_lt v
  have := G.num_lt a
  have : num v ≠ num a := fun e => ne (G.num_inj e)
  intro e
  have := G.num_next w.zero (fun l => by rw [G.num_last, G.num_zero] at l; omega)
  rw [e] at this
  omega

variable (w a) in
/-- The constants. -/
structure Con (y : V) (W : Var → V) : Prop where
  a : W .a = a
  z : W .z = y
  first : W .first = w.zero
  second : W .second = w.next w.zero

variable (w a) in
/-- The contents of a frame: level, ends, middle, and whether the second half is tested. -/
structure Frame (y : V) (k : ℕ) (u v m : V) (b : Bool) (W : Var → V) : Prop where
  con : Con w a y W
  lev : W .lev = level w k
  u : W .u = u
  v : W .v = v
  m : W .m = m
  half : W .half = if b = true then w.next w.zero else w.zero

variable (w a) in
/-- The way from `u` to `v` is to be tested at the level `k`. -/
structure CallAt (y : V) (k : ℕ) (u v : V) (S : List (Var → V)) (s : Regs Ctrl Var V) : Prop where
  con : Con w a y s.W
  lev : s.W .lev = level w k
  u : s.W .u = u
  v : s.W .v = v
  S : s.S = S
  call : s.c.call = true
  stop : s.c.stop = false

variable (w a) in
/-- The test at the level `k` has given the answer `b`. -/
structure RetAt (y : V) (k : ℕ) (b : Prop) (S : List (Var → V)) (s : Regs Ctrl Var V) : Prop where
  con : Con w a y s.W
  lev : s.W .lev = level w k
  S : s.S = S
  call : s.c.call = false
  ret : s.c.ret = true ↔ b
  stop : s.c.stop = false
  r : s.r = true ↔ level w k = w.zero

variable {y u v m : V} {k : ℕ} {S : List (Var → V)} {s : Regs Ctrl Var V} {F : Var → V}

lemma call_down (G : Good w a N K num lv) (hk : k < K) (h : CallAt w a y k u v S s) :
    ∃ t, RunR w body s t ∧ ∃ F, t.S = F :: S ∧ Frame w a y k u v w.zero false F ∧
      CallAt w a y (k + 1) u w.zero (F :: S) t := by
  obtain ⟨⟨ha, hz, h₁, h₂⟩, hl, hu, hv, hS, hc, hs⟩ := h
  have nf : ¬ w.full (level w k) := fun f => by rw [full_level G hk.le] at f; omega
  refine ⟨_, ⟨_, .inl ⟨hc, _, rfl, _, rfl, .inr ⟨?_, _, rfl, _, rfl, _, rfl, _, rfl, _, rfl,
    rfl⟩⟩, rfl⟩, _, congrArg (_ :: ·) hS, ?_, ?_⟩
  · simpa [hl] using nf
  · constructor <;> try constructor
    all_goals simp [ha, hz, h₁, h₂, hl, hu, hv, hS, hc, hs]
  · constructor <;> try constructor
    all_goals simp [ha, hz, h₁, h₂, hl, hu, hv, hS, hc, hs, level]

lemma call_leaf (G : Good w a N K num lv) (h : CallAt w a y K u v S s) :
    ∃ t, RunR w body s t ∧ RetAt w a y K (u = v ∨ w.E u v) S t := by
  obtain ⟨⟨ha, hz, h₁, h₂⟩, hl, hu, hv, hS, hc, hs⟩ := h
  refine ⟨_, ⟨_, .inl ⟨hc, _, rfl, _, rfl, .inl ⟨?_, _, rfl, _, rfl, _, rfl, rfl⟩⟩, rfl⟩, ?_⟩
  · simpa [hl] using (full_level G le_rfl).mpr rfl
  · constructor <;> try constructor
    all_goals simp [ha, hz, h₁, h₂, hl, hu, hv, hS, hc, hs]

lemma ret_second (G : Good w a N K num lv) (hF : Frame w a y k u v m false F)
    (h : RetAt w a y (k + 1) True (F :: S) s) :
    ∃ t, RunR w body s t ∧ ∃ F', t.S = F' :: S ∧ Frame w a y k u v m true F' ∧
      CallAt w a y (k + 1) m v (F' :: S) t := by
  obtain ⟨-, -, hS, hc, hr, hs, -⟩ := h
  obtain ⟨⟨ha, hz, h₁, h₂⟩, hl, hu, hv, hm, hh⟩ := hF
  have hr : s.c.ret = true := hr.mpr trivial
  have ne := second_ne G
  refine ⟨_, ⟨_, .inr ⟨by simp [hc], _, ⟨F, S, hS, rfl⟩, .inl ⟨hr, _, rfl, .inr ⟨?_, _, rfl,
    _, rfl, _, rfl, _, rfl, rfl⟩⟩⟩, rfl⟩, _, rfl, ?_, ?_⟩
  · simpa [hh, h₂] using ne.symm
  · constructor <;> try constructor
    all_goals simp [ha, hz, h₁, h₂, hl, hu, hv, hm]
  · constructor <;> try constructor
    all_goals simp [ha, hz, h₁, h₂, hl, hu, hv, hm, hs, level]

lemma ret_true (hF : Frame w a y k u v m true F) (h : RetAt w a y (k + 1) True (F :: S) s) :
    ∃ t, RunR w body s t ∧ RetAt w a y k True S t := by
  obtain ⟨-, -, hS, hc, hr, hs, -⟩ := h
  obtain ⟨⟨ha, hz, h₁, h₂⟩, hl, hu, hv, hm, hh⟩ := hF
  have hr : s.c.ret = true := hr.mpr trivial
  refine ⟨_, ⟨_, .inr ⟨by simp [hc], _, ⟨F, S, hS, rfl⟩, .inl ⟨hr, _, rfl, .inl ⟨?_, rfl⟩⟩⟩,
    rfl⟩, ?_⟩
  · simp [hh, h₂]
  · constructor <;> try constructor
    all_goals simp [ha, hz, h₁, h₂, hl, hu, hv, hm, hs, hc, hr]

lemma ret_next {b : Bool} (hF : Frame w a y k u v m b F) (hm' : ¬ w.last m)
    (h : RetAt w a y (k + 1) False (F :: S) s) :
    ∃ t, RunR w body s t ∧ ∃ F', t.S = F' :: S ∧ Frame w a y k u v (w.next m) false F' ∧
      CallAt w a y (k + 1) u (w.next m) (F' :: S) t := by
  obtain ⟨-, -, hS, hc, hr, hs, -⟩ := h
  obtain ⟨⟨ha, hz, h₁, h₂⟩, hl, hu, hv, hm, hh⟩ := hF
  have hr : ¬ s.c.ret = true := hr.mp
  refine ⟨_, ⟨_, .inr ⟨by simp [hc], _, ⟨F, S, hS, rfl⟩, .inr ⟨hr, _, rfl, .inr ⟨?_, _, rfl,
    _, rfl, _, rfl, _, rfl, rfl⟩⟩⟩, rfl⟩, _, rfl, ?_, ?_⟩
  · simpa [hm] using hm'
  · constructor <;> try constructor
    all_goals simp [ha, hz, h₁, h₂, hl, hu, hv, hm]
  · constructor <;> try constructor
    all_goals simp [ha, hz, h₁, h₂, hl, hu, hv, hm, hs, level]

lemma ret_false {b : Bool} (hF : Frame w a y k u v m b F) (hm' : w.last m)
    (h : RetAt w a y (k + 1) False (F :: S) s) :
    ∃ t, RunR w body s t ∧ RetAt w a y k False S t := by
  obtain ⟨-, -, hS, hc, hr, hs, -⟩ := h
  obtain ⟨⟨ha, hz, h₁, h₂⟩, hl, hu, hv, hm, hh⟩ := hF
  have hr : ¬ s.c.ret = true := hr.mp
  refine ⟨_, ⟨_, .inr ⟨by simp [hc], _, ⟨F, S, hS, rfl⟩, .inr ⟨hr, _, rfl, .inl ⟨?_, rfl⟩⟩⟩,
    rfl⟩, ?_⟩
  · simpa [hm] using hm'
  · constructor <;> try constructor
    all_goals simp [ha, hz, h₁, h₂, hl, hu, hv, hm, hs, hc, hr]

/-- One round of the loop. -/
abbrev Round (w : World V) (s t : Regs Ctrl Var V) : Prop :=
  (s.c.call = true ∨ s.r = false) ∧ RunR w body s t

lemma RetAt.congr {b b' : Prop} (e : b ↔ b') (h : RetAt w a y k b S s) : RetAt w a y k b' S s :=
  { h with ret := h.ret.trans e }

/-- The recursion: the call at the level `k` ends with the right answer, and the stack is as
before. -/
lemma call_ret (G : Good w a N K num lv) (n : ℕ) : ∀ k, k + n = K → ∀ u v S s,
    CallAt w a y k u v S s →
    ∃ t, ReflTransGen (Round w) s t ∧ RetAt w a y k (Half w.E n u v) S t := by
  induction n with
  | zero =>
    rintro k hk u v S s h
    obtain rfl : k = K := hk
    obtain ⟨t, r, h'⟩ := call_leaf G h
    exact ⟨t, .single ⟨.inl h.call, r⟩, h'⟩
  | succ n ih =>
    intro k hk u v S s h
    have ne := level_ne G (k := k) (by omega)
    have go : ∀ {b S s}, RetAt w a y (k + 1) b S s → s.c.call = true ∨ s.r = false :=
      fun h => .inr (Bool.eq_false_iff.mpr fun e => ne (h.r.mp e))
    -- all middles from `m` on, where the earlier ones have failed
    have scan : ∀ j m F s, num m + 1 + j = N → (∀ m', num m' < num m →
        ¬ (Half w.E n u m' ∧ Half w.E n m' v)) → Frame w a y k u v m false F →
        CallAt w a y (k + 1) u m (F :: S) s →
        ∃ t, ReflTransGen (Round w) s t ∧ RetAt w a y k (Half w.E (n + 1) u v) S t := by
      intro j
      induction j with
      | zero =>
        intro m F s hm fail hF h
        have last : w.last m := (G.num_last m).mpr hm
        obtain ⟨t₁, r₁, h₁⟩ := ih (k + 1) (by omega) _ _ _ _ h
        have no : ¬ (Half w.E n u m ∧ Half w.E n m v) → ¬ Half w.E (n + 1) u v := by
          rintro no ⟨m', hm'⟩
          rcases Nat.lt_or_ge (num m') (num m) with l | l
          · exact fail m' l hm'
          · have := G.num_lt m'
            exact no (G.num_inj (show num m' = num m by omega) ▸ hm')
        by_cases p : Half w.E n u m
        · obtain ⟨t₂, r₂, F', -, hF', h₂⟩ := ret_second G hF (h₁.congr (iff_true_intro p))
          obtain ⟨t₃, r₃, h₃⟩ := ih (k + 1) (by omega) _ _ _ _ h₂
          have path := (r₁.tail ⟨go h₁, r₂⟩).trans r₃
          by_cases q : Half w.E n m v
          · obtain ⟨t₄, r₄, h₄⟩ := ret_true hF' (h₃.congr (iff_true_intro q))
            exact ⟨t₄, path.tail ⟨go h₃, r₄⟩, h₄.congr (iff_of_true trivial ⟨m, p, q⟩)⟩
          · obtain ⟨t₄, r₄, h₄⟩ := ret_false hF' last (h₃.congr (iff_false_intro q))
            exact ⟨t₄, path.tail ⟨go h₃, r₄⟩, h₄.congr (iff_of_false id (no fun h => q h.2))⟩
        · obtain ⟨t₂, r₂, h₂⟩ := ret_false hF last (h₁.congr (iff_false_intro p))
          exact ⟨t₂, r₁.tail ⟨go h₁, r₂⟩, h₂.congr (iff_of_false id (no fun h => p h.1))⟩
      | succ j ihj =>
        intro m F s hm fail hF h
        have last : ¬ w.last m := fun l => by rw [G.num_last] at l; omega
        have hn := G.num_next m last
        have fail' : ¬ (Half w.E n u m ∧ Half w.E n m v) → ∀ m', num m' < num (w.next m) →
            ¬ (Half w.E n u m' ∧ Half w.E n m' v) := by
          intro no m' l
          rcases Nat.lt_or_ge (num m') (num m) with l' | l'
          · exact fail m' l'
          · rwa [G.num_inj (show num m' = num m by omega)]
        obtain ⟨t₁, r₁, h₁⟩ := ih (k + 1) (by omega) _ _ _ _ h
        by_cases p : Half w.E n u m
        · obtain ⟨t₂, r₂, F', -, hF', h₂⟩ := ret_second G hF (h₁.congr (iff_true_intro p))
          obtain ⟨t₃, r₃, h₃⟩ := ih (k + 1) (by omega) _ _ _ _ h₂
          have path := (r₁.tail ⟨go h₁, r₂⟩).trans r₃
          by_cases q : Half w.E n m v
          · obtain ⟨t₄, r₄, h₄⟩ := ret_true hF' (h₃.congr (iff_true_intro q))
            exact ⟨t₄, path.tail ⟨go h₃, r₄⟩, h₄.congr (iff_of_true trivial ⟨m, p, q⟩)⟩
          · obtain ⟨t₄, r₄, F'', -, hF'', h₄⟩ := ret_next hF' last (h₃.congr (iff_false_intro q))
            obtain ⟨t₅, r₅, h₅⟩ := ihj _ _ _ (by omega) (fail' fun h => q h.2) hF'' h₄
            exact ⟨t₅, (path.tail ⟨go h₃, r₄⟩).trans r₅, h₅⟩
        · obtain ⟨t₂, r₂, F', -, hF', h₂⟩ := ret_next hF last (h₁.congr (iff_false_intro p))
          obtain ⟨t₅, r₅, h₅⟩ := ihj _ _ _ (by omega) (fail' fun h => p h.1) hF' h₂
          exact ⟨t₅, (r₁.tail ⟨go h₁, r₂⟩).trans r₅, h₅⟩
    obtain ⟨t₁, r₁, F, -, hF, h₁⟩ := call_down G (by omega) h
    have pos := G.num_lt w.zero
    obtain ⟨t, r, h'⟩ := scan (N - 1) w.zero F t₁ (by rw [G.num_zero] at pos ⊢; omega)
      (fun m' l => by rw [G.num_zero] at l; omega) hF h₁
    exact ⟨t, .head ⟨.inl h.call, r₁⟩ r, h'⟩

variable (w a) in
/-- The stack during the recursion: one frame for each level before the present one. -/
inductive Stack (y : V) : ℕ → List (Var → V) → Prop
  | nil : Stack y 0 []
  | cons {k u v m b F S} : Frame w a y k u v m b F → Stack y k S → Stack y (k + 1) (F :: S)

lemma Stack.length (h : Stack w a y k S) : S.length = k := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

variable (w a K) in
def Inv (y : V) (s : Regs Ctrl Var V) : Prop := ∃ k ≤ K, ∃ S, Stack w a y k S ∧
  ((∃ u v, CallAt w a y k u v S s) ∨ ∃ b, RetAt w a y k b S s)

lemma body_det : body.All Ins.Det := by
  simp only [body, callBody, retBody, leaf, child₁, child₂, skip, Prog.All, Ins.Det, and_self]

lemma inv_round (G : Good w a N K num lv) {t} (h : Inv w a K y s) (r : Round w s t) :
    Inv w a K y t := by
  obtain ⟨k, hk, S, hS, ⟨u, v, h⟩ | ⟨b, h⟩⟩ := h
  · rcases hk.lt_or_eq with l | rfl
    · obtain ⟨t', r', F, -, hF, h'⟩ := call_down G l h
      obtain rfl := regs_det body_det r' r.2
      exact ⟨k + 1, l, _, .cons hF hS, .inl ⟨_, _, h'⟩⟩
    · obtain ⟨t', r', h'⟩ := call_leaf G h
      obtain rfl := regs_det body_det r' r.2
      exact ⟨k, le_rfl, _, hS, .inr ⟨_, h'⟩⟩
  · cases hS with
    | nil =>
      have := h.r.mpr rfl
      rcases r.1 with c | c
      · rw [h.call] at c; cases c
      · rw [this] at c; cases c
    | @cons k u v m d F S hF hS =>
      by_cases p : b
      · have h := h.congr (iff_true_intro p)
        cases d
        · obtain ⟨t', r', F', -, hF', h'⟩ := ret_second G hF h
          obtain rfl := regs_det body_det r' r.2
          exact ⟨k + 1, hk, _, .cons hF' hS, .inl ⟨_, _, h'⟩⟩
        · obtain ⟨t', r', h'⟩ := ret_true hF h
          obtain rfl := regs_det body_det r' r.2
          exact ⟨k, by omega, _, hS, .inr ⟨_, h'⟩⟩
      · have h := h.congr (iff_false_intro p)
        by_cases l : w.last m
        · obtain ⟨t', r', h'⟩ := ret_false hF l h
          obtain rfl := regs_det body_det r' r.2
          exact ⟨k, by omega, _, hS, .inr ⟨_, h'⟩⟩
        · obtain ⟨t', r', F', -, hF', h'⟩ := ret_next hF l h
          obtain rfl := regs_det body_det r' r.2
          exact ⟨k + 1, hk, _, .cons hF' hS, .inl ⟨_, _, h'⟩⟩

lemma Inv.length (h : Inv w a K y s) : s.S.length ≤ K := by
  obtain ⟨k, hk, S, hS, ⟨u, v, h⟩ | ⟨b, h⟩⟩ := h <;> rw [h.S, hS.length] <;> exact hk

/-- What the recursion does, and how high the stack becomes. -/
lemma inner_run (G : Good w a N K num lv) (h : CallAt w a y 0 u v [] s) :
    (∃ t, RunR w inner s t ∧ RetAt w a y 0 (Half w.E K u v) [] t) ∧
      ∀ t, VisR w inner s t → t.S.length ≤ K + 1 := by
  constructor
  · obtain ⟨t, r, h'⟩ := call_ret G K 0 (by omega) u v [] s h
    refine ⟨t, ⟨r, ?_⟩, h'⟩
    have := h'.r.mpr rfl
    simp [h'.call, this]
  · rintro t ⟨t', r, k⟩
    have inv : Inv w a K y t' := by
      have h₀ : Inv w a K y s := ⟨0, by omega, [], .nil, .inl ⟨u, v, h⟩⟩
      exact Prog.loop_inv (act := Ins.act w) (ct := fun s => (s.r, s.c))
        (b := fun q => q.2.call = true ∨ q.1 = false) (p := body) (Inv w a K y)
        (fun s t hs c r => inv_round G hs ⟨c, r⟩) h₀ r
    rcases k with rfl | ⟨-, k⟩
    · exact inv.length.trans (by omega)
    · refine ((grow_le (P := body) ?_ t').2 t k).trans ?_
      · simp only [body, callBody, retBody, leaf, child₁, child₂, skip, Flat, and_self]
      · have : grow body = 1 := rfl
        have := inv.length
        omega

variable (w a) in
/-- The store between two rounds of the search through all `z`. -/
structure Outer (y : V) (e : Prop) (b : Prop) (s : Regs Ctrl Var V) : Prop where
  con : Con w a y s.W
  S : s.S = []
  stop : s.c.stop = true ↔ e
  ret : e → (s.c.ret = true ↔ b)

/-- One accepting configuration is tested. -/
lemma outer_step (G : Good w a N K num lv) (h : Outer w a y False False s) :
    (∃ t, RunR w outerBody s t ∧
      ((w.Acc y ∧ Half w.E K a y ∧ Outer w a y True True t) ∨
        (¬ (w.Acc y ∧ Half w.E K a y) ∧ Outer w a (w.next y) (w.last y) False t))) ∧
      ∀ t, VisR w outerBody s t → t.S.length ≤ K + 1 := by
  classical
  obtain ⟨⟨ha, hz, h₁, h₂⟩, hS, hs, -⟩ := h
  have hs : s.c.stop = false := by simpa using hs
  have len : ∀ {P : Pr} {s t : Regs Ctrl Var V}, P.All Ins.NoPush → s.S = [] →
      VisR w P s t → t.S.length ≤ K + 1 := fun hP h₀ h =>
    ((no_push hP (L := 0) (by simp [h₀])).2 _ h).trans (by omega)
  -- the part after the test
  have last : ∀ t : Regs Ctrl Var V, Con w a y t.W → t.S = [] → t.c.stop = false →
      (t.c.ret = true ↔ w.Acc y ∧ Half w.E K a y) →
      (∃ t', RunR w (.ite (fun q => q.2.ret = true)
        (.atom (ctrl fun q => (q.1, { q.2 with stop := true })))
        (.atom (next z) ;; .atom (ctrl fun q => (q.1, { q.2 with stop := q.1 })))) t t' ∧
      ((w.Acc y ∧ Half w.E K a y ∧ Outer w a y True True t') ∨
        (¬ (w.Acc y ∧ Half w.E K a y) ∧ Outer w a (w.next y) (w.last y) False t'))) := by
    rintro t ⟨ha, hz, h₁, h₂⟩ hS hs hr
    by_cases p : w.Acc y ∧ Half w.E K a y
    · have hr := hr.mpr p
      refine ⟨_, .inl ⟨hr, rfl⟩, .inl ⟨p.1, p.2, ?_⟩⟩
      constructor <;> try constructor
      all_goals simp [ha, hz, h₁, h₂, hS, hr]
    · have hr : ¬ t.c.ret = true := fun h => p (hr.mp h)
      refine ⟨_, .inr ⟨hr, _, rfl, rfl⟩, .inr ⟨p, ?_⟩⟩
      constructor <;> try constructor
      all_goals simp [ha, hz, h₁, h₂, hS, hr]
  have np : (Prog.ite (fun q => q.2.ret = true)
      (.atom (ctrl fun q => (q.1, { q.2 with stop := true })))
      (.atom (next z) ;; .atom (ctrl fun q => (q.1, { q.2 with stop := q.1 }))) : Pr).All
      Ins.NoPush := by simp only [Prog.All, Ins.NoPush, and_self]
  by_cases p : w.Acc y
  · obtain ⟨⟨t, r, h⟩, vis⟩ := inner_run (u := a) (v := y) (y := y) (s := ⟨decide (w.Acc (s.W z)),
      ⟨true, false, s.c.stop⟩, Function.update (Function.update (Function.update s.W Var.u (s.W .a))
        Var.v (s.W .z)) Var.lev (s.W .first), s.S⟩) G (by
        constructor <;> try constructor
        all_goals simp [ha, hz, h₁, h₂, hS, hs, level])
    have run : RunR w (.atom (copy .u .a) ;; .atom (copy .v .z) ;; .atom (copy .lev .first) ;;
        .atom (ctrl fun q => (q.1, { q.2 with call := true })) ;; inner)
        ⟨decide (w.Acc (s.W z)), { s.c with ret := false }, s.W, s.S⟩ t :=
      ⟨_, rfl, _, rfl, _, rfl, _, rfl, by simpa using r⟩
    constructor
    · obtain ⟨t', r', h'⟩ := last t h.con h.S h.stop (h.ret.trans (by simp [p]))
      exact ⟨t', ⟨_, rfl, _, rfl, _, .inl ⟨by simp [hz, p], run⟩, r'⟩, h'⟩
    · rintro t₁ (h' | ⟨_, rfl, h' | ⟨_, rfl, h' | ⟨t₂, r₂, h'⟩⟩⟩)
      · obtain rfl := h'; simp [hS]
      · obtain rfl := h'; simp [hS]
      · rcases h' with rfl | ⟨-, h'⟩ | ⟨-, h'⟩
        · simp [hS]
        · rcases h' with rfl | ⟨_, rfl, rfl | ⟨_, rfl, rfl | ⟨_, rfl, rfl | ⟨_, rfl, h'⟩⟩⟩⟩
          · simp [hS]
          · simp [hS]
          · simp [hS]
          · simp [hS]
          · exact vis t₁ (by simpa using h')
        · obtain rfl := h'; simp [hS]
      · rcases r₂ with ⟨-, r₂⟩ | ⟨c, -⟩
        · have det : (Prog.seq (.atom (copy .u .a)) (.atom (copy .v .z) ;;
              .atom (copy .lev .first) ;; .atom (ctrl fun q => (q.1, { q.2 with call := true })) ;;
              inner) : Pr).All Ins.Det :=
            ⟨trivial, trivial, trivial, trivial, body_det⟩
          obtain rfl := regs_det det run r₂
          exact len np h.S h'
        · exact absurd (by simp [hz, p]) c
  · constructor
    · obtain ⟨t', r', h'⟩ := last ⟨decide (w.Acc (s.W z)), { s.c with ret := false }, s.W, s.S⟩
        ⟨ha, hz, h₁, h₂⟩ hS hs (by simp [p])
      exact ⟨t', ⟨_, rfl, _, rfl, _, .inr ⟨by simp [hz, p], rfl⟩, r'⟩, h'⟩
    · rintro t₁ (h' | ⟨_, rfl, h' | ⟨_, rfl, h' | ⟨t₂, r₂, h'⟩⟩⟩)
      · obtain rfl := h'; simp [hS]
      · obtain rfl := h'; simp [hS]
      · rcases h' with rfl | ⟨c, -⟩ | ⟨-, h'⟩
        · simp [hS]
        · exact absurd c (by simp [hz, p])
        · obtain rfl := h'; simp [hS]
      · rcases r₂ with ⟨c, -⟩ | ⟨-, rfl⟩
        · exact absurd c (by simp [hz, p])
        · refine len np ?_ h'
          exact hS

lemma outerBody_det : outerBody.All Ins.Det := by
  simp only [outerBody, inner, body, callBody, retBody, leaf, child₁, child₂,
    skip, Prog.All, Ins.Det, and_self]

/-- The search through all accepting configurations. -/
lemma outer_run (G : Good w a N K num lv) : ∀ j y s, num y + 1 + j = N →
    (∀ z, num z < num y → ¬ (w.Acc z ∧ Half w.E K a z)) → Outer w a y False False s →
    (∃ t, RunR w outer s t ∧ (t.c.ret = true ↔ ∃ z, w.Acc z ∧ Half w.E K a z) ∧ t.S = []) ∧
      ∀ t, VisR w outer s t → t.S.length ≤ K + 1 := by
  intro j
  induction j with
  | zero =>
    intro y s hy fail h
    obtain ⟨⟨t, r, h'⟩, vis⟩ := outer_step G h
    have go : s.c.stop = false := by simpa using h.stop
    have last : w.last y := (G.num_last y).mpr hy
    have res : t.c.stop = true ∧ (t.c.ret = true ↔ ∃ z, w.Acc z ∧ Half w.E K a z) ∧ t.S = [] := by
      rcases h' with ⟨p, q, h'⟩ | ⟨p, h'⟩
      · exact ⟨h'.stop.mpr trivial, (h'.ret trivial).trans (iff_of_true trivial ⟨y, p, q⟩), h'.S⟩
      · refine ⟨h'.stop.mpr last, (h'.ret last).trans (iff_of_false id ?_), h'.S⟩
        rintro ⟨z, hz⟩
        rcases Nat.lt_or_ge (num z) (num y) with l | l
        · exact fail z l hz
        · have := G.num_lt z
          exact p (G.num_inj (show num z = num y by omega) ▸ hz)
    refine ⟨⟨t, Prog.run_loop.mpr (.inl ⟨go, t, r, Prog.run_loop.mpr (.inr ⟨by simp [res.1],
      rfl⟩)⟩), res.2⟩, fun t₁ h₁ => ?_⟩
    rcases Prog.vis_loop.mp h₁ with rfl | ⟨-, h₁ | ⟨t₂, r₂, h₁⟩⟩
    · simp [h.S]
    · exact vis _ h₁
    · obtain rfl := regs_det outerBody_det r r₂
      rcases Prog.vis_loop.mp h₁ with rfl | ⟨c, -⟩
      · simp [res.2.2]
      · exact absurd c (by simp [res.1])
  | succ j ih =>
    intro y s hy fail h
    obtain ⟨⟨t, r, h'⟩, vis⟩ := outer_step G h
    have go : s.c.stop = false := by simpa using h.stop
    have last : ¬ w.last y := fun l => by rw [G.num_last] at l; omega
    rcases h' with ⟨p, q, h'⟩ | ⟨p, h'⟩
    · have st := h'.stop.mpr trivial
      refine ⟨⟨t, Prog.run_loop.mpr (.inl ⟨go, t, r, Prog.run_loop.mpr (.inr ⟨by simp [st],
        rfl⟩)⟩), (h'.ret trivial).trans (iff_of_true trivial ⟨y, p, q⟩), h'.S⟩, fun t₁ h₁ => ?_⟩
      rcases Prog.vis_loop.mp h₁ with rfl | ⟨-, h₁ | ⟨t₂, r₂, h₁⟩⟩
      · simp [h.S]
      · exact vis _ h₁
      · obtain rfl := regs_det outerBody_det r r₂
        rcases Prog.vis_loop.mp h₁ with rfl | ⟨c, -⟩
        · simp [h'.S]
        · exact absurd c (by simp [st])
    · have hn := G.num_next y last
      have h'' : Outer w a (w.next y) False False t :=
        ⟨h'.con, h'.S, h'.stop.trans (iff_false_intro last), False.elim⟩
      obtain ⟨⟨t', r', res⟩, vis'⟩ := ih (w.next y) t (by omega) (by
        intro z l
        rcases Nat.lt_or_ge (num z) (num y) with l' | l'
        · exact fail z l'
        · rwa [G.num_inj (show num z = num y by omega)]) h''
      refine ⟨⟨t', Prog.run_loop.mpr (.inl ⟨go, t, r, r'⟩), res⟩, fun t₁ h₁ => ?_⟩
      rcases Prog.vis_loop.mp h₁ with rfl | ⟨-, h₁ | ⟨t₂, r₂, h₁⟩⟩
      · simp [h.S]
      · exact vis _ h₁
      · obtain rfl := regs_det outerBody_det r r₂
        exact vis' _ h₁

/-- Step 2 for the program: it stops with the right answer, and the stack has at most `K + 1`
frames. -/
theorem main_run (G : Good w a N K num lv) (c : Ctrl) :
    (∃ t, RunR w main (initial c a) t ∧
      (t.r = true ↔ ∃ z, ReflTransGen w.E a z ∧ w.Acc z)) ∧
      ∀ t, VisR w main (initial c a) t ∨ RunR w main (initial c a) t → t.S.length ≤ K + 1 := by
  have pos := G.num_lt w.zero
  have b : ∃ s, RunR w begin (initial c a) s ∧ Outer w a w.zero False False s := by
    refine ⟨_, ⟨_, rfl, _, rfl, _, rfl, _, rfl, rfl⟩, ?_⟩
    constructor <;> try constructor
    all_goals simp [initial]
  obtain ⟨s, r₀, h₀⟩ := b
  obtain ⟨⟨t, r, h, hS⟩, vis⟩ := outer_run G (N - 1) w.zero s (by rw [G.num_zero] at pos ⊢; omega)
    (fun m' l => by rw [G.num_zero] at l; omega) h₀
  have run : RunR w main (initial c a) ⟨t.c.ret, t.c, t.W, t.S⟩ := ⟨s, r₀, t, r, rfl⟩
  refine ⟨⟨_, run, h.trans ?_⟩, ?_⟩
  · simp only [half_reach w.E G.num_inj G.num_lt G.size, and_comm]
  · rintro t' (h' | h')
    · rcases h' with h' | ⟨s', r', h' | ⟨t₂, r₂, h'⟩⟩
      · refine ((no_push (P := begin) ?_ (L := 0) (by simp [initial])).2 _ h').trans (by omega)
        simp only [begin, Prog.All, Ins.NoPush, and_self]
      · obtain rfl := regs_det (by simp only [begin, Prog.All, Ins.Det, and_self]) r₀ r'
        exact vis _ h'
      · obtain rfl := regs_det (by simp only [begin, Prog.All, Ins.Det, and_self]) r₀ r'
        obtain rfl := regs_det (P := outer) outerBody_det r r₂
        obtain rfl := h'
        simp [hS]
    · obtain rfl := regs_det main_det run h'
      simp [hS]

end run

/-- logic.complexity.savitch.proof. Let `s n ≥ log₂ (n + 2)`, and let some deterministic machine
mark exactly `s n` cells in space `C s n` for each input of length `n`. If a nondeterministic
machine accepts `L` in space `s`, then a deterministic machine decides `L` in space `C' s(n)²`. -/
theorem savitch (s : ℕ → ℕ) (hs : ∀ n : ℕ, Real.logb 2 (n + 2) ≤ s n)
    (mark : ∃ (M₀ : TM) (C : ℕ), M₀.Marks s ∧ M₀.InSpace fun n => C * s n)
    (L : Set (List Bool)) (M : TM) (hM : M.AcceptsSet L) (space : M.InSpace s) :
    ∃ (M' : TM) (C' : ℕ), M'.Decides L ∧ M'.InSpace fun n => C' * s n ^ 2 := by
  obtain ⟨M₀, C, marks, sp⟩ := mark
  have hs' : ∀ n, n + 2 ≤ 2 ^ s n := fun n => two_pow_of_log (hs n)
  obtain ⟨M', b, det, h⟩ := realize hs' marks sp M space (⟨false, false, false⟩ : Ctrl) main
  refine ⟨M', 2 * C + 9 * b + 8, ⟨det main_det, fun x => ?_, fun x => ?_⟩, fun x f N hf i => ?_⟩
  · obtain ⟨V, w, a, N, num, lv, G, -, -, halt, -⟩ := h x
    obtain ⟨⟨t, r, -⟩, -⟩ := main_run G ⟨false, false, false⟩
    exact halt ⟨t, r⟩
  · obtain ⟨V, w, a, N, num, lv, G, acc, acc', -, -⟩ := h x
    obtain ⟨⟨t, r, ht⟩, -⟩ := main_run G ⟨false, false, false⟩
    rw [← hM x, acc', acc, ← ht]
    constructor
    · rintro ⟨t', r', h'⟩
      rwa [regs_det main_det r r']
    · exact fun h' => ⟨t, r, h'⟩
  · obtain ⟨V, w, a, N', num, lv, G, -, -, -, bound⟩ := h x
    refine (bound _ (main_run G ⟨false, false, false⟩).2 f N hf i).trans ?_
    have one : 1 ≤ s x.length := by
      by_contra! k
      have := hs' x.length
      rw [show s x.length = 0 by omega] at this
      omega
    dsimp only
    generalize s x.length = S at one
    have h₁ : 2 * S + 1 ≤ 3 * S := by omega
    have h₂ := Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_right b h₁) 1) h₁
    have h₃ : S ≤ S ^ 2 := by nlinarith
    have h₄ : C * S ≤ C * S ^ 2 := Nat.mul_le_mul_left C h₃
    nlinarith

end Arche.Lessons.Complexity.Savitch
