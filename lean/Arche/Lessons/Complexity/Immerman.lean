import Arche.Lessons.Complexity.MachineWays

/-!
# Counting what can be reached (Immerman and Szelepcsényi)

The points are the configurations of a nondeterministic machine, written as words
(`MachineGraph`), and `R E a i` is the set of the points that can be reached from the beginning in
at most `i` steps. The program `prove` guesses a way step by step, `absent` proves that a point is
not in `R E a (i + 1)` if the number of the elements of `R E a i` is known, `count` finds the next
number, and `main` proves that no accepting configuration can be reached. A run in which a proof
fails stops without acceptance.
-/

namespace Arche.Lessons.Complexity.Immerman

open Machine Relation

set_option linter.unusedSimpArgs false

/-- The variables: the beginning `a`; the points `u`, `v`, `z` of the three searches; the present
point `p`, the next one `q` and the step counter `j` of a way; the index `i` and the next index
`i'`; the known number `cnt`, the next number `cnt'`, and the number `tally` of the treated
points. -/
inductive Var
  | a | u | v | z | p | q | j | i | i' | cnt | cnt' | tally
  deriving DecidableEq, Fintype

abbrev Pr := Prog (Bool × Unit) (Ins Unit Var)

local infixr:60 " ;; " => Prog.seq

open Ins Var

def skip : Pr := .atom (ctrl id)

/-- The stack is always empty, so this action has no possible result: the run stops. -/
def fail : Pr := .atom pop

def check : Pr := .ite (fun q => q.1 = true) skip fail
def refute : Pr := .ite (fun q => q.1 = true) fail skip

/-- Guess the next point of a way of at most `b` steps. -/
def walk (b : Var) : Pr := .atom (guess q) ;; .atom (eq p q) ;;
  .ite (fun q => q.1 = true) skip (.atom (edge p q) ;; check) ;;
  .atom (copy p q) ;; .atom (next j) ;; .atom (eq j b)

/-- Prove by guessing a way that `y` is reached in at most `b` steps. -/
def prove (y b : Var) : Pr := .atom (copy p a) ;; .atom (zero j) ;; .atom (eq j b) ;;
  .loop (fun q => q.1 = false) (walk b) ;; .atom (eq p y) ;; check

/-- Go through all points in a fixed order. -/
def forAll (y : Var) (B : Pr) : Pr := .atom (zero y) ;; .atom (ctrl fun q => (false, q.2)) ;;
  .loop (fun q => q.1 = false) (B ;; .atom (next y))

/-- One point `u` in the proof that `y` is absent. -/
def treat (y : Var) : Pr := .atom coin ;; .ite (fun q => q.1 = true)
  (prove u i ;; .atom (eq u y) ;; refute ;; .atom (edge u y) ;; refute ;; .atom (next tally)) skip

/-- Step 1: prove that `y` cannot be reached in at most `i + 1` steps. -/
def absent (y : Var) : Pr := .atom (zero tally) ;; forAll u (treat y) ;;
  .atom (eq tally cnt) ;; check

/-- Find the number for `i'` from the number for `i`. -/
def count : Pr := .atom (zero cnt') ;;
  forAll v (.atom coin ;; .ite (fun q => q.1 = true) (prove v i' ;; .atom (next cnt')) (absent v)) ;;
  .atom (copy cnt cnt') ;; .atom (copy i i') ;; .atom (next i')

def begin : Pr := .atom (zero i) ;; .atom (zero cnt) ;; .atom (next cnt) ;;
  .atom (copy i' i) ;; .atom (next i')

def main : Pr := begin ;; .loop (fun q => q.1 = false) count ;;
  forAll z (.atom (acc z) ;; .ite (fun q => q.1 = true) (absent z) skip) ;;
  .atom (ctrl fun q => (true, q.2))

lemma main_noPush : main.All Ins.NoPush := by
  simp only [main, begin, count, absent, treat, forAll, prove, walk, check, refute, skip, fail,
    Prog.All, Ins.NoPush, and_self]

section run
variable {V : Type} {w : World V} {a₀ : V} {N K : ℕ} {num lv : V → ℕ}

abbrev St (V : Type) := Regs Unit Var V

/-- At most the variables in `A` are changed. -/
structure Keep (A : List Var) (s t : St V) : Prop where
  W : ∀ x, x ∉ A → t.W x = s.W x
  S : t.S = s.S

lemma Keep.trans {A : List Var} {s t r : St V} (h : Keep A s t) (k : Keep A t r) : Keep A s r :=
  ⟨fun x hx => (k.W x hx).trans (h.W x hx), k.S.trans h.S⟩

lemma Keep.mono {A B : List Var} {s t : St V} (h : Keep A s t) (hB : A ⊆ B) : Keep B s t :=
  ⟨fun x hx => h.W x fun k => hx (hB k), h.S⟩

lemma run_check {s t : St V} (hS : s.S = []) : RunR w check s t ↔ s.r = true ∧ t = s := by
  constructor
  · rintro (⟨h, rfl⟩ | ⟨-, W, S, h, -⟩)
    · exact ⟨h, rfl⟩
    · rw [hS] at h; cases h
  · rintro ⟨h, rfl⟩; exact .inl ⟨h, rfl⟩

lemma run_refute {s t : St V} (hS : s.S = []) : RunR w refute s t ↔ s.r = false ∧ t = s := by
  constructor
  · rintro (⟨-, W, S, h, -⟩ | ⟨h, rfl⟩)
    · rw [hS] at h; cases h
    · exact ⟨by simpa using h, rfl⟩
  · rintro ⟨h, rfl⟩; exact .inr ⟨by simp [h], rfl⟩

/-- The points that can be reached in at most `n` steps. -/
def R (E : V → V → Prop) (a : V) (n : ℕ) : Set V := {v | way E n a v}

section prove
variable {s t : St V} {y b : Var}

lemma walk_sound (G : Good w a₀ N K num lv) (hb : b ∉ [p, q, j]) (hS : s.S = [])
    (go : s.r = false) (hw : way w.E (num (s.W j)) a₀ (s.W p)) (le : num (s.W j) ≤ num (s.W b))
    (hr : s.r = true ↔ s.W j = s.W b) (h : RunR w (walk b) s t) :
    Keep [p, q, j] s t ∧ way w.E (num (t.W j)) a₀ (t.W p) ∧ num (t.W j) ≤ num (t.W b) ∧
      (t.r = true ↔ t.W j = t.W b) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hb
  have ne : num (s.W j) ≠ num (s.W b) := fun e => by
    have := hr.mpr (G.num_inj e); rw [go] at this; cases this
  have nl : ¬ w.last (s.W j) := fun l => by
    rw [G.num_last] at l; have := G.num_lt (s.W b); omega
  have hn := G.num_next _ nl
  obtain ⟨_, ⟨x, rfl⟩, _, rfl, s₂, h, _, rfl, _, rfl, rfl⟩ := h
  have key : (s.W p = x ∨ w.E (s.W p) x) ∧ s₂.W = Function.update s.W q x ∧ s₂.S = [] := by
    rcases h with ⟨e, rfl⟩ | ⟨-, _, rfl, h⟩
    · exact ⟨.inl (by simpa using e), rfl, hS⟩
    · obtain ⟨e, rfl⟩ := (run_check (by exact hS)).mp h
      exact ⟨.inr (by simpa using e), rfl, hS⟩
  obtain ⟨e, hW, hS'⟩ := key
  refine ⟨⟨fun x hx => ?_, by simp [hS, hS']⟩, ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    simp [hW, hx]
  · simp only [hW, Function.update_self, ne_eq, reduceCtorEq, not_false_eq_true,
      Function.update_of_ne, hn]
    exact ⟨_, hw, e⟩
  · simp [hW, hn, hb]; omega
  · simp [hW, hb]

lemma prove_sound (G : Good w a₀ N K num lv) (hb : b ∉ [p, q, j]) (hy : y ∉ [p, q, j])
    (hS : s.S = []) (ha : s.W a = a₀) (h : RunR w (prove y b) s t) :
    Keep [p, q, j] s t ∧ s.W y ∈ R w.E a₀ (num (s.W b)) := by
  obtain ⟨_, rfl, _, rfl, _, rfl, s₁, ⟨h, stop⟩, _, rfl, h'⟩ := h
  have hb' := hb
  have hy' := hy
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hb' hy'
  have inv := Prog.loop_inv (act := Ins.act w) (ct := fun s : St V => (s.r, s.c)) (p := walk b)
    (b := fun q => q.1 = false)
    (fun t => Keep [p, q, j] s t ∧ way w.E (num (t.W j)) a₀ (t.W p) ∧ num (t.W j) ≤ num (t.W b) ∧
      (t.r = true ↔ t.W j = t.W b)) (by
      rintro s₁ t₁ ⟨k, h₁, h₂, h₃⟩ go r
      obtain ⟨k', h'⟩ := walk_sound G hb (k.S.trans hS) go h₁ h₂ h₃ r
      exact ⟨k.trans k', h'⟩) (by
      refine ⟨⟨fun x hx => ?_, rfl⟩, ?_, ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
        simp [hx]
      · simp [ha, G.num_zero, way]
      · simp [G.num_zero]
      · simp) h
  obtain ⟨k, h₁, -, h₃⟩ := inv
  have e : s₁.W j = s₁.W b := h₃.mp (by simpa using stop)
  obtain ⟨e', rfl⟩ := (run_check (by exact k.S.trans hS)).mp h'
  have e' : s₁.W p = s₁.W y := by simpa using e'
  refine ⟨⟨k.W, k.S⟩, ?_⟩
  rw [e, e', k.W y hy, k.W b hb] at h₁
  exact h₁

open Classical in
lemma prove_complete (G : Good w a₀ N K num lv) (hb : b ∉ [p, q, j]) (hy : y ∉ [p, q, j])
    (hS : s.S = []) (ha : s.W a = a₀) (h : s.W y ∈ R w.E a₀ (num (s.W b))) :
    ∃ t, RunR w (prove y b) s t ∧ Keep [p, q, j] s t := by
  have hb' := hb
  have hy' := hy
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hb' hy'
  let s₀ : St V := ⟨decide (w.zero = s.W b), s.c,
    Function.update (Function.update s.W p (s.W a)) j w.zero, s.S⟩
  have steps : ∀ n ≤ num (s.W b), ∀ x, way w.E n a₀ x → ∃ t,
      ReflTransGen (fun s t => s.r = false ∧ RunR w (walk b) s t) s₀ t ∧
      Keep [p, q, j] s t ∧ t.W p = x ∧ num (t.W j) = n ∧ (t.r = true ↔ t.W j = t.W b) := by
    intro n
    induction n with
    | zero =>
      rintro - x rfl
      refine ⟨s₀, .refl, ⟨fun x hx => ?_, rfl⟩, ?_, ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
        simp [s₀, hx]
      · simp [s₀, ha]
      · simp [s₀, G.num_zero]
      · simp [s₀, hb']
    | succ n ih =>
      rintro hn x ⟨y', h, e⟩
      obtain ⟨t, r, k, h₁, h₂, h₃⟩ := ih (by omega) y' h
      have ne : t.W j ≠ t.W b := fun e => by rw [e, k.W b hb] at h₂; omega
      have nl : ¬ w.last (t.W j) := fun l => by
        rw [G.num_last] at l; have := G.num_lt (s.W b); omega
      have hn' := G.num_next _ nl
      have go : t.r = false := by
        rw [Bool.eq_false_iff]; exact fun e => ne (h₃.mp e)
      have mid : ∃ r₁, RunR w (.ite (fun q => q.1 = true) skip (.atom (edge p q) ;; check))
          ⟨decide (Function.update t.W q x p = Function.update t.W q x q), t.c,
            Function.update t.W q x, t.S⟩ ⟨r₁, t.c, Function.update t.W q x, t.S⟩ := by
        by_cases c : y' = x
        · exact ⟨_, .inl ⟨by simp [h₁, c], rfl⟩⟩
        · refine ⟨_, .inr ⟨by simp [h₁, c], _, rfl, (run_check (by exact k.S.trans hS)).mpr
            ⟨?_, rfl⟩⟩⟩
          simpa [h₁] using e.resolve_left c
      obtain ⟨r₁, mid⟩ := mid
      refine ⟨_, r.tail ⟨go, _, ⟨x, rfl⟩, _, rfl, _, mid, _, rfl, _, rfl, rfl⟩,
        ⟨fun x hx => ?_, k.S⟩, ?_, ?_, ?_⟩
      · have := k.W x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
        simp [hx, this]
      · simp
      · simp [hn', h₂]
      · simp [hb']
  obtain ⟨t, r, k, h₁, h₂, h₃⟩ := steps _ le_rfl _ h
  have e : t.W j = t.W b := G.num_inj (by rw [h₂, k.W b hb])
  refine ⟨_, ⟨_, rfl, _, rfl, _, rfl, t, ⟨?_, by simp [h₃.mpr e]⟩, _, rfl,
    (run_check (by exact k.S.trans hS)).mpr ⟨?_, rfl⟩⟩, ⟨k.W, k.S⟩⟩
  · simpa [s₀, hb', Function.update_of_ne hb'.2.2] using r
  · simp [h₁, k.W y hy]

end prove

section all
variable {y : Var} {B : Pr}

open Classical in
/-- An invariant for a search through all points. -/
lemma all_sound (G : Good w a₀ N K num lv) (I : ℕ → St V → Prop) {s t : St V}
    (h₀ : I 0 ⟨false, s.c, Function.update s.W y w.zero, s.S⟩)
    (h₁ : ∀ s t, I (num (s.W y)) s → RunR w B s t → t.W y = s.W y ∧
      I (num (s.W y) + 1) ⟨decide (w.last (t.W y)), t.c, Function.update t.W y (w.next (t.W y)), t.S⟩)
    (h : RunR w (forAll y B) s t) : I N t := by
  obtain ⟨_, rfl, _, rfl, h, stop⟩ := h
  have inv := Prog.loop_inv (act := Ins.act w) (ct := fun s : St V => (s.r, s.c))
    (b := fun q => q.1 = false) (p := B ;; .atom (next y))
    (fun s => (s.r = false ∧ I (num (s.W y)) s) ∨ (s.r = true ∧ I N s)) (by
      rintro s t (⟨-, h⟩ | ⟨c, -⟩) go ⟨u, r, rfl⟩
      · obtain ⟨e, h'⟩ := h₁ _ _ h r
        by_cases l : w.last (u.W y)
        · refine .inr ⟨by simpa using l, ?_⟩
          rw [e, G.num_last] at l
          rwa [l] at h'
        · refine .inl ⟨by simpa using l, ?_⟩
          simp only [Function.update_self]
          rw [← e] at h'
          rwa [G.num_next _ l]
      · rw [show s.r = false from go] at c; cases c)
    (.inl ⟨rfl, by simpa [G.num_zero] using h₀⟩) h
  rcases inv with ⟨c, -⟩ | ⟨-, h⟩
  · exact absurd c stop
  · exact h

open Classical in
lemma all_complete (G : Good w a₀ N K num lv) (I : ℕ → St V → Prop) {s : St V}
    (h₀ : I 0 ⟨false, s.c, Function.update s.W y w.zero, s.S⟩)
    (h₁ : ∀ s, I (num (s.W y)) s → ∃ t, RunR w B s t ∧ t.W y = s.W y ∧
      I (num (s.W y) + 1)
        ⟨decide (w.last (t.W y)), t.c, Function.update t.W y (w.next (t.W y)), t.S⟩) :
    ∃ t, RunR w (forAll y B) s t ∧ I N t := by
  have go : ∀ n s, num (s.W y) + 1 + n = N → s.r = false → I (num (s.W y)) s → ∃ t,
      RunR w (.loop (fun q => q.1 = false) (B ;; .atom (next y))) s t ∧ I N t := by
    intro n
    induction n with
    | zero =>
      intro s hn hr h
      obtain ⟨t, r, e, h'⟩ := h₁ s h
      have l : w.last (t.W y) := by rw [e, G.num_last]; exact hn
      refine ⟨_, Prog.run_loop.mpr (.inl ⟨hr, _, ⟨t, r, rfl⟩, Prog.run_loop.mpr (.inr ⟨?_, rfl⟩)⟩),
        by rwa [show num (s.W y) + 1 = N from hn] at h'⟩
      simpa using l
    | succ n ih =>
      intro s hn hr h
      obtain ⟨t, r, e, h'⟩ := h₁ s h
      have l : ¬ w.last (t.W y) := by rw [e, G.num_last]; omega
      have hn' := G.num_next _ l
      have e' : num (Function.update t.W y (w.next (t.W y)) y) = num (s.W y) + 1 := by
        rw [Function.update_self, hn', e]
      obtain ⟨t', r', h''⟩ := ih
        ⟨decide (w.last (t.W y)), t.c, Function.update t.W y (w.next (t.W y)), t.S⟩
        (by simp only [e']; omega) (by simpa using l) (by simp only [e']; exact h')
      exact ⟨t', Prog.run_loop.mpr (.inl ⟨hr, _, ⟨t, r, rfl⟩, r'⟩), h''⟩
  have pos := G.num_lt w.zero
  obtain ⟨t, r, h⟩ := go (N - 1) ⟨false, s.c, Function.update s.W y w.zero, s.S⟩
    (by simp only [Function.update_self, G.num_zero] at pos ⊢; omega) rfl
    (by simpa [G.num_zero] using h₀)
  exact ⟨t, ⟨_, rfl, _, rfl, r⟩, h⟩

end all

section counting

lemma finite (G : Good w a₀ N K num lv) : Finite V :=
  Finite.of_injective (fun v => (⟨num v, G.num_lt v⟩ : Fin N)) fun _ _ h =>
    G.num_inj (congrArg Fin.val h)

/-- Some configuration cannot be reached, so all the numbers can be stored. -/
lemma card_lt (G : Good w a₀ N K num lv) (n : ℕ) {T : Set V} (hT : T ⊆ R w.E a₀ n) :
    T.ncard < N := by
  have := finite G
  obtain ⟨x, hx⟩ := G.spare
  have h₁ : T.ncard < (Set.univ : Set V).ncard := Set.ncard_lt_ncard
    ⟨Set.subset_univ _, fun h => hx (way_reach (hT (h (Set.mem_univ x))))⟩
  have h₂ : (Set.univ : Set V).ncard ≤ N := by
    rw [Set.ncard_univ]
    simpa using Nat.card_le_card_of_injective (fun v => (⟨num v, G.num_lt v⟩ : Fin N))
      fun _ _ h => G.num_inj (congrArg Fin.val h)
  omega

/-- The elements of `T` that come before the number `n`. -/
def upTo (num : V → ℕ) (T : Set V) (n : ℕ) : Set V := {x ∈ T | num x < n}

lemma upTo_zero (T : Set V) : upTo num T 0 = ∅ := by ext; simp [upTo]

lemma upTo_all (G : Good w a₀ N K num lv) (T : Set V) : upTo num T N = T := by
  ext x; simp [upTo, G.num_lt x]

lemma upTo_in (G : Good w a₀ N K num lv) {T : Set V} {x : V} (h : x ∈ T) :
    (upTo num T (num x + 1)).ncard = (upTo num T (num x)).ncard + 1 := by
  have := finite G
  have e : upTo num T (num x + 1) = insert x (upTo num T (num x)) := by
    ext z
    simp only [upTo, Set.mem_ofPred_eq, Set.mem_insert_iff]
    constructor
    · rintro ⟨h₁, h₂⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h₂ with l | l
      · exact .inr ⟨h₁, l⟩
      · exact .inl (G.num_inj l)
    · rintro (rfl | ⟨h₁, h₂⟩)
      · exact ⟨h, by omega⟩
      · exact ⟨h₁, by omega⟩
  rw [e, Set.ncard_insert_of_notMem (by simp [upTo])]

lemma upTo_out (G : Good w a₀ N K num lv) {T : Set V} {x : V} (h : x ∉ T) :
    upTo num T (num x + 1) = upTo num T (num x) := by
  ext z
  simp only [upTo, Set.mem_ofPred_eq]
  refine ⟨fun ⟨h₁, h₂⟩ => ⟨h₁, ?_⟩, fun ⟨h₁, h₂⟩ => ⟨h₁, by omega⟩⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp h₂ with l | l
  · exact l
  · exact absurd (G.num_inj l ▸ h₁) h

lemma next_num (G : Good w a₀ N K num lv) {n : ℕ} {T : Set V} (hT : T ⊆ R w.E a₀ n) {x : V}
    (h : num x + 1 = T.ncard) : num (w.next x) = T.ncard := by
  have := card_lt G n hT
  rw [G.num_next _ fun l => by rw [G.num_last] at l; omega, h]

end counting

section absent
variable {s t : St V} {y : Var}

/-- Step 1, first half: a successful run has treated all elements of `R i`. -/
lemma absent_sound (G : Good w a₀ N K num lv) (hy : y ∉ [u, tally, p, q, j])
    (hS : s.S = []) (ha : s.W a = a₀)
    (hc : num (s.W cnt) = (R w.E a₀ (num (s.W i))).ncard) (h : RunR w (absent y) s t) :
    Keep [u, tally, p, q, j] s t ∧ s.W y ∉ R w.E a₀ (num (s.W i) + 1) := by
  have := finite G
  have hy' := hy
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy'
  obtain ⟨_, rfl, s₁, h, _, rfl, h'⟩ := h
  have inv := all_sound (y := u) G (fun n t => Keep [u, tally, p, q, j] s t ∧ ∃ T : Set V,
      (∀ x ∈ T, x ∈ R w.E a₀ (num (s.W i)) ∧ x ≠ s.W y ∧ ¬ w.E x (s.W y) ∧ num x < n) ∧
      num (t.W tally) = T.ncard) (by
    refine ⟨⟨fun x hx => ?_, rfl⟩, ∅, by simp, by simp [G.num_zero]⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    simp [hx]) (by
    rintro s₁ t₁ ⟨k, T, hT, ht⟩ ⟨_, ⟨b, rfl⟩, ⟨-, r⟩ | ⟨-, rfl⟩⟩
    · obtain ⟨s₂, r, _, rfl, s₃, r₁, _, rfl, s₄, r₂, rfl⟩ := r
      obtain ⟨k₂, m₂⟩ := prove_sound (y := u) (b := i) G (by simp) (by simp) (by exact k.S.trans hS)
        (by simpa using (k.W a (by simp)).trans ha) r
      have S₂ : s₂.S = [] := k₂.S.trans (k.S.trans hS)
      obtain ⟨e₁, rfl⟩ := (run_refute (by exact S₂)).mp r₁
      obtain ⟨e₂, rfl⟩ := (run_refute (by exact S₂)).mp r₂
      have k₃ : Keep [u, tally, p, q, j] s s₂ :=
        k.trans (Keep.mono (A := [p, q, j]) ⟨k₂.W, k₂.S⟩ (by simp))
      have hu : s₂.W u = s₁.W u := k₂.W u (by simp)
      have hi : s₁.W i = s.W i := k.W i (by simp)
      have ht' : s₂.W tally = s₁.W tally := k₂.W tally (by simp)
      simp only [decide_eq_false_iff_not, hu, k₃.W y hy] at e₁ e₂
      simp only [hi] at m₂
      refine ⟨by simpa using hu, ⟨fun x hx => ?_, k₃.S⟩, insert (s₁.W u) T, ?_, ?_⟩
      · have := k₃.W x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
        simp [hx, this]
      · intro x hx
        rcases Set.mem_insert_iff.mp hx with rfl | hx
        · exact ⟨m₂, e₁, e₂, by omega⟩
        · obtain ⟨h₁, h₂, h₃, h₄⟩ := hT x hx
          exact ⟨h₁, h₂, h₃, by omega⟩
      · have c : (insert (s₁.W u) T).ncard = T.ncard + 1 :=
          Set.ncard_insert_of_notMem fun h => by have := (hT _ h).2.2.2; omega
        have sub : insert (s₁.W u) T ⊆ R w.E a₀ (num (s.W i)) := by
          intro x hx
          rcases Set.mem_insert_iff.mp hx with rfl | hx
          · exact m₂
          · exact (hT x hx).1
        have := next_num G sub (x := s₁.W tally) (by rw [ht, c])
        simpa [ht'] using this
    · refine ⟨rfl, ⟨fun x hx => ?_, k.S⟩, T, fun x hx => ?_, ?_⟩
      · have := k.W x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
        simp [hx, this]
      · obtain ⟨h₁, h₂, h₃, h₄⟩ := hT x hx
        exact ⟨h₁, h₂, h₃, by omega⟩
      · simpa using ht) h
  obtain ⟨k, T, hT, ht⟩ := inv
  obtain ⟨e, rfl⟩ := (run_check (by exact k.S.trans hS)).mp h'
  have e : s₁.W tally = s₁.W cnt := by simpa using e
  refine ⟨⟨k.W, k.S⟩, ?_⟩
  have all : T = R w.E a₀ (num (s.W i)) := Set.eq_of_subset_of_ncard_le (fun x hx => (hT x hx).1)
    (by rw [← ht, e, k.W cnt (by simp), hc])
  rintro ⟨x, hx, e⟩
  obtain ⟨-, h₁, h₂, -⟩ := hT x (all ▸ hx)
  exact e.elim h₁ h₂

/-- Step 1, second half: the right guesses give a successful run. -/
lemma absent_complete (G : Good w a₀ N K num lv) (hy : y ∉ [u, tally, p, q, j])
    (hS : s.S = []) (ha : s.W a = a₀)
    (hc : num (s.W cnt) = (R w.E a₀ (num (s.W i))).ncard)
    (no : s.W y ∉ R w.E a₀ (num (s.W i) + 1)) :
    ∃ t, RunR w (absent y) s t ∧ Keep [u, tally, p, q, j] s t := by
  have := finite G
  obtain ⟨t, r, k, ht⟩ := all_complete (y := u) (B := treat y) (s := ⟨s.r, s.c,
      Function.update s.W tally w.zero, s.S⟩) G (fun n t => Keep [u, tally, p, q, j] s t ∧
      num (t.W tally) = (upTo num (R w.E a₀ (num (s.W i))) n).ncard) (by
    refine ⟨⟨fun x hx => ?_, rfl⟩, by simp [G.num_zero, upTo_zero]⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    simp [hx]) (by
    rintro s₁ ⟨k, ht⟩
    have hi : s₁.W i = s.W i := k.W i (by simp)
    by_cases m : s₁.W u ∈ R w.E a₀ (num (s.W i))
    · obtain ⟨s₂, r, k₂⟩ := prove_complete (s := ⟨true, s₁.c, s₁.W, s₁.S⟩) (y := u) (b := i) G
        (by simp) (by simp) (by exact k.S.trans hS) (by exact (k.W a (by simp)).trans ha)
        (by simpa only [hi] using m)
      have S₂ : s₂.S = [] := k₂.S.trans (k.S.trans hS)
      have k₃ : Keep [u, tally, p, q, j] s s₂ :=
        k.trans (Keep.mono (A := [p, q, j]) ⟨k₂.W, k₂.S⟩ (by simp))
      have hu : s₂.W u = s₁.W u := k₂.W u (by simp)
      have ht' : s₂.W tally = s₁.W tally := k₂.W tally (by simp)
      have ny := k₃.W y hy
      refine ⟨_, ⟨_, ⟨true, rfl⟩, .inl ⟨rfl, s₂, r, _, rfl, _, (run_refute (by exact S₂)).mpr
        ⟨?_, rfl⟩, _, rfl, _, (run_refute (by exact S₂)).mpr ⟨?_, rfl⟩, rfl⟩⟩, ?_,
        ⟨fun x hx => ?_, k₃.S⟩, ?_⟩
      · simp only [decide_eq_false_iff_not, hu, ny]
        exact fun e => no ⟨_, m, .inl e⟩
      · simp only [decide_eq_false_iff_not, hu, ny]
        exact fun e => no ⟨_, m, .inr e⟩
      · simpa using hu
      · have := k₃.W x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
        simp [hx, this]
      · have c := upTo_in G m
        have := next_num G (T := upTo num (R w.E a₀ (num (s.W i))) (num (s₁.W u) + 1))
          (fun x hx => hx.1) (x := s₁.W tally) (by rw [ht, c])
        simpa [ht'] using this
    · refine ⟨_, ⟨_, ⟨false, rfl⟩, .inr ⟨by simp, rfl⟩⟩, rfl, ⟨fun x hx => ?_, k.S⟩, ?_⟩
      · have := k.W x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
        simp [hx, this]
      · rw [upTo_out G m]; simpa using ht)
  rw [upTo_all G] at ht
  refine ⟨_, ⟨_, rfl, t, r, _, rfl, (run_check (by exact k.S.trans hS)).mpr ⟨?_, rfl⟩⟩,
    ⟨k.W, k.S⟩⟩
  have : t.W tally = t.W cnt := G.num_inj (by rw [ht, k.W cnt (by simp), hc])
  simpa using this

end absent

/-- Between two rounds the number for `i` is known. -/
structure Known (w : World V) (a₀ : V) (num : V → ℕ) (s : St V) : Prop where
  S : s.S = []
  a : s.W a = a₀
  next : s.W i' = w.next (s.W i)
  r : s.r = true ↔ w.last (s.W i)
  cnt : num (s.W cnt) = (R w.E a₀ (num (s.W i))).ncard

section count
variable {s t : St V}

/-- The invariant of the search through all `v`. -/
structure Part (w : World V) (a₀ : V) (num : V → ℕ) (s : St V) (n : ℕ) (t : St V) : Prop where
  S : t.S = []
  a : t.W a = a₀
  i : t.W i = s.W i
  i' : t.W i' = s.W i'
  cnt : t.W cnt = s.W cnt
  cnt' : num (t.W cnt') = (upTo num (R w.E a₀ (num (s.W .i'))) n).ncard

lemma Part.keep {n : ℕ} {t r : St V} (h : Part w a₀ num s n t) {A : List Var} (k : Keep A t r)
    (hA : ∀ x ∈ [Var.a, .i, .i', .cnt, .cnt'], x ∉ A) : Part w a₀ num s n r where
  S := k.S.trans h.S
  a := (k.W _ (hA _ (by simp))).trans h.a
  i := (k.W _ (hA _ (by simp))).trans h.i
  i' := (k.W _ (hA _ (by simp))).trans h.i'
  cnt := (k.W _ (hA _ (by simp))).trans h.cnt
  cnt' := by rw [k.W _ (hA _ (by simp))]; exact h.cnt'

lemma part_zero (G : Good w a₀ N K num lv) (h : Known w a₀ num s) (r : Bool) (x : V) :
    Part w a₀ num s 0 ⟨r, s.c, Function.update (Function.update s.W .cnt' w.zero) v x, s.S⟩ := by
  constructor <;> simp [h.S, h.a, upTo_zero, G.num_zero]

lemma count_end (G : Good w a₀ N K num lv) (h : Part w a₀ num s N t)
    (hi : num (s.W i') = num (s.W i) + 1) :
    ∃ t', RunR w (.atom (copy cnt cnt') ;; .atom (copy i i') ;; .atom (next i')) t t' ∧
      Known w a₀ num t' ∧ num (t'.W i) = num (s.W i) + 1 := by
  refine ⟨_, ⟨_, rfl, _, rfl, rfl⟩, ?_, by simp [h.i', hi]⟩
  have := h.cnt'
  rw [upTo_all G] at this
  constructor <;> simp [h.S, h.a, h.i', this]

/-- Step 2, one round: every run that is not stopped ends with the right number. -/
lemma count_sound (G : Good w a₀ N K num lv) (h : Known w a₀ num s) (go : s.r = false)
    (r : RunR w count s t) : Known w a₀ num t ∧ num (t.W i) = num (s.W i) + 1 := by
  have nl : ¬ w.last (s.W i) := fun l => by have := h.r.mpr l; rw [go] at this; cases this
  have hi : num (s.W i') = num (s.W i) + 1 := by rw [h.next, G.num_next _ nl]
  obtain ⟨_, rfl, s₁, r, r'⟩ := r
  have inv := all_sound (y := v) G (Part w a₀ num s) (part_zero G h _ _) (by
    rintro s₁ t₁ P ⟨_, ⟨b, rfl⟩, ⟨hb, s₂, r, rfl⟩ | ⟨-, r⟩⟩
    · obtain ⟨k, m⟩ := prove_sound (y := v) (b := i') G (by simp) (by simp) (s := ⟨b, s₁.c, s₁.W, s₁.S⟩)
        P.S P.a r
      have P₂ := P.keep (r := s₂) (A := [p, q, j]) ⟨k.W, k.S⟩ (by simp)
      have hv : s₂.W v = s₁.W v := k.W v (by simp)
      simp only [P.i'] at m
      refine ⟨by simpa using hv, ?_⟩
      have c := upTo_in G m
      have nx := next_num G (T := upTo num (R w.E a₀ (num (s.W i'))) (num (s₁.W v) + 1))
        (fun x hx => hx.1) (x := s₂.W cnt') (by
          rw [c, show s₂.W cnt' = s₁.W cnt' from k.W _ (by simp), P.cnt'])
      constructor <;> simp [P₂.S, P₂.a, P₂.i, P₂.i', P₂.cnt, nx]
    · obtain ⟨k, m⟩ := absent_sound (s := ⟨b, s₁.c, s₁.W, s₁.S⟩) (y := v) G (by simp) P.S P.a
        (by simp only [P.cnt, P.i]; exact h.cnt) r
      have P₂ := P.keep (r := t₁) (A := [u, tally, p, q, j]) ⟨k.W, k.S⟩ (by simp)
      simp only [P.i, ← hi] at m
      refine ⟨k.W v (by simp), ?_⟩
      constructor <;> simp [P₂.S, P₂.a, P₂.i, P₂.i', P₂.cnt, P₂.cnt', upTo_out G m]) r
  obtain ⟨t', r'', res⟩ := count_end G inv hi
  have : t = t' := regs_det (by simp only [Prog.All, Ins.Det, and_self]) r' r''
  exact this ▸ res

lemma count_complete (G : Good w a₀ N K num lv) (h : Known w a₀ num s) (go : s.r = false) :
    ∃ t, RunR w count s t := by
  have nl : ¬ w.last (s.W i) := fun l => by have := h.r.mpr l; rw [go] at this; cases this
  have hi : num (s.W i') = num (s.W i) + 1 := by rw [h.next, G.num_next _ nl]
  obtain ⟨t, r, P⟩ := all_complete (y := v)
    (B := .atom coin ;; .ite (fun q => q.1 = true) (prove v i' ;; .atom (next cnt')) (absent v))
    (s := ⟨s.r, s.c, Function.update s.W cnt' w.zero, s.S⟩) G (Part w a₀ num s)
    (part_zero G h _ _) (by
    intro s₁ P
    by_cases m : s₁.W v ∈ R w.E a₀ (num (s.W i'))
    · obtain ⟨s₂, r, k⟩ := prove_complete (s := ⟨true, s₁.c, s₁.W, s₁.S⟩) (y := v) (b := i') G
        (by simp) (by simp) P.S P.a (by simpa only [P.i'] using m)
      have P₂ := P.keep (r := s₂) (A := [p, q, j]) ⟨k.W, k.S⟩ (by simp)
      refine ⟨_, ⟨_, ⟨true, rfl⟩, .inl ⟨rfl, s₂, r, rfl⟩⟩, by simpa using k.W v (by simp), ?_⟩
      have c := upTo_in G m
      have nx := next_num G (T := upTo num (R w.E a₀ (num (s.W i'))) (num (s₁.W v) + 1))
        (fun x hx => hx.1) (x := s₂.W cnt') (by
          rw [c, show s₂.W cnt' = s₁.W cnt' from k.W _ (by simp), P.cnt'])
      constructor <;> simp [P₂.S, P₂.a, P₂.i, P₂.i', P₂.cnt, nx]
    · obtain ⟨s₂, r, k⟩ := absent_complete (s := ⟨false, s₁.c, s₁.W, s₁.S⟩) (y := v) G (by simp)
        P.S P.a (by simp only [P.cnt, P.i]; exact h.cnt) (by simpa only [P.i, ← hi] using m)
      have P₂ := P.keep (r := s₂) (A := [u, tally, p, q, j]) ⟨k.W, k.S⟩ (by simp)
      refine ⟨_, ⟨_, ⟨false, rfl⟩, .inr ⟨by simp, r⟩⟩, k.W v (by simp), ?_⟩
      constructor <;> simp [P₂.S, P₂.a, P₂.i, P₂.i', P₂.cnt, P₂.cnt', upTo_out G m])
  obtain ⟨t', r', -⟩ := count_end G P hi
  exact ⟨t', _, rfl, t, r, r'⟩

end count

lemma begin_known (G : Good w a₀ N K num lv) :
    ∃ s, RunR w begin (initial () a₀) s ∧ Known w a₀ num s := by
  refine ⟨_, ⟨_, rfl, _, rfl, _, rfl, _, rfl, rfl⟩, ?_⟩
  have one : R w.E a₀ 0 = {a₀} := by ext x; simp [R, way, eq_comm]
  have := next_num G (n := 0) (T := {a₀}) (x := w.zero) (by rw [one]) (by simp [G.num_zero])
  constructor
  case r => exact (@decide_eq_true_iff _ (_)).trans (by simp [initial])
  all_goals simp [initial, G.num_zero, one, this]

/-- Step 2: a successful run exists if and only if no accepting point can be reached. -/
theorem main_run (G : Good w a₀ N K num lv) :
    (∃ t, RunR w main (initial () a₀) t ∧ t.r = true) ↔
      ¬ ∃ z, ReflTransGen w.E a₀ z ∧ w.Acc z := by
  have pos := G.num_lt a₀
  obtain ⟨s₀, r₀, k₀⟩ := begin_known G
  have reach : ∀ x, x ∈ R w.E a₀ (N - 1 + 1) ↔ ReflTransGen w.E a₀ x := by
    refine fun x => ⟨way_reach, fun h => ?_⟩
    obtain ⟨n, hn, h⟩ := way_short G.num_inj G.num_lt h
    exact way_mono (by omega) h
  have final : ∀ {s : St V}, Known w a₀ num s → s.r = true → num (s.W i) = N - 1 := by
    intro s k h
    have := (G.num_last _).mp (k.r.mp h)
    omega
  constructor
  · rintro ⟨t, ⟨s, r, s₁, ⟨r₁, stop⟩, s₂, r₂, -⟩, -⟩ ⟨x, hx, ac⟩
    obtain rfl := regs_det (by simp only [begin, Prog.All, Ins.Det, and_self]) r₀ r
    have k₁ : Known w a₀ num s₁ := Prog.loop_inv (act := Ins.act w)
      (ct := fun s : St V => (s.r, s.c)) (b := fun q => q.1 = false) (p := count)
      (Known w a₀ num) (fun s t k go r => (count_sound G k go r).1) k₀ r₁
    have hi := final k₁ (by simpa using stop)
    have inv := all_sound (y := z) G (fun n t => Keep [z, u, tally, p, q, j] s₁ t ∧
      ∀ x, num x < n → w.Acc x → x ∉ R w.E a₀ (N - 1 + 1)) (by
        refine ⟨⟨fun x hx => ?_, rfl⟩, by simp⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
        simp [hx]) (by
        rintro s₃ t₃ ⟨k, no⟩ ⟨_, rfl, r⟩
        have key : Keep [u, tally, p, q, j] s₃ t₃ ∧
            (w.Acc (s₃.W z) → s₃.W z ∉ R w.E a₀ (N - 1 + 1)) := by
          rcases r with ⟨-, r⟩ | ⟨c, rfl⟩
          · obtain ⟨k', m⟩ := absent_sound (y := z) G (by simp) (by exact k.S.trans k₁.S)
              (by exact (k.W a (by simp)).trans k₁.a)
              (by simp only [k.W cnt (by simp), k.W i (by simp)]; exact k₁.cnt) r
            simp only [k.W i (by simp), hi] at m
            exact ⟨⟨k'.W, k'.S⟩, fun _ => m⟩
          · exact ⟨⟨fun _ _ => rfl, rfl⟩, fun h => absurd (by simpa using h) c⟩
        obtain ⟨k', m⟩ := key
        refine ⟨k'.W z (by simp), ⟨fun x hx => ?_, k'.S.trans k.S⟩, fun x hx => ?_⟩
        · have := (k.trans (k'.mono (by simp))).W x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
          simp [hx, this]
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hx with l | l
          · exact no x l
          · rw [G.num_inj l]; exact m) r₂
    exact inv.2 x (G.num_lt x) ac ((reach x).mpr hx)
  · intro no
    have loop : ∀ n s, num (s.W i) + n = N - 1 → Known w a₀ num s → ∃ t,
        RunR w (.loop (fun q => q.1 = false) count) s t ∧ Known w a₀ num t ∧ t.r = true := by
      intro n
      induction n with
      | zero =>
        intro s hn k
        have h : s.r = true := k.r.mpr ((G.num_last _).mpr (by omega))
        exact ⟨s, Prog.run_loop.mpr (.inr ⟨by simp [h], rfl⟩), k, h⟩
      | succ n ih =>
        intro s hn k
        have h : s.r = false := by
          rw [Bool.eq_false_iff]
          intro h; have := final k h; omega
        obtain ⟨t, r⟩ := count_complete G k h
        obtain ⟨k', e⟩ := count_sound G k h r
        obtain ⟨t', r', res⟩ := ih t (by omega) k'
        exact ⟨t', Prog.run_loop.mpr (.inl ⟨h, t, r, r'⟩), res⟩
    have b : num (s₀.W i) ≤ N - 1 := by have := G.num_lt (s₀.W i); omega
    obtain ⟨s₁, r₁, k₁, h₁⟩ := loop (N - 1 - num (s₀.W i)) s₀ (by omega) k₀
    have hi := final k₁ h₁
    obtain ⟨t, r₂, -⟩ := all_complete (y := z) (s := s₁)
      (B := .atom (acc z) ;; .ite (fun q => q.1 = true) (absent z) skip) G
      (fun _ t => Keep [z, u, tally, p, q, j] s₁ t) (by
        refine ⟨fun x hx => ?_, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
        simp [hx]) (by
        intro s₃ k
        have key : ∃ t₃, RunR w (.atom (acc z) ;; .ite (fun q => q.1 = true) (absent z) skip) s₃ t₃ ∧
            Keep [u, tally, p, q, j] s₃ t₃ := by
          by_cases c : w.Acc (s₃.W z)
          · obtain ⟨t₃, r, k'⟩ := absent_complete (s := ⟨true, s₃.c, s₃.W, s₃.S⟩) (y := z) G
              (by simp) (by exact k.S.trans k₁.S) (by exact (k.W a (by simp)).trans k₁.a)
              (by simp only [k.W cnt (by simp), k.W i (by simp)]; exact k₁.cnt) (by
                simp only [k.W i (by simp), hi]
                exact fun h => no ⟨_, (reach _).mp h, c⟩)
            exact ⟨t₃, ⟨_, rfl, .inl ⟨by simpa using c, by simpa [c] using r⟩⟩, ⟨k'.W, k'.S⟩⟩
          · exact ⟨_, ⟨_, rfl, .inr ⟨by simpa using c, rfl⟩⟩, ⟨fun _ _ => rfl, rfl⟩⟩
        obtain ⟨t₃, r, k'⟩ := key
        refine ⟨t₃, r, k'.W z (by simp), ⟨fun x hx => ?_, k'.S.trans k.S⟩⟩
        have := (k.trans (k'.mono (by simp))).W x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
        simp [hx, this])
    exact ⟨_, ⟨s₀, r₀, s₁, r₁, t, r₂, rfl⟩, rfl⟩

end run

/-- logic.complexity.immerman.proof. Let `s` be as in Savitch's theorem. If a nondeterministic
machine accepts `L` in space `s`, then some nondeterministic machine accepts the complement of `L`
in space `C' s n`. -/
theorem immerman (s : ℕ → ℕ) (hs : ∀ n : ℕ, Real.logb 2 (n + 2) ≤ s n)
    (mark : ∃ (M₀ : TM) (C : ℕ), M₀.Marks s ∧ M₀.InSpace fun n => C * s n)
    (L : Set (List Bool)) (M : TM) (hM : M.AcceptsSet L) (space : M.InSpace s) :
    ∃ (M' : TM) (C' : ℕ), M'.AcceptsSet Lᶜ ∧ M'.InSpace fun n => C' * s n := by
  obtain ⟨M₀, C, marks, sp⟩ := mark
  have hs' : ∀ n, n + 2 ≤ 2 ^ s n := fun n => two_pow_of_log (hs n)
  obtain ⟨M', b, -, h⟩ := realize hs' marks sp M space () main
  refine ⟨M', 2 * C + 5, fun x => ?_, fun x f N hf i => ?_⟩
  · obtain ⟨V, w, a, N, num, lv, G, acc, acc', -, -⟩ := h x
    rw [acc', main_run G, ← acc, hM x]
    rfl
  · obtain ⟨V, w, a, N', num, lv, G, -, -, -, bound⟩ := h x
    have np := no_push (w := w) main_noPush (s := initial () a) (L := 0) (by simp [initial])
    refine (bound 0 (fun t h => h.elim (np.2 t) (np.1 t)) f N hf i).trans ?_
    have one : 1 ≤ s x.length := by
      by_contra! k
      have := hs' x.length
      rw [show s x.length = 0 by omega] at this
      omega
    dsimp only
    generalize s x.length = S at one
    nlinarith

end Arche.Lessons.Complexity.Immerman

