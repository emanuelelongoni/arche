import Arche.Lessons.Complexity.MachineProgram

/-!
# Programs on a register and a stack

A machine keeps a word on one work tape (the register) and a second word on another one (the
stack). The actions `Op` are: a pass over the register with a finite control, a push of the
register on the stack, a pop, and a step that looks at the input tape. Each of them is carried out
by a program of transition tables (`Op.code`), whatever is written on the other work tapes.
-/

namespace Arche.Lessons.Complexity.Machine

open Relation

/-- The control passes over a word and rewrites it letter by letter. -/
inductive Sweep {σ Y : Type} (t : σ → Y → σ → Y → Prop) : σ → List Y → σ → List Y → Prop
  | nil (q) : Sweep t q [] q []
  | cons {q a r b q' l l'} : t q a r b → Sweep t r l q' l' → Sweep t q (a :: l) q' (b :: l')

lemma sweep_nil {σ Y : Type} {t : σ → Y → σ → Y → Prop} {q q' l'} :
    Sweep t q [] q' l' ↔ q' = q ∧ l' = [] :=
  ⟨by rintro ⟨⟩; exact ⟨rfl, rfl⟩, by rintro ⟨rfl, rfl⟩; exact .nil _⟩

lemma sweep_cons {σ Y : Type} {t : σ → Y → σ → Y → Prop} {q a l q' l'} :
    Sweep t q (a :: l) q' l' ↔ ∃ r b l₁, t q a r b ∧ Sweep t r l q' l₁ ∧ l' = b :: l₁ :=
  ⟨by rintro ⟨⟩; exact ⟨_, _, _, ‹_›, ‹_›, rfl⟩, by rintro ⟨r, b, l₁, h, k, rfl⟩; exact .cons h k⟩

lemma Sweep.length {σ Y : Type} {t : σ → Y → σ → Y → Prop} {q l q' l'}
    (h : Sweep t q l q' l') : l'.length = l.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- A store on the level of words. -/
@[ext] structure Words (σ Y : Type) where
  q : σ
  p : ℕ
  w : List Y
  v : List Y

inductive Op (σ Y : Type)
  | tick (t : σ → Sign → σ → Dir → Prop)
  | sweep (t : σ → Y → σ → Y → Prop)
  | push
  | pop

variable {σ Y : Type}

/-- The meaning of the actions. -/
def Op.act (x : List Bool) : Op σ Y → Words σ Y → Words σ Y → Prop
  | tick t, s, s' => ∃ q d, t s.q (sign x s.p) q d ∧ s' = ⟨q, shift x s.p d, s.w, s.v⟩
  | sweep t, s, s' => ∃ q w, Sweep t s.q s.w q w ∧ s' = ⟨q, s.p, w, s.v⟩
  | push, s, s' => s' = ⟨s.q, s.p, s.w, s.v ++ s.w⟩
  | pop, s, s' => ∃ v f, s.v = v ++ f ∧ f.length = s.w.length ∧ s' = ⟨s.q, s.p, f, v⟩

/-- An action that leaves at most one possibility. -/
def Op.Det : Op σ Y → Prop
  | tick t => ∀ q a q₁ d₁ q₂ d₂, t q a q₁ d₁ → t q a q₂ d₂ → q₁ = q₂ ∧ d₁ = d₂
  | sweep t => ∀ q a q₁ b₁ q₂ b₂, t q a q₁ b₁ → t q a q₂ b₂ → q₁ = q₂ ∧ b₁ = b₂
  | push => True
  | pop => True

/-- A word on a tape that is blank elsewhere. -/
def cell (l : List Y) (z : ℤ) : Option Y := if 0 ≤ z then l[z.toNat]? else none

lemma cell_neg (l : List Y) : cell l (-1) = none := by simp [cell]

lemma cell_length (l : List Y) : cell l l.length = none := by simp [cell]

lemma cell_mid (l : List Y) (a : Y) (l' : List Y) : cell (l ++ a :: l') l.length = some a := by
  simp [cell]

lemma update_mid (l : List Y) (a b : Y) (l' : List Y) :
    Function.update (cell (l ++ a :: l')) l.length (some b) = cell (l ++ b :: l') := by
  ext1 z
  by_cases h : z = l.length
  · subst h; simp [cell]
  · rw [Function.update_of_ne h]
    unfold cell
    split_ifs with hz
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hz
      have : n ≠ l.length := by exact_mod_cast h
      simp only [Int.toNat_natCast, List.getElem?_append]
      split_ifs with k
      · rfl
      · obtain ⟨j, hj⟩ : ∃ j, n - l.length = j + 1 := ⟨n - l.length - 1, by omega⟩
        rw [hj]; rfl
    · rfl

lemma update_end (l : List Y) (a : Y) :
    Function.update (cell l) l.length (some a) = cell (l ++ [a]) := by
  ext1 z
  by_cases h : z = l.length
  · subst h; simp [cell]
  · rw [Function.update_of_ne h]
    unfold cell
    split_ifs with hz
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hz
      have : n ≠ l.length := by exact_mod_cast h
      simp only [Int.toNat_natCast, List.getElem?_append]
      split_ifs with k
      · rfl
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
    · rfl

lemma update_erase (l : List Y) (a : Y) :
    Function.update (cell (l ++ [a])) l.length none = cell l := by
  rw [← update_end, Function.update_idem, ← cell_length l, Function.update_eq_self]

/-- What is on the other tapes, and an additional part of the state. -/
structure Rest (κ Z K : Type) where
  k : K
  tape : κ → ℤ → Z
  head : κ → ℤ

section
variable {κ G K : Type} (g₀ : G)

/-- The store with register tape `W`, stack tape `V` and heads `h`, `j`. -/
def st (r : Rest κ (G × Option Y) K) (f : Bool) (q : σ) (p : ℕ) (W : ℤ → Option Y) (h : ℤ)
    (V : ℤ → Option Y) (j : ℤ) : Cfg (κ ⊕ Bool) (G × Option Y) (K × σ × Bool) where
  q := (r.k, q, f)
  p := p
  tape := Sum.elim r.tape fun b z => (g₀, bif b then V z else W z)
  head := Sum.elim r.head fun b => bif b then j else h

/-- The store on the tapes that belongs to a store on the level of words. -/
def enc (r : Rest κ (G × Option Y) K) (s : Words σ Y) :
    Cfg (κ ⊕ Bool) (G × Option Y) (K × σ × Bool) :=
  st g₀ r true s.q s.p (cell s.w) 0 (cell s.v) s.v.length

abbrev Local (σ Y : Type) := σ × Bool → Option Y → Option Y →
  σ × Bool → Option Y → Option Y → Dir → Dir → Prop

/-- A transition that concerns only the register and the stack. -/
def onTapes (R : Local σ Y) :
    Table (κ ⊕ Bool) (G × Option Y) (K × σ × Bool) (K × σ × Bool) :=
  fun c _ g c' d g' μ => ∃ w v i j, R c.2 (g (.inr false)).2 (g (.inr true)).2 c'.2 w v i j ∧
    c'.1 = c.1 ∧ d = .S ∧ (g' = Sum.elim (fun i => g (.inl i)) fun b => (g₀, bif b then v else w)) ∧
    μ = Sum.elim (fun _ => .S) fun b => bif b then j else i

/-- A transition that concerns only the input tape and the control. -/
def onInput (t : σ → Sign → σ → Dir → Prop) :
    Table (κ ⊕ Bool) (G × Option Y) (K × σ × Bool) (K × σ × Bool) :=
  fun c a g c' d g' μ => t c.2.1 a c'.2.1 d ∧ c'.1 = c.1 ∧ c'.2.2 = c.2.2 ∧ g' = g ∧
    μ = fun _ => .S

variable {g₀} {r : Rest κ (G × Option Y) K} {x : List Bool}

lemma onTapes_iff {R : Local σ Y} {f q p W h V j t} :
    (onTapes g₀ R).Step x (st g₀ r f q p W h V j) t ↔ ∃ q' f' w v i k,
      R (q, f) (W h) (V j) (q', f') w v i k ∧
      t = st g₀ r f' q' p (Function.update W h w) (h + i.int) (Function.update V j v)
        (j + k.int) := by
  constructor
  · rintro ⟨d, g, μ, ⟨w, v, i, k, a, b, rfl, rfl, rfl⟩, e₁, e₂, e₃⟩
    refine ⟨t.q.2.1, t.q.2.2, w, v, i, k, a, Cfg.ext (Prod.ext b rfl) e₁ (e₂.trans ?_)
      (e₃.trans ?_)⟩
    · funext i z
      rcases i with i | _ | _
      · simp [st]
      · by_cases e : z = h
        · subst e; simp [st]
        · simp [st, Function.update_of_ne e]
      · by_cases e : z = j
        · subst e; simp [st]
        · simp [st, Function.update_of_ne e]
    · funext i
      rcases i with i | _ | _ <;> simp [st, Dir.int]
  · rintro ⟨q', f', w, v, i, k, a, rfl⟩
    refine ⟨_, _, _, ⟨w, v, i, k, a, rfl, rfl, rfl, rfl⟩, rfl, ?_, ?_⟩
    · funext i z
      rcases i with i | _ | _
      · simp [st]
      · by_cases e : z = h
        · subst e; simp [st]
        · simp [st, Function.update_of_ne e]
      · by_cases e : z = j
        · subst e; simp [st]
        · simp [st, Function.update_of_ne e]
    · funext i
      rcases i with i | _ | _ <;> simp [st, Dir.int]

lemma onInput_iff {u : σ → Sign → σ → Dir → Prop} {f q p W h V j t} :
    (onInput u).Step x (st g₀ r f q p W h V j) t ↔ ∃ q' d, u q (sign x p) q' d ∧
      t = st g₀ r f q' (shift x p d) W h V j := by
  constructor
  · rintro ⟨d, g, μ, ⟨a, b, c, rfl, rfl⟩, e₁, e₂, e₃⟩
    refine ⟨t.q.2.1, d, a, Cfg.ext (Prod.ext b (Prod.ext rfl c)) e₁ (e₂.trans ?_)
      (e₃.trans ?_)⟩ <;> simp [st, Dir.int]
  · rintro ⟨q', d, a, rfl⟩
    exact ⟨d, _, _, ⟨a, rfl, rfl, rfl, rfl⟩, rfl, by simp [st], by simp [st, Dir.int]⟩

inductive Mode
  | keep
  | push
  | pop

/-- The way from left to right; at the end the control turns around. -/
def fwd (m : Mode) (t : σ → Y → σ → Y → Prop) : Local σ Y
  | (q, _), some a, c, (q', f'), w, v, i, j => ∃ b, t q a q' b ∧ f' = true ∧ w = some b ∧ i = .R ∧
      match m with
      | .push => v = some a ∧ j = .R
      | _ => v = c ∧ j = .S
  | (q, _), none, c, (q', f'), w, v, i, j => q' = q ∧ f' = false ∧ w = none ∧ i = .L ∧ v = c ∧
      match m with
      | .pop => j = .L
      | _ => j = .S

/-- The way back. -/
def back (m : Mode) : Local σ Y
  | (q, _), some a, c, (q', f'), w, v, i, j => q' = q ∧ f' = false ∧ i = .L ∧
      match m with
      | .pop => ∃ b, c = some b ∧ w = some b ∧ v = none ∧ j = .L
      | _ => w = some a ∧ v = c ∧ j = .S
  | (q, _), none, c, (q', f'), w, v, i, j => q' = q ∧ f' = true ∧ w = none ∧ i = .R ∧ v = c ∧
      match m with
      | .pop => j = .R
      | _ => j = .S

abbrev Code (κ G K σ Y : Type) :=
  Prog (K × σ × Bool) (Table (κ ⊕ Bool) (G × Option Y) (K × σ × Bool) (K × σ × Bool))

variable (g₀) in
def goR (m : Mode) (t : σ → Y → σ → Y → Prop) : Code κ G K σ Y :=
  .loop (fun c => c.2.2 = true) (.atom (onTapes g₀ (fwd m t)))

variable (g₀) in
def goL (m : Mode) : Code κ G K σ Y :=
  .loop (fun c => c.2.2 = false) (.atom (onTapes g₀ (back m)))

variable (g₀) in
def Op.code : Op σ Y → Code κ G K σ Y
  | tick t => .atom (onInput t)
  | sweep t => .seq (goR g₀ .keep t) (goL g₀ .keep)
  | push => .seq (goR g₀ .push fun q a q' b => q' = q ∧ b = a) (goL g₀ .push)
  | pop => .seq (goR g₀ .pop fun q a q' b => q' = q ∧ b = a) (goL g₀ .pop)

def Mode.add : Mode → List Y → List Y
  | .push, l => l
  | _, _ => []

def Mode.off : Mode → ℤ
  | .pop => -1
  | _ => 0

/-- The heads are not far from the two words. -/
def Near (r : Rest κ (G × Option Y) K) (A B : ℕ)
    (u : Cfg (κ ⊕ Bool) (G × Option Y) (K × σ × Bool)) : Prop :=
  u.head ∘ .inl = r.head ∧ (-1 ≤ u.head (.inr false) ∧ u.head (.inr false) ≤ A) ∧
    (-1 ≤ u.head (.inr true) ∧ u.head (.inr true) ≤ B)

lemma near_st {A B : ℕ} {f q p W h V j} : Near r A B (st (σ := σ) g₀ r f q p W h V j) ↔
    (-1 ≤ h ∧ h ≤ A) ∧ (-1 ≤ j ∧ j ≤ B) := by
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨rfl, h⟩

section steps
variable {m : Mode} {t : σ → Y → σ → Y → Prop} {q : σ} {p : ℕ} {W V : ℤ → Option Y} {h j : ℤ}
  {u : Cfg (κ ⊕ Bool) (G × Option Y) (K × σ × Bool)}

lemma goR_true : Prog.Run (Prog.does x) Cfg.q (goR g₀ m t) (st g₀ r true q p W h V j) u ↔
    ∃ q' f' w v i k, fwd m t (q, true) (W h) (V j) (q', f') w v i k ∧
      Prog.Run (Prog.does x) Cfg.q (goR g₀ m t) (st g₀ r f' q' p (Function.update W h w)
        (h + i.int) (Function.update V j v) (j + k.int)) u := by
  rw [goR, Prog.run_loop]
  constructor
  · rintro (⟨-, s, a, b⟩ | ⟨a, -⟩)
    · obtain ⟨q', f', w, v, i, k, a', rfl⟩ := onTapes_iff.mp a
      exact ⟨q', f', w, v, i, k, a', b⟩
    · exact absurd rfl a
  · rintro ⟨q', f', w, v, i, k, a, b⟩
    exact .inl ⟨rfl, _, onTapes_iff.mpr ⟨q', f', w, v, i, k, a, rfl⟩, b⟩

lemma goR_false : Prog.Run (Prog.does x) Cfg.q (goR g₀ m t) (st g₀ r false q p W h V j) u ↔
    u = st g₀ r false q p W h V j := by
  rw [goR, Prog.run_loop]
  constructor
  · rintro (⟨a, -⟩ | ⟨-, a⟩)
    · cases a
    · exact a
  · exact fun a => .inr ⟨by rintro ⟨⟩, a⟩

lemma goL_false : Prog.Run (Prog.does x) Cfg.q (goL g₀ m) (st g₀ r false q p W h V j) u ↔
    ∃ q' f' w v i k, back m (q, false) (W h) (V j) (q', f') w v i k ∧
      Prog.Run (Prog.does x) Cfg.q (goL g₀ m) (st g₀ r f' q' p (Function.update W h w)
        (h + i.int) (Function.update V j v) (j + k.int)) u := by
  rw [goL, Prog.run_loop]
  constructor
  · rintro (⟨-, s, a, b⟩ | ⟨a, -⟩)
    · obtain ⟨q', f', w, v, i, k, a', rfl⟩ := onTapes_iff.mp a
      exact ⟨q', f', w, v, i, k, a', b⟩
    · exact absurd rfl a
  · rintro ⟨q', f', w, v, i, k, a, b⟩
    exact .inl ⟨rfl, _, onTapes_iff.mpr ⟨q', f', w, v, i, k, a, rfl⟩, b⟩

lemma goL_true : Prog.Run (Prog.does x) Cfg.q (goL g₀ m) (st g₀ r true q p W h V j) u ↔
    u = st g₀ r true q p W h V j := by
  rw [goL, Prog.run_loop]
  constructor
  · rintro (⟨a, -⟩ | ⟨-, a⟩)
    · cases a
    · exact a
  · exact fun a => .inr ⟨by rintro ⟨⟩, a⟩

lemma visR_true (hu : Prog.Vis (Prog.does x) Cfg.q (goR g₀ m t) (st g₀ r true q p W h V j) u) :
    u = st g₀ r true q p W h V j ∨
    ∃ q' f' w v i k, fwd m t (q, true) (W h) (V j) (q', f') w v i k ∧
      Prog.Vis (Prog.does x) Cfg.q (goR g₀ m t) (st g₀ r f' q' p (Function.update W h w)
        (h + i.int) (Function.update V j v) (j + k.int)) u := by
  rw [goR, Prog.vis_loop] at hu
  rcases hu with rfl | ⟨-, rfl | ⟨s, a, b⟩⟩
  · exact .inl rfl
  · exact .inl rfl
  · obtain ⟨q', f', w, v, i, k, a', rfl⟩ := onTapes_iff.mp a
    exact .inr ⟨q', f', w, v, i, k, a', b⟩

lemma visR_false (hu : Prog.Vis (Prog.does x) Cfg.q (goR g₀ m t) (st g₀ r false q p W h V j) u) :
    u = st g₀ r false q p W h V j := by
  rw [goR, Prog.vis_loop] at hu
  rcases hu with a | ⟨a, -⟩
  · exact a
  · cases a

lemma visL_false (hu : Prog.Vis (Prog.does x) Cfg.q (goL g₀ m) (st g₀ r false q p W h V j) u) :
    u = st g₀ r false q p W h V j ∨
    ∃ q' f' w v i k, back m (q, false) (W h) (V j) (q', f') w v i k ∧
      Prog.Vis (Prog.does x) Cfg.q (goL g₀ m) (st g₀ r f' q' p (Function.update W h w)
        (h + i.int) (Function.update V j v) (j + k.int)) u := by
  rw [goL, Prog.vis_loop] at hu
  rcases hu with rfl | ⟨-, rfl | ⟨s, a, b⟩⟩
  · exact .inl rfl
  · exact .inl rfl
  · obtain ⟨q', f', w, v, i, k, a', rfl⟩ := onTapes_iff.mp a
    exact .inr ⟨q', f', w, v, i, k, a', b⟩

lemma visL_true (hu : Prog.Vis (Prog.does x) Cfg.q (goL g₀ m) (st g₀ r true q p W h V j) u) :
    u = st g₀ r true q p W h V j := by
  rw [goL, Prog.vis_loop] at hu
  rcases hu with a | ⟨a, -⟩
  · exact a
  · cases a

end steps

lemma update_blank (l : List Y) : Function.update (cell l) l.length none = cell l := by
  rw [← cell_length l, Function.update_eq_self]

lemma update_neg (l : List Y) : Function.update (cell l) (-1) none = cell l := by
  rw [← cell_neg l, Function.update_eq_self]

lemma fwd_run (m : Mode) (t : σ → Y → σ → Y → Prop) (p : ℕ) (l' : List Y) :
    ∀ (l : List Y) (v : List Y) (q : σ) u,
      Prog.Run (Prog.does x) Cfg.q (goR g₀ m t)
        (st g₀ r true q p (cell (l ++ l')) l.length (cell v) v.length) u ↔
      ∃ q' l'', Sweep t q l' q' l'' ∧ u = st g₀ r false q' p (cell (l ++ l''))
        ((l ++ l'').length - 1) (cell (v ++ m.add l')) ((v ++ m.add l').length + m.off) := by
  induction l' with
  | nil =>
    intro l v q u
    simp only [goR_true, List.append_nil, cell_length, sweep_nil]
    have E : ∀ k, Dir.int k = m.off → st g₀ r false q p (Function.update (cell l) l.length none)
        (l.length + Dir.L.int) (Function.update (cell v) v.length none) (v.length + k.int) =
        st g₀ r false q p (cell l) (l.length - 1) (cell (v ++ m.add []))
          ((v ++ m.add []).length + m.off) := by
      intro k hk
      rw [update_blank, update_blank, hk, show m.add ([] : List Y) = [] by cases m <;> rfl,
        List.append_nil]
      rfl
    constructor
    · rintro ⟨q', f', w, c, i, k, ⟨rfl, rfl, rfl, rfl, rfl, h⟩, e⟩
      rw [goR_false, E k (by cases m <;> obtain rfl := h <;> rfl)] at e
      exact ⟨q', [], ⟨rfl, rfl⟩, by simpa using e⟩
    · rintro ⟨q', l'', ⟨rfl, rfl⟩, e⟩
      have hk : ∃ k, Dir.int k = m.off ∧ (match m with | .pop => k = Dir.L | _ => k = .S) := by
        cases m
        exacts [⟨.S, rfl, rfl⟩, ⟨.S, rfl, rfl⟩, ⟨.L, rfl, rfl⟩]
      obtain ⟨k, hk, hk'⟩ := hk
      rw [List.append_nil, ← E k hk] at e
      exact ⟨q', false, none, none, .L, k,
        ⟨rfl, rfl, rfl, rfl, rfl, by cases m <;> exact hk'⟩, goR_false.mpr e⟩
  | cons a l' ih =>
    intro l v q u
    simp only [goR_true, cell_mid, sweep_cons, cell_length]
    have E : ∀ (q' : σ) b c k, (match m with
          | .push => c = some a ∧ k = Dir.R
          | _ => c = none ∧ k = .S) → st g₀ r true q' p
            (Function.update (cell (l ++ a :: l')) l.length (some b)) (l.length + Dir.R.int)
            (Function.update (cell v) v.length c) (v.length + k.int) =
          st g₀ r true q' p (cell ((l ++ [b]) ++ l')) (l ++ [b]).length (cell (v ++ m.add [a]))
            (v ++ m.add [a]).length := by
      intro q' b c k h
      rw [update_mid]
      cases m <;> obtain ⟨rfl, rfl⟩ := h <;>
        simp [Mode.add, update_blank, update_end, Dir.int]
    have F : (v ++ m.add [a]) ++ m.add l' = v ++ m.add (a :: l') := by cases m <;> simp [Mode.add]
    constructor
    · rintro ⟨q', f', w, c, i, k, ⟨b, hb, rfl, rfl, rfl, h⟩, e⟩
      rw [E q' b c k h, ih, F] at e
      obtain ⟨q'', l'', s, e⟩ := e
      exact ⟨q'', b :: l'', ⟨q', b, l'', hb, s, rfl⟩, by simpa using e⟩
    · rintro ⟨q'', _, ⟨q', b, l'', hb, s, rfl⟩, e⟩
      obtain ⟨c, k, h⟩ : ∃ c k, (match m with
          | .push => c = some a ∧ k = Dir.R
          | _ => c = none ∧ k = .S) := by
        cases m
        exacts [⟨_, _, rfl, rfl⟩, ⟨_, _, rfl, rfl⟩, ⟨_, _, rfl, rfl⟩]
      refine ⟨q', true, some b, c, .R, k, ⟨b, hb, rfl, rfl, rfl, ?_⟩, ?_⟩
      · cases m <;> exact h
      · rw [E q' b c k h, ih, F]
        exact ⟨q'', l'', s, by simpa using e⟩

lemma fwd_vis (m : Mode) (t : σ → Y → σ → Y → Prop) (p : ℕ) (l' : List Y) :
    ∀ (l : List Y) (v : List Y) (q : σ) u,
      Prog.Vis (Prog.does x) Cfg.q (goR g₀ m t)
        (st g₀ r true q p (cell (l ++ l')) l.length (cell v) v.length) u →
      Near r (l ++ l').length (v ++ m.add l').length u := by
  induction l' with
  | nil =>
    intro l v q u h
    rcases visR_true h with rfl | ⟨q', f', w, c, i, k, a, h⟩
    · rw [near_st]; simp
    · rw [List.append_nil, cell_length] at a
      obtain ⟨rfl, rfl, rfl, rfl, rfl, a⟩ := a
      rw [visR_false h, near_st]
      cases m <;> obtain rfl := a <;> simp [Dir.int]
  | cons a l' ih =>
    intro l v q u h
    rcases visR_true h with rfl | ⟨q', f', w, c, i, k, e, h⟩
    · rw [near_st]; simp; omega
    · rw [cell_mid] at e
      obtain ⟨b, hb, rfl, rfl, rfl, e⟩ := e
      rw [update_mid] at h
      have := ih (l ++ [b]) (v ++ m.add [a]) q' u (by
        cases m <;> obtain ⟨rfl, rfl⟩ := e <;>
          simpa [Mode.add, cell_length, update_blank, update_end, Dir.int] using h)
      cases m <;> simpa [Mode.add] using this

lemma back_run (m : Mode) (hm : m ≠ .pop) (p : ℕ) (q : σ) (V : ℤ → Option Y) (j : ℤ)
    (l : List Y) : ∀ (l' : List Y) u,
      Prog.Run (Prog.does x) Cfg.q (goL g₀ m)
        (st g₀ r false q p (cell (l ++ l')) (l.length - 1) V j) u ↔
      u = st g₀ r true q p (cell (l ++ l')) 0 V j := by
  induction l using List.reverseRecOn with
  | nil =>
    intro l' u
    simp only [goL_false, List.nil_append, List.length_nil, Nat.cast_zero, zero_sub, cell_neg]
    constructor
    · rintro ⟨q', f', w, c, i, k, ⟨rfl, rfl, rfl, rfl, rfl, h⟩, e⟩
      rw [goL_true, update_neg, Function.update_eq_self] at e
      cases m <;> first | exact absurd rfl hm | (obtain rfl := h; simpa [Dir.int] using e)
    · rintro rfl
      refine ⟨q, true, none, V j, .R, .S, ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩, ?_⟩
      · cases m <;> first | exact absurd rfl hm | rfl
      · rw [goL_true, update_neg, Function.update_eq_self]; simp [Dir.int]
  | append_singleton l a ih =>
    intro l' u
    have e : ((l ++ [a]).length : ℤ) - 1 = l.length := by simp
    rw [e, List.append_assoc, List.singleton_append, goL_false, cell_mid]
    constructor
    · rintro ⟨q', f', w, c, i, k, ⟨rfl, rfl, rfl, h⟩, e⟩
      cases m <;> first
        | exact absurd rfl hm
        | (obtain ⟨rfl, rfl, rfl⟩ := h
           rw [update_mid, Function.update_eq_self] at e
           exact (ih (a :: l') u).mp (by simpa [Dir.int, sub_eq_add_neg] using e))
    · intro h
      refine ⟨q, false, some a, V j, .L, .S, ⟨rfl, rfl, rfl, ?_⟩, ?_⟩
      · cases m <;> first | exact absurd rfl hm | exact ⟨rfl, rfl, rfl⟩
      · rw [update_mid, Function.update_eq_self]
        simpa [Dir.int, sub_eq_add_neg] using (ih (a :: l') u).mpr h

lemma back_vis (m : Mode) (hm : m ≠ .pop) (p : ℕ) (q : σ) (V : ℤ → Option Y) (j : ℤ) (B : ℕ)
    (hj : -1 ≤ j ∧ j ≤ B) (l : List Y) : ∀ (l' : List Y) u,
      Prog.Vis (Prog.does x) Cfg.q (goL g₀ m)
        (st g₀ r false q p (cell (l ++ l')) (l.length - 1) V j) u →
      Near r (l ++ l').length B u := by
  induction l using List.reverseRecOn with
  | nil =>
    intro l' u h
    rcases visL_false h with rfl | ⟨q', f', w, c, i, k, a, h⟩
    · rw [near_st]; simp; omega
    · simp only [List.nil_append, List.length_nil, Nat.cast_zero, zero_sub, cell_neg] at a
      obtain ⟨rfl, rfl, rfl, rfl, rfl, a⟩ := a
      rw [visL_true h, near_st]
      cases m <;> first
        | exact absurd rfl hm
        | (obtain rfl := a; simp [Dir.int]; omega)
  | append_singleton l a ih =>
    intro l' u h
    have e : ((l ++ [a]).length : ℤ) - 1 = l.length := by simp
    rw [e, List.append_assoc, List.singleton_append] at h
    rcases visL_false h with rfl | ⟨q', f', w, c, i, k, b, h⟩
    · rw [near_st]; simp; omega
    · rw [cell_mid] at b
      obtain ⟨rfl, rfl, rfl, b⟩ := b
      cases m <;> first
        | exact absurd rfl hm
        | (obtain ⟨rfl, rfl, rfl⟩ := b
           rw [update_mid, Function.update_eq_self] at h
           simpa using ih (a :: l') u (by simpa [Dir.int, sub_eq_add_neg] using h))

lemma pop_run (p : ℕ) (q : σ) (l : List Y) : ∀ (l' v : List Y) u,
      Prog.Run (Prog.does x) Cfg.q (goL g₀ .pop)
        (st g₀ r false q p (cell (l ++ l')) (l.length - 1) (cell v) (v.length - 1)) u ↔
      ∃ v' f, v = v' ++ f ∧ f.length = l.length ∧
        u = st g₀ r true q p (cell (f ++ l')) 0 (cell v') v'.length := by
  induction l using List.reverseRecOn with
  | nil =>
    intro l' v u
    simp only [goL_false, List.nil_append, List.length_nil, Nat.cast_zero, zero_sub, cell_neg]
    constructor
    · rintro ⟨q', f', w, c, i, k, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, e⟩
      rw [goL_true, update_neg, Function.update_eq_self] at e
      exact ⟨v, [], by simp, rfl, by simpa [Dir.int] using e⟩
    · rintro ⟨v', f, rfl, hf, rfl⟩
      obtain rfl := List.length_eq_zero_iff.mp hf
      refine ⟨q, true, none, _, .R, .R, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
      rw [goL_true, update_neg, Function.update_eq_self]; simp [Dir.int]
  | append_singleton l a ih =>
    intro l' v u
    have e : ((l ++ [a]).length : ℤ) - 1 = l.length := by simp
    rw [e, List.append_assoc, List.singleton_append, goL_false, cell_mid]
    rcases List.eq_nil_or_concat v with rfl | ⟨v, b, rfl⟩
    · constructor
      · rintro ⟨q', f', w, c, i, k, ⟨rfl, rfl, rfl, b, h, -⟩, -⟩
        simp [cell] at h
      · rintro ⟨v', f, h, hf, -⟩
        obtain ⟨-, rfl⟩ := List.append_eq_nil_iff.mp h.symm
        simp at hf
    · have e' : ((v ++ [b]).length : ℤ) - 1 = v.length := by simp
      rw [List.concat_eq_append, e', cell_mid]
      constructor
      · rintro ⟨q', f', w, c, i, k, ⟨rfl, rfl, rfl, b', h, rfl, rfl, rfl⟩, e⟩
        cases h
        rw [update_mid, update_erase] at e
        obtain ⟨v', f, rfl, hf, rfl⟩ := (ih (b :: l') v u).mp
          (by simpa [Dir.int, sub_eq_add_neg] using e)
        exact ⟨v', f ++ [b], by simp, by simp [hf], by simp⟩
      · rintro ⟨v', f, h, hf, rfl⟩
        rcases List.eq_nil_or_concat f with rfl | ⟨f, b', rfl⟩
        · simp at hf
        rw [List.concat_eq_append, ← List.append_assoc] at h
        obtain ⟨rfl, h⟩ := List.append_inj' h (by simp)
        obtain rfl : b = b' := by simpa using h
        refine ⟨q, false, some b, none, .L, .L, ⟨rfl, rfl, rfl, b, rfl, rfl, rfl, rfl⟩, ?_⟩
        rw [update_mid, update_erase]
        have := (ih (b :: l') (v' ++ f) (st g₀ r true q p (cell (f ++ b :: l')) 0 (cell v')
          v'.length)).mpr ⟨v', f, rfl, by simpa using hf, rfl⟩
        simpa [Dir.int, sub_eq_add_neg] using this

lemma pop_vis (p : ℕ) (q : σ) (l : List Y) : ∀ (l' v : List Y) (A B : ℕ) u,
      (l ++ l').length ≤ A → v.length ≤ B →
      Prog.Vis (Prog.does x) Cfg.q (goL g₀ .pop)
        (st g₀ r false q p (cell (l ++ l')) (l.length - 1) (cell v) (v.length - 1)) u →
      Near r A B u := by
  induction l using List.reverseRecOn with
  | nil =>
    intro l' v A B u hA hB h
    rcases visL_false h with rfl | ⟨q', f', w, c, i, k, a, h⟩
    · rw [near_st]; simp; omega
    · simp only [List.nil_append, List.length_nil, Nat.cast_zero, zero_sub, cell_neg] at a
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := a
      rw [visL_true h, near_st]; simp [Dir.int]; omega
  | append_singleton l a ih =>
    intro l' v A B u hA hB h
    have e : ((l ++ [a]).length : ℤ) - 1 = l.length := by simp
    rw [e, List.append_assoc, List.singleton_append] at h
    simp only [List.length_append, List.length_singleton] at hA
    rcases visL_false h with rfl | ⟨q', f', w, c, i, k, b, h⟩
    · rw [near_st]; omega
    · rw [cell_mid] at b
      obtain ⟨rfl, rfl, rfl, b, hb, rfl, rfl, rfl⟩ := b
      rcases List.eq_nil_or_concat v with rfl | ⟨v, b', rfl⟩
      · simp [cell] at hb
      have e' : ((v ++ [b']).length : ℤ) - 1 = v.length := by simp
      rw [List.concat_eq_append, e', update_mid, update_erase] at h
      refine ih (b :: l') v A B u (by simp; omega) (by simp at hB; omega) ?_
      simpa [Dir.int, sub_eq_add_neg] using h

lemma sweep_id (q : σ) (l : List Y) {q' l'} :
    Sweep (fun q a q' b => q' = q ∧ b = a) q l q' l' ↔ q' = q ∧ l' = l := by
  induction l generalizing l' with
  | nil => exact sweep_nil
  | cons a l ih =>
    rw [sweep_cons]
    constructor
    · rintro ⟨r, b, l₁, ⟨rfl, rfl⟩, h, rfl⟩
      obtain ⟨rfl, rfl⟩ := ih.mp h
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨_, _, _, ⟨rfl, rfl⟩, ih.mpr ⟨rfl, rfl⟩, rfl⟩

/-- Each action is carried out by its program. -/
theorem Op.run (o : Op σ Y) (s : Words σ Y) (u) :
    Prog.Run (Prog.does x) Cfg.q (o.code g₀) (enc g₀ r s) u ↔
      ∃ s', o.act x s s' ∧ u = enc g₀ r s' := by
  have F := fun m t => fwd_run (x := x) (g₀ := g₀) (r := r) m t s.p s.w [] s.v s.q
  simp only [List.nil_append, List.length_nil, Nat.cast_zero] at F
  cases o with
  | tick t =>
    refine onInput_iff.trans ⟨?_, ?_⟩
    · rintro ⟨q, d, h, rfl⟩; exact ⟨_, ⟨q, d, h, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨q, d, h, rfl⟩, rfl⟩; exact ⟨q, d, h, rfl⟩
  | sweep t =>
    constructor
    · rintro ⟨u', h, k⟩
      obtain ⟨q', w', h', rfl⟩ := (F _ _ _).mp h
      have := (back_run (x := x) (g₀ := g₀) (r := r) .keep (by simp) s.p q'
        (cell (s.v ++ Mode.keep.add s.w)) _ w' [] u).mp (by simpa using k)
      exact ⟨_, ⟨q', w', h', rfl⟩, by simpa [Mode.add, Mode.off, enc] using this⟩
    · rintro ⟨_, ⟨q', w', h, rfl⟩, rfl⟩
      refine ⟨_, (F _ _ _).mpr ⟨q', w', h, rfl⟩, ?_⟩
      have := (back_run (x := x) (g₀ := g₀) (r := r) .keep (by simp) s.p q'
        (cell (s.v ++ Mode.keep.add s.w)) ((s.v ++ Mode.keep.add s.w).length + Mode.keep.off)
        w' [] _).mpr rfl
      simpa [Mode.add, Mode.off, enc] using this
  | push =>
    constructor
    · rintro ⟨u', h, k⟩
      obtain ⟨q', w', h', rfl⟩ := (F _ _ _).mp h
      obtain ⟨rfl, rfl⟩ := (sweep_id _ _).mp h'
      have := (back_run (x := x) (g₀ := g₀) (r := r) .push (by simp) s.p s.q
        (cell (s.v ++ Mode.push.add s.w)) _ s.w [] u).mp (by simpa using k)
      exact ⟨_, rfl, by simpa [Mode.add, Mode.off, enc] using this⟩
    · rintro ⟨_, rfl, rfl⟩
      refine ⟨_, (F _ _ _).mpr ⟨_, _, (sweep_id _ _).mpr ⟨rfl, rfl⟩, rfl⟩, ?_⟩
      have := (back_run (x := x) (g₀ := g₀) (r := r) .push (by simp) s.p s.q
        (cell (s.v ++ Mode.push.add s.w)) ((s.v ++ Mode.push.add s.w).length + Mode.push.off)
        s.w [] _).mpr rfl
      simpa [Mode.add, Mode.off, enc] using this
  | pop =>
    constructor
    · rintro ⟨u', h, k⟩
      obtain ⟨q', w', h', rfl⟩ := (F _ _ _).mp h
      obtain ⟨rfl, rfl⟩ := (sweep_id _ _).mp h'
      obtain ⟨v', f, a, b, c⟩ := (pop_run (x := x) (g₀ := g₀) (r := r) s.p s.q s.w [] s.v u).mp
        (by simpa [Mode.add, Mode.off, sub_eq_add_neg] using k)
      exact ⟨_, ⟨v', f, a, b, rfl⟩, by simpa [enc] using c⟩
    · rintro ⟨_, ⟨v', f, a, b, rfl⟩, rfl⟩
      refine ⟨_, (F _ _ _).mpr ⟨_, _, (sweep_id _ _).mpr ⟨rfl, rfl⟩, rfl⟩, ?_⟩
      have := (pop_run (x := x) (g₀ := g₀) (r := r) s.p s.q s.w [] s.v _).mpr
        ⟨v', f, a, b, rfl⟩
      simpa [Mode.add, Mode.off, enc, sub_eq_add_neg] using this

lemma Near.mono {A B A' B' : ℕ} (hA : A ≤ A') (hB : B ≤ B') {u}
    (h : Near (σ := σ) r A B u) : Near r A' B' u :=
  ⟨h.1, ⟨h.2.1.1, h.2.1.2.trans (by exact_mod_cast hA)⟩, h.2.2.1,
    h.2.2.2.trans (by exact_mod_cast hB)⟩

lemma near_enc (s : Words σ Y) : Near r s.w.length s.v.length (enc g₀ r s) := by
  rw [enc, near_st]; omega

/-- During an action the heads stay near the two words. -/
theorem Op.vis (o : Op σ Y) (s : Words σ Y) (u)
    (h : Prog.Vis (Prog.does x) Cfg.q (o.code g₀) (enc g₀ r s) u) :
    Near r s.w.length (s.v.length + s.w.length) u := by
  have V := fun m t => fwd_vis (x := x) (g₀ := g₀) (r := r) m t s.p s.w [] s.v s.q
  have F := fun m t => fwd_run (x := x) (g₀ := g₀) (r := r) m t s.p s.w [] s.v s.q
  simp only [List.nil_append, List.length_nil, Nat.cast_zero] at F V
  have le : ∀ m : Mode, (s.v ++ m.add s.w).length ≤ s.v.length + s.w.length := by
    intro m; cases m <;> simp [Mode.add]
  cases o with
  | tick t =>
    obtain rfl : u = _ := h
    exact (near_enc s).mono le_rfl (by omega)
  | sweep t =>
    rcases h with h | ⟨u', h, k⟩
    · exact (V _ _ _ h).mono le_rfl (le _)
    · obtain ⟨q', w', h', rfl⟩ := (F _ _ _).mp h
      have := back_vis (x := x) (g₀ := g₀) (r := r) .keep (by simp) s.p q'
        (cell (s.v ++ Mode.keep.add s.w)) ((s.v ++ Mode.keep.add s.w).length + Mode.keep.off)
        (s.v.length + s.w.length) (by simp [Mode.add, Mode.off]) w' [] u (by simpa using k)
      simpa [h'.length] using this
  | push =>
    rcases h with h | ⟨u', h, k⟩
    · exact (V _ _ _ h).mono le_rfl (le _)
    · obtain ⟨q', w', h', rfl⟩ := (F _ _ _).mp h
      have := back_vis (x := x) (g₀ := g₀) (r := r) .push (by simp) s.p q'
        (cell (s.v ++ Mode.push.add s.w)) ((s.v ++ Mode.push.add s.w).length + Mode.push.off)
        (s.v.length + s.w.length) (by simp [Mode.add, Mode.off]; omega) w' [] u (by simpa using k)
      simpa [h'.length] using this
  | pop =>
    rcases h with h | ⟨u', h, k⟩
    · exact (V _ _ _ h).mono le_rfl (le _)
    · obtain ⟨q', w', h', rfl⟩ := (F _ _ _).mp h
      obtain ⟨rfl, rfl⟩ := (sweep_id _ _).mp h'
      exact pop_vis (x := x) (g₀ := g₀) (r := r) s.p s.q s.w [] s.v _ _ u (by simp) (by omega)
        (by simpa [Mode.add, Mode.off, sub_eq_add_neg] using k)

lemma onTapes_det {R : Local σ Y} (h : ∀ c w v c₁ w₁ v₁ i₁ j₁ c₂ w₂ v₂ i₂ j₂,
    R c w v c₁ w₁ v₁ i₁ j₁ → R c w v c₂ w₂ v₂ i₂ j₂ →
      c₁ = c₂ ∧ w₁ = w₂ ∧ v₁ = v₂ ∧ i₁ = i₂ ∧ j₁ = j₂) :
    (onTapes (κ := κ) (K := K) g₀ R).Det := by
  rintro q a g q₁ d₁ g₁ μ₁ q₂ d₂ g₂ μ₂ ⟨w, v, i, j, r, a, rfl, rfl, rfl⟩
    ⟨w', v', i', j', r', a', rfl, rfl, rfl⟩
  obtain ⟨b, rfl, rfl, rfl, rfl⟩ := h _ _ _ _ _ _ _ _ _ _ _ _ _ r r'
  exact ⟨Prod.ext (a.trans a'.symm) b, rfl, rfl, rfl⟩

lemma fwd_det {m : Mode} {t : σ → Y → σ → Y → Prop}
    (ht : ∀ q a q₁ b₁ q₂ b₂, t q a q₁ b₁ → t q a q₂ b₂ → q₁ = q₂ ∧ b₁ = b₂) :
    (onTapes (κ := κ) (K := K) g₀ (fwd m t)).Det := by
  apply onTapes_det
  rintro ⟨q, f⟩ (_ | a) v ⟨q₁, f₁⟩ w₁ v₁ i₁ j₁ ⟨q₂, f₂⟩ w₂ v₂ i₂ j₂ h₁ h₂
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, h₁⟩ := h₁
    obtain ⟨rfl, rfl, rfl, rfl, rfl, h₂⟩ := h₂
    cases m <;> obtain rfl := h₁ <;> obtain rfl := h₂ <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨b, h, rfl, rfl, rfl, h₁⟩ := h₁
    obtain ⟨b', h', rfl, rfl, rfl, h₂⟩ := h₂
    obtain ⟨rfl, rfl⟩ := ht _ _ _ _ _ _ h h'
    cases m <;> obtain ⟨rfl, rfl⟩ := h₁ <;> obtain ⟨rfl, rfl⟩ := h₂ <;>
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩

lemma back_det {m : Mode} : (onTapes (σ := σ) (Y := Y) (κ := κ) (K := K) g₀ (back m)).Det := by
  apply onTapes_det
  rintro ⟨q, f⟩ (_ | a) v ⟨q₁, f₁⟩ w₁ v₁ i₁ j₁ ⟨q₂, f₂⟩ w₂ v₂ i₂ j₂ h₁ h₂
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, h₁⟩ := h₁
    obtain ⟨rfl, rfl, rfl, rfl, rfl, h₂⟩ := h₂
    cases m <;> obtain rfl := h₁ <;> obtain rfl := h₂ <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨rfl, rfl, rfl, h₁⟩ := h₁
    obtain ⟨rfl, rfl, rfl, h₂⟩ := h₂
    cases m
    · obtain ⟨rfl, rfl, rfl⟩ := h₁
      obtain ⟨rfl, rfl, rfl⟩ := h₂
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨rfl, rfl, rfl⟩ := h₁
      obtain ⟨rfl, rfl, rfl⟩ := h₂
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨b, rfl, rfl, rfl, rfl⟩ := h₁
      obtain ⟨b', h, rfl, rfl, rfl⟩ := h₂
      cases h
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩

lemma id_det (q : σ) (a : Y) (q₁ b₁ q₂ b₂) (h : q₁ = q ∧ b₁ = a) (k : q₂ = q ∧ b₂ = a) :
    q₁ = q₂ ∧ b₁ = b₂ := ⟨h.1.trans k.1.symm, h.2.trans k.2.symm⟩

lemma Op.Det.code {o : Op σ Y} (h : o.Det) :
    Prog.All Table.Det (o.code (κ := κ) (K := K) g₀) := by
  cases o with
  | tick t =>
    rintro q a g q₁ d₁ g₁ μ₁ q₂ d₂ g₂ μ₂ ⟨a₁, b₁, c₁, rfl, rfl⟩ ⟨a₂, b₂, c₂, rfl, rfl⟩
    obtain ⟨e, rfl⟩ := h _ _ _ _ _ _ a₁ a₂
    exact ⟨Prod.ext (b₁.trans b₂.symm) (Prod.ext e (c₁.trans c₂.symm)), rfl, rfl, rfl⟩
  | sweep t => exact ⟨fwd_det h, back_det⟩
  | push => exact ⟨fwd_det id_det, back_det⟩
  | pop => exact ⟨fwd_det id_det, back_det⟩

end
end Arche.Lessons.Complexity.Machine
