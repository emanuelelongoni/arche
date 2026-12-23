import Arche.Lessons.Complexity.Machine

/-!
# Structured programs and the machines that carry them out

A program is built from single actions by sequence, branching and loops. `Run P s t` says that a
run of `P` can lead from `s` to `t`, and `Vis P s u` that a run from `s`, finished or not, can pass
through `u`. If the actions are transition tables, then the program is carried out by a machine
(`machine`), and `machine_reach` says what its reachable configurations are.
-/

namespace Arche.Lessons.Complexity.Machine

open Relation

inductive Prog (σ : Type) (A : Type)
  | atom (a : A)
  | seq (p q : Prog σ A)
  | ite (b : σ → Prop) (p q : Prog σ A)
  | loop (b : σ → Prop) (p : Prog σ A)

namespace Prog
variable {σ τ A B S T : Type}

section semantics
variable (act : A → S → S → Prop) (ct : S → σ)

def Run : Prog σ A → S → S → Prop
  | atom a, s, t => act a s t
  | seq p q, s, t => ∃ u, Run p s u ∧ Run q u t
  | ite b p q, s, t => (b (ct s) ∧ Run p s t) ∨ (¬ b (ct s) ∧ Run q s t)
  | loop b p, s, t => ReflTransGen (fun s t => b (ct s) ∧ Run p s t) s t ∧ ¬ b (ct t)

def Vis : Prog σ A → S → S → Prop
  | atom _, s, u => u = s
  | seq p q, s, u => Vis p s u ∨ ∃ t, Run act ct p s t ∧ Vis q t u
  | ite b p q, s, u => u = s ∨ (b (ct s) ∧ Vis p s u) ∨ (¬ b (ct s) ∧ Vis q s u)
  | loop b p, s, u => ∃ t, ReflTransGen (fun s t => b (ct s) ∧ Run act ct p s t) s t ∧
      (u = t ∨ b (ct t) ∧ Vis p t u)

variable {act ct}

lemma vis_self (P : Prog σ A) (s : S) : Vis act ct P s s := by
  induction P with
  | atom => rfl
  | seq p q ih _ => exact .inl ih
  | ite => exact .inl rfl
  | loop => exact ⟨s, .refl, .inl rfl⟩

lemma run_loop {b : σ → Prop} {p : Prog σ A} {s t : S} : Run act ct (loop b p) s t ↔
    (b (ct s) ∧ ∃ u, Run act ct p s u ∧ Run act ct (loop b p) u t) ∨ (¬ b (ct s) ∧ t = s) := by
  constructor
  · rintro ⟨h, e⟩
    rcases ReflTransGen.cases_head h with rfl | ⟨u, ⟨c, r⟩, h⟩
    · exact .inr ⟨e, rfl⟩
    · exact .inl ⟨c, u, r, h, e⟩
  · rintro (⟨c, u, r, h, e⟩ | ⟨e, rfl⟩)
    · exact ⟨.head ⟨c, r⟩ h, e⟩
    · exact ⟨.refl, e⟩

lemma vis_loop {b : σ → Prop} {p : Prog σ A} {s u : S} : Vis act ct (loop b p) s u ↔
    u = s ∨ (b (ct s) ∧ (Vis act ct p s u ∨
      ∃ t, Run act ct p s t ∧ Vis act ct (loop b p) t u)) := by
  constructor
  · rintro ⟨t, h, e⟩
    rcases ReflTransGen.cases_head h with rfl | ⟨v, ⟨c, r⟩, h⟩
    · exact e.imp id fun e => ⟨e.1, .inl e.2⟩
    · exact .inr ⟨c, .inr ⟨v, r, t, h, e⟩⟩
  · rintro (rfl | ⟨c, e | ⟨v, r, t, h, e⟩⟩)
    · exact vis_self _ _
    · exact ⟨s, .refl, .inr ⟨c, e⟩⟩
    · exact ⟨t, .head ⟨c, r⟩ h, e⟩

/-- An invariant of the loop holds in the end; everything visited belongs to a round. -/
lemma loop_inv {b : σ → Prop} {p : Prog σ A} (I : S → Prop)
    (h : ∀ s t, I s → b (ct s) → Run act ct p s t → I t) {s t : S} (hs : I s)
    (r : ReflTransGen (fun s t => b (ct s) ∧ Run act ct p s t) s t) : I t := by
  induction r with
  | refl => exact hs
  | tail _ r ih => exact h _ _ ih r.1 r.2

end semantics

/-! ### Replacing the actions by programs -/

section bind
variable (T : A → Prog τ B) (π : τ → σ)

def bind : Prog σ A → Prog τ B
  | atom a => T a
  | seq p q => seq (bind p) (bind q)
  | ite b p q => ite (fun c => b (π c)) (bind p) (bind q)
  | loop b p => loop (fun c => b (π c)) (bind p)

variable {T π} {S' : Type} {act : A → S → S → Prop} {ct : S → σ}
  {act' : B → S' → S' → Prop} {ct' : S' → τ} {e : S → S'}

lemma run_bind (hπ : ∀ s, π (ct' (e s)) = ct s)
    (H : ∀ a s t, Run act' ct' (T a) (e s) t ↔ ∃ s', act a s s' ∧ t = e s')
    (P : Prog σ A) (s : S) (t : S') :
    Run act' ct' (bind T π P) (e s) t ↔ ∃ s', Run act ct P s s' ∧ t = e s' := by
  induction P generalizing s t with
  | atom a => exact H a s t
  | seq p q hp hq =>
    simp only [bind, Run, hp]
    constructor
    · rintro ⟨_, ⟨u, h, rfl⟩, k⟩
      obtain ⟨v, k', rfl⟩ := (hq _ _).mp k
      exact ⟨v, ⟨u, h, k'⟩, rfl⟩
    · rintro ⟨v, ⟨u, h, k⟩, rfl⟩
      exact ⟨_, ⟨u, h, rfl⟩, (hq _ _).mpr ⟨v, k, rfl⟩⟩
  | ite b p q hp hq =>
    simp only [bind, Run, hp, hq, hπ]
    constructor
    · rintro (⟨c, u, h, rfl⟩ | ⟨c, u, h, rfl⟩)
      · exact ⟨u, .inl ⟨c, h⟩, rfl⟩
      · exact ⟨u, .inr ⟨c, h⟩, rfl⟩
    · rintro ⟨u, ⟨c, h⟩ | ⟨c, h⟩, rfl⟩
      · exact .inl ⟨c, u, h, rfl⟩
      · exact .inr ⟨c, u, h, rfl⟩
  | loop b p hp =>
    simp only [bind, Run]
    constructor
    · rintro ⟨h, c⟩
      obtain ⟨u, k, rfl⟩ : ∃ u, ReflTransGen (fun s t => b (ct s) ∧ Run act ct p s t) s u ∧
          t = e u := by
        clear c
        induction h with
        | refl => exact ⟨s, .refl, rfl⟩
        | tail _ r ih =>
          obtain ⟨u, k, rfl⟩ := ih
          obtain ⟨v, r', rfl⟩ := (hp _ _).mp r.2
          exact ⟨v, k.tail ⟨by simpa only [hπ] using r.1, r'⟩, rfl⟩
      exact ⟨u, ⟨k, by simpa only [hπ] using c⟩, rfl⟩
    · rintro ⟨u, ⟨h, c⟩, rfl⟩
      refine ⟨?_, by simpa only [hπ] using c⟩
      exact ReflTransGen.lift e (fun a c r => ⟨by simpa only [hπ] using r.1,
        (hp _ _).mpr ⟨_, r.2, rfl⟩⟩) _ _ h

lemma vis_bind (hπ : ∀ s, π (ct' (e s)) = ct s)
    (H : ∀ a s t, Run act' ct' (T a) (e s) t ↔ ∃ s', act a s s' ∧ t = e s')
    (P : Prog σ A) (s : S) (u : S') (h : Vis act' ct' (bind T π P) (e s) u) :
    ∃ s', Vis act ct P s s' ∧ (u = e s' ∨ ∃ a, Vis act' ct' (T a) (e s') u) := by
  induction P generalizing s u with
  | atom a => exact ⟨s, rfl, .inr ⟨a, h⟩⟩
  | seq p q hp hq =>
    rcases h with h | ⟨t, r, h⟩
    · obtain ⟨s', k, l⟩ := hp _ _ h
      exact ⟨s', .inl k, l⟩
    · obtain ⟨v, r', rfl⟩ := (run_bind hπ H p s t).mp r
      obtain ⟨s', k, l⟩ := hq _ _ h
      exact ⟨s', .inr ⟨v, r', k⟩, l⟩
  | ite b p q hp hq =>
    simp only [bind, Vis, hπ] at h
    rcases h with rfl | ⟨c, h⟩ | ⟨c, h⟩
    · exact ⟨s, .inl rfl, .inl rfl⟩
    · obtain ⟨s', k, l⟩ := hp _ _ h
      exact ⟨s', .inr (.inl ⟨c, k⟩), l⟩
    · obtain ⟨s', k, l⟩ := hq _ _ h
      exact ⟨s', .inr (.inr ⟨c, k⟩), l⟩
  | loop b p hp =>
    simp only [bind, Vis] at h
    obtain ⟨t, h, l⟩ := h
    obtain ⟨v, k, rfl⟩ : ∃ v, ReflTransGen (fun s t => b (ct s) ∧ Run act ct p s t) s v ∧
        t = e v := by
      clear l
      induction h with
      | refl => exact ⟨s, .refl, rfl⟩
      | tail _ r ih =>
        obtain ⟨u, k, rfl⟩ := ih
        obtain ⟨v, r', rfl⟩ := (run_bind hπ H p _ _).mp r.2
        exact ⟨v, k.tail ⟨by simpa only [hπ] using r.1, r'⟩, rfl⟩
    rcases l with rfl | ⟨c, l⟩
    · exact ⟨v, ⟨v, k, .inl rfl⟩, .inl rfl⟩
    · obtain ⟨s', m, l⟩ := hp _ _ l
      exact ⟨s', ⟨v, k, .inr ⟨by simpa only [hπ] using c, m⟩⟩, l⟩

end bind

/-- Every action of the program has the property `D`. -/
def All (D : A → Prop) : Prog σ A → Prop
  | atom a => D a
  | seq p q => All D p ∧ All D q
  | ite _ p q => All D p ∧ All D q
  | loop _ p => All D p

lemma All.bind {D : A → Prop} {D' : B → Prop} {T : A → Prog τ B} {π : τ → σ}
    (h : ∀ a, D a → All D' (T a)) {P : Prog σ A} (hP : All D P) : All D' (bind T π P) := by
  induction P with
  | atom a => exact h a hP
  | seq p q hp hq => exact ⟨hp hP.1, hq hP.2⟩
  | ite b p q hp hq => exact ⟨hp hP.1, hq hP.2⟩
  | loop b p hp => exact hp hP

/-! ### Programs whose actions are transitions of a machine -/

section compile
variable {ι Γ : Type}

/-- The places of a program: its actions and its tests. -/
def Loc : Prog σ A → Type
  | atom _ => Unit
  | seq p q => Loc p ⊕ Loc q
  | ite _ p q => Option (Loc p ⊕ Loc q)
  | loop _ p => Option (Loc p)

instance finite_loc : ∀ P : Prog σ A, Finite (Loc P)
  | atom _ => inferInstanceAs (Finite Unit)
  | seq p q => by
    have := finite_loc p; have := finite_loc q
    exact inferInstanceAs (Finite (Loc p ⊕ Loc q))
  | ite _ p q => by
    have := finite_loc p; have := finite_loc q
    exact inferInstanceAs (Finite (Option (Loc p ⊕ Loc q)))
  | loop _ p => by
    have := finite_loc p
    exact inferInstanceAs (Finite (Option (Loc p)))

def entry : (P : Prog σ A) → Loc P
  | atom _ => ()
  | seq p _ => .inl (entry p)
  | ite _ _ _ => none
  | loop _ _ => none

/-- A step of the control that changes nothing on the tapes. -/
def Idle (g : ι → Γ) (d : Dir) (g' : ι → Γ) (μ : ι → Dir) : Prop :=
  d = .S ∧ g' = g ∧ μ = fun _ => .S

/-- The transitions within a program; `none` is the place after its end. -/
def tab : (P : Prog σ (Table ι Γ σ σ)) → Table ι Γ (Loc P × σ) (Option (Loc P) × σ)
  | atom t, (_, s), a, g, (o, s'), d, g', μ => o = none ∧ t s a g s' d g' μ
  | seq p q, (.inl l, s), a, g, (o, s'), d, g', μ =>
      ∃ o', tab p (l, s) a g (o', s') d g' μ ∧ o = some (o'.elim (.inr (entry q)) .inl)
  | seq _ q, (.inr l, s), a, g, (o, s'), d, g', μ =>
      ∃ o', tab q (l, s) a g (o', s') d g' μ ∧ o = o'.map .inr
  | ite b p q, (none, s), _, g, (o, s'), d, g', μ => Idle g d g' μ ∧ s' = s ∧
      (b s ∧ o = some (some (.inl (entry p))) ∨ ¬ b s ∧ o = some (some (.inr (entry q))))
  | ite _ p _, (some (.inl l), s), a, g, (o, s'), d, g', μ =>
      ∃ o', tab p (l, s) a g (o', s') d g' μ ∧ o = o'.map fun l => some (.inl l)
  | ite _ _ q, (some (.inr l), s), a, g, (o, s'), d, g', μ =>
      ∃ o', tab q (l, s) a g (o', s') d g' μ ∧ o = o'.map fun l => some (.inr l)
  | loop b p, (none, s), _, g, (o, s'), d, g', μ => Idle g d g' μ ∧ s' = s ∧
      (b s ∧ o = some (some (entry p)) ∨ ¬ b s ∧ o = none)
  | loop _ p, (some l, s), a, g, (o, s'), d, g', μ =>
      ∃ o', tab p (l, s) a g (o', s') d g' μ ∧ o = some o'

/-- A store together with a place. -/
def _root_.Arche.Lessons.Complexity.Machine.Cfg.at {L : Type} (c : Cfg ι Γ σ) (l : L) :
    Cfg ι Γ (L × σ) := ⟨(l, c.q), c.p, c.tape, c.head⟩

variable (x : List Bool)

/-- What an action does with a store. -/
abbrev does : Table ι Γ σ σ → Cfg ι Γ σ → Cfg ι Γ σ → Prop := fun t => t.Step x

/-- One step within a program. -/
def Go (P : Prog σ (Table ι Γ σ σ)) (l : Loc P) (s : Cfg ι Γ σ) (o : Option (Loc P))
    (t : Cfg ι Γ σ) : Prop := (tab P).Step x (s.at l) (t.at o)

variable {x}

lemma idle_iff {s t : Cfg ι Γ σ} : (∃ d g μ, (Idle (fun i => s.tape i (s.head i)) d g μ ∧ t.q = s.q)
    ∧ t.p = shift x s.p d ∧ (t.tape = fun i => Function.update (s.tape i) (s.head i) (g i)) ∧
    (t.head = fun i => s.head i + (μ i).int)) ↔ t = s := by
  constructor
  · rintro ⟨d, g, μ, ⟨⟨rfl, rfl, rfl⟩, h⟩, p, k, l⟩
    exact Cfg.ext h p (by simpa using k) (by simpa [Dir.int] using l)
  · rintro rfl
    exact ⟨_, _, _, ⟨⟨rfl, rfl, rfl⟩, rfl⟩, rfl, by simp, by simp [Dir.int]⟩

lemma go_atom {t : Table ι Γ σ σ} {l s o u} :
    Go x (atom t) l s o u ↔ o = none ∧ does x t s u := by
  simp only [Go, Table.Step, tab, Cfg.at, and_assoc]
  constructor
  · rintro ⟨d, g, μ, a, h⟩; exact ⟨a, d, g, μ, h⟩
  · rintro ⟨a, d, g, μ, h⟩; exact ⟨d, g, μ, a, h⟩

lemma go_seq₁ {p q : Prog σ (Table ι Γ σ σ)} {l s o u} : Go x (seq p q) (.inl l) s o u ↔
    ∃ o', Go x p l s o' u ∧ o = some (o'.elim (.inr (entry q)) .inl) := by
  simp only [Go, Table.Step, tab, Cfg.at]
  constructor
  · rintro ⟨d, g, μ, ⟨o', a, b⟩, h⟩; exact ⟨o', ⟨d, g, μ, a, h⟩, b⟩
  · rintro ⟨o', ⟨d, g, μ, a, h⟩, b⟩; exact ⟨d, g, μ, ⟨o', a, b⟩, h⟩

lemma go_seq₂ {p q : Prog σ (Table ι Γ σ σ)} {l s o u} : Go x (seq p q) (.inr l) s o u ↔
    ∃ o', Go x q l s o' u ∧ o = o'.map .inr := by
  simp only [Go, Table.Step, tab, Cfg.at]
  constructor
  · rintro ⟨d, g, μ, ⟨o', a, b⟩, h⟩; exact ⟨o', ⟨d, g, μ, a, h⟩, b⟩
  · rintro ⟨o', ⟨d, g, μ, a, h⟩, b⟩; exact ⟨d, g, μ, ⟨o', a, b⟩, h⟩

lemma go_ite₁ {b} {p q : Prog σ (Table ι Γ σ σ)} {l s o u} :
    Go x (ite b p q) (some (.inl l)) s o u ↔
      ∃ o', Go x p l s o' u ∧ o = o'.map fun l => some (.inl l) := by
  simp only [Go, Table.Step, tab, Cfg.at]
  constructor
  · rintro ⟨d, g, μ, ⟨o', a, b⟩, h⟩; exact ⟨o', ⟨d, g, μ, a, h⟩, b⟩
  · rintro ⟨o', ⟨d, g, μ, a, h⟩, b⟩; exact ⟨d, g, μ, ⟨o', a, b⟩, h⟩

lemma go_ite₂ {b} {p q : Prog σ (Table ι Γ σ σ)} {l s o u} :
    Go x (ite b p q) (some (.inr l)) s o u ↔
      ∃ o', Go x q l s o' u ∧ o = o'.map fun l => some (.inr l) := by
  simp only [Go, Table.Step, tab, Cfg.at]
  constructor
  · rintro ⟨d, g, μ, ⟨o', a, b⟩, h⟩; exact ⟨o', ⟨d, g, μ, a, h⟩, b⟩
  · rintro ⟨o', ⟨d, g, μ, a, h⟩, b⟩; exact ⟨d, g, μ, ⟨o', a, b⟩, h⟩

lemma go_loop {b} {p : Prog σ (Table ι Γ σ σ)} {l s o u} :
    Go x (loop b p) (some l) s o u ↔ ∃ o', Go x p l s o' u ∧ o = some o' := by
  simp only [Go, Table.Step, tab, Cfg.at]
  constructor
  · rintro ⟨d, g, μ, ⟨o', a, b⟩, h⟩; exact ⟨o', ⟨d, g, μ, a, h⟩, b⟩
  · rintro ⟨o', ⟨d, g, μ, a, h⟩, b⟩; exact ⟨d, g, μ, ⟨o', a, b⟩, h⟩

lemma go_ite₀ {b} {p q : Prog σ (Table ι Γ σ σ)} {s o u} : Go x (ite b p q) none s o u ↔ u = s ∧
    (b s.q ∧ o = some (some (.inl (entry p))) ∨ ¬ b s.q ∧ o = some (some (.inr (entry q)))) := by
  rw [← idle_iff (x := x) (s := s) (t := u)]
  simp only [Go, Table.Step, tab, Cfg.at]
  constructor
  · rintro ⟨d, g, μ, ⟨a, a', b⟩, h⟩; exact ⟨⟨d, g, μ, ⟨a, a'⟩, h⟩, b⟩
  · rintro ⟨⟨d, g, μ, ⟨a, a'⟩, h⟩, b⟩; exact ⟨d, g, μ, ⟨a, a', b⟩, h⟩

lemma go_loop₀ {b} {p : Prog σ (Table ι Γ σ σ)} {s o u} : Go x (loop b p) none s o u ↔ u = s ∧
    (b s.q ∧ o = some (some (entry p)) ∨ ¬ b s.q ∧ o = none) := by
  rw [← idle_iff (x := x) (s := s) (t := u)]
  simp only [Go, Table.Step, tab, Cfg.at]
  constructor
  · rintro ⟨d, g, μ, ⟨a, a', b⟩, h⟩; exact ⟨⟨d, g, μ, ⟨a, a'⟩, h⟩, b⟩
  · rintro ⟨⟨d, g, μ, ⟨a, a'⟩, h⟩, b⟩; exact ⟨d, g, μ, ⟨a, a', b⟩, h⟩

variable (x) in
/-- A run of `P` from `s` can be at the place `l` with the store `u`. -/
def At : (P : Prog σ (Table ι Γ σ σ)) → Cfg ι Γ σ → Loc P → Cfg ι Γ σ → Prop
  | atom _, s, _, u => u = s
  | seq p _, s, .inl l, u => At p s l u
  | seq p q, s, .inr l, u => ∃ t, Run (does x) Cfg.q p s t ∧ At q t l u
  | ite _ _ _, s, none, u => u = s
  | ite b p _, s, some (.inl l), u => b s.q ∧ At p s l u
  | ite b _ q, s, some (.inr l), u => ¬ b s.q ∧ At q s l u
  | loop b p, s, none, u =>
      ReflTransGen (fun s t => b (Cfg.q s) ∧ Run (does x) Cfg.q p s t) s u
  | loop b p, s, some l, u =>
      ∃ t, ReflTransGen (fun s t => b (Cfg.q s) ∧ Run (does x) Cfg.q p s t) s t ∧ b t.q ∧ At p t l u

lemma at_entry (P : Prog σ (Table ι Γ σ σ)) (s) : At x P s (entry P) s := by
  induction P generalizing s with
  | atom => rfl
  | seq p q ih _ => exact ih s
  | ite => rfl
  | loop => exact ReflTransGen.refl

lemma At.vis {P : Prog σ (Table ι Γ σ σ)} {s l u} (h : At x P s l u) :
    Vis (does x) Cfg.q P s u := by
  induction P generalizing s with
  | atom => exact h
  | seq p q hp hq =>
    rcases l with l | l
    · exact .inl (hp h)
    · obtain ⟨t, r, h⟩ := h
      exact .inr ⟨t, r, hq h⟩
  | ite b p q hp hq =>
    rcases l with _ | l | l
    · exact .inl h
    · exact .inr (.inl ⟨h.1, hp h.2⟩)
    · exact .inr (.inr ⟨h.1, hq h.2⟩)
  | loop b p hp =>
    rcases l with _ | l
    · exact ⟨u, h, .inl rfl⟩
    · obtain ⟨t, r, c, h⟩ := h
      exact ⟨t, r, .inr ⟨c, hp h⟩⟩

lemma At.go {P : Prog σ (Table ι Γ σ σ)} {s l u o v} (h : At x P s l u) (g : Go x P l u o v) :
    (∀ l', o = some l' → At x P s l' v) ∧ (o = none → Run (does x) Cfg.q P s v) := by
  induction P generalizing s with
  | atom =>
    obtain ⟨rfl, g'⟩ := go_atom.mp g
    obtain rfl : u = s := h
    exact ⟨by simp, fun _ => g'⟩
  | seq p q hp hq =>
    rcases l with l | l
    · obtain ⟨o', g', rfl⟩ := go_seq₁.mp g
      have := hp h g'
      rcases o' with _ | l'
      · refine ⟨?_, by simp⟩
        rintro _ ⟨⟩
        exact ⟨v, this.2 rfl, at_entry q v⟩
      · refine ⟨?_, by simp⟩
        rintro _ ⟨⟩
        exact this.1 _ rfl
    · obtain ⟨o', g', rfl⟩ := go_seq₂.mp g
      obtain ⟨t, r, h⟩ := h
      have := hq h g'
      rcases o' with _ | l'
      · exact ⟨fun _ e => (Option.some_ne_none _ e.symm).elim, fun _ => ⟨t, r, this.2 rfl⟩⟩
      · refine ⟨?_, fun e => (Option.some_ne_none _ e).elim⟩
        rintro _ ⟨⟩
        exact ⟨t, r, this.1 _ rfl⟩
  | ite b p q hp hq =>
    rcases l with _ | l | l
    · obtain ⟨rfl, ⟨c, rfl⟩ | ⟨c, rfl⟩⟩ := go_ite₀.mp g <;> obtain rfl : v = s := h <;>
        refine ⟨?_, by simp⟩ <;> rintro _ ⟨⟩ <;> exact ⟨c, at_entry _ _⟩
    · obtain ⟨o', g', rfl⟩ := go_ite₁.mp g
      have := hp h.2 g'
      rcases o' with _ | l'
      · exact ⟨by simp, fun _ => .inl ⟨h.1, this.2 rfl⟩⟩
      · refine ⟨?_, by simp⟩
        rintro _ ⟨⟩
        exact ⟨h.1, this.1 _ rfl⟩
    · obtain ⟨o', g', rfl⟩ := go_ite₂.mp g
      have := hq h.2 g'
      rcases o' with _ | l'
      · exact ⟨by simp, fun _ => .inr ⟨h.1, this.2 rfl⟩⟩
      · refine ⟨?_, by simp⟩
        rintro _ ⟨⟩
        exact ⟨h.1, this.1 _ rfl⟩
  | loop b p hp =>
    rcases l with _ | l
    · obtain ⟨rfl, ⟨c, rfl⟩ | ⟨c, rfl⟩⟩ := go_loop₀.mp g
      · refine ⟨?_, by simp⟩
        rintro _ ⟨⟩
        exact ⟨v, h, c, at_entry _ _⟩
      · exact ⟨by simp, fun _ => ⟨h, c⟩⟩
    · obtain ⟨o', g', rfl⟩ := go_loop.mp g
      obtain ⟨t, r, c, h⟩ := h
      have := hp h g'
      refine ⟨?_, by simp⟩
      rintro _ ⟨⟩
      rcases o' with _ | l'
      · exact r.tail ⟨c, this.2 rfl⟩
      · exact ⟨t, r, c, this.1 _ rfl⟩

variable (x) in
/-- One step on places and stores; it starts within the program. -/
def Move (P : Prog σ (Table ι Γ σ σ)) (a b : Option (Loc P) × Cfg ι Γ σ) : Prop :=
  ∃ l, a.1 = some l ∧ Go x P l a.2 b.1 b.2

lemma run_path {P : Prog σ (Table ι Γ σ σ)} {s t} (h : Run (does x) Cfg.q P s t) :
    ReflTransGen (Move x P) (some (entry P), s) (none, t) := by
  induction P generalizing s t with
  | atom a => exact .single ⟨(), rfl, go_atom.mpr ⟨rfl, h⟩⟩
  | seq p q hp hq =>
    obtain ⟨u, h, k⟩ := h
    have A := ReflTransGen.lift (p := Move x (seq p q))
      (fun a : Option (Loc p) × Cfg ι Γ σ => (some (a.1.elim (.inr (entry q)) .inl), a.2))
      (by rintro ⟨a, s⟩ b ⟨l, rfl, g⟩; exact ⟨.inl l, rfl, go_seq₁.mpr ⟨_, g, rfl⟩⟩) _ _ (hp h)
    have B := ReflTransGen.lift (p := Move x (seq p q))
      (fun a : Option (Loc q) × Cfg ι Γ σ => (a.1.map .inr, a.2))
      (by rintro ⟨a, s⟩ b ⟨l, rfl, g⟩; exact ⟨.inr l, rfl, go_seq₂.mpr ⟨_, g, rfl⟩⟩) _ _ (hq k)
    exact A.trans B
  | ite b p q hp hq =>
    rcases h with ⟨c, h⟩ | ⟨c, h⟩
    · have B := ReflTransGen.lift (p := Move x (ite b p q))
        (fun a : Option (Loc p) × Cfg ι Γ σ => (a.1.map fun l => some (.inl l), a.2))
        (by rintro ⟨a, s⟩ b ⟨l, rfl, g⟩; exact ⟨_, rfl, go_ite₁.mpr ⟨_, g, rfl⟩⟩) _ _ (hp h)
      refine .head ?_ B
      exact ⟨none, rfl, go_ite₀.mpr ⟨rfl, .inl ⟨c, rfl⟩⟩⟩
    · have B := ReflTransGen.lift (p := Move x (ite b p q))
        (fun a : Option (Loc q) × Cfg ι Γ σ => (a.1.map fun l => some (.inr l), a.2))
        (by rintro ⟨a, s⟩ b ⟨l, rfl, g⟩; exact ⟨_, rfl, go_ite₂.mpr ⟨_, g, rfl⟩⟩) _ _ (hq h)
      refine .head ?_ B
      exact ⟨none, rfl, go_ite₀.mpr ⟨rfl, .inr ⟨c, rfl⟩⟩⟩
  | loop b p hp =>
    obtain ⟨h, c⟩ := h
    have A : ReflTransGen (Move x (loop b p)) (some none, s) (some none, t) := by
      clear c
      induction h with
      | refl => exact .refl
      | tail _ r ih =>
        have B := ReflTransGen.lift (p := Move x (loop b p))
          (fun a : Option (Loc p) × Cfg ι Γ σ => (some a.1, a.2))
          (by rintro ⟨a, s⟩ b ⟨l, rfl, g⟩; exact ⟨_, rfl, go_loop.mpr ⟨_, g, rfl⟩⟩) _ _ (hp r.2)
        refine ih.trans (.head ?_ B)
        exact ⟨none, rfl, go_loop₀.mpr ⟨rfl, .inl ⟨r.1, rfl⟩⟩⟩
    exact A.tail ⟨none, rfl, go_loop₀.mpr ⟨rfl, .inr ⟨c, rfl⟩⟩⟩

lemma idle_det {g : ι → Γ} {d₁ g₁ μ₁ d₂ g₂ μ₂} (a : Idle g d₁ g₁ μ₁) (b : Idle g d₂ g₂ μ₂) :
    d₁ = d₂ ∧ g₁ = g₂ ∧ μ₁ = μ₂ := by
  obtain ⟨rfl, rfl, rfl⟩ := a
  obtain ⟨rfl, rfl, rfl⟩ := b
  exact ⟨rfl, rfl, rfl⟩

lemma tab_det {P : Prog σ (Table ι Γ σ σ)} (h : All Table.Det P) : (tab P).Det := by
  induction P with
  | atom t =>
    rintro ⟨l, s⟩ a g ⟨o₁, s₁⟩ d₁ g₁ μ₁ ⟨o₂, s₂⟩ d₂ g₂ μ₂ ⟨rfl, h₁⟩ ⟨rfl, h₂⟩
    obtain ⟨rfl, r⟩ := h _ _ _ _ _ _ _ _ _ _ _ h₁ h₂
    exact ⟨rfl, r⟩
  | seq p q hp hq =>
    rintro ⟨l | l, s⟩ a g ⟨o₁, s₁⟩ d₁ g₁ μ₁ ⟨o₂, s₂⟩ d₂ g₂ μ₂ ⟨u, h₁, rfl⟩ ⟨v, h₂, rfl⟩
    · obtain ⟨e, r⟩ := hp h.1 _ _ _ _ _ _ _ _ _ _ _ h₁ h₂
      cases e; exact ⟨rfl, r⟩
    · obtain ⟨e, r⟩ := hq h.2 _ _ _ _ _ _ _ _ _ _ _ h₁ h₂
      cases e; exact ⟨rfl, r⟩
  | ite b p q hp hq =>
    rintro ⟨_ | l | l, s⟩ a g ⟨o₁, s₁⟩ d₁ g₁ μ₁ ⟨o₂, s₂⟩ d₂ g₂ μ₂ h₁ h₂
    · obtain ⟨i, rfl, k⟩ := h₁
      obtain ⟨j, rfl, l⟩ := h₂
      refine ⟨?_, idle_det i j⟩
      rcases k with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> rcases l with ⟨c', rfl⟩ | ⟨c', rfl⟩ <;>
        first | rfl | exact absurd c c' | exact absurd c' c
    · obtain ⟨u, h₁, rfl⟩ := h₁
      obtain ⟨v, h₂, rfl⟩ := h₂
      obtain ⟨e, r⟩ := hp h.1 _ _ _ _ _ _ _ _ _ _ _ h₁ h₂
      cases e; exact ⟨rfl, r⟩
    · obtain ⟨u, h₁, rfl⟩ := h₁
      obtain ⟨v, h₂, rfl⟩ := h₂
      obtain ⟨e, r⟩ := hq h.2 _ _ _ _ _ _ _ _ _ _ _ h₁ h₂
      cases e; exact ⟨rfl, r⟩
  | loop b p hp =>
    rintro ⟨_ | l, s⟩ a g ⟨o₁, s₁⟩ d₁ g₁ μ₁ ⟨o₂, s₂⟩ d₂ g₂ μ₂ h₁ h₂
    · obtain ⟨i, rfl, k⟩ := h₁
      obtain ⟨j, rfl, l⟩ := h₂
      refine ⟨?_, idle_det i j⟩
      rcases k with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> rcases l with ⟨c', rfl⟩ | ⟨c', rfl⟩ <;>
        first | rfl | exact absurd c c' | exact absurd c' c
    · obtain ⟨u, h₁, rfl⟩ := h₁
      obtain ⟨v, h₂, rfl⟩ := h₂
      obtain ⟨e, r⟩ := hp h _ _ _ _ _ _ _ _ _ _ _ h₁ h₂
      cases e; exact ⟨rfl, r⟩

/-- The machine of a program. Its states are pairs of a place and a value of the control. After
the end of the program it accepts or rejects as `ok` says, and it rejects where the program has no
possible next step. -/
def machine [hι : Finite ι] [hσ : Finite σ] [hΓ : Finite Γ] (P : Prog σ (Table ι Γ σ σ))
    (blank : Γ) (s₀ : σ) (ok : σ → Prop) : TM where
  ι := ι
  Q := Option (Option (Loc P) × σ)
  Γ := Γ
  finι := hι
  finQ := inferInstance
  finΓ := hΓ
  blank := blank
  start := some (some (entry P), s₀)
  acc := {q | ∃ s, q = some (none, s) ∧ ok s}
  rej := {q | q = none ∨ ∃ s, q = some (none, s) ∧ ¬ ok s}
  disj := by
    rw [Set.disjoint_left]
    rintro _ ⟨s, rfl, h⟩ (k | ⟨s', k, h'⟩)
    · cases k
    · cases k; exact h' h
  tr q a g q' d g' μ := ∃ l s, q = some (some l, s) ∧
    ((∃ o, q' = some o ∧ tab P (l, s) a g o d g' μ) ∨
      (q' = none ∧ Idle g d g' μ ∧ ¬ ∃ o d g' μ, tab P (l, s) a g o d g' μ))
  total := by
    rintro (_ | ⟨_ | l, s⟩) h a g
    · exact absurd (.inr (.inl rfl)) h
    · by_cases k : ok s
      · exact absurd (.inl ⟨s, rfl, k⟩) h
      · exact absurd (.inr (.inr ⟨s, rfl, k⟩)) h
    · by_cases k : ∃ o d g' μ, tab P (l, s) a g o d g' μ
      · obtain ⟨o, d, g', μ, k⟩ := k
        exact ⟨some o, d, g', μ, l, s, rfl, .inl ⟨o, rfl, k⟩⟩
      · exact ⟨none, _, _, _, l, s, rfl, .inr ⟨rfl, ⟨rfl, rfl, rfl⟩, k⟩⟩

variable [Finite ι] [Finite σ] [Finite Γ] {P : Prog σ (Table ι Γ σ σ)} {blank : Γ} {s₀ : σ}
  {ok : σ → Prop}

/-- The store at the beginning. -/
def begin (blank : Γ) (s₀ : σ) : Cfg ι Γ σ := ⟨s₀, 0, fun _ _ => blank, fun _ => 0⟩

lemma machine_det (h : All Table.Det P) : (machine P blank s₀ ok).Det := by
  rintro q - a g q₁ d₁ g₁ μ₁ q₂ d₂ g₂ μ₂ ⟨l, s, rfl, h₁⟩ ⟨l', s', e, h₂⟩
  cases e
  rcases h₁ with ⟨o₁, rfl, h₁⟩ | ⟨rfl, i, n⟩ <;> rcases h₂ with ⟨o₂, rfl, h₂⟩ | ⟨rfl, j, m⟩
  · obtain ⟨rfl, r⟩ := tab_det h _ _ _ _ _ _ _ _ _ _ _ h₁ h₂
    exact ⟨rfl, r⟩
  · exact absurd ⟨_, _, _, _, h₁⟩ m
  · exact absurd ⟨_, _, _, _, h₂⟩ n
  · exact ⟨rfl, idle_det i j⟩

/-- Every reachable configuration of the machine belongs to a visited store, or to a store at the
end of the program. -/
theorem machine_reach {c} (h : (machine P blank s₀ ok).Reach x c) :
    ∃ u : Cfg ι Γ σ, (c.p = u.p ∧ c.tape = u.tape ∧ c.head = u.head) ∧
      ((c.q = some (none, u.q) ∧ Run (does x) Cfg.q P (begin blank s₀) u) ∨
        ((∀ s, c.q ≠ some (none, s)) ∧ Vis (does x) Cfg.q P (begin blank s₀) u)) := by
  suffices H : ∃ u : Cfg ι Γ σ, (c.p = u.p ∧ c.tape = u.tape ∧ c.head = u.head) ∧
      ((c.q = some (none, u.q) ∧ Run (does x) Cfg.q P (begin blank s₀) u) ∨
        (∃ l, c.q = some (some l, u.q) ∧ At x P (begin blank s₀) l u) ∨
        (c.q = none ∧ Vis (does x) Cfg.q P (begin blank s₀) u)) by
    obtain ⟨u, e, h | ⟨l, h, k⟩ | ⟨h, k⟩⟩ := H
    · exact ⟨u, e, .inl h⟩
    · exact ⟨u, e, .inr ⟨by rw [h]; rintro s ⟨⟩, k.vis⟩⟩
    · exact ⟨u, e, .inr ⟨by rw [h]; rintro s ⟨⟩, k⟩⟩
  induction h with
  | refl =>
    exact ⟨begin blank s₀, ⟨rfl, rfl, rfl⟩, .inr (.inl ⟨_, rfl, at_entry _ _⟩)⟩
  | @tail c c' _ st ih =>
    obtain ⟨u, ⟨e₁, e₂, e₃⟩, h⟩ := ih
    obtain ⟨-, d, g, μ, ⟨l, s, hq, t⟩, h₁, h₂, h₃⟩ := st
    rcases h with ⟨h, -⟩ | ⟨l', h, k⟩ | ⟨h, -⟩
    · rw [h] at hq; cases hq
    · rw [h] at hq; cases hq
      rcases t with ⟨⟨o, s'⟩, ho, t⟩ | ⟨ho, i, -⟩
      · let v : Cfg ι Γ σ := ⟨s', c'.p, c'.tape, c'.head⟩
        have go : Go x P l u o v := by
          refine ⟨d, g, μ, ?_, ?_, ?_, ?_⟩
          · rw [e₁, e₂, e₃] at t; exact t
          · rw [e₁] at h₁; exact h₁
          · rw [e₂, e₃] at h₂; exact h₂
          · rw [e₃] at h₃; exact h₃
        have := k.go go
        refine ⟨v, ⟨rfl, rfl, rfl⟩, ?_⟩
        rcases o with _ | l'
        · exact .inl ⟨ho, this.2 rfl⟩
        · exact .inr (.inl ⟨l', ho, this.1 _ rfl⟩)
      · obtain ⟨rfl, rfl, rfl⟩ := i
        refine ⟨u, ⟨h₁.trans e₁, ?_, ?_⟩, .inr (.inr ⟨ho, k.vis⟩)⟩
        · rw [h₂, ← e₂]; simp
        · rw [h₃, ← e₃]; simp [Dir.int]
    · rw [h] at hq; cases hq

/-- Each run of the program is carried out by the machine. -/
theorem reach_of_run {u : Cfg ι Γ σ} (h : Run (does x) Cfg.q P (begin blank s₀) u) :
    (machine P blank s₀ ok).Reach x ⟨some (none, u.q), u.p, u.tape, u.head⟩ := by
  refine ReflTransGen.lift (p := (machine P blank s₀ ok).Step x)
    (fun a : Option (Loc P) × Cfg ι Γ σ => ⟨some (a.1, a.2.q), a.2.p, a.2.tape, a.2.head⟩) ?_ _ _
    (run_path h)
  rintro ⟨_, s⟩ ⟨o, t⟩ ⟨l, rfl, d, g, μ, k, r⟩
  refine ⟨?_, d, g, μ, ⟨l, s.q, rfl, .inl ⟨_, rfl, k⟩⟩, r⟩
  rintro (⟨_, e, _⟩ | e | ⟨_, e, _⟩) <;> cases e

theorem machine_accepts : (machine P blank s₀ ok).Accepts x ↔
    ∃ u : Cfg ι Γ σ, Run (does x) Cfg.q P (begin blank s₀) u ∧ ok u.q := by
  constructor
  · rintro ⟨c, h, s, e, k⟩
    obtain ⟨u, -, ⟨e', r⟩ | ⟨n, -⟩⟩ := machine_reach h
    · rw [e] at e'; cases e'; exact ⟨u, r, k⟩
    · exact absurd e (n s)
  · rintro ⟨u, r, k⟩
    exact ⟨_, reach_of_run r, u.q, rfl, k⟩

theorem machine_halts {u : Cfg ι Γ σ} (h : Run (does x) Cfg.q P (begin blank s₀) u) :
    ∃ c, (machine P blank s₀ ok).Reach x c ∧
      c.q ∈ (machine P blank s₀ ok).acc ∪ (machine P blank s₀ ok).rej := by
  refine ⟨_, reach_of_run h, ?_⟩
  by_cases k : ok u.q
  · exact .inl ⟨u.q, rfl, k⟩
  · exact .inr (.inr ⟨u.q, rfl, k⟩)

end compile
end Prog
end Arche.Lessons.Complexity.Machine
